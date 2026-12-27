//! Kode terselesaikan: bentuk program yang dijalankan mesin penafsir.
//!
//! Penurunan ([`super::turun`]) menyelesaikan semua keputusan statis sekali
//! saja: nama variabel menjadi nomor slot bingkai, tipe numerik menjadi
//! deskriptor [`Num`], pemanggilan menjadi indeks fungsi atau jenis bawaan,
//! dan bentuk tempat (`a.b[i]`) beserta sifat stabilnya dihitung di muka.
//! Mesin tidak pernah lagi mencari nama, menyalin `Ty`, atau membaca tabel
//! hash per ekspresi.

use super::nilai::{Proyeksi, Teks};
use crate::analisis::pola::Tuju;
use crate::analisis::Ikatan;
use crate::pustaka::Pustaka;
use crate::sintaks::ast::Ty;
use crate::sistem::Sistem;
use std::rc::Rc;
use std::sync::Arc;

/// Cara melipat hasil aritmetika ke lebar tipenya (dipakai saat penjaga
/// dimatikan oleh `takaman`, sehingga luber membungkus seperti LLVM).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Lipat {
    I8,
    U8,
    I32,
    U64,
    Log,
    Tidak,
}

/// Deskriptor tipe bilangan bulat.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Num {
    pub bertanda: bool,
    pub lo: i128,
    pub hi: i128,
    pub lipat: Lipat,
    /// Lebar untuk pemeriksaan geser (`<<`, `>>`).
    pub lebar_geser: i64,
    /// `bil` (i64 penuh): jalur cepat tanpa i128.
    pub i64_penuh: bool,
}

impl Num {
    pub fn dari(t: &Ty) -> Num {
        let (bertanda, lo, hi, lipat) = match t {
            Ty::Bil => (true, i64::MIN as i128, i64::MAX as i128, Lipat::Tidak),
            Ty::Bil32 => (true, i32::MIN as i128, i32::MAX as i128, Lipat::I32),
            Ty::Bil8 => (true, i8::MIN as i128, i8::MAX as i128, Lipat::I8),
            Ty::Nat => (false, 0, u64::MAX as i128, Lipat::U64),
            Ty::Nat8 | Ty::Huruf => (false, 0, 255, Lipat::U8),
            Ty::Log => (false, 0, 1, Lipat::Log),
            _ => (false, i64::MIN as i128, i64::MAX as i128, Lipat::Tidak),
        };
        let lebar_geser = match t {
            Ty::Bil8 | Ty::Nat8 => 8,
            Ty::Bil32 => 32,
            _ => 64,
        };
        Num {
            bertanda,
            lo,
            hi,
            lipat,
            lebar_geser,
            i64_penuh: matches!(t, Ty::Bil),
        }
    }

    /// Tafsirkan pola bit `v` sebagai bilangan tipe ini.
    #[inline]
    pub fn ke_i128(self, v: i64) -> i128 {
        if self.bertanda {
            v as i128
        } else {
            (v as u64) as i128
        }
    }

    /// Lipat `x` ke lebar tipe lalu kembalikan pola bit `i64`.
    #[inline]
    pub fn dari_i128(self, x: i128) -> i64 {
        let x = match self.lipat {
            Lipat::I8 => (x as i8) as i128,
            Lipat::U8 => (x as u8) as i128,
            Lipat::I32 => (x as i32) as i128,
            Lipat::U64 => (x as u64) as i128,
            Lipat::Log => (x != 0) as i128,
            Lipat::Tidak => x,
        };
        if self.bertanda {
            x as i64
        } else {
            x as u64 as i64
        }
    }

    #[inline]
    pub fn muat(self, x: i128) -> bool {
        x >= self.lo && x <= self.hi
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OpArit {
    Tambah,
    Kurang,
    Kali,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OpPecah {
    Tambah,
    Kurang,
    Kali,
    Bagi,
    Sisa,
    Lain,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OpBanding {
    Sama,
    TidakSama,
    Kecil,
    KecilSama,
    Besar,
    BesarSama,
}

impl OpBanding {
    #[inline]
    pub fn uji<T: PartialOrd>(self, a: T, b: T) -> bool {
        match self {
            OpBanding::Sama => a == b,
            OpBanding::TidakSama => a != b,
            OpBanding::Kecil => a < b,
            OpBanding::KecilSama => a <= b,
            OpBanding::Besar => a > b,
            OpBanding::BesarSama => a >= b,
        }
    }
}

/// Cara membandingkan, ditentukan dari tipe operan kiri.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum JenisBanding {
    Bulat {
        bertanda: bool,
    },
    Pecah,
    Teks,
    Log,
    /// Kesetaraan struktural: struk, enumerasi, larik, irisan, daftar, peta.
    Struktur,
}

/// Cara mencetak nilai bulat.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sajian {
    Biasa,
    Nat,
    Huruf,
}

/// Konversi `sebagai` yang sudah diputuskan saat penurunan.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Konversi {
    Sama,
    KePecah {
        dari: Num,
    },
    DariPecah {
        ke: Num,
    },
    Bulat {
        dari: Num,
        ke: Num,
    },
    /// `x sebagai teks`: sama dengan yang dicetak `cetak(x)`.
    KeTeks(Sajian),
    /// `teks sebagai pecah`.
    TeksKePecah,
    /// `teks sebagai bil` dan tipe bulat lain.
    TeksKeBulat {
        ke: Num,
    },
}

/// Medan literal struk atau muatan varian, menurut urutan dihitungnya.
pub(super) struct Isi {
    pub(super) nilai: Box<[E]>,
    /// Tempat tiap nilai, bila bukan berurutan dari nol.
    pub(super) letak: Option<Box<[usize]>>,
}

/// Ekspresi.
pub(crate) enum E {
    Bulat(i64),
    Pecah(f64),
    Log(bool),
    Teks(Teks),
    /// `a + b` pada teks.
    Sambung(Box<E>, Box<E>),
    /// `dasar[dari..sampai]` pada teks.
    Potong(Box<Potong>),
    /// Baca variabel (mengikuti satu lapis rujukan).
    Var(u32),
    /// Medan, indeks, atau alamat sebagai nilai.
    Tempat(Box<P>),
    /// Nilai untuk disimpan dari tempat bertipe rujukan: rujukan tetap
    /// rujukan, sehingga salinan nama lain menunjuk target yang sama.
    Simpan(Box<P>),
    /// Isi yang dirujuk elemen bertipe rujukan.
    Isi(Box<P>),
    Arit {
        op: OpArit,
        num: Num,
        a: Box<E>,
        b: Box<E>,
        baris: u32,
    },
    Bagi {
        sisa: bool,
        num: Num,
        a: Box<E>,
        b: Box<E>,
        baris: u32,
    },
    Geser {
        kiri: bool,
        num: Num,
        a: Box<E>,
        b: Box<E>,
        baris: u32,
    },
    OpPecah {
        op: OpPecah,
        a: Box<E>,
        b: Box<E>,
    },
    Banding {
        op: OpBanding,
        jenis: JenisBanding,
        a: Box<E>,
        b: Box<E>,
    },
    Dan(Box<E>, Box<E>),
    Atau(Box<E>, Box<E>),
    Bukan(Box<E>),
    NegBulat {
        num: Num,
        a: Box<E>,
        baris: u32,
    },
    NegPecah(Box<E>),
    Sebagai {
        a: Box<E>,
        konversi: Konversi,
        baris: u32,
    },
    StrukLit {
        nama: Rc<str>,
        medan: Isi,
    },
    Varian {
        nama: Rc<str>,
        indeks: usize,
        muatan: Isi,
    },
    /// Muatan varian yang disimpan di kotaknya sendiri.
    Kotak(Box<E>),
    Larik(Box<[E]>),
    /// `[nilai; n]`.
    Ulang(Box<E>, usize),
    Panggil {
        fungsi: u32,
        args: Box<[Arg]>,
        /// Jumlah argumen kurang dari parameter (galat setelah evaluasi).
        kurang: bool,
    },
    /// Closure, atau nama fungsi sebagai nilai.
    Closure(Box<BuatClosure>),
    /// Panggilan lewat nilai fungsi.
    PanggilNilai(Box<PanggilNilai>),
    Bawaan(Box<Bawaan>),
    /// `jika` dan `cocok` di dalam ekspresi. Yang hasilnya langsung disimpan
    /// diturunkan menjadi pernyataan, lihat `Penurun::tanam`.
    Jika(Box<PilihJika>),
    Cocok(Box<PilihCocok>),
    /// Galat runtime yang sudah diketahui saat penurunan.
    Galat(Rc<str>),
}

/// Cabang bernilai: isinya dijalankan, lalu nilainya dihitung.
pub(crate) struct Cabang {
    pub isi: Blok,
    /// `None` bila isinya selalu menghentikan program.
    pub nilai: Option<E>,
}

pub(crate) struct PilihJika {
    pub kond: E,
    pub maka: Cabang,
    pub lain: Cabang,
}

pub(crate) struct PilihCocok {
    pub nilai: E,
    pub kasus: Kasus<Cabang>,
}

pub(crate) struct Potong {
    pub dasar: E,
    pub dari: Option<E>,
    pub sampai: Option<E>,
    pub inklusif: bool,
    pub baris: u32,
}

/// Tempat (lvalue) beserta sifat stabilnya: tempat stabil dapat diuraikan
/// menjadi akar + proyeksi tanpa mengevaluasi ulang ekspresi indeksnya.
pub(crate) struct P {
    pub jenis: JenisP,
    pub stabil: bool,
}

pub(crate) enum JenisP {
    Var(u32),
    Medan {
        dasar: Box<P>,
        /// Indeks medan menurut tipe statis dasar.
        idx: Option<usize>,
        nama: Rc<str>,
        /// Dasar bertipe rujukan.
        rujukan: bool,
    },
    Indeks {
        dasar: Box<P>,
        indeks: Box<E>,
        /// Baris ekspresi indeks utuh (untuk pembacaan nilai).
        baris: u32,
        /// Baris ekspresi indeks di dalam kurung (untuk penguraian tempat).
        baris_indeks: u32,
        /// Dasar bertipe `Daftar`/larik tetap (atau rujukan ke keduanya).
        ulang: bool,
        /// Dasar bertipe rujukan.
        rujukan: bool,
    },
    /// `p[k]`: nilai di kunci `k`, yang harus sudah ada.
    Kunci {
        peta: Box<P>,
        kunci: Box<E>,
        baris: u32,
        /// Petanya bertipe rujukan.
        rujukan: bool,
    },
    Alamat(Box<P>),
    Lain(Box<E>),
}

/// Pemakaian satu kunci `Peta` atau `Himpunan`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OpKunci {
    Punya,
    /// `h.tambah(x)`.
    Tambah,
    Hapus,
    Keluarkan,
}

pub(crate) struct BuatClosure {
    pub fungsi: u32,
    /// Isi slot sesudah parameter, menurut urutannya.
    pub tangkapan: Box<[Arg]>,
}

pub(crate) struct PanggilNilai {
    pub fungsi: E,
    pub args: Box<[Arg]>,
}

/// Argumen pemanggilan fungsi, atau tangkapan closure.
pub(crate) enum Arg {
    /// Parameter nilai: disalin, kecuali parameter irisan yang memandang
    /// penyimpanan pemanggil.
    Nilai { e: E, irisan: bool },
    /// Parameter rujukan: sel tempat asal dipakai bersama.
    Sel(P),
    /// Closure dibuat setelah argumen lainnya dievaluasi.
    Closure(BuatClosure),
}

pub(crate) enum CaraUrut {
    /// Dari yang terkecil.
    Biasa(JenisBanding),
    Fungsi {
        pembanding: E,
        /// Elemennya dipinjamkan ke pembanding, bukan disalin.
        rujukan: bool,
    },
}

pub(crate) enum Bawaan {
    Cetak {
        baris_baru: bool,
        args: Box<[(E, Sajian)]>,
    },
    Panjang(E),
    Ambil {
        wadah: P,
        ulang: bool,
        indeks: E,
        baris: u32,
    },
    Daftar,
    /// `peta()` atau `himpunan()`.
    Peta,
    Kunci {
        apa: OpKunci,
        wadah: P,
        kunci: E,
        baris: u32,
    },
    /// `p.ambil(k, bawaan)`.
    AmbilKunci {
        peta: P,
        kunci: E,
        bawaan: E,
    },
    Tambah {
        sel: P,
        nilai: E,
    },
    Sisip {
        sel: P,
        indeks: E,
        nilai: E,
        baris: u32,
    },
    Hapus {
        sel: P,
        indeks: E,
        baris: u32,
    },
    /// Tanpa indeks: elemen terakhir.
    Keluarkan {
        sel: P,
        indeks: Option<E>,
        baris: u32,
    },
    Tukar {
        sel: P,
        i: E,
        j: E,
        baris: u32,
    },
    Urutkan {
        sel: P,
        cara: CaraUrut,
    },
    Gagal(E),
    Sistem {
        apa: Sistem,
        args: Box<[E]>,
        baris: u32,
    },
    Pustaka {
        fungsi: Pustaka,
        penerima: E,
        args: Box<[E]>,
    },
}

/// Pernyataan.
pub(crate) enum S {
    Ikat {
        slot: u32,
        nilai: E,
    },
    TugasVar {
        slot: u32,
        nilai: E,
    },
    /// Penugasan bilangan bulat ke variabel: jalur cepat tanpa `Nilai` antara.
    TugasVarBulat {
        slot: u32,
        nilai: E,
    },
    /// `x = v` dengan `x` rujukan: isinya yang diganti.
    TugasIsi {
        slot: u32,
        nilai: E,
    },
    TugasIndeks {
        dasar: E,
        indeks: E,
        nilai: E,
        baris: u32,
    },
    /// `p[k] = v`: tambah kuncinya, atau ganti nilainya.
    TugasKunci {
        peta: E,
        kunci: E,
        nilai: E,
    },
    TugasMedan {
        slot: u32,
        jalur: Box<[Proyeksi]>,
        nilai: E,
    },
    /// Penugasan ke tempat yang melewati elemen wadah (`d[i].x = v`):
    /// indeks dievaluasi sekali, lalu ditulis menembus proyeksinya.
    TugasTempat {
        tempat: P,
        nilai: E,
        baris: u32,
    },
    Jika {
        kond: E,
        maka: Blok,
        lain: Option<Blok>,
    },
    Selama {
        kond: E,
        badan: Blok,
    },
    UntukRentang {
        slot: u32,
        dari: E,
        sampai: E,
        inklusif: bool,
        badan: Blok,
    },
    UntukIsi {
        slot: u32,
        /// Dengan dua variabel, `slot` kunci atau letaknya dan ini nilai atau
        /// elemennya.
        kedua: Option<u32>,
        wadah: E,
        badan: Blok,
    },
    Kembali(Option<E>),
    Tegas {
        kond: E,
        pesan: Option<E>,
        baris: u32,
    },
    Ekspresi {
        e: E,
        /// Tipe statis, untuk penyajian REPL.
        ty: Ty,
    },
    Henti,
    Lanjut,
    Blok(Blok),
    Takaman(Blok),
    Cocok {
        nilai: E,
        kasus: Kasus<Blok>,
    },
}

/// Pilihan `cocok`: pohon keputusan dari `analisis::pola`, dengan `B` isi tiap
/// kasusnya.
pub(crate) struct Kasus<B> {
    pub simpul: Box<[SimpulUji]>,
    pub mulai: Tuju,
    /// Ikatan muatan dan isi tiap kasus.
    pub isi: Box<[(Box<[IkatMuatan]>, B)]>,
    pub lainnya: Option<B>,
    /// Variabel yang dicocokkan. Dikosongkan bila muatannya berpindah,
    /// supaya penerimanya menjadi pemegang tunggal.
    pub akar: Option<u32>,
}

/// Letak sebuah nilai di dalam nilai yang dicocokkan: indeks muatan dari yang
/// terluar. Kosong berarti nilai itu sendiri.
pub(crate) type JalurMuatan = Box<[usize]>;

pub(crate) struct SimpulUji {
    pub jalur: JalurMuatan,
    pub uji: TabelUji,
}

/// Tujuan menurut nilai yang diuji. Yang berbentuk pasangan terurut menurut
/// kuncinya, dengan `lain` untuk nilai selebihnya.
pub(crate) enum TabelUji {
    /// Indeks varian → tujuan.
    Varian(Box<[Tuju]>),
    /// Hanya sedikit varian dari enumerasi besar yang disebut.
    VarianJarang(Box<[(usize, Tuju)]>, Tuju),
    Bulat(Box<[(i64, Tuju)]>, Tuju),
    /// Tujuan `salah`, lalu `benar`.
    Log([Tuju; 2]),
    Teks(Box<[(Arc<str>, Tuju)]>, Tuju),
}

/// `kasus A(x)`: nilai di `jalur` diikat ke `slot`.
pub(crate) struct IkatMuatan {
    pub slot: u32,
    pub jalur: JalurMuatan,
    pub cara: Ikatan,
}

pub(crate) type Blok = Box<[S]>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum JenisParam {
    Biasa,
    Irisan,
    Rujukan,
}

pub(crate) struct Fungsi {
    pub nama: Rc<str>,
    pub jumlah_slot: u32,
    /// Slot parameter selalu 0..params.len().
    pub params: Box<[JenisParam]>,
    pub badan: Blok,
}

/// Program siap jalan.
pub(crate) struct Kode {
    pub fungsi: Vec<Fungsi>,
    pub utama: Option<u32>,
    /// Lihat [`crate::sintaks::ast::Prog::berkas`].
    pub berkas: Vec<String>,
    /// Rentang baris global tiap potongan masukan REPL: `(mulai, jumlah)`.
    pub peta_baris: Vec<(u32, u32)>,
}
