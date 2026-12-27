//! Penafsir (interpreter) Nusa.
//!
//! Program diturunkan sekali menjadi kode terselesaikan (`kode`): nama
//! variabel menjadi slot bingkai, tipe numerik menjadi deskriptor, dan
//! pemanggilan menjadi indeks. Mesin (`mesin`) lalu menjalankannya tanpa
//! pencarian nama atau tabel hash di jalur panas.
//!
//! Penjaga runtime, semantik bilangan, dan keluarannya dibuat sama dengan
//! hasil kompilasi LLVM, sehingga `nusa jalan` dan `nusa bangun` memberi
//! perilaku yang setara (diuji oleh `uji/jalankan.sh`).

mod kode;
mod mesin;
mod nilai;
mod peta;
mod sajian;
mod sistem;
mod teks;
mod turun;

use crate::analisis::Sema;
use crate::sintaks::ast::{Prog, Stmt};
use std::ffi::OsString;
use std::io::Write;
use std::rc::Rc;

/// Batas kedalaman panggilan fungsi penafsir.
pub const KEDALAMAN_MAKS: usize = mesin::KEDALAMAN_MAKS;

/// Ukuran tumpukan utas penafsir yang dicoba, dari yang terbesar. Hanya
/// ruang alamat yang dipesan; halaman fisik dipakai sesuai kedalaman nyata.
const UKURAN_TUMPUKAN: [usize; 3] = [1 << 30, 256 << 20, 32 << 20];

/// Cadangan tumpukan di luar anggaran mesin: bingkai pemanggil dan satu
/// ruas rekursi tanpa panggilan fungsi (blok/ekspresi dibatasi 64 tingkat
/// oleh pengurai).
const CADANGAN: usize = 4 << 20;

/// Jalankan `utama()` program yang sudah lolos pemeriksaan. Hasilnya kode
/// keluar proses: nilai kembalian `utama` (mod 256), atau 1 bila terjadi
/// galat runtime (pesannya ditulis ke stderr). `argumen` yang dilihat
/// program lewat `argumen()`.
pub fn jalan(prog: &Prog, sema: &Sema, argumen: &[OsString]) -> i32 {
    dalam_utas(&|anggaran| {
        let kode = Rc::new(turun::turunkan(prog, sema));
        let mut m = mesin::Mesin::baru(&kode, sema, anggaran);
        m.luar = sistem::Luar::stdin().dengan_argumen(argumen);
        let hasil = m.mulai();
        selesai(&mut m, hasil)
    })
}

/// Keadaan sesi REPL di antara dua masukan: nilai semua variabelnya.
///
/// Hidup di utas penafsir (lihat [`dengan_sesi`]) karena nilainya berbagi
/// penyimpanan lewat `Rc`.
pub struct KeadaanSesi {
    anggaran: usize,
    /// `None` bila belum ada atau masukan terakhir gagal di tengah jalan;
    /// riwayat lalu diputar ulang sekali untuk memulihkannya.
    bingkai: Option<Vec<nilai::Nilai>>,
    /// Stdin-nya dipakai bergantian dengan pembaca REPL sendiri.
    luar: sistem::Luar,
}

impl KeadaanSesi {
    /// Lupakan semua variabel.
    pub fn kosongkan(&mut self) {
        self.bingkai = None;
        self.luar.lupakan_rekaman();
    }

    /// Jalankan satu masukan. `jumlah_riwayat` pernyataan pertama `utama`
    /// adalah masukan sebelumnya yang sudah pernah dijalankan; hanya
    /// pernyataan sesudahnya yang dijalankan. Bila pernyataan terakhir berupa
    /// ekspresi dan `cetak_terakhir` benar, nilainya dicetak. `peta_baris`
    /// memetakan baris global program sintetis ke baris lokal potongan
    /// masukan, sehingga galat runtime menunjuk kode pengguna.
    pub fn jalan(
        &mut self,
        prog: &Prog,
        sema: &Sema,
        jumlah_riwayat: usize,
        cetak_terakhir: bool,
        peta_baris: &[(u32, u32)],
    ) -> i32 {
        // Lemma di dalam riwayat tidak ikut menjadi pernyataan yang jalan.
        let utama = prog.fungsi.iter().find(|f| f.nama == "utama");
        let isi = utama.map_or(&[][..], |f| &f.badan.stmts);
        let jalan = |s: &&Stmt| !sema.hanya_bukti(s);
        let cetak_terakhir = cetak_terakhir && isi.last().is_some_and(|s| jalan(&s));
        let jumlah_riwayat = isi.iter().take(jumlah_riwayat).filter(jalan).count();
        let mut kode = turun::turunkan(prog, sema);
        kode.peta_baris = peta_baris.to_vec();
        let kode = Rc::new(kode);
        let mut m = mesin::Mesin::baru(&kode, sema, self.anggaran);
        std::mem::swap(&mut m.luar, &mut self.luar);
        let penanda = m.luar.mulai(self.bingkai.is_none());
        let hasil = m
            .mulai_sesi(self.bingkai.take(), jumlah_riwayat, cetak_terakhir)
            .map(|b| {
                self.bingkai = Some(b);
                0
            });
        if hasil.is_err() {
            m.luar.batalkan(penanda);
        }
        std::mem::swap(&mut m.luar, &mut self.luar);
        selesai(&mut m, hasil)
    }
}

/// Jalankan `kerja` di utas penafsir dengan keadaan sesi yang masih kosong.
pub fn dengan_sesi(argumen: &[OsString], kerja: &(dyn Fn(&mut KeadaanSesi) -> i32 + Sync)) -> i32 {
    dalam_utas(&|anggaran| {
        kerja(&mut KeadaanSesi {
            anggaran,
            bingkai: None,
            luar: sistem::Luar::sesi().dengan_argumen(argumen),
        })
    })
}

/// Hasil [`jalan_uji`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HasilUji {
    pub kode: i32,
    /// Keluaran program (paling banyak 1 MiB).
    pub keluaran: Vec<u8>,
    /// Pesan galat runtime, bila ada.
    pub galat: Option<String>,
}

/// Jalankan `utama()` untuk pengujian: keluaran ditampung di memori dan
/// eksekusi berhenti setelah `langkah` putaran loop/panggilan
/// (galat "batas langkah habis"). Tidak menulis ke stdout/stderr, tidak
/// membaca stdin, dan tidak menyentuh berkas apa pun: `masukan` pengganti
/// papan ketiknya.
pub fn jalan_uji(
    prog: &Prog,
    sema: &Sema,
    langkah: u64,
    masukan: &[u8],
    argumen: &[OsString],
) -> HasilUji {
    let hasil = std::sync::Mutex::new(None);
    dalam_utas(&|anggaran| {
        let kode = Rc::new(turun::turunkan(prog, sema));
        let mut m = mesin::Mesin::baru(&kode, sema, anggaran);
        m.keluar = sajian::Keluaran::tertampung();
        m.luar = sistem::Luar::tetap(masukan).dengan_argumen(argumen);
        m.batasi_langkah(langkah);
        let r = m.mulai();
        let keluaran = m.keluar.ambil_tampungan();
        let (kode, galat) = match r {
            Ok(k) => (k, None),
            Err(e) => (1, Some(String::from_utf8_lossy(e.byte()).into_owned())),
        };
        if let Ok(mut h) = hasil.lock() {
            *h = Some(HasilUji {
                kode,
                keluaran,
                galat,
            });
        }
        kode
    });
    let h = hasil.into_inner().ok().flatten();
    h.unwrap_or(HasilUji {
        kode: 2,
        keluaran: Vec::new(),
        galat: Some("gagal membuat utas penafsir".into()),
    })
}

/// Jalankan `kerja` di utas sendiri dengan tumpukan yang ukurannya
/// diketahui, sehingga anggaran rekursi mesin tepat apa pun utas
/// pemanggilnya.
fn dalam_utas(kerja: &(dyn Fn(usize) -> i32 + Sync)) -> i32 {
    std::thread::scope(|cakupan| {
        for ukuran in UKURAN_TUMPUKAN {
            let dibuat = std::thread::Builder::new()
                .name("nusa-tafsir".into())
                .stack_size(ukuran)
                .spawn_scoped(cakupan, move || kerja(ukuran - CADANGAN));
            if let Ok(utas) = dibuat {
                return utas.join().unwrap_or(101);
            }
        }
        let _ = writeln!(
            std::io::stderr().lock(),
            "Nusa: gagal membuat utas penafsir (memori tidak cukup)"
        );
        2
    })
}

fn selesai(m: &mut mesin::Mesin<'_>, hasil: mesin::Hasil<i32>) -> i32 {
    // Keluaran program selalu mendahului pesan galat.
    m.keluar.siram();
    match hasil {
        Ok(kode) => kode,
        Err(e) => {
            let mut pesan = b"Nusa: ".to_vec();
            pesan.extend_from_slice(e.byte());
            pesan.push(b'\n');
            let _ = std::io::stderr().lock().write_all(&pesan);
            1
        }
    }
}
