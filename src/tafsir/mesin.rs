//! Mesin penafsir: menjalankan [`Kode`] terselesaikan.
//!
//! Variabel hidup di satu tumpukan bingkai (`bingkai`), diakses lewat
//! `dasar + slot`; tidak ada tabel hash per lingkup. Slot menyimpan nilainya
//! langsung; baru ketika identitas variabel dibutuhkan (`&x`, argumen
//! rujukan) slot itu "dikotakkan" menjadi sel bersama ([`Nilai::Kotak`]).
//! Dengan begitu variabel skalar di jalur panas tidak pernah dialokasikan
//! atau dipinjam lewat `RefCell`.
//!
//! Ekspresi bilangan bulat dan logika punya jalur cepat (`eks_i`, `eks_l`)
//! yang tidak membangun `Nilai` antara. Semantik rujukan, tempat, dan
//! penjaga runtime mengikuti hasil kompilasi LLVM dan diuji setara oleh
//! `uji/jalankan.sh`.

use super::kode::*;
use super::nilai::*;
use super::sajian::{self, Keluaran};
use crate::analisis::Sema;
use crate::sintaks::ast::Ty;
use std::borrow::Cow;
use std::cell::{Ref, RefMut};

/// Kesalahan runtime: dicetak sebagai `Nusa: ...`, lalu keluar dengan kode 1.
///
/// Dikotakkan agar `Hasil<i64>` cukup dua register: jalur sukses yang panas
/// tidak membayar ukuran pesan galat.
#[allow(clippy::box_collection)] // sengaja: penunjuk tipis, bukan String 24 byte
pub(crate) struct Mati(Box<String>);

impl Mati {
    pub fn pesan(&self) -> &str {
        &self.0
    }
}

#[cold]
#[inline(never)]
fn galat(pesan: impl Into<String>) -> Mati {
    Mati(Box::new(pesan.into()))
}

#[inline]
fn pinjam(s: &Sel) -> Hasil<Ref<'_, Nilai>> {
    s.try_borrow().map_err(|_| galat(PESAN_PINJAM))
}

#[inline]
fn pinjam_ubah(s: &Sel) -> Hasil<RefMut<'_, Nilai>> {
    s.try_borrow_mut().map_err(|_| galat(PESAN_PINJAM))
}

#[inline]
fn isi(w: &Wadah) -> Hasil<Ref<'_, Vec<Nilai>>> {
    w.try_borrow().map_err(|_| galat(PESAN_PINJAM))
}

#[inline]
fn isi_ubah(w: &Wadah) -> Hasil<RefMut<'_, Vec<Nilai>>> {
    w.try_borrow_mut().map_err(|_| galat(PESAN_PINJAM))
}

pub(crate) type Hasil<T> = Result<T, Mati>;

pub(crate) enum Aliran {
    Normal,
    Kembali(Nilai),
    Henti,
    Lanjut,
}

/// Batas kedalaman panggilan. Selain batas ini, setiap panggilan memeriksa
/// sisa anggaran tumpukan (lihat [`Mesin::anggaran`]), sehingga rekursi
/// sedalam apa pun berakhir dengan galat yang rapi, bukan stack overflow.
pub(crate) const KEDALAMAN_MAKS: usize = 1_000_000;

/// Alamat kira-kira puncak tumpukan saat ini (tanpa `unsafe`).
#[inline(always)]
fn alamat_tumpukan() -> usize {
    let penanda = 0u8;
    std::hint::black_box(&penanda) as *const u8 as usize
}

const PESAN_PINJAM: &str = "nilai sedang dipakai di tempat lain (akses ganda)";

struct Terurai {
    akar: Sel,
    proyeksi: Vec<Proyeksi>,
}

pub(crate) struct Mesin<'a> {
    kode: &'a Kode,
    sema: &'a Sema,
    jaga: bool,
    takaman: u32,
    kedalaman: usize,
    /// Alamat tumpukan saat mesin dibuat dan berapa byte boleh dipakai di
    /// bawahnya. Tumpukan tumbuh ke bawah pada semua target yang didukung;
    /// bila tidak, `saturating_sub` membuat pemeriksaan ini tak pernah gagal
    /// dan hanya `KEDALAMAN_MAKS` yang berlaku.
    alas: usize,
    anggaran: usize,
    /// Sisa langkah (putaran loop + panggilan) sebelum mesin berhenti.
    /// Tak terbatas secara bawaan; dibatasi untuk pengujian/fuzzing.
    bahan_bakar: u64,
    /// Slot semua bingkai aktif. Slot berisi nilai langsung, atau
    /// `Nilai::Kotak` bila variabelnya sudah dipinjam.
    bingkai: Vec<Nilai>,
    dasar: usize,
    /// `cetak`/`tulis` tidak menulis apa pun (pemutaran ulang riwayat REPL).
    senyap: bool,
    /// Rentang baris global tiap potongan masukan REPL: `(mulai, jumlah)`.
    peta_baris: Vec<(u32, u32)>,
    pub keluar: Keluaran,
}

impl<'a> Mesin<'a> {
    /// `anggaran`: byte tumpukan yang boleh dipakai mesin dari titik ini.
    pub fn baru(kode: &'a Kode, sema: &'a Sema, anggaran: usize) -> Mesin<'a> {
        Mesin {
            kode,
            sema,
            jaga: true,
            takaman: 0,
            kedalaman: 0,
            alas: alamat_tumpukan(),
            anggaran,
            bahan_bakar: u64::MAX,
            bingkai: Vec::with_capacity(256),
            dasar: 0,
            senyap: false,
            peta_baris: Vec::new(),
            keluar: Keluaran::baru(),
        }
    }

    pub fn atur_peta_baris(&mut self, peta: &[(u32, u32)]) {
        self.peta_baris = peta.to_vec();
    }

    pub fn batasi_langkah(&mut self, langkah: u64) {
        self.bahan_bakar = langkah;
    }

    /// Satu langkah: setiap putaran loop dan setiap panggilan fungsi.
    #[inline(always)]
    fn langkah(&mut self) -> Hasil<()> {
        match self.bahan_bakar.checked_sub(1) {
            Some(n) => {
                self.bahan_bakar = n;
                Ok(())
            }
            None => Err(galat("batas langkah habis")),
        }
    }

    // ---- titik masuk -----------------------------------------------------

    /// Jalankan `utama()`; hasilnya kode keluar proses.
    pub fn mulai(&mut self) -> Hasil<i32> {
        let Some(ui) = self.kode.utama else {
            return Err(self.mati("tidak ada fungsi `utama()` untuk dijalankan"));
        };
        if !self.kode.fungsi[ui as usize].params.is_empty() {
            return Err(self.mati("`utama` tidak boleh meminta argumen"));
        }
        let v = self.panggil(ui, &[], false)?;
        Ok(match v {
            Nilai::Bulat(n) => (n as u8) as i32,
            _ => 0,
        })
    }

    /// Jalankan isi `utama` sintetis REPL pernyataan demi pernyataan.
    /// `jumlah_riwayat` pernyataan pertama diputar ulang secara senyap; bila
    /// pernyataan terakhir berupa ekspresi dan `cetak_terakhir`, nilainya
    /// dicetak.
    pub fn mulai_sesi(&mut self, jumlah_riwayat: usize, cetak_terakhir: bool) -> Hasil<()> {
        let Some(ui) = self.kode.utama else {
            return Err(self.mati("tidak ada fungsi `utama()` untuk dijalankan"));
        };
        let kode = self.kode;
        let f = &kode.fungsi[ui as usize];
        self.dasar = self.bingkai.len();
        self.bingkai
            .resize(self.dasar + f.jumlah_slot as usize, Nilai::Kosong);
        let n = f.badan.len();
        for (i, st) in f.badan.iter().enumerate() {
            self.senyap = i < jumlah_riwayat;
            let tampil = !self.senyap && cetak_terakhir && i + 1 == n;
            if tampil {
                if let S::Ekspresi { e, ty } = st {
                    let v = self.eks(e)?;
                    if *ty != Ty::Kosong {
                        let s = self.sajian_repl(&v, ty)?;
                        self.keluar.tulis(s.as_bytes());
                        self.keluar.tulis(b"\n");
                        self.keluar.selesai_satu();
                    }
                    continue;
                }
            }
            match self.stmt(st)? {
                Aliran::Normal => {}
                _ => break,
            }
        }
        self.senyap = false;
        Ok(())
    }

    // ---- galat dan penjaga -----------------------------------------------

    #[inline]
    fn mati(&self, pesan: impl Into<String>) -> Mati {
        galat(pesan)
    }

    /// Nomor baris lokal potongan masukan REPL yang memuat `baris` global.
    fn baris_lokal(&self, baris: u32) -> u32 {
        for (mulai, n) in self.peta_baris.iter().rev() {
            if baris >= *mulai && baris < *mulai + *n {
                return baris - *mulai + 1;
            }
        }
        if let Some((mulai, n)) = self.peta_baris.last() {
            return baris
                .saturating_sub(*mulai)
                .saturating_add(1)
                .clamp(1, (*n).max(1));
        }
        baris
    }

    #[cold]
    #[inline(never)]
    fn pelanggaran(&self, kode: u32, baris: u32) -> Mati {
        let pesan = match kode {
            1 => "luber bilangan (overflow)",
            2 => "indeks di luar batas",
            3 => "pembagian dengan nol",
            4 => "geser tidak sah",
            _ => "pelanggaran runtime",
        };
        galat(format!("{} pada baris {}", pesan, self.baris_lokal(baris)))
    }

    #[inline]
    fn jaga_aktif(&self) -> bool {
        self.jaga && self.takaman == 0
    }

    #[inline]
    fn jaga(&self, ok: bool, kode: u32, baris: u32) -> Hasil<()> {
        if ok || !self.jaga_aktif() {
            Ok(())
        } else {
            Err(self.pelanggaran(kode, baris))
        }
    }

    // ---- slot dan sel ----------------------------------------------------

    #[inline]
    fn pinjam<'s>(&self, s: &'s Sel) -> Hasil<Ref<'s, Nilai>> {
        pinjam(s)
    }

    #[inline]
    fn pinjam_ubah<'s>(&self, s: &'s Sel) -> Hasil<RefMut<'s, Nilai>> {
        pinjam_ubah(s)
    }

    #[inline]
    fn isi<'s>(&self, w: &'s Wadah) -> Hasil<Ref<'s, Vec<Nilai>>> {
        isi(w)
    }

    #[inline]
    fn isi_ubah<'s>(&self, w: &'s Wadah) -> Hasil<RefMut<'s, Vec<Nilai>>> {
        isi_ubah(w)
    }

    /// Isi mentah slot (bisa `Kotak`).
    #[inline]
    fn slot(&self, s: u32) -> Hasil<&Nilai> {
        match self.bingkai.get(self.dasar + s as usize) {
            Some(v) => Ok(v),
            None => Err(galat("slot variabel tidak sah")),
        }
    }

    #[inline]
    fn slot_ubah(&mut self, s: u32) -> Hasil<&mut Nilai> {
        match self.bingkai.get_mut(self.dasar + s as usize) {
            Some(v) => Ok(v),
            None => Err(galat("slot variabel tidak sah")),
        }
    }

    /// Sel variabel. Slot yang masih berisi nilai langsung dikotakkan dulu,
    /// sehingga semua pinjaman berikutnya berbagi sel yang sama.
    fn sel_var(&mut self, s: u32) -> Hasil<Sel> {
        let t = self.slot_ubah(s)?;
        if let Nilai::Kotak(c) = t {
            return Ok(c.clone());
        }
        let c = sel(std::mem::replace(t, Nilai::Kosong));
        *t = Nilai::Kotak(c.clone());
        Ok(c)
    }

    /// Ikat nilai baru ke slot: setiap pengikatan adalah variabel baru,
    /// jadi sel lama (bila pernah dipinjam) dilepas, bukan ditimpa.
    #[inline]
    fn ikat(&mut self, slot: u32, v: Nilai) {
        if let Some(t) = self.bingkai.get_mut(self.dasar + slot as usize) {
            *t = v;
        }
    }

    /// Tulis ke variabel yang sudah ada (menembus kotak bila dipinjam).
    #[inline]
    fn tulis_var(&mut self, s: u32, v: Nilai) -> Hasil<()> {
        match self.slot_ubah(s)? {
            Nilai::Kotak(c) => *pinjam_ubah(c)? = v,
            t => *t = v,
        }
        Ok(())
    }

    fn tulis_sel(&self, s: &Sel, v: Nilai) -> Hasil<()> {
        *self.pinjam_ubah(s)? = v;
        Ok(())
    }

    /// Baca isi sel, mengikuti satu lapis rujukan.
    fn baca_sel(&self, s: &Sel) -> Hasil<Nilai> {
        let v = self.pinjam(s)?.clone();
        self.ikut_satu(v)
    }

    fn ikut_satu(&self, v: Nilai) -> Hasil<Nilai> {
        Ok(match v {
            Nilai::Ref(d) => self.pinjam(&d)?.clone(),
            Nilai::RefTempat(t) => self.baca_ref(&t, 0).unwrap_or(Nilai::Kosong),
            lain => lain,
        })
    }

    fn baca(&self, v: &Nilai) -> Hasil<Nilai> {
        self.ikut_satu(v.clone())
    }

    fn ikut_ref(&self, mut v: Nilai) -> Hasil<Nilai> {
        for _ in 0..64 {
            match v {
                Nilai::Ref(_) | Nilai::RefTempat(_) => v = self.ikut_satu(v)?,
                lain => return Ok(lain),
            }
        }
        Ok(v)
    }

    #[inline]
    fn baca_var(&self, slot: u32) -> Hasil<Nilai> {
        match self.slot(slot)? {
            Nilai::Kotak(c) => {
                let v = pinjam(c)?.clone();
                self.ikut_satu(v)
            }
            v @ (Nilai::Ref(_) | Nilai::RefTempat(_)) => self.ikut_satu(v.clone()),
            v => Ok(v.clone()),
        }
    }

    #[inline]
    fn var_bulat(&self, slot: u32) -> Hasil<i64> {
        match self.slot(slot)? {
            Nilai::Bulat(n) => Ok(*n),
            _ => self.var_bulat_lambat(slot),
        }
    }

    #[inline(never)]
    fn var_bulat_lambat(&self, slot: u32) -> Hasil<i64> {
        let v = self.baca_var(slot)?;
        self.nilai_bulat(v)
    }

    fn nilai_bulat(&self, v: Nilai) -> Hasil<i64> {
        match v {
            Nilai::Bulat(n) => Ok(n),
            Nilai::Log(b) => Ok(b as i64),
            Nilai::Ref(s) => match &*self.pinjam(&s)? {
                Nilai::Bulat(n) => Ok(*n),
                Nilai::Log(b) => Ok(*b as i64),
                _ => Err(self.mati("diharapkan bilangan")),
            },
            Nilai::RefTempat(t) => match self.baca_ref(&t, 0)? {
                Nilai::Bulat(n) => Ok(n),
                Nilai::Log(b) => Ok(b as i64),
                _ => Err(self.mati("diharapkan bilangan")),
            },
            _ => Err(self.mati("diharapkan bilangan")),
        }
    }

    fn nilai_log(&self, v: Nilai) -> Hasil<bool> {
        match v {
            Nilai::Log(b) => Ok(b),
            Nilai::Bulat(n) => Ok(n != 0),
            _ => Err(self.mati("diharapkan nilai logika")),
        }
    }

    fn ke_pecah(&self, v: &Nilai) -> Hasil<f64> {
        Ok(match self.baca(v)? {
            Nilai::Pecah(f) => f,
            Nilai::Bulat(n) => n as f64,
            _ => 0.0,
        })
    }

    fn nama_varian(&self, nama: &str, indeks: usize) -> Cow<'a, str> {
        match self
            .sema
            .enumerasi
            .get(nama)
            .and_then(|e| e.varian.get(indeks))
        {
            Some(v) => Cow::Borrowed(v.as_str()),
            None => Cow::Owned(format!("{}::{}", nama, indeks)),
        }
    }

    fn ke_teks(&self, v: &Nilai) -> Hasil<String> {
        Ok(match self.baca(v)? {
            Nilai::Teks(t) => t.to_string(),
            lain => self.sajian_biasa(&lain),
        })
    }

    fn sajian_biasa(&self, v: &Nilai) -> String {
        let mut k = Vec::new();
        match v {
            Nilai::Teks(t) => return t.to_string(),
            Nilai::Log(b) => return if *b { "benar" } else { "salah" }.into(),
            Nilai::Pecah(f) => return fmt_pecah(*f),
            Nilai::Bulat(n) => return n.to_string(),
            Nilai::Varian { nama, indeks, .. } => {
                k.extend_from_slice(self.nama_varian(nama, *indeks).as_bytes())
            }
            _ => {}
        }
        String::from_utf8_lossy(&k).into_owned()
    }

    // ---- aritmetika ------------------------------------------------------

    #[inline]
    fn arit(&self, op: OpArit, x: i64, y: i64, num: Num, baris: u32) -> Hasil<i64> {
        if num.i64_penuh {
            let r = match op {
                OpArit::Tambah => x.checked_add(y),
                OpArit::Kurang => x.checked_sub(y),
                OpArit::Kali => x.checked_mul(y),
            };
            return match r {
                Some(v) => Ok(v),
                None => {
                    self.jaga(false, 1, baris)?;
                    Ok(match op {
                        OpArit::Tambah => x.wrapping_add(y),
                        OpArit::Kurang => x.wrapping_sub(y),
                        OpArit::Kali => x.wrapping_mul(y),
                    })
                }
            };
        }
        let (a, b) = (num.ke_i128(x), num.ke_i128(y));
        let r = match op {
            OpArit::Tambah => a + b,
            OpArit::Kurang => a - b,
            OpArit::Kali => a * b,
        };
        self.jaga(num.muat(r), 1, baris)?;
        Ok(num.dari_i128(r))
    }

    #[inline]
    fn bagi(&self, sisa: bool, x: i64, y: i64, num: Num, baris: u32) -> Hasil<i64> {
        // Bagi nol selalu dihentikan, juga di dalam `takaman`: penafsir
        // tidak pernah membiarkan perilaku tak terdefinisi.
        if y == 0 {
            return Err(self.pelanggaran(3, baris));
        }
        if num.i64_penuh {
            if x == i64::MIN && y == -1 {
                return Err(self.pelanggaran(1, baris));
            }
            return Ok(if sisa { x % y } else { x / y });
        }
        let (a, b) = (num.ke_i128(x), num.ke_i128(y));
        if num.bertanda && a == num.lo && b == -1 {
            return Err(self.pelanggaran(1, baris));
        }
        let r = if sisa { a % b } else { a / b };
        Ok(num.dari_i128(r))
    }

    fn geser(&self, kiri: bool, p: i64, q: i64, num: Num, baris: u32) -> Hasil<i64> {
        self.jaga(q >= 0 && q < num.lebar_geser, 4, baris)?;
        if !(0..64).contains(&q) {
            return Ok(0);
        }
        let r: i128 = if kiri {
            if num.bertanda {
                (p as i128) << q
            } else {
                ((p as u64) << q) as i128
            }
        } else if num.bertanda {
            (p >> q) as i128
        } else {
            ((p as u64) >> q) as i128
        };
        Ok(num.dari_i128(r))
    }

    fn konversi(&self, v: Nilai, k: Konversi, baris: u32) -> Hasil<Nilai> {
        match k {
            Konversi::Sama => Ok(v),
            Konversi::KePecah { dari } => Ok(Nilai::Pecah(match self.baca(&v)? {
                Nilai::Pecah(f) => f,
                Nilai::Bulat(n) => dari.ke_i128(n) as f64,
                _ => 0.0,
            })),
            Konversi::DariPecah { ke } => {
                let f = self.ke_pecah(&v)?;
                if f.is_nan() {
                    self.jaga(false, 1, baris)?;
                }
                let x = f.trunc() as i128;
                self.jaga(ke.muat(x), 1, baris)?;
                Ok(Nilai::Bulat(ke.dari_i128(x)))
            }
            Konversi::Bulat { dari, ke } => {
                let n = self.nilai_bulat(v)?;
                let x = dari.ke_i128(n);
                self.jaga(ke.muat(x), 1, baris)?;
                Ok(Nilai::Bulat(ke.dari_i128(x)))
            }
        }
    }

    // ---- ekspresi --------------------------------------------------------

    /// Operan bilangan bulat: daun (konstanta, variabel) dibaca di tempat
    /// tanpa memanggil `eks_i` secara rekursif.
    #[inline(always)]
    fn opr(&mut self, e: &E) -> Hasil<i64> {
        match e {
            E::Bulat(n) => Ok(*n),
            E::Var(s) => self.var_bulat(*s),
            _ => self.eks_i(e),
        }
    }

    /// Jalur cepat ekspresi bilangan bulat.
    fn eks_i(&mut self, e: &E) -> Hasil<i64> {
        match e {
            E::Bulat(n) => Ok(*n),
            E::Var(s) => self.var_bulat(*s),
            E::Arit {
                op,
                num,
                a,
                b,
                baris,
            } => {
                let x = self.opr(a)?;
                let y = self.opr(b)?;
                self.arit(*op, x, y, *num, *baris)
            }
            E::Bagi {
                sisa,
                num,
                a,
                b,
                baris,
            } => {
                let x = self.opr(a)?;
                let y = self.opr(b)?;
                self.bagi(*sisa, x, y, *num, *baris)
            }
            E::Geser {
                kiri,
                num,
                a,
                b,
                baris,
            } => {
                let x = self.opr(a)?;
                let y = self.opr(b)?;
                self.geser(*kiri, x, y, *num, *baris)
            }
            E::NegBulat { num, a, baris } => {
                let n = self.opr(a)?;
                let x = num.ke_i128(n);
                self.jaga(num.muat(-x), 1, *baris)?;
                Ok(num.dari_i128(-x))
            }
            _ => {
                let v = self.eks(e)?;
                self.nilai_bulat(v)
            }
        }
    }

    /// Jalur cepat ekspresi logika.
    fn eks_l(&mut self, e: &E) -> Hasil<bool> {
        match e {
            E::Log(b) => Ok(*b),
            E::Banding {
                op,
                jenis: JenisBanding::Bulat { bertanda },
                a,
                b,
            } => {
                let x = self.opr(a)?;
                let y = self.opr(b)?;
                Ok(if *bertanda {
                    op.uji(x, y)
                } else {
                    op.uji(x as u64, y as u64)
                })
            }
            E::Banding { op, jenis, a, b } => self.banding(*op, *jenis, a, b),
            E::Dan(a, b) => Ok(self.eks_l(a)? && self.eks_l(b)?),
            E::Atau(a, b) => Ok(self.eks_l(a)? || self.eks_l(b)?),
            E::Bukan(a) => Ok(!self.eks_l(a)?),
            _ => {
                let v = self.eks(e)?;
                self.nilai_log(v)
            }
        }
    }

    pub(crate) fn eks(&mut self, e: &E) -> Hasil<Nilai> {
        Ok(match e {
            E::Bulat(n) => Nilai::Bulat(*n),
            E::Pecah(f) => Nilai::Pecah(*f),
            E::Log(b) => Nilai::Log(*b),
            E::Teks(t) => Nilai::Teks(t.clone()),
            E::Var(s) => return self.baca_var(*s),
            E::Tempat(p) => return self.nilai_p(p),
            E::Simpan(p) => return self.simpan(p),
            E::Arit { .. } | E::Bagi { .. } | E::Geser { .. } | E::NegBulat { .. } => {
                Nilai::Bulat(self.eks_i(e)?)
            }
            E::Banding { .. } | E::Dan(..) | E::Atau(..) | E::Bukan(_) => {
                Nilai::Log(self.eks_l(e)?)
            }
            E::OpPecah { op, a, b } => {
                let x = self.eks(a)?;
                let y = self.eks(b)?;
                let (p, q) = (self.ke_pecah(&x)?, self.ke_pecah(&y)?);
                Nilai::Pecah(match op {
                    OpPecah::Tambah => p + q,
                    OpPecah::Kurang => p - q,
                    OpPecah::Kali => p * q,
                    OpPecah::Bagi => p / q,
                    OpPecah::Sisa => p % q,
                    OpPecah::Lain => p,
                })
            }
            E::NegPecah(a) => {
                let v = self.eks(a)?;
                Nilai::Pecah(-self.ke_pecah(&v)?)
            }
            E::Sebagai { a, konversi, baris } => {
                let v = self.eks(a)?;
                return self.konversi(v, *konversi, *baris);
            }
            E::StrukLit { nama, medan } => {
                let mut isi = Vec::with_capacity(medan.len());
                for m in medan.iter() {
                    isi.push(match m {
                        Some(x) => {
                            let v = self.eks(x)?;
                            salin(&v)
                        }
                        None => Nilai::Kosong,
                    });
                }
                Nilai::Struk {
                    nama: nama.clone(),
                    medan: isi,
                }
            }
            E::Varian {
                nama,
                indeks,
                muatan,
            } => Nilai::Varian {
                nama: nama.clone(),
                indeks: *indeks,
                muatan: match muatan {
                    Some(m) => Some(Box::new(self.eks(m)?)),
                    None => None,
                },
            },
            E::Larik(isi) => {
                let mut v = Vec::with_capacity(isi.len());
                for x in isi.iter() {
                    let n = self.eks(x)?;
                    v.push(salin(&n));
                }
                Nilai::Larik(wadah(v))
            }
            E::Panggil {
                fungsi,
                args,
                kurang,
            } => return self.panggil(*fungsi, args, *kurang),
            E::Bawaan(b) => return self.bawaan(b),
            E::Galat(p) => return Err(self.mati(p.to_string())),
        })
    }

    fn banding(&mut self, op: OpBanding, jenis: JenisBanding, a: &E, b: &E) -> Hasil<bool> {
        let x = self.eks(a)?;
        let y = self.eks(b)?;
        Ok(match jenis {
            JenisBanding::Teks => {
                let (x, y) = (self.baca(&x)?, self.baca(&y)?);
                match (&x, &y) {
                    (Nilai::Teks(p), Nilai::Teks(q)) => op.uji(&**p, &**q),
                    _ => op.uji(self.ke_teks(&x)?, self.ke_teks(&y)?),
                }
            }
            JenisBanding::Pecah => op.uji(self.ke_pecah(&x)?, self.ke_pecah(&y)?),
            JenisBanding::Log => {
                let (p, q) = (matches!(x, Nilai::Log(true)), matches!(y, Nilai::Log(true)));
                match op {
                    OpBanding::Sama => p == q,
                    OpBanding::TidakSama => p != q,
                    _ => false,
                }
            }
            JenisBanding::Struktur => match op {
                OpBanding::Sama => self.sama(&x, &y)?,
                OpBanding::TidakSama => !self.sama(&x, &y)?,
                _ => false,
            },
            JenisBanding::Bulat { bertanda } => {
                let p = self.nilai_bulat(x)?;
                let q = self.nilai_bulat(y)?;
                if bertanda {
                    op.uji(p, q)
                } else {
                    op.uji(p as u64, q as u64)
                }
            }
        })
    }

    fn sama(&self, a: &Nilai, b: &Nilai) -> Hasil<bool> {
        let (a, b) = (self.baca(a)?, self.baca(b)?);
        Ok(match (&a, &b) {
            (Nilai::Bulat(x), Nilai::Bulat(y)) => x == y,
            (Nilai::Pecah(x), Nilai::Pecah(y)) => x == y,
            (Nilai::Log(x), Nilai::Log(y)) => x == y,
            (Nilai::Teks(x), Nilai::Teks(y)) => x == y,
            (
                Nilai::Varian {
                    nama: n1,
                    indeks: i1,
                    muatan: m1,
                },
                Nilai::Varian {
                    nama: n2,
                    indeks: i2,
                    muatan: m2,
                },
            ) => {
                n1 == n2
                    && i1 == i2
                    && match (m1, m2) {
                        (None, None) => true,
                        (Some(x), Some(y)) => self.sama(x, y)?,
                        _ => false,
                    }
            }
            (
                Nilai::Struk {
                    nama: n1,
                    medan: m1,
                },
                Nilai::Struk {
                    nama: n2,
                    medan: m2,
                },
            ) => {
                if n1 != n2 || m1.len() != m2.len() {
                    return Ok(false);
                }
                for (x, y) in m1.iter().zip(m2.iter()) {
                    if !self.sama(x, y)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Nilai::Larik(x), Nilai::Larik(y)) | (Nilai::Daftar(x), Nilai::Daftar(y)) => {
                let (x, y) = (self.isi(x)?.clone(), self.isi(y)?.clone());
                self.sama_urutan(x.iter(), y.iter(), x.len(), y.len())?
            }
            (
                Nilai::Irisan {
                    data: d1,
                    mulai: m1,
                    panjang: p1,
                },
                Nilai::Irisan {
                    data: d2,
                    mulai: m2,
                    panjang: p2,
                },
            ) => {
                let (a, b) = (self.isi(d1)?.clone(), self.isi(d2)?.clone());
                let x = a.iter().skip(*m1).take(*p1);
                let y = b.iter().skip(*m2).take(*p2);
                self.sama_urutan(x, y, *p1, *p2)?
            }
            (Nilai::Kosong, Nilai::Kosong) => true,
            _ => false,
        })
    }

    fn sama_urutan<'x>(
        &self,
        x: impl Iterator<Item = &'x Nilai>,
        y: impl Iterator<Item = &'x Nilai>,
        nx: usize,
        ny: usize,
    ) -> Hasil<bool> {
        if nx != ny {
            return Ok(false);
        }
        let (mut x, mut y) = (x, y);
        loop {
            match (x.next(), y.next()) {
                (Some(p), Some(q)) => {
                    if !self.sama(p, q)? {
                        return Ok(false);
                    }
                }
                (None, None) => return Ok(true),
                _ => return Ok(false),
            }
        }
    }

    // ---- tempat ----------------------------------------------------------

    fn medan_idx(&self, struk: &str, medan: &str) -> Option<usize> {
        self.sema
            .struk
            .get(struk)
            .and_then(|s| s.indeks.get(medan).copied())
    }

    fn nilai_p(&mut self, p: &P) -> Hasil<Nilai> {
        match &p.jenis {
            JenisP::Var(s) => self.baca_var(*s),
            JenisP::Medan { dasar, idx, nama } => {
                // Jalur cepat: medan langsung dari variabel struk.
                if let (JenisP::Var(s), Some(i)) = (&dasar.jenis, idx) {
                    match self.slot(*s)? {
                        Nilai::Struk { medan, .. } => {
                            return Ok(medan.get(*i).cloned().unwrap_or(Nilai::Kosong))
                        }
                        Nilai::Kotak(c) => {
                            if let Nilai::Struk { medan, .. } = &*pinjam(c)? {
                                return Ok(medan.get(*i).cloned().unwrap_or(Nilai::Kosong));
                            }
                        }
                        _ => {}
                    }
                }
                let w = self.nilai_p(dasar)?;
                match self.ikut_ref(w)? {
                    Nilai::Struk { nama: sn, medan } => {
                        match idx.or_else(|| self.medan_idx(&sn, nama)) {
                            Some(i) => Ok(medan.get(i).cloned().unwrap_or(Nilai::Kosong)),
                            None => {
                                Err(self
                                    .mati(format!("struk `{}` tidak punya medan `{}`", sn, nama)))
                            }
                        }
                    }
                    _ => Err(self.mati(format!("nilai bukan struk, tidak punya medan `{}`", nama))),
                }
            }
            JenisP::Indeks {
                dasar,
                indeks,
                baris,
                ulang,
                ..
            } => self.baca_indeks(dasar, *ulang, indeks, *baris),
            JenisP::Alamat(dasar) => {
                if dasar.stabil {
                    if let Some(t) = self.urai_tempat(dasar)? {
                        return Ok(if t.proyeksi.is_empty() {
                            Nilai::Ref(t.akar)
                        } else {
                            Nilai::RefTempat(TempatRef {
                                akar: t.akar,
                                proyeksi: t.proyeksi,
                            })
                        });
                    }
                }
                let s = self.sel_argumen(dasar)?;
                Ok(Nilai::Ref(s))
            }
            JenisP::Lain(e) => self.eks(e),
        }
    }

    fn baca_indeks(&mut self, dasar: &P, ulang: bool, indeks: &E, baris: u32) -> Hasil<Nilai> {
        if let (JenisP::Var(s), true) = (&dasar.jenis, ulang) {
            let i = self.eks_i(indeks)?;
            // Wadah dibaca setelah indeks: indeks boleh memutasinya.
            return match self.slot(*s)? {
                Nilai::Larik(d) | Nilai::Daftar(d) => {
                    let isi = isi(d)?;
                    let idx = self.batas(i, isi.len(), baris)?;
                    Ok(isi.get(idx).cloned().unwrap_or(Nilai::Kosong))
                }
                Nilai::Kotak(c) => {
                    let c = c.clone();
                    self.unsur_sel(&c, i, baris)
                }
                v => {
                    let v = self.ikut_ref(v.clone())?;
                    self.unsur(&v, i, baris)
                }
            };
        }
        let (w, tempat) = if dasar.stabil && ulang {
            match self.urai_tempat(dasar)? {
                Some(t) => (None, Some(t)),
                None => (Some(self.nilai_p(dasar)?), None),
            }
        } else {
            (Some(self.nilai_p(dasar)?), None)
        };
        let i = self.eks_i(indeks)?;
        // Baca ulang setelah indeks dievaluasi: indeks boleh memutasi wadah.
        let w = match (tempat, w) {
            (Some(t), _) => self.baca_terurai(&t, baris)?,
            (None, Some(Nilai::RefTempat(t))) => self.baca_ref(&t, baris)?,
            (None, Some(w)) => w,
            (None, None) => Nilai::Kosong,
        };
        self.unsur(&w, i, baris)
    }

    /// Elemen ke-`i` dari wadah yang disimpan di sel `s`.
    fn unsur_sel(&self, s: &Sel, i: i64, baris: u32) -> Hasil<Nilai> {
        {
            let b = self.pinjam(s)?;
            match &*b {
                Nilai::Larik(d) | Nilai::Daftar(d) => {
                    let isi = self.isi(d)?;
                    let idx = self.batas(i, isi.len(), baris)?;
                    return Ok(isi.get(idx).cloned().unwrap_or(Nilai::Kosong));
                }
                Nilai::Ref(_) | Nilai::RefTempat(_) => {}
                lain => return self.unsur(lain, i, baris),
            }
        }
        let w = self.baca_sel(s)?;
        let w = self.ikut_ref(w)?;
        self.unsur(&w, i, baris)
    }

    fn batas(&self, i: i64, n: usize, baris: u32) -> Hasil<usize> {
        let ok = i >= 0 && (i as u128) < (n as u128);
        self.jaga(ok, 2, baris)?;
        Ok(if ok { i as usize } else { 0 })
    }

    fn unsur(&self, wadah: &Nilai, i: i64, baris: u32) -> Hasil<Nilai> {
        match wadah {
            Nilai::Larik(d) | Nilai::Daftar(d) => {
                let isi = self.isi(d)?;
                let idx = self.batas(i, isi.len(), baris)?;
                Ok(isi.get(idx).cloned().unwrap_or(Nilai::Kosong))
            }
            Nilai::Irisan {
                data,
                mulai,
                panjang,
            } => {
                let idx = self.batas(i, *panjang, baris)?;
                Ok(self
                    .isi(data)?
                    .get(mulai + idx)
                    .cloned()
                    .unwrap_or(Nilai::Kosong))
            }
            Nilai::Teks(t) => {
                let idx = self.batas(i, t.len(), baris)?;
                Ok(Nilai::Bulat(
                    t.as_bytes().get(idx).copied().unwrap_or(0) as i64
                ))
            }
            Nilai::Ref(s) => {
                let dalam = self.pinjam(s)?.clone();
                self.unsur(&dalam, i, baris)
            }
            Nilai::RefTempat(t) => {
                let dalam = self.baca_ref(t, baris)?;
                self.unsur(&dalam, i, baris)
            }
            _ => Err(self.mati("nilai ini tidak dapat diindeks")),
        }
    }

    fn panjang(&self, wadah: &Nilai) -> Hasil<i64> {
        Ok(match wadah {
            Nilai::Larik(d) | Nilai::Daftar(d) => self.isi(d)?.len() as i64,
            Nilai::Irisan { panjang, .. } => *panjang as i64,
            Nilai::Teks(t) => t.len() as i64,
            Nilai::Ref(s) => {
                let dalam = self.pinjam(s)?.clone();
                self.panjang(&dalam)?
            }
            Nilai::RefTempat(t) => {
                let dalam = self.baca_ref(t, 0).unwrap_or(Nilai::Kosong);
                self.panjang(&dalam)?
            }
            _ => 0,
        })
    }

    /// Uraikan tempat stabil menjadi akar dan proyeksi yang sudah
    /// dievaluasi, sehingga pembacaan ulang tidak menjalankan indeks lagi.
    fn urai_tempat(&mut self, p: &P) -> Hasil<Option<Terurai>> {
        self.urai(p, false)
    }

    /// Seperti `urai_tempat`, tetapi juga untuk tempat tak stabil (elemen
    /// `Daftar`): aman untuk penulisan seketika karena tidak ada rujukan
    /// yang disimpan melewati pernyataan.
    fn urai_tulis(&mut self, p: &P) -> Hasil<Option<Terurai>> {
        self.urai(p, true)
    }

    fn urai(&mut self, p: &P, tulis: bool) -> Hasil<Option<Terurai>> {
        if !p.stabil && !tulis {
            return Ok(None);
        }
        match &p.jenis {
            JenisP::Var(s) => Ok(Some(Terurai {
                akar: self.sel_var(*s)?,
                proyeksi: Vec::new(),
            })),
            JenisP::Medan { dasar, idx, .. } => {
                let Some(mut t) = self.urai(dasar, tulis)? else {
                    return Ok(None);
                };
                let Some(i) = idx else {
                    return Ok(None);
                };
                t.proyeksi.push(Proyeksi::Medan(*i));
                Ok(Some(t))
            }
            JenisP::Alamat(dasar) => self.urai(dasar, tulis),
            JenisP::Indeks {
                dasar,
                indeks,
                baris_indeks,
                ..
            } => {
                let Some(mut t) = self.urai(dasar, tulis)? else {
                    return Ok(None);
                };
                let i = self.eks_i(indeks)?;
                let wadah = self.baca_terurai(&t, *baris_indeks)?;
                let n = self.panjang(&wadah)?.max(0) as usize;
                self.batas(i, n, *baris_indeks)?;
                t.proyeksi.push(Proyeksi::Indeks(i));
                Ok(Some(t))
            }
            JenisP::Lain(_) => Ok(None),
        }
    }

    fn baca_terurai(&self, t: &Terurai, baris: u32) -> Hasil<Nilai> {
        let v = self.baca_sel(&t.akar)?;
        let v = self.baca_proyeksi_dalam(v, &t.proyeksi, baris)?;
        self.ikut_ref(v)
    }

    fn baca_ref(&self, t: &TempatRef, baris: u32) -> Hasil<Nilai> {
        let v = self.baca_sel(&t.akar)?;
        let v = self.baca_proyeksi_dalam(v, &t.proyeksi, baris)?;
        self.ikut_ref(v)
    }

    fn baca_proyeksi_dalam(&self, mut v: Nilai, proyeksi: &[Proyeksi], baris: u32) -> Hasil<Nilai> {
        for p in proyeksi {
            v = match p {
                Proyeksi::Medan(i) => match self.ikut_ref(v)? {
                    Nilai::Struk { medan, .. } => medan.get(*i).cloned().unwrap_or(Nilai::Kosong),
                    _ => return Err(self.mati("nilai bukan struk saat membaca tempat")),
                },
                Proyeksi::Indeks(i) => self.unsur(&v, *i, baris)?,
            };
        }
        Ok(v)
    }

    /// Nilai untuk disimpan dari tempat bertipe rujukan.
    fn simpan(&mut self, p: &P) -> Hasil<Nilai> {
        match &p.jenis {
            JenisP::Var(s) => {
                let isi = match self.slot(*s)? {
                    Nilai::Kotak(c) => pinjam(c)?.clone(),
                    v => v.clone(),
                };
                Ok(match isi {
                    Nilai::Ref(_) | Nilai::RefTempat(_) => isi,
                    // Parameter rujukan diikat langsung ke sel target.
                    _ => Nilai::Ref(self.sel_var(*s)?),
                })
            }
            JenisP::Medan { .. } | JenisP::Indeks { .. } if p.stabil => {
                match self.urai_tempat(p)? {
                    Some(t) => {
                        let akar = self.baca_sel(&t.akar)?;
                        let v = self.baca_proyeksi_dalam(akar, &t.proyeksi, 0)?;
                        Ok(match v {
                            Nilai::Ref(_) | Nilai::RefTempat(_) => v,
                            _ => Nilai::RefTempat(TempatRef {
                                akar: t.akar,
                                proyeksi: t.proyeksi,
                            }),
                        })
                    }
                    None => self.nilai_p(p),
                }
            }
            _ => self.nilai_p(p),
        }
    }

    /// Sel sebuah argumen rujukan: memakai sel asal sehingga penulisan di
    /// dalam fungsi terlihat oleh pemanggil.
    fn sel_argumen(&mut self, p: &P) -> Hasil<Sel> {
        match &p.jenis {
            JenisP::Alamat(dasar) => {
                if dasar.stabil {
                    if let Some(t) = self.urai_tempat(dasar)? {
                        if !t.proyeksi.is_empty() {
                            return Ok(sel(Nilai::RefTempat(TempatRef {
                                akar: t.akar,
                                proyeksi: t.proyeksi,
                            })));
                        }
                        return Ok(t.akar);
                    }
                }
                match &dasar.jenis {
                    JenisP::Var(s) => self.sel_var(*s),
                    _ => Ok(sel(self.nilai_p(dasar)?)),
                }
            }
            JenisP::Var(s) => {
                let isi = match self.slot(*s)? {
                    Nilai::Kotak(c) => pinjam(c)?.clone(),
                    v => v.clone(),
                };
                match isi {
                    Nilai::Ref(d) => Ok(d),
                    Nilai::RefTempat(t) if t.proyeksi.is_empty() => Ok(t.akar),
                    _ => self.sel_var(*s),
                }
            }
            _ => Ok(match self.nilai_p(p)? {
                Nilai::Ref(s) => s,
                Nilai::RefTempat(t) => sel(Nilai::RefTempat(t)),
                lain => sel(lain),
            }),
        }
    }

    fn akar_tulis(&self, s: &Sel) -> Hasil<Sel> {
        let mut s = s.clone();
        for _ in 0..64 {
            let v = self.pinjam(&s)?.clone();
            match v {
                Nilai::Ref(d) => s = d,
                Nilai::RefTempat(t) if t.proyeksi.is_empty() => s = t.akar,
                Nilai::RefTempat(_) => {
                    return Err(self.mati("tidak dapat menulis menembus rujukan bersarang"))
                }
                _ => return Ok(s),
            }
        }
        Err(self.mati("rantai rujukan terlalu panjang"))
    }

    fn tulis_proyeksi(
        &self,
        wadah: Nilai,
        proyeksi: &[Proyeksi],
        v: Nilai,
        baris: u32,
    ) -> Hasil<Nilai> {
        let Some((p, sisa)) = proyeksi.split_first() else {
            return Ok(v);
        };
        match wadah {
            Nilai::Ref(s) => {
                let dalam = self.pinjam(&s)?.clone();
                let baru = self.tulis_proyeksi(dalam, proyeksi, v, baris)?;
                *self.pinjam_ubah(&s)? = baru.clone();
                Ok(baru)
            }
            Nilai::RefTempat(mut t) => {
                t.proyeksi.extend_from_slice(proyeksi);
                self.tulis_ref(&t, v, baris)?;
                self.baca_ref(&t, baris)
            }
            Nilai::Struk { nama, mut medan } => {
                let Proyeksi::Medan(i) = p else {
                    return Err(self.mati("indeks pada struk tidak didukung"));
                };
                if let Some(slot) = medan.get_mut(*i) {
                    let anak = std::mem::replace(slot, Nilai::Kosong);
                    *slot = self.tulis_proyeksi(anak, sisa, v, baris)?;
                }
                Ok(Nilai::Struk { nama, medan })
            }
            Nilai::Larik(d) => {
                let Proyeksi::Indeks(i) = p else {
                    return Err(self.mati("medan pada larik tidak didukung"));
                };
                self.tulis_proyeksi_wadah(&d, *i, sisa, v, baris)?;
                Ok(Nilai::Larik(d))
            }
            Nilai::Daftar(d) => {
                let Proyeksi::Indeks(i) = p else {
                    return Err(self.mati("medan pada daftar tidak didukung"));
                };
                self.tulis_proyeksi_wadah(&d, *i, sisa, v, baris)?;
                Ok(Nilai::Daftar(d))
            }
            Nilai::Irisan {
                data,
                mulai,
                panjang,
            } => {
                let Proyeksi::Indeks(i) = p else {
                    return Err(self.mati("medan pada irisan tidak didukung"));
                };
                let idx = self.batas(*i, panjang, baris)?;
                let anak = self
                    .isi(&data)?
                    .get(mulai + idx)
                    .cloned()
                    .unwrap_or(Nilai::Kosong);
                let baru = self.tulis_proyeksi(anak, sisa, v, baris)?;
                if let Some(slot) = self.isi_ubah(&data)?.get_mut(mulai + idx) {
                    *slot = baru;
                }
                Ok(Nilai::Irisan {
                    data,
                    mulai,
                    panjang,
                })
            }
            _ => Err(self.mati("tempat ini tidak dapat ditulis")),
        }
    }

    fn tulis_proyeksi_wadah(
        &self,
        d: &Wadah,
        i: i64,
        sisa: &[Proyeksi],
        v: Nilai,
        baris: u32,
    ) -> Hasil<()> {
        let n = self.isi(d)?.len();
        let idx = self.batas(i, n, baris)?;
        let anak = self.isi(d)?.get(idx).cloned().unwrap_or(Nilai::Kosong);
        let baru = self.tulis_proyeksi(anak, sisa, v, baris)?;
        if let Some(slot) = self.isi_ubah(d)?.get_mut(idx) {
            *slot = baru;
        }
        Ok(())
    }

    fn tulis_ref(&self, t: &TempatRef, v: Nilai, baris: u32) -> Hasil<()> {
        let akar = self.akar_tulis(&t.akar)?;
        let wadah = self.baca_sel(&akar)?;
        let baru = self.tulis_proyeksi(wadah, &t.proyeksi, v, baris)?;
        self.tulis_sel(&akar, baru)
    }

    fn tulis_unsur(&self, wadah: &Nilai, i: i64, v: Nilai, baris: u32) -> Hasil<()> {
        match wadah {
            Nilai::Larik(d) | Nilai::Daftar(d) => {
                let n = self.isi(d)?.len();
                let idx = self.batas(i, n, baris)?;
                if let Some(slot) = self.isi_ubah(d)?.get_mut(idx) {
                    *slot = v;
                }
                Ok(())
            }
            Nilai::Irisan {
                data,
                mulai,
                panjang,
            } => {
                let idx = self.batas(i, *panjang, baris)?;
                if let Some(slot) = self.isi_ubah(data)?.get_mut(mulai + idx) {
                    *slot = v;
                }
                Ok(())
            }
            Nilai::Ref(s) => {
                let dalam = self.pinjam(s)?.clone();
                self.tulis_unsur(&dalam, i, v, baris)
            }
            Nilai::RefTempat(t) => {
                let mut t = t.clone();
                t.proyeksi.push(Proyeksi::Indeks(i));
                self.tulis_ref(&t, v, baris)
            }
            _ => Err(self.mati("nilai ini tidak dapat diindeks")),
        }
    }

    /// Penugasan medan `dasar.nama = v` beserta tulis-balik ke tempat dasar.
    fn tulis_medan(&mut self, t: &TulisMedan, v: Nilai, pernyataan: bool) -> Hasil<()> {
        let mut w = self.eks(&t.dasar)?;
        let mut berubah = false;
        if let Nilai::Struk { nama: sn, medan } = &mut w {
            if let Some(idx) = t.idx.or_else(|| self.medan_idx(sn, &t.nama)) {
                if let Some(slot) = medan.get_mut(idx) {
                    *slot = v;
                    berubah = true;
                }
            }
        }
        // Pernyataan tingkat atas hanya menulis balik bila medan ditemukan;
        // tingkat bersarang selalu menulis balik (seperti penafsir lama).
        if pernyataan && !berubah {
            return Ok(());
        }
        match &t.balik {
            TulisP::Var(s) => self.tulis_var(*s, w),
            TulisP::Medan(dalam) => self.tulis_medan(dalam, w, false),
            TulisP::Abaikan => Ok(()),
        }
    }

    // ---- pemanggilan -----------------------------------------------------

    fn panggil(&mut self, fi: u32, args: &[Arg], kurang: bool) -> Hasil<Nilai> {
        let kode = self.kode;
        let Some(f) = kode.fungsi.get(fi as usize) else {
            return Err(self.mati("fungsi tidak ditemukan"));
        };
        self.langkah()?;
        if self.kedalaman + 1 >= KEDALAMAN_MAKS
            || self.alas.saturating_sub(alamat_tumpukan()) > self.anggaran
        {
            return Err(self.mati("rekursi terlalu dalam"));
        }
        self.kedalaman += 1;
        let baru = self.bingkai.len();
        self.bingkai
            .resize(baru + f.jumlah_slot as usize, Nilai::Kosong);
        let mut h = self.isi_param(f, args, baru, kurang);
        if h.is_ok() {
            let lama = self.dasar;
            self.dasar = baru;
            // `takaman` bersifat leksikal (sama dengan backend LLVM): badan
            // fungsi yang dipanggil dari dalam blok `takaman` tetap dijaga.
            let takaman = std::mem::take(&mut self.takaman);
            let hasil = self.blok(&f.badan);
            self.takaman = takaman;
            h = match hasil {
                Ok(Aliran::Kembali(v)) => {
                    self.dasar = lama;
                    self.bingkai.truncate(baru);
                    self.kedalaman -= 1;
                    return Ok(v);
                }
                Ok(_) => Ok(()),
                Err(e) => Err(e),
            };
            self.dasar = lama;
        }
        self.bingkai.truncate(baru);
        self.kedalaman -= 1;
        h.map(|_| Nilai::Kosong)
    }

    fn isi_param(&mut self, f: &Fungsi, args: &[Arg], baru: usize, kurang: bool) -> Hasil<()> {
        for (i, arg) in args.iter().enumerate() {
            let s = match arg {
                Arg::Sel(p) => Nilai::Kotak(self.sel_argumen(p)?),
                Arg::Nilai { e, irisan } => {
                    let v = self.eks(e)?;
                    if *irisan {
                        // Larik yang diteruskan sebagai nilai disalin, sama
                        // seperti kode terkompilasi; `&d` / `&a` berbagi
                        // wadah pemiliknya tanpa salinan.
                        let v = match v {
                            Nilai::Larik(_) => salin(&v),
                            lain => self.ikut_ref(lain)?,
                        };
                        match v {
                            Nilai::Larik(d) | Nilai::Daftar(d) => {
                                let panjang = self.isi(&d)?.len();
                                Nilai::Irisan {
                                    data: d,
                                    mulai: 0,
                                    panjang,
                                }
                            }
                            lain => lain,
                        }
                    } else {
                        salin(&v)
                    }
                }
            };
            if let Some(slot) = self.bingkai.get_mut(baru + i) {
                *slot = s;
            }
        }
        if kurang {
            return Err(self.mati(format!(
                "`{}` memerlukan {} argumen",
                f.nama,
                f.params.len()
            )));
        }
        Ok(())
    }

    fn sel_daftar(&self, c: &Sel, nama: &str) -> Hasil<Wadah> {
        match self.baca_sel(c)? {
            Nilai::Daftar(d) => Ok(d),
            _ => Err(self.mati(format!("`{}` memerlukan `Daftar<T>`", nama))),
        }
    }

    fn bawaan(&mut self, b: &Bawaan) -> Hasil<Nilai> {
        match b {
            Bawaan::Cetak { baris_baru, args } => {
                for (e, s) in args.iter() {
                    let v = self.eks(e)?;
                    if !self.senyap {
                        let v = self.baca(&v)?;
                        let nama = match &v {
                            Nilai::Varian { nama, indeks, .. } => {
                                Some(self.nama_varian(nama, *indeks))
                            }
                            _ => None,
                        };
                        sajian::tulis_nilai(&mut self.keluar, &v, *s, nama.as_deref());
                    }
                }
                if !self.senyap {
                    if *baris_baru {
                        self.keluar.tulis(b"\n");
                    }
                    self.keluar.selesai_satu();
                }
                Ok(Nilai::Kosong)
            }
            Bawaan::Panjang(e) => {
                let w = self.eks(e)?;
                Ok(Nilai::Bulat(self.panjang(&w)?))
            }
            Bawaan::Ambil {
                wadah,
                ulang,
                indeks,
                baris,
            } => self.baca_indeks(wadah, *ulang, indeks, *baris),
            Bawaan::Daftar => Ok(Nilai::Daftar(wadah(Vec::new()))),
            Bawaan::Tambah { sel, nilai } => {
                let c = self.sel_argumen(sel)?;
                let v = self.eks(nilai)?;
                let v = salin(&v);
                let d = self.sel_daftar(&c, "tambah")?;
                self.isi_ubah(&d)?.push(v);
                Ok(Nilai::Kosong)
            }
            Bawaan::Sisip {
                sel,
                indeks,
                nilai,
                baris,
            } => {
                let c = self.sel_argumen(sel)?;
                let i = self.eks_i(indeks)?;
                let v = self.eks(nilai)?;
                let v = salin(&v);
                let d = self.sel_daftar(&c, "sisip")?;
                let mut isi = self.isi_ubah(&d)?;
                if i < 0 || i as u64 > isi.len() as u64 {
                    return Err(self.pelanggaran(2, *baris));
                }
                isi.insert(i as usize, v);
                Ok(Nilai::Kosong)
            }
            Bawaan::Hapus { sel, indeks, baris } => {
                let c = self.sel_argumen(sel)?;
                let i = self.eks_i(indeks)?;
                let d = self.sel_daftar(&c, "hapus")?;
                let mut isi = self.isi_ubah(&d)?;
                if i < 0 || i as u64 >= isi.len() as u64 {
                    return Err(self.pelanggaran(2, *baris));
                }
                isi.remove(i as usize);
                Ok(Nilai::Kosong)
            }
            Bawaan::Gagal(e) => {
                let v = self.eks(e)?;
                Err(galat(self.ke_teks(&v)?))
            }
        }
    }

    // ---- pernyataan ------------------------------------------------------

    fn blok(&mut self, b: &[S]) -> Hasil<Aliran> {
        for st in b {
            match self.stmt(st)? {
                Aliran::Normal => {}
                lain => return Ok(lain),
            }
        }
        Ok(Aliran::Normal)
    }

    fn stmt(&mut self, st: &S) -> Hasil<Aliran> {
        match st {
            S::Ikat { slot, nilai } => {
                let v = self.eks(nilai)?;
                self.ikat(*slot, salin(&v));
            }
            S::TugasVarBulat { slot, nilai } => {
                // Hanya simpul aritmetika yang pasti menghasilkan bilangan
                // yang lewat jalur cepat; selainnya memakai jalur umum.
                let n = match nilai {
                    E::Bulat(_)
                    | E::Arit { .. }
                    | E::Bagi { .. }
                    | E::Geser { .. }
                    | E::NegBulat { .. } => self.eks_i(nilai)?,
                    _ => {
                        let v = self.eks(nilai)?;
                        self.tulis_var(*slot, salin(&v))?;
                        return Ok(Aliran::Normal);
                    }
                };
                match self.slot_ubah(*slot)? {
                    Nilai::Bulat(x) => *x = n,
                    Nilai::Kotak(c) => *pinjam_ubah(c)? = Nilai::Bulat(n),
                    t => *t = Nilai::Bulat(n),
                }
            }
            S::TugasVar { slot, nilai } => {
                let v = self.eks(nilai)?;
                self.tulis_var(*slot, salin(&v))?;
            }
            S::TugasIndeks {
                dasar,
                indeks,
                nilai,
                baris,
            } => {
                let v = self.eks(nilai)?;
                let v = salin(&v);
                let w = self.eks(dasar)?;
                let i = self.eks_i(indeks)?;
                self.tulis_unsur(&w, i, v, *baris)?;
            }
            S::TugasMedan { tujuan, nilai } => {
                let v = self.eks(nilai)?;
                let v = salin(&v);
                self.tulis_medan(tujuan, v, true)?;
            }
            S::TugasTempat {
                tempat,
                nilai,
                baris,
            } => {
                let v = self.eks(nilai)?;
                let v = salin(&v);
                let Some(t) = self.urai_tulis(tempat)? else {
                    return Err(self.mati("tempat ini tidak dapat ditulis"));
                };
                let t = TempatRef {
                    akar: t.akar,
                    proyeksi: t.proyeksi,
                };
                self.tulis_ref(&t, v, *baris)?;
            }
            S::Jika { kond, maka, lain } => {
                if self.eks_l(kond)? {
                    return self.blok(maka);
                } else if let Some(l) = lain {
                    return self.blok(l);
                }
            }
            S::Selama { kond, badan } => {
                while self.eks_l(kond)? {
                    self.langkah()?;
                    match self.blok(badan)? {
                        Aliran::Henti => break,
                        Aliran::Kembali(v) => return Ok(Aliran::Kembali(v)),
                        _ => {}
                    }
                }
            }
            S::UntukRentang {
                slot,
                dari,
                sampai,
                inklusif,
                badan,
            } => {
                let awal = self.eks_i(dari)?;
                let akhir = self.eks_i(sampai)?;
                let mut i = awal;
                loop {
                    let lanjut = if *inklusif { i <= akhir } else { i < akhir };
                    if !lanjut {
                        break;
                    }
                    self.langkah()?;
                    self.ikat(*slot, Nilai::Bulat(i));
                    match self.blok(badan)? {
                        Aliran::Henti => break,
                        Aliran::Kembali(v) => return Ok(Aliran::Kembali(v)),
                        _ => {}
                    }
                    match i.checked_add(1) {
                        Some(n) => i = n,
                        None => break,
                    }
                }
            }
            S::UntukIsi {
                slot,
                wadah: sumber,
                badan,
            } => {
                let w = self.eks(sumber)?;
                let (data, mulai, panjang) = match &w {
                    Nilai::Larik(d) | Nilai::Daftar(d) => (d.clone(), 0, self.isi(d)?.len()),
                    Nilai::Irisan {
                        data,
                        mulai,
                        panjang,
                    } => (data.clone(), *mulai, *panjang),
                    Nilai::Teks(t) => {
                        let bytes: Vec<Nilai> = t.bytes().map(|b| Nilai::Bulat(b as i64)).collect();
                        (wadah(bytes), 0, t.len())
                    }
                    _ => (wadah(Vec::new()), 0, 0),
                };
                for i in 0..panjang {
                    self.langkah()?;
                    let el = self
                        .isi(&data)?
                        .get(mulai + i)
                        .cloned()
                        .unwrap_or(Nilai::Kosong);
                    self.ikat(*slot, el);
                    match self.blok(badan)? {
                        Aliran::Henti => break,
                        Aliran::Kembali(v) => return Ok(Aliran::Kembali(v)),
                        _ => {}
                    }
                }
            }
            S::Kembali(nilai) => {
                let v = match nilai {
                    Some(e) => self.eks(e)?,
                    None => Nilai::Kosong,
                };
                return Ok(Aliran::Kembali(v));
            }
            S::Tegas { kond, pesan, baris } => {
                if !self.eks_l(kond)? {
                    let tambahan = match pesan {
                        Some(p) => format!(": {}", p),
                        None => String::new(),
                    };
                    return Err(self.mati(format!(
                        "`tegas` gagal pada baris {}{}",
                        self.baris_lokal(*baris),
                        tambahan
                    )));
                }
            }
            S::Ekspresi { e, .. } => {
                self.eks(e)?;
            }
            S::Henti => return Ok(Aliran::Henti),
            S::Lanjut => return Ok(Aliran::Lanjut),
            S::Blok(b) => return self.blok(b),
            S::Takaman(b) => {
                self.takaman += 1;
                let r = self.blok(b);
                self.takaman -= 1;
                return r;
            }
            S::Cocok {
                nilai,
                kasus,
                lainnya,
            } => {
                let v = self.eks(nilai)?;
                let Nilai::Varian {
                    nama,
                    indeks,
                    muatan,
                } = v
                else {
                    return Err(self.mati("`cocok` memerlukan nilai enumerasi"));
                };
                let sema = self.sema;
                let varian = sema
                    .enumerasi
                    .get(&*nama)
                    .and_then(|e| e.varian.get(indeks))
                    .map(String::as_str);
                for k in kasus.iter() {
                    if Some(&*k.varian) == varian {
                        if let Some(slot) = k.ikat {
                            match &muatan {
                                Some(m) => self.ikat(slot, salin(m)),
                                None => {
                                    return Err(self
                                        .mati(format!("varian `{}` tidak punya muatan", k.varian)))
                                }
                            }
                        }
                        return self.blok(&k.badan);
                    }
                }
                return match lainnya {
                    Some(b) => self.blok(b),
                    None => Err(self.mati("tidak ada `kasus` yang cocok")),
                };
            }
        }
        Ok(Aliran::Normal)
    }

    // ---- penyajian REPL --------------------------------------------------

    /// Seperti `cetak`, tetapi juga menampilkan larik, irisan, `Daftar<T>`,
    /// dan struk; teks dan huruf diberi tanda kutip.
    fn sajian_repl(&self, v: &Nilai, ty: &Ty) -> Hasil<String> {
        let v = self.baca(v)?;
        let ty = match ty {
            Ty::Ref { dalam, .. } => dalam,
            t => t,
        };
        Ok(match (&v, ty) {
            (Nilai::Teks(s), _) => format!("{:?}", &**s),
            (Nilai::Bulat(n), Ty::Huruf) => format!("{:?}", (*n as u64 as u8) as char),
            (Nilai::Bulat(n), Ty::Nat | Ty::Nat8) => (*n as u64).to_string(),
            (Nilai::Pecah(f), _) => {
                let s = fmt_pecah(*f);
                if s.contains(['.', 'e']) || s.contains("nan") || s.contains("inf") {
                    s
                } else {
                    format!("{}.0", s)
                }
            }
            (Nilai::Daftar(d), Ty::Daftar(elem)) | (Nilai::Larik(d), Ty::Array(elem, _)) => {
                let isi = self.isi(d)?.clone();
                let bagian: Hasil<Vec<String>> =
                    isi.iter().map(|x| self.sajian_repl(x, elem)).collect();
                format!("[{}]", bagian?.join(", "))
            }
            (
                Nilai::Irisan {
                    data,
                    mulai,
                    panjang,
                },
                Ty::Irisan(elem),
            ) => {
                let isi = self.isi(data)?.clone();
                let bagian: Hasil<Vec<String>> = isi
                    .iter()
                    .skip(*mulai)
                    .take(*panjang)
                    .map(|x| self.sajian_repl(x, elem))
                    .collect();
                format!("[{}]", bagian?.join(", "))
            }
            (
                Nilai::Varian {
                    nama,
                    indeks,
                    muatan,
                },
                _,
            ) => {
                let vn = self.nama_varian(nama, *indeks);
                match muatan {
                    Some(m) => {
                        let pt = self
                            .sema
                            .enumerasi
                            .get(&**nama)
                            .and_then(|e| e.muatan.get(&*vn).cloned())
                            .unwrap_or(Ty::Bil);
                        format!("{}({})", vn, self.sajian_repl(m, &pt)?)
                    }
                    None => vn.into_owned(),
                }
            }
            (Nilai::Struk { nama, medan }, _) => match self.sema.struk.get(&**nama) {
                Some(info) => {
                    let mut bagian = Vec::with_capacity(info.medan.len());
                    for (i, (n, t)) in info.medan.iter().enumerate() {
                        let x = medan.get(i).cloned().unwrap_or(Nilai::Kosong);
                        bagian.push(format!("{}: {}", n, self.sajian_repl(&x, t)?));
                    }
                    format!("{} {{ {} }}", nama, bagian.join(", "))
                }
                None => format!("{} {{ ... }}", nama),
            },
            (Nilai::Log(b), _) => if *b { "benar" } else { "salah" }.into(),
            (Nilai::Bulat(n), _) => n.to_string(),
            _ => String::new(),
        })
    }
}
