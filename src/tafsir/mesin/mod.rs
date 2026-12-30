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
use super::peta::{Peta, Tabel};
use super::sajian::{self, Keluaran};
use super::sistem::Luar;
use crate::analisis::{Ikatan, Sema};
use crate::sintaks::ast::{Ty, BIT_BARIS};
use crate::sistem::Sistem;
use std::borrow::Cow;
use std::cell::{Ref, RefMut};
use std::rc::Rc;

mod ekspresi;
mod fungsi;
mod panggilan;
mod pernyataan;
mod peta;
mod pustaka;
mod sistem;
mod tempat;

/// Kesalahan runtime: dicetak sebagai `Nusa: ...`, lalu keluar dengan kode 1.
///
/// Dikotakkan agar `Hasil<i64>` cukup dua register: jalur sukses yang panas
/// tidak membayar ukuran pesan galat.
#[allow(clippy::box_collection)] // sengaja: penunjuk tipis, bukan Vec 24 byte
pub(crate) struct Mati(Box<Vec<u8>>);

impl Mati {
    /// Isi pesan apa adanya: `gagal(s)` boleh memuat teks yang bukan UTF-8.
    pub fn byte(&self) -> &[u8] {
        &self.0
    }
}

#[cold]
#[inline(never)]
fn galat(pesan: impl Into<Vec<u8>>) -> Mati {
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

pub(crate) struct Mesin<'a> {
    kode: &'a Rc<Kode>,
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
    /// Ke-256 byte berurutan, dibuat saat pertama diperlukan: teks satu
    /// huruf adalah potongannya, tanpa alokasi.
    huruf: Option<Teks>,
    pub keluar: Keluaran,
    pub luar: Luar,
}

impl<'a> Mesin<'a> {
    /// `anggaran`: byte tumpukan yang boleh dipakai mesin dari titik ini.
    pub fn baru(kode: &'a Rc<Kode>, sema: &'a Sema, anggaran: usize) -> Mesin<'a> {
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
            huruf: None,
            keluar: Keluaran::baru(),
            luar: Luar::stdin(),
        }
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

    /// Kerja yang sebanding ukuran data ikut memakai anggaran langkah.
    fn pakai_langkah(&mut self, n: u64) -> Hasil<()> {
        match self.bahan_bakar {
            u64::MAX => Ok(()),
            sisa => {
                self.bahan_bakar = sisa.saturating_sub(n);
                self.langkah()
            }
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
    /// `bingkai` berisi variabel hasil `jumlah_riwayat` pernyataan pertama;
    /// bila tidak ada, riwayat itu diputar ulang secara senyap. Slot dibagikan
    /// berurutan, jadi awalan program yang sama selalu memakai slot yang sama.
    /// Bila pernyataan terakhir berupa ekspresi dan `cetak_terakhir`, nilainya
    /// dicetak. Hasilnya bingkai untuk masukan berikutnya.
    pub fn mulai_sesi(
        &mut self,
        bingkai: Option<Vec<Nilai>>,
        jumlah_riwayat: usize,
        cetak_terakhir: bool,
    ) -> Hasil<Vec<Nilai>> {
        let Some(ui) = self.kode.utama else {
            return Err(self.mati("tidak ada fungsi `utama()` untuk dijalankan"));
        };
        let kode = self.kode;
        let f = &kode.fungsi[ui as usize];
        let lewati = if bingkai.is_some() { jumlah_riwayat } else { 0 };
        self.bingkai = bingkai.unwrap_or_default();
        self.dasar = 0;
        self.bingkai.resize(f.jumlah_slot as usize, Nilai::Kosong);
        let n = f.badan.len();
        for (i, st) in f.badan.iter().enumerate().skip(lewati) {
            self.senyap = i < jumlah_riwayat;
            let tampil = !self.senyap && cetak_terakhir && i + 1 == n;
            if tampil {
                if let S::Ekspresi { e, ty } = st {
                    let v = self.eks(e)?;
                    if *ty != Ty::Kosong {
                        let s = self.sajian_repl(&v, ty, 0)?;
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
        self.bingkai.truncate(f.jumlah_slot as usize);
        Ok(std::mem::take(&mut self.bingkai))
    }

    // ---- galat dan penjaga -----------------------------------------------

    #[inline]
    fn mati(&self, pesan: impl Into<Vec<u8>>) -> Mati {
        galat(pesan)
    }

    /// ` pada baris 3` atau ` pada baris 3 (geometri.ns)`.
    #[cold]
    #[inline(never)]
    fn pada(&self, letak: u32) -> String {
        let baris = letak & ((1 << BIT_BARIS) - 1);
        let modul = (letak >> BIT_BARIS) as usize;
        let mut s = match (modul, baris) {
            (_, 0) => String::new(),
            (0, b) => format!(" pada baris {}", self.baris_lokal(b)),
            (_, b) => format!(" pada baris {b}"),
        };
        if let Some(nama) = self.kode.berkas.get(modul).filter(|_| modul > 0) {
            s.push_str(&format!(" ({nama})"));
        }
        s
    }

    /// Nomor baris lokal potongan masukan REPL yang memuat `baris` global.
    fn baris_lokal(&self, baris: u32) -> u32 {
        for (mulai, n) in self.kode.peta_baris.iter().rev() {
            if baris >= *mulai && baris < *mulai + *n {
                return baris - *mulai + 1;
            }
        }
        if let Some((mulai, n)) = self.kode.peta_baris.last() {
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
            6 => "potongan teks di luar batas",
            7 => "teks bukan bilangan",
            8 => "masukan habis",
            9 => "masukan tidak bisa dibaca",
            10 => "satu baris masukan lebih dari 1 GiB",
            11 => "kunci tidak ada di peta",
            _ => "pelanggaran runtime",
        };
        galat(format!("{}{}", pesan, self.pada(baris)))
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

    /// Baca isi sel, mengikuti satu lapis rujukan.
    fn baca_sel(&self, s: &Sel) -> Hasil<Nilai> {
        let v = self.pinjam(s)?.clone();
        self.ikut_satu(v)
    }

    fn ikut_satu(&self, v: Nilai) -> Hasil<Nilai> {
        Ok(match v {
            Nilai::Ref(d) | Nilai::Kotak(d) => self.pinjam(&d)?.clone(),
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
                Nilai::Ref(_) | Nilai::RefTempat(_) | Nilai::Kotak(_) => v = self.ikut_satu(v)?,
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

    /// Teks dari nilai yang sudah dievaluasi, sama persis dengan yang
    /// dicetak `cetak`.
    #[inline(never)]
    fn ke_teks(&mut self, v: &Nilai, s: Sajian) -> Hasil<Teks> {
        let v = self.baca(v)?;
        match (&v, s) {
            (Nilai::Teks(t), _) => return Ok(t.clone()),
            (Nilai::Bulat(n), Sajian::Huruf) => {
                let c = *n as u8 as usize;
                let semua = self
                    .huruf
                    .get_or_insert_with(|| Teks::dari((0..=255).collect()));
                return Ok(semua.potong(c, c + 1));
            }
            _ => {}
        }
        let nama = match &v {
            Nilai::Varian { nama, indeks, .. } => Some(self.nama_varian(nama, *indeks)),
            _ => None,
        };
        let mut isi = Vec::new();
        sajian::tulis_nilai(&mut isi, &v, s, nama.as_deref());
        Ok(Teks::dari(isi))
    }

    // ---- aritmetika ------------------------------------------------------

    /// Seperti `cetak`, tetapi juga menampilkan larik, irisan, `Daftar<T>`,
    /// dan struk; teks dan huruf diberi tanda kutip. Isi yang bersarang terlalu
    /// dalam (senarai panjang) disingkat menjadi `…`.
    fn sajian_repl(&self, v: &Nilai, ty: &Ty, sarang: u32) -> Hasil<String> {
        let v = self.baca(v)?;
        if sarang > 32 && bertingkat(&v) {
            return Ok("…".into());
        }
        let sarang = sarang + 1;
        let ty = match ty {
            Ty::Ref { dalam, .. } => dalam,
            t => t,
        };
        Ok(match (&v, ty) {
            (Nilai::Teks(s), _) => format!("{:?}", String::from_utf8_lossy(&s.byte())),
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
                let bagian: Hasil<Vec<String>> = isi
                    .iter()
                    .map(|x| self.sajian_repl(x, elem, sarang))
                    .collect();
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
                    .map(|x| self.sajian_repl(x, elem, sarang))
                    .collect();
                format!("[{}]", bagian?.join(", "))
            }
            (Nilai::Peta(p), t) => self.sajian_peta(p, t, sarang)?,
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
                        let sema = self.sema;
                        let tipe = match sema.enumerasi.get(&**nama) {
                            Some(e) => e.muatan_varian(&vn),
                            None => &[],
                        };
                        let bagian: Hasil<Vec<String>> = m
                            .iter()
                            .zip(tipe)
                            .map(|(x, t)| self.sajian_repl(x, t, sarang))
                            .collect();
                        format!("{}({})", vn, bagian?.join(", "))
                    }
                    None => vn.into_owned(),
                }
            }
            (Nilai::Struk { nama, medan }, _) => match self.sema.struk.get(&**nama) {
                Some(info) => {
                    let mut bagian = Vec::with_capacity(info.medan.len());
                    for (i, (n, t)) in info.medan.iter().enumerate() {
                        let x = medan.get(i).cloned().unwrap_or(Nilai::Kosong);
                        bagian.push(format!("{}: {}", n, self.sajian_repl(&x, t, sarang)?));
                    }
                    format!("{} {{ {} }}", nama, bagian.join(", "))
                }
                None => format!("{} {{ ... }}", nama),
            },
            (Nilai::Log(b), _) => if *b { "benar" } else { "salah" }.into(),
            (Nilai::Bulat(n), _) => n.to_string(),
            (Nilai::Fungsi(_), t) => t.sebutan(),
            _ => String::new(),
        })
    }
}

/// Nilai yang tersusun dari nilai lain.
fn bertingkat(v: &Nilai) -> bool {
    match v {
        Nilai::Varian { muatan, .. } => muatan.is_some(),
        Nilai::Struk { .. } => true,
        Nilai::Larik(d) | Nilai::Daftar(d) => d.try_borrow().is_ok_and(|d| !d.is_empty()),
        Nilai::Peta(p) => p.tabel.try_borrow().is_ok_and(|t| t.panjang() > 0),
        _ => false,
    }
}
