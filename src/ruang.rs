//! Ruang nama: setiap berkas hanya melihat namanya sendiri dan nama yang
//! diimpornya.
//!
//! [`satukan`] menggabungkan semua berkas menjadi satu [`Prog`] datar. Fungsi
//! dan tipe milik modul diberi nama `modul::nama`, sedangkan yang ditulis di
//! berkas utama tetap memakai namanya sendiri. Setiap pemakaian nama diganti
//! dengan nama itu, dan alias `jenis` dengan tipe yang dirujuknya, sehingga
//! tahap sesudahnya tidak perlu tahu berkas mana yang menulis apa.
//!
//! Urutan pencarian sebuah nama: berkas itu sendiri, lalu nama yang dipilih
//! (`impor luas dari "a"`), lalu semua modul yang diimpor utuh. Nama yang ada
//! di dua modul utuh hanya ditolak bila dipakai, sehingga menambah fungsi di
//! satu modul tidak merusak berkas yang tidak memakainya.

use crate::analisis::{daftar_ringkas, nama_bawaan, saran_terdekat};
use crate::diag::{ada_galat, Diagnostik};
use crate::sintaks::ast::*;
use crate::sintaks::urai::tipe_bawaan;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

/// Satu berkas yang sudah diurai.
#[derive(Debug, Default)]
pub struct Modul {
    pub berkas: String,
    pub prog: Prog,
    /// Modul tujuan setiap `prog.impor`, sebagai indeks.
    pub tujuan: Vec<usize>,
}

/// Hasil [`satukan`].
pub struct Satuan {
    pub prog: Prog,
    pub ruang: Arc<Ruang>,
    pub diag: Vec<Diagnostik>,
}

/// Fungsi dan tipe boleh bernama sama: keduanya tidak pernah tertukar.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ranah {
    Fungsi,
    Tipe,
}

const RANAH: [Ranah; 2] = [Ranah::Fungsi, Ranah::Tipe];

impl Ranah {
    fn sebutan(self) -> &'static str {
        match self {
            Ranah::Fungsi => "fungsi",
            Ranah::Tipe => "tipe",
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Tipe {
    Struk,
    Enumerasi,
    /// Indeks ke daftar alias.
    Alias(usize),
}

/// Nama yang dideklarasikan satu berkas.
#[derive(Debug, Default)]
struct Isi {
    berkas: String,
    /// Awalan nama dalam; kosong untuk berkas utama.
    tanda: String,
    fungsi: HashSet<String>,
    tipe: HashMap<String, Tipe>,
    /// Semua nama menurut urutan ditulis, untuk saran yang tetap.
    urut: [Vec<String>; 2],
}

impl Isi {
    fn punya(&self, ranah: Ranah, nama: &str) -> bool {
        match ranah {
            Ranah::Fungsi => self.fungsi.contains(nama),
            Ranah::Tipe => self.tipe.contains_key(nama),
        }
    }
}

/// Sebuah deklarasi: berkasnya dan namanya di sana.
type Rujukan = (usize, String);

/// Nama dari luar yang terlihat di satu berkas.
#[derive(Debug, Default)]
struct Lingkup {
    pilih: [HashMap<String, Rujukan>; 2],
    /// Kebalikan `pilih`, untuk menyebut nama seperti ditulis di berkas ini.
    pilih_balik: HashMap<Rujukan, String>,
    /// Modul yang semua namanya terlihat.
    semua: BTreeSet<usize>,
    /// Arti `m` di `m::nama`; `None` bila dua berkas bernama sama.
    modul: HashMap<String, Option<usize>>,
    modul_balik: HashMap<usize, String>,
}

/// Peta nama semua berkas dalam satu program.
#[derive(Debug, Default)]
pub struct Ruang {
    isi: Vec<Isi>,
    lingkup: Vec<Lingkup>,
    /// Berkas-berkas yang mendeklarasikan sebuah nama.
    pemilik: [HashMap<String, Vec<usize>>; 2],
    berkas: HashMap<String, usize>,
    tanda: HashMap<String, usize>,
}

enum Cari {
    Ada(usize, String),
    Ganda(usize, usize),
    Tidak,
}

/// Bagian terakhir nama dalam: `luas` untuk `geometri::luas`.
pub fn nama_akhir(nama: &str) -> &str {
    nama.rsplit("::").next().unwrap_or(nama)
}

impl Ruang {
    /// Nama dalam sebuah deklarasi.
    fn dalam(&self, m: usize, nama: &str) -> String {
        match self.isi[m].tanda.as_str() {
            "" => nama.to_string(),
            tanda => format!("{tanda}::{nama}"),
        }
    }

    fn cari(&self, m: usize, ranah: Ranah, nama: &str) -> Cari {
        if self.isi[m].punya(ranah, nama) {
            return Cari::Ada(m, nama.to_string());
        }
        let l = &self.lingkup[m];
        if let Some((t, asli)) = l.pilih[ranah as usize].get(nama) {
            return Cari::Ada(*t, asli.clone());
        }
        let Some(pemilik) = self.pemilik[ranah as usize].get(nama) else {
            return Cari::Tidak;
        };
        // Telusuri yang lebih sedikit: pemilik nama ini atau modul yang
        // diimpor. Keduanya bisa panjang, tetapi jarang bersamaan.
        let mut calon: Box<dyn Iterator<Item = &usize>> = if pemilik.len() <= l.semua.len() {
            Box::new(pemilik.iter().filter(|t| l.semua.contains(t)))
        } else {
            Box::new(l.semua.iter().filter(|t| self.isi[**t].punya(ranah, nama)))
        };
        match (calon.next(), calon.next()) {
            (Some(&a), Some(&b)) => Cari::Ganda(a, b),
            (Some(&a), None) => Cari::Ada(a, nama.to_string()),
            _ => Cari::Tidak,
        }
    }

    /// Benar bila `nama` adalah modul yang diimpor `berkas`.
    pub fn modul_dikenal(&self, berkas: &str, nama: &str) -> bool {
        let m = self.berkas.get(berkas);
        m.is_some_and(|m| self.lingkup[*m].modul.contains_key(nama))
    }

    /// Nama dalam `nama` adalah enumerasi.
    fn enumerasi_dalam(&self, nama: &str) -> bool {
        let (m, n) = match nama.rsplit_once("::") {
            Some((q, n)) => (self.tanda.get(q).copied(), n),
            None => (Some(0), nama),
        };
        m.is_some_and(|m| matches!(self.isi[m].tipe.get(n), Some(Tipe::Enumerasi)))
    }

    /// Semua fungsi yang dapat dipanggil dari `berkas` tanpa nama modul.
    pub fn fungsi_terlihat<'a>(&'a self, berkas: &str) -> impl Iterator<Item = &'a str> {
        let f = Ranah::Fungsi as usize;
        let m = self.berkas.get(berkas).copied();
        m.into_iter().flat_map(move |m| {
            let l = &self.lingkup[m];
            std::iter::once(m)
                .chain(l.semua.iter().copied())
                .flat_map(move |t| &self.isi[t].urut[f])
                .chain(l.pilih[f].keys())
                .map(String::as_str)
        })
    }

    /// Deklarasi `nama` milik modul `t` seperti ditulis di berkas `m`.
    fn sebutan(&self, m: usize, t: usize, nama: &str) -> String {
        let l = &self.lingkup[m];
        let langsung = |r: &Ranah| {
            self.isi[t].punya(*r, nama)
                && matches!(self.cari(m, *r, nama), Cari::Ada(a, n) if a == t && n == nama)
        };
        if RANAH.iter().any(langsung) {
            return nama.to_string();
        }
        if let Some(n) = l.pilih_balik.get(&(t, nama.to_string())) {
            return n.clone();
        }
        match l.modul_balik.get(&t) {
            Some(q) => format!("{q}::{nama}"),
            None => self.dalam(t, nama),
        }
    }

    /// Pesan untuk pembaca `berkas`: nama dalam ditulis seperti di berkas itu.
    pub fn tampilan(&self, berkas: &str, teks: &str) -> Option<String> {
        if self.tanda.is_empty() || !teks.contains("::") {
            return None;
        }
        let m = *self.berkas.get(berkas)?;
        let bukan_nama = |c: char| !(c.is_ascii_alphanumeric() || c == '_');
        let mut hasil = String::with_capacity(teks.len());
        let mut sisa = teks;
        while let Some(i) = sisa.find("::") {
            let awal = match sisa[..i].char_indices().rev().find(|(_, c)| bukan_nama(*c)) {
                Some((p, c)) => p + c.len_utf8(),
                None => 0,
            };
            let nama = &sisa[i + 2..];
            let nama = &nama[..nama.find(bukan_nama).unwrap_or(nama.len())];
            let akhir = i + 2 + nama.len();
            let milik = self.tanda.get(&sisa[awal..i]);
            match milik.filter(|t| RANAH.iter().any(|r| self.isi[**t].punya(*r, nama))) {
                Some(&t) => {
                    hasil.push_str(&sisa[..awal]);
                    hasil.push_str(&self.sebutan(m, t, nama));
                }
                None => hasil.push_str(&sisa[..akhir]),
            }
            sisa = &sisa[akhir..];
        }
        hasil.push_str(sisa);
        Some(hasil)
    }

    /// Nama modul untuk pesan galat: nama berkasnya.
    fn nama_berkas(&self, t: usize) -> String {
        let p = Path::new(&self.isi[t].berkas);
        let n = p.file_stem().unwrap_or(p.as_os_str());
        n.to_string_lossy().into_owned()
    }

    /// Isi `impor` di berkas `m` yang menuju berkas `t`.
    fn jalur_impor(&self, m: usize, t: usize) -> String {
        let bagian = |p: &str| {
            let mut b: Vec<PathBuf> = Vec::new();
            for c in Path::new(p).components() {
                match c {
                    Component::CurDir => {}
                    Component::ParentDir if b.last().is_some_and(|x| x != Path::new("..")) => {
                        b.pop();
                    }
                    c => b.push(PathBuf::from(c.as_os_str())),
                }
            }
            b
        };
        let (mut dari, mut ke) = (bagian(&self.isi[m].berkas), bagian(&self.isi[t].berkas));
        dari.pop();
        let sama = dari.iter().zip(&ke).take_while(|(a, b)| a == b).count();
        let naik = dari.len() - sama;
        ke.drain(..sama);
        let mut p: PathBuf = std::iter::repeat_n(PathBuf::from(".."), naik)
            .chain(ke)
            .collect();
        if p.extension().is_some_and(|e| e == "ns") {
            p.set_extension("");
        }
        p.to_string_lossy().into_owned()
    }

    /// Kelompokkan nama tiap berkas dan beri tanda unik tiap modul.
    fn daftarkan(&mut self, modul: &[Modul], diag: &mut Vec<Diagnostik>) {
        let mut jumlah_alias = 0;
        let mut dipakai: HashMap<String, usize> = HashMap::new();
        for (m, md) in modul.iter().enumerate() {
            let mut isi = Isi {
                berkas: md.berkas.clone(),
                ..Isi::default()
            };
            if m > 0 {
                let dasar = tanda_dasar(&md.berkas);
                let n = dipakai.entry(dasar.clone()).or_insert(0);
                loop {
                    *n += 1;
                    isi.tanda = match *n {
                        1 => dasar.clone(),
                        n => format!("{dasar}_{n}"),
                    };
                    if !self.tanda.contains_key(&isi.tanda) {
                        break;
                    }
                }
                self.tanda.insert(isi.tanda.clone(), m);
            }
            self.berkas.insert(md.berkas.clone(), m);
            for f in &md.prog.fungsi {
                if isi.fungsi.insert(f.nama.clone()) {
                    isi.urut[0].push(f.nama.clone());
                }
            }
            let p = &md.prog;
            let struk = p.struk.iter().map(|s| (&s.nama, s.span, Tipe::Struk));
            let enumerasi = p.enumerasi.iter();
            let enumerasi = enumerasi.map(|e| (&e.nama, e.span, Tipe::Enumerasi));
            let alias = p.alias.iter().zip(jumlah_alias..);
            let alias = alias.map(|(a, k)| (&a.nama, a.span, Tipe::Alias(k)));
            for (nama, span, tipe) in struk.chain(enumerasi).chain(alias) {
                if tipe_bawaan(nama).is_some() {
                    let pesan = format!("`{nama}` adalah tipe bawaan; pilih nama lain");
                    diag.push(Diagnostik::galat(&md.berkas, span, pesan, "E0209"));
                }
                // Struk dan enumerasi kembar dilaporkan pemeriksa deklarasi.
                match (isi.tipe.get(nama), tipe) {
                    (None, _) => {
                        isi.tipe.insert(nama.clone(), tipe);
                        isi.urut[1].push(nama.clone());
                    }
                    (Some(_), Tipe::Alias(_)) => {
                        let pesan = format!("tipe `{nama}` dideklarasikan dua kali");
                        diag.push(Diagnostik::galat(&md.berkas, span, pesan, "E0201"));
                    }
                    _ => {}
                }
            }
            jumlah_alias += p.alias.len();
            for (r, pemilik) in self.pemilik.iter_mut().enumerate() {
                for n in &isi.urut[r] {
                    pemilik.entry(n.clone()).or_default().push(m);
                }
            }
            self.isi.push(isi);
        }
    }

    /// Susun nama yang diimpor tiap berkas.
    fn hubungkan(&mut self, modul: &[Modul], diag: &mut Vec<Diagnostik>) {
        for (m, md) in modul.iter().enumerate() {
            let mut l = Lingkup::default();
            let impor = || md.prog.impor.iter().zip(&md.tujuan);
            // Nama yang dipilih sendiri didahulukan dari nama berkas.
            for (i, &t) in impor() {
                let BentukImpor::Sebagai(nama, span) = &i.bentuk else {
                    continue;
                };
                let bentrok = match l.modul.insert(nama.clone(), Some(t)) {
                    _ if self.isi[m].punya(Ranah::Tipe, nama) => {
                        format!("`{nama}` sudah menjadi nama tipe di berkas ini")
                    }
                    Some(Some(a)) if a != t => {
                        let a = self.nama_berkas(a);
                        format!("`{nama}` sudah menjadi nama modul `{a}`")
                    }
                    _ => {
                        l.modul_balik.entry(t).or_insert_with(|| nama.clone());
                        continue;
                    }
                };
                diag.push(
                    Diagnostik::galat(&md.berkas, *span, bentrok, "E0218")
                        .saran("pilih nama lain setelah `sebagai`"),
                );
            }
            let sendiri = l.modul.len();
            let mut dari_berkas: HashMap<&str, Option<usize>> = HashMap::new();
            for (i, &t) in impor() {
                match &i.bentuk {
                    BentukImpor::Sebagai(..) => {}
                    BentukImpor::Semua => {
                        l.semua.insert(t);
                        if let Some(n) = i.modul() {
                            let arti = dari_berkas.entry(n).or_insert(Some(t));
                            *arti = arti.filter(|a| *a == t);
                        }
                    }
                    BentukImpor::Pilih(pilihan) => {
                        for n in pilihan {
                            let bersaran = diag.len() < SARAN_MAKS;
                            if let Err(mut d) = self.pilih(m, t, n, &mut l, bersaran) {
                                d.berkas = md.berkas.clone();
                                diag.push(*d);
                            }
                        }
                    }
                }
            }
            debug_assert_eq!(sendiri, l.modul.len());
            for (n, arti) in dari_berkas {
                if let Some(t) = arti.filter(|_| !l.modul.contains_key(n)) {
                    l.modul_balik.entry(t).or_insert_with(|| n.to_string());
                }
                l.modul.entry(n.to_string()).or_insert(arti);
            }
            self.lingkup.push(l);
        }
    }

    /// Impor satu nama dari modul `t` ke berkas `m`.
    fn pilih(
        &self,
        m: usize,
        t: usize,
        n: &NamaImpor,
        l: &mut Lingkup,
        bersaran: bool,
    ) -> Result<(), Box<Diagnostik>> {
        let lokal = &n.lokal;
        let tolak =
            |pesan: String, kode: &str| Box::new(Diagnostik::galat("", n.span, pesan, kode));
        let bentrok = |pesan, kode| {
            let mut d = tolak(pesan, kode);
            d.saran = Some(format!("beri nama lain: `{} sebagai …`", n.nama));
            Err(d)
        };
        let mut ada = false;
        for r in RANAH {
            if !self.isi[t].punya(r, &n.nama) {
                continue;
            }
            ada = true;
            let jenis = r.sebutan();
            let bawaan = match r {
                Ranah::Fungsi => nama_bawaan(lokal),
                Ranah::Tipe => tipe_bawaan(lokal).is_some(),
            };
            if bawaan {
                return bentrok(format!("`{lokal}` adalah {jenis} bawaan"), "E0209");
            }
            if self.isi[m].punya(r, lokal) && (m, lokal) != (t, &n.nama) {
                let pesan = format!("{jenis} `{lokal}` sudah dideklarasikan di berkas ini");
                return bentrok(pesan, "E0218");
            }
            let rujukan = (t, n.nama.clone());
            match l.pilih[r as usize].get(lokal) {
                Some(a) if *a != rujukan => {
                    let a = self.nama_berkas(a.0);
                    let pesan = format!("`{lokal}` sudah diimpor dari modul `{a}`");
                    return bentrok(pesan, "E0218");
                }
                Some(_) => {}
                None => {
                    let balik = l.pilih_balik.entry(rujukan.clone());
                    balik.or_insert_with(|| lokal.clone());
                    l.pilih[r as usize].insert(lokal.clone(), rujukan);
                }
            }
        }
        if ada {
            return Ok(());
        }
        let modul = self.nama_berkas(t);
        let mut d = tolak(format!("modul `{modul}` tidak punya `{}`", n.nama), "E0216");
        if bersaran {
            let semua = RANAH.iter().flat_map(|r| &self.isi[t].urut[*r as usize]);
            d.saran = Some(self.saran_isi(m, t, &RANAH, &n.nama, semua, ""));
        }
        Err(d)
    }

    /// Bantuan untuk nama yang tidak ada di modul `t`: nama terdekat, modul
    /// lain yang memilikinya, atau isi modul itu.
    fn saran_isi<'a>(
        &self,
        m: usize,
        t: usize,
        ranah: &[Ranah],
        nama: &str,
        calon: impl Iterator<Item = &'a String> + Clone,
        awalan: &str,
    ) -> String {
        for r in ranah {
            let pemilik = self.pemilik[*r as usize].get(nama);
            if let Some(&a) = pemilik.and_then(|p| p.iter().find(|a| **a != m)) {
                return self.saran_impor(m, a, nama);
            }
        }
        if let Some(s) = saran_terdekat(nama, calon.clone().map(String::as_str)) {
            return format!("mungkin maksud Anda `{awalan}{s}`?");
        }
        let calon: Vec<&str> = calon.map(String::as_str).collect();
        if calon.is_empty() {
            return format!("berkas `{}` tidak mendeklarasikannya", self.isi[t].berkas);
        }
        format!("isinya: {}", daftar_ringkas(calon.into_iter()))
    }

    fn saran_impor(&self, m: usize, t: usize, nama: &str) -> String {
        format!(
            "`{nama}` ada di modul `{}`; tulis `impor \"{}\"` di berkas ini",
            self.nama_berkas(t),
            self.jalur_impor(m, t)
        )
    }
}

/// Nama berkas sebagai awalan nama dalam; hanya memuat huruf ASCII, angka,
/// dan `_`.
fn tanda_dasar(berkas: &str) -> String {
    let p = Path::new(berkas);
    let nama = p.file_stem().unwrap_or(p.as_os_str()).to_string_lossy();
    let sah = |c: char| c.is_ascii_alphanumeric() || c == '_';
    nama.chars().map(|c| if sah(c) { c } else { '_' }).collect()
}

/// Gabungkan semua berkas; berkas utama di indeks 0. `urut` adalah urutan
/// deklarasinya di program gabungan.
///
/// Waktunya linear terhadap jumlah nama dan pemakaiannya. Bila `diag` memuat
/// galat, `prog` tidak boleh diperiksa lebih lanjut.
pub fn satukan(mut modul: Vec<Modul>, urut: &[usize]) -> Satuan {
    let mut diag = Vec::new();
    let mut ruang = Ruang::default();
    ruang.daftarkan(&modul, &mut diag);
    ruang.hubungkan(&modul, &mut diag);
    let mut alias = Vec::new();
    if !ada_galat(&diag) {
        alias = selesaikan_alias(&ruang, &modul, &mut diag);
    }
    let mut prog = Prog::default();
    if !ada_galat(&diag) {
        let nama = |m| match ruang.jalur_impor(0, m) {
            n if m == 0 => n,
            mut n => {
                n.push_str(".ns");
                n
            }
        };
        prog.berkas = (0..modul.len()).map(nama).collect();
        for &m in urut {
            let mut p = Penyelesai::baru(&ruang, m, &alias, &mut diag);
            let mut isi = std::mem::take(&mut modul[m].prog);
            p.program(&mut isi);
            prog.fungsi.append(&mut isi.fungsi);
            prog.struk.append(&mut isi.struk);
            prog.enumerasi.append(&mut isi.enumerasi);
        }
    }
    Satuan {
        prog,
        ruang: Arc::new(ruang),
        diag,
    }
}

/// Nama tipe di dalam `t`, bila ada. Tipe tidak pernah bercabang.
fn inti(t: &mut Ty) -> &mut Ty {
    match t {
        Ty::Array(d, _) | Ty::Irisan(d) | Ty::Daftar(d) | Ty::Ref { dalam: d, .. } => inti(d),
        t => t,
    }
}

fn dalamnya(t: &Ty) -> usize {
    match t {
        Ty::Array(d, _) | Ty::Irisan(d) | Ty::Daftar(d) | Ty::Ref { dalam: d, .. } => {
            1 + dalamnya(d)
        }
        _ => 0,
    }
}

/// Lapisan tipe terbanyak yang boleh terkumpul lewat alias.
const LAPIS_ALIAS_MAKS: usize = 64;

/// Tipe yang dirujuk setiap alias. Setiap alias merujuk paling banyak satu
/// alias lain, jadi rantainya diikuti dengan perulangan, bukan rekursi.
fn selesaikan_alias(ruang: &Ruang, modul: &[Modul], diag: &mut Vec<Diagnostik>) -> Vec<Ty> {
    let mut tipe: Vec<Ty> = Vec::new();
    let mut rujuk: Vec<Option<usize>> = Vec::new();
    let mut asal: Vec<(usize, &Alias)> = Vec::new();
    for (m, md) in modul.iter().enumerate() {
        let mut p = Penyelesai::baru(ruang, m, &[], diag);
        for a in &md.prog.alias {
            let mut ty = a.ty.clone();
            let mut tujuan = None;
            if let Ty::Nama(n) = inti(&mut ty) {
                let sebelum = p.diag.len();
                match p.rujuk(Ranah::Tipe, n, a.span) {
                    Some((t, asli)) => match ruang.isi[t].tipe[&asli] {
                        Tipe::Alias(k) => tujuan = Some(k),
                        _ => *n = ruang.dalam(t, &asli),
                    },
                    None if p.diag.len() == sebelum => {
                        let pesan = format!(
                            "`jenis {}` merujuk tipe `{n}` yang belum dideklarasikan",
                            a.nama
                        );
                        p.galat(a.span, pesan, "E0203", None);
                    }
                    None => {}
                }
            }
            tipe.push(ty);
            rujuk.push(tujuan);
            asal.push((m, a));
        }
    }
    let mut selesai = vec![false; tipe.len()];
    let mut dilihat = vec![false; tipe.len()];
    for k in 0..tipe.len() {
        let mut rantai = Vec::new();
        let mut kini = Some(k);
        while let Some(i) = kini.filter(|i| !selesai[*i]) {
            if std::mem::replace(&mut dilihat[i], true) {
                let (m, a) = asal[i];
                let pesan = format!(
                    "`jenis {}` merujuk dirinya sendiri, jadi tidak pernah sampai ke tipe yang sebenarnya",
                    a.nama
                );
                let berkas = &modul[m].berkas;
                diag.push(Diagnostik::galat(berkas, a.span, pesan, "E0204"));
                break;
            }
            rantai.push(i);
            kini = rujuk[i];
        }
        while let Some(i) = rantai.pop() {
            selesai[i] = true;
            let Some(isi) = rujuk[i].map(|j| tipe[j].clone()) else {
                continue;
            };
            *inti(&mut tipe[i]) = isi;
            if dalamnya(&tipe[i]) > LAPIS_ALIAS_MAKS {
                let (m, a) = asal[i];
                let pesan = format!(
                    "`jenis {}` terlalu dalam (batas {LAPIS_ALIAS_MAKS} tingkat)",
                    a.nama
                );
                let berkas = &modul[m].berkas;
                diag.push(Diagnostik::galat(berkas, a.span, pesan, "E0115"));
                tipe[i] = Ty::Bil;
            }
        }
    }
    tipe
}

/// Pengganti nama di satu berkas.
struct Penyelesai<'a> {
    ruang: &'a Ruang,
    m: usize,
    alias: &'a [Ty],
    diag: &'a mut Vec<Diagnostik>,
    /// Hasil pencarian per nama, sehingga setiap nama yang salah dilaporkan
    /// sekali saja per berkas.
    memo: [HashMap<String, Option<Rujukan>>; 2],
}

/// Galat yang masih diberi saran nama terdekat: mencarinya menelusuri semua
/// nama.
const SARAN_MAKS: usize = 64;

impl<'a> Penyelesai<'a> {
    fn baru(
        ruang: &'a Ruang,
        m: usize,
        alias: &'a [Ty],
        diag: &'a mut Vec<Diagnostik>,
    ) -> Penyelesai<'a> {
        Penyelesai {
            ruang,
            m,
            alias,
            diag,
            memo: Default::default(),
        }
    }

    fn galat(&mut self, span: Span, pesan: String, kode: &str, saran: Option<String>) {
        let mut d = Diagnostik::galat(&self.ruang.isi[self.m].berkas, span, pesan, kode);
        d.saran = saran;
        self.diag.push(d);
    }

    /// Deklarasi yang dimaksud `nama` (`luas` atau `modul::luas`). `None`
    /// tanpa galat berarti namanya tidak ada di mana pun: pemeriksa yang
    /// melaporkannya, karena ia tahu apa saja yang boleh ditulis di situ.
    fn rujuk(&mut self, ranah: Ranah, nama: &str, span: Span) -> Option<Rujukan> {
        if let Some(r) = self.memo[ranah as usize].get(nama) {
            return r.clone();
        }
        let r = match nama.split_once("::") {
            Some((modul, n)) => self.rujuk_modul(ranah, modul, n, span),
            None => self.rujuk_langsung(ranah, nama, span),
        };
        self.memo[ranah as usize].insert(nama.to_string(), r.clone());
        r
    }

    fn rujuk_langsung(&mut self, ranah: Ranah, nama: &str, span: Span) -> Option<Rujukan> {
        let ruang = self.ruang;
        match ruang.cari(self.m, ranah, nama) {
            Cari::Ada(t, asli) => return Some((t, asli)),
            Cari::Ganda(a, b) => {
                let (na, nb) = (ruang.nama_berkas(a), ruang.nama_berkas(b));
                let saran = match ruang.lingkup[self.m].modul_balik.get(&a) {
                    Some(q) => format!("sebut modulnya: `{q}::{nama}`"),
                    None => format!(
                        "pilih salah satu: `impor {nama} dari \"{}\"`",
                        ruang.jalur_impor(self.m, a)
                    ),
                };
                let pesan = format!(
                    "{} `{nama}` ada di modul `{na}` dan `{nb}`",
                    ranah.sebutan()
                );
                self.galat(span, pesan, "E0215", Some(saran));
            }
            Cari::Tidak => {
                let pemilik = ruang.pemilik[ranah as usize].get(nama);
                let bawaan = ranah == Ranah::Fungsi && nama_bawaan(nama);
                let pemilik = pemilik.filter(|_| !bawaan)?;
                // Modul yang sudah diimpor dengan nama lain didahulukan.
                let balik = &ruang.lingkup[self.m].modul_balik;
                let bernama = pemilik.iter().find_map(|t| Some((t, balik.get(t)?)));
                let (pesan, saran) = match bernama {
                    Some((&t, q)) => (
                        format!(
                            "{} `{nama}` milik modul `{}`",
                            ranah.sebutan(),
                            ruang.nama_berkas(t)
                        ),
                        format!("tulis `{q}::{nama}`"),
                    ),
                    None => (
                        format!("{} `{nama}` belum diimpor", ranah.sebutan()),
                        ruang.saran_impor(self.m, pemilik[0], nama),
                    ),
                };
                self.galat(span, pesan, "E0219", Some(saran));
            }
        }
        None
    }

    fn rujuk_modul(&mut self, ranah: Ranah, q: &str, n: &str, span: Span) -> Option<Rujukan> {
        let t = self.modul(q, span)?;
        if self.ruang.isi[t].punya(ranah, n) {
            return Some((t, n.to_string()));
        }
        self.tidak_ada(ranah, t, q, n, span);
        None
    }

    /// Modul yang dimaksud `q` di `q::nama`.
    fn modul(&mut self, q: &str, span: Span) -> Option<usize> {
        let ruang = self.ruang;
        match ruang.lingkup[self.m].modul.get(q) {
            Some(Some(t)) => return Some(*t),
            Some(None) => {
                let pesan = format!("ada lebih dari satu modul bernama `{q}`");
                let saran = "beri nama saat mengimpornya: `impor \"…\" sebagai nama`".to_string();
                self.galat(span, pesan, "E0215", Some(saran));
            }
            None => {
                let dimuat = ruang.tanda.get(q);
                let jalur = match dimuat {
                    Some(&t) => ruang.jalur_impor(self.m, t),
                    None => q.to_string(),
                };
                let pesan = format!("modul `{q}` belum diimpor");
                let saran = match ruang.lingkup[self.m]
                    .modul_balik
                    .get(dimuat.unwrap_or(&usize::MAX))
                {
                    Some(nama) => format!("di berkas ini modul itu bernama `{nama}`"),
                    None => format!("tulis `impor \"{jalur}\"` di berkas ini"),
                };
                self.galat(span, pesan, "E0217", Some(saran));
            }
        }
        None
    }

    /// `q::n` tidak ada sebagai `ranah` di modul `t`.
    fn tidak_ada(&mut self, ranah: Ranah, t: usize, q: &str, n: &str, span: Span) {
        let isi = &self.ruang.isi[t];
        let lain = match (isi.tipe.get(n), isi.fungsi.contains(n)) {
            (Some(Tipe::Struk), _) => Some((
                format!("`{q}::{n}` adalah struk"),
                format!("buat nilainya dengan `{q}::{n} {{ … }}`"),
            )),
            (Some(Tipe::Enumerasi), _) => Some((
                format!("`{q}::{n}` adalah enumerasi"),
                format!("sebut variannya: `{q}::{n}::Varian`"),
            )),
            (Some(Tipe::Alias(_)), _) => Some((
                format!("`{q}::{n}` adalah nama tipe"),
                "nama tipe tidak dapat dipakai sebagai nilai".to_string(),
            )),
            (None, true) => Some((
                format!("`{q}::{n}` adalah fungsi"),
                format!("panggil dengan `{q}::{n}(…)`"),
            )),
            (None, false) => None,
        };
        if let Some((pesan, saran)) = lain {
            return self.galat(span, pesan, "E0216", Some(saran));
        }
        let pesan = format!("modul `{q}` tidak punya {} `{n}`", ranah.sebutan());
        let saran = (self.diag.len() < SARAN_MAKS).then(|| {
            let calon = isi.urut[ranah as usize].iter();
            let awalan = format!("{q}::");
            self.ruang.saran_isi(self.m, t, &[ranah], n, calon, &awalan)
        });
        self.galat(span, pesan, "E0216", saran);
    }

    /// Ganti nama fungsi dengan nama dalamnya.
    fn fungsi(&mut self, nama: &mut String, span: Span) {
        if let Some((t, asli)) = self.rujuk(Ranah::Fungsi, nama, span) {
            *nama = self.ruang.dalam(t, &asli);
        }
    }

    fn nama_tipe(&mut self, nama: &str, span: Span) -> Option<Ty> {
        let (t, asli) = self.rujuk(Ranah::Tipe, nama, span)?;
        Some(match self.ruang.isi[t].tipe.get(&asli) {
            Some(Tipe::Alias(k)) => self.alias.get(*k)?.clone(),
            _ => Ty::Nama(self.ruang.dalam(t, &asli)),
        })
    }

    /// Ganti nama struk atau enumerasi, juga yang disebut lewat aliasnya.
    fn tipe_bernama(&mut self, nama: &mut String, span: Span) {
        if let Some(Ty::Nama(n)) = self.nama_tipe(nama, span) {
            *nama = n;
        }
    }

    fn tipe(&mut self, t: &mut Ty, span: Span) {
        if let t @ Ty::Nama(_) = inti(t) {
            if let Ty::Nama(n) = t {
                if let Some(baru) = self.nama_tipe(n, span) {
                    *t = baru;
                }
            }
        }
    }

    /// `nama` adalah enumerasi, atau alias untuk enumerasi.
    fn punya_varian(&self, nama: &str) -> bool {
        let Cari::Ada(t, asli) = self.ruang.cari(self.m, Ranah::Tipe, nama) else {
            return false;
        };
        match self.ruang.isi[t].tipe.get(&asli) {
            Some(Tipe::Alias(k)) => match self.alias.get(*k) {
                Some(Ty::Nama(dalam)) => self.ruang.enumerasi_dalam(dalam),
                _ => false,
            },
            tipe => matches!(tipe, Some(Tipe::Enumerasi)),
        }
    }

    /// `e` di `e::varian`, yang mungkin sebenarnya nama modul.
    fn enumerasi(&mut self, e: &mut String, varian: &str, span: Span) {
        let modul = self.ruang.lingkup[self.m].modul.contains_key(e);
        let ada = |s: &Self| !matches!(s.ruang.cari(s.m, Ranah::Tipe, e), Cari::Tidak);
        if e.contains("::") || (ada(self) && !(modul && !self.punya_varian(e))) {
            return self.tipe_bernama(e, span);
        }
        if modul {
            if let Some(t) = self.modul(e, span) {
                self.tidak_ada(Ranah::Fungsi, t, e, varian, span);
            }
            return;
        }
        let dideklarasikan = self.ruang.pemilik[Ranah::Tipe as usize].contains_key(e);
        if !dideklarasikan && self.ruang.tanda.contains_key(e) {
            self.modul(e, span);
            return;
        }
        self.tipe_bernama(e, span);
    }

    fn program(&mut self, p: &mut Prog) {
        let (ruang, m) = (self.ruang, self.m);
        for s in &mut p.struk {
            s.nama = ruang.dalam(m, &s.nama);
            for f in &mut s.medan {
                self.tipe(&mut f.ty, f.span);
            }
        }
        for e in &mut p.enumerasi {
            e.nama = ruang.dalam(m, &e.nama);
            for v in &mut e.varian {
                for t in &mut v.muatan {
                    self.tipe(t, v.span);
                }
            }
        }
        for f in &mut p.fungsi {
            f.nama = ruang.dalam(m, &f.nama);
            f.modul = m as u32;
            for p in &mut f.params {
                self.tipe(&mut p.ty, p.span);
            }
            self.tipe(&mut f.hasil, f.span);
            for e in f.perlu.iter_mut().chain(&mut f.jamin) {
                self.ekspresi(e);
            }
            self.blok(&mut f.badan);
        }
    }

    // Tanpa `_`: simpul baru yang lupa ditelusuri menjadi galat kompilasi.
    fn blok(&mut self, b: &mut Block) {
        for s in &mut b.stmts {
            self.pernyataan(s);
        }
        if let Some(n) = &mut b.nilai {
            self.ekspresi(n);
        }
    }

    fn pernyataan(&mut self, s: &mut Stmt) {
        match s {
            Stmt::Ikat {
                ty, nilai, span, ..
            } => {
                if let Some(t) = ty {
                    self.tipe(t, *span);
                }
                self.ekspresi(nilai);
            }
            Stmt::Tugas { target, nilai, .. } => {
                self.ekspresi(target);
                self.ekspresi(nilai);
            }
            Stmt::Jika {
                kond, maka, lain, ..
            } => {
                self.ekspresi(kond);
                self.blok(maka);
                if let Some(l) = lain {
                    self.blok(l);
                }
            }
            Stmt::Selama {
                kond,
                invarian,
                badan,
                ..
            } => {
                self.ekspresi(kond);
                for i in invarian {
                    self.ekspresi(i);
                }
                self.blok(badan);
            }
            Stmt::UntukRentang {
                dari,
                sampai,
                badan,
                ..
            } => {
                self.ekspresi(dari);
                self.ekspresi(sampai);
                self.blok(badan);
            }
            Stmt::UntukIsi { wadah, badan, .. } => {
                self.ekspresi(wadah);
                self.blok(badan);
            }
            Stmt::Tegas { kond, pesan, .. } => {
                self.ekspresi(kond);
                if let Some(p) = pesan {
                    self.ekspresi(p);
                }
            }
            Stmt::Cocok {
                nilai,
                kasus,
                lainnya,
                ..
            } => self.cocok(nilai, kasus, lainnya),
            Stmt::Kembali(Some(e), _) | Stmt::Ekspresi(e) => self.ekspresi(e),
            Stmt::Blok(b) | Stmt::Takaman(b) => self.blok(b),
            Stmt::Kembali(None, _) | Stmt::Henti(_) | Stmt::Lanjut(_) => {}
        }
    }

    fn cocok(&mut self, nilai: &mut Expr, kasus: &mut [Kasus], lainnya: &mut Option<Block>) {
        self.ekspresi(nilai);
        for k in kasus {
            self.pola(&mut k.pola);
            self.blok(&mut k.badan);
        }
        if let Some(b) = lainnya {
            self.blok(b);
        }
    }

    fn pola(&mut self, p: &mut Pola) {
        match &mut p.jenis {
            JenisPola::Varian {
                enumerasi,
                nama,
                isi,
            } => {
                if let Some(e) = enumerasi {
                    self.enumerasi(e, nama, p.span);
                }
                for p in isi {
                    self.pola(p);
                }
            }
            JenisPola::Abai
            | JenisPola::Nama(_)
            | JenisPola::Bulat(_)
            | JenisPola::Huruf(_)
            | JenisPola::Log(_)
            | JenisPola::Teks(_) => {}
        }
    }

    fn ekspresi(&mut self, e: &mut Expr) {
        let span = e.span;
        match &mut e.kind {
            ExprKind::Panggil { nama, args } => {
                for a in args.iter_mut() {
                    self.ekspresi(a);
                }
                // `m::A(x)` diurai sebagai panggilan karena `m` nama modul,
                // tetapi enumerasi bernama sama didahulukan.
                let tipe = nama.split_once("::").filter(|(q, _)| self.punya_varian(q));
                if let Some((q, varian)) = tipe {
                    let (mut enumerasi, varian) = (q.to_string(), varian.to_string());
                    let muatan = std::mem::take(args);
                    self.tipe_bernama(&mut enumerasi, span);
                    e.kind = ExprKind::Varian {
                        enumerasi,
                        varian,
                        muatan,
                    };
                } else if !nama.starts_with("__metode__") {
                    self.fungsi(nama, span);
                }
            }
            ExprKind::StrukLit { nama, medan } => {
                self.tipe_bernama(nama, span);
                for (_, v) in medan {
                    self.ekspresi(v);
                }
            }
            ExprKind::Varian {
                enumerasi,
                varian,
                muatan,
            } => {
                self.enumerasi(enumerasi, varian, span);
                for m in muatan {
                    self.ekspresi(m);
                }
            }
            ExprKind::Sebagai { nilai, ty } => {
                self.ekspresi(nilai);
                self.tipe(ty, span);
            }
            ExprKind::Biner(_, a, b)
            | ExprKind::Indeks {
                dasar: a,
                indeks: b,
            } => {
                self.ekspresi(a);
                self.ekspresi(b);
            }
            ExprKind::Uner(_, a)
            | ExprKind::Ulang { nilai: a, .. }
            | ExprKind::Medan { dasar: a, .. }
            | ExprKind::Alamat { dasar: a, .. } => self.ekspresi(a),
            ExprKind::Potong {
                dasar,
                dari,
                sampai,
                ..
            } => {
                self.ekspresi(dasar);
                for x in dari.iter_mut().chain(sampai) {
                    self.ekspresi(x);
                }
            }
            ExprKind::ArrayLit(isi) => {
                for x in isi {
                    self.ekspresi(x);
                }
            }
            ExprKind::Jika(p) => {
                self.ekspresi(&mut p.kond);
                self.blok(&mut p.maka);
                self.blok(&mut p.lain);
            }
            ExprKind::Cocok(p) => self.cocok(&mut p.nilai, &mut p.kasus, &mut p.lainnya),
            ExprKind::Var(_)
            | ExprKind::Bil(_)
            | ExprKind::Huruf(_)
            | ExprKind::Pecah(_)
            | ExprKind::Teks(_)
            | ExprKind::Log(_) => {}
        }
    }
}
