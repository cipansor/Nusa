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
    /// Bagian `fungsi` yang berupa lemma.
    lemma: HashSet<String>,
    tipe: HashMap<String, Tipe>,
    /// Parameter struk dan enumerasi yang generik.
    generik: HashMap<String, Vec<String>>,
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

    fn sebutan(&self, ranah: Ranah, nama: &str) -> &'static str {
        match ranah {
            Ranah::Fungsi if self.lemma.contains(nama) => "lemma",
            _ => ranah.sebutan(),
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

/// Nama dalam (`modul::nama`, `Kotak<bil>`) yang aman sebagai bagian nama di
/// IR dan SMT: `::` menjadi `..`, dan huruf lain yang bukan bagian nama biasa
/// menjadi titik dan kode heksanya. Titik tidak ada di nama biasa, jadi dua
/// nama berbeda tidak pernah menjadi sama.
pub fn nama_aman(nama: &str) -> String {
    let nama = nama.replace("::", "..");
    let biasa = |c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | '.');
    if nama.chars().all(biasa) {
        return nama;
    }
    let mut hasil = String::with_capacity(nama.len() + 16);
    for c in nama.chars() {
        match biasa(c) {
            true => hasil.push(c),
            false => hasil.push_str(&format!(".{:02x}", c as u32)),
        }
    }
    hasil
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
        let nama = nama.split('<').next().unwrap_or(nama);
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
                if f.lemma {
                    isi.lemma.insert(f.nama.clone());
                }
            }
            let p = &md.prog;
            let generik = p.struk.iter().map(|s| (&s.nama, &s.generik));
            let generik = generik.chain(p.enumerasi.iter().map(|e| (&e.nama, &e.generik)));
            for (nama, param) in generik.filter(|(_, p)| !p.is_empty()) {
                let param = param.iter().map(|p| p.nama.clone()).collect();
                isi.generik.entry(nama.clone()).or_insert(param);
            }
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
            let bawaan = match r {
                Ranah::Fungsi => nama_bawaan(lokal),
                Ranah::Tipe => tipe_bawaan(lokal).is_some(),
            };
            if bawaan {
                let jenis = r.sebutan();
                return bentrok(format!("`{lokal}` adalah {jenis} bawaan"), "E0209");
            }
            if self.isi[m].punya(r, lokal) && (m, lokal) != (t, &n.nama) {
                let jenis = self.isi[m].sebutan(r, lokal);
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
    let mut gudang = Gudang::default();
    if !ada_galat(&diag) {
        alias = selesaikan_alias(&ruang, &modul, &mut gudang, &mut diag);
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
            let mut p = Penyelesai::baru(&ruang, m, &alias, &mut gudang, &mut diag);
            let mut isi = std::mem::take(&mut modul[m].prog);
            p.program(&mut isi);
            prog.fungsi.append(&mut isi.fungsi);
            prog.struk.append(&mut isi.struk);
            prog.enumerasi.append(&mut isi.enumerasi);
        }
        prog.terapan = gudang.urut;
    }
    Satuan {
        prog,
        ruang: Arc::new(ruang),
        diag,
    }
}

fn dalamnya(t: &Ty) -> usize {
    match t {
        Ty::Array(d, _)
        | Ty::Irisan(d)
        | Ty::Daftar(d)
        | Ty::Himpunan(d)
        | Ty::Ref { dalam: d, .. } => 1 + dalamnya(d),
        Ty::Peta(k, v) => 1 + dalamnya(k).max(dalamnya(v)),
        Ty::Fungsi(t) => {
            let params = t.params.iter().map(dalamnya).max();
            1 + params.unwrap_or(0).max(dalamnya(&t.hasil))
        }
        _ => 0,
    }
}

/// Parameter tipe wadah bawaan bernama `nama`.
fn isian_wadah(nama: &str) -> Option<&'static str> {
    match nama {
        "Daftar" | "Himpunan" => Some("T"),
        "Peta" => Some("K, V"),
        _ => None,
    }
}

/// `&F` dengan `F` sebuah alias untuk tipe fungsi berarti `&fungsi(…)`, sama
/// seperti bila isinya ditulis langsung.
fn rujuk_alias(t: &mut Ty) {
    if let Ty::Ref { ubah, dalam } = t {
        if let Ty::Fungsi(f) = &mut **dalam {
            if f.pegang == Pegang::Milik {
                f.pegang = if *ubah { Pegang::Ubah } else { Pegang::Baca };
                *t = std::mem::replace(dalam, Ty::Kosong);
            }
        }
    }
}

/// Tipe fungsi boleh menyebut tipe yang sama berkali-kali, jadi lewat alias
/// panjangnya dapat berlipat ganda di setiap tingkat.
fn terlalu_panjang(t: &Ty) -> bool {
    matches!(t, Ty::Fungsi(_)) && t.sebutan().len() > NAMA_TERAP_MAKS
}

/// Lapisan tipe terbanyak yang boleh terkumpul lewat alias.
const LAPIS_ALIAS_MAKS: usize = 64;

/// Tipe generik yang isinya sudah pasti, masing-masing sekali.
#[derive(Default)]
struct Gudang {
    urut: Vec<Terapan>,
    ada: HashSet<String>,
}

impl Gudang {
    /// `dasar<isi>` sebagai tipe biasa. `None` bila namanya terlalu panjang.
    fn catat(&mut self, dasar: &str, isi: Vec<Ty>) -> Option<Ty> {
        let nama = Ty::nama_terap(dasar, &isi);
        if nama.len() > NAMA_TERAP_MAKS {
            return None;
        }
        if self.ada.insert(nama.clone()) {
            self.urut.push(Terapan {
                nama: nama.clone(),
                dasar: dasar.to_string(),
                isi,
            });
        }
        Some(Ty::Nama(nama))
    }

    /// Ganti alias bernomor di `t` dengan tipe yang dirujuknya.
    fn isi_alias(&mut self, t: &mut Ty, tipe: &[Ty]) -> bool {
        match t {
            Ty::Array(d, _) | Ty::Irisan(d) | Ty::Daftar(d) | Ty::Himpunan(d) => {
                self.isi_alias(d, tipe)
            }
            Ty::Peta(k, v) => {
                let muat = self.isi_alias(k, tipe);
                self.isi_alias(v, tipe) && muat
            }
            Ty::Ref { dalam: d, .. } => {
                let alias = matches!(**d, Ty::Param(_));
                let muat = self.isi_alias(d, tipe);
                if alias {
                    rujuk_alias(t);
                }
                muat
            }
            Ty::Fungsi(f) => {
                let mut muat = f.params.iter_mut().all(|t| self.isi_alias(t, tipe));
                muat &= self.isi_alias(&mut f.hasil, tipe);
                if muat && terlalu_panjang(t) {
                    *t = Ty::Galat;
                    return false;
                }
                muat
            }
            Ty::Param(k) => {
                *t = k.parse().map_or(Ty::Bil, |k: usize| tipe[k].clone());
                true
            }
            Ty::Terap(dasar, isi) => {
                let muat = isi.iter_mut().all(|t| self.isi_alias(t, tipe));
                // Alias di dalamnya sudah salah: cukup dilaporkan di sana.
                let salah = isi.iter().any(|t| t.ada(&|t| *t == Ty::Galat));
                let hasil = match muat && !salah {
                    true => self.catat(dasar, std::mem::take(isi)),
                    false => None,
                };
                let muat = hasil.is_some() || salah;
                *t = hasil.unwrap_or(Ty::Galat);
                muat
            }
            _ => true,
        }
    }
}

fn pesan_panjang(nama: &str) -> String {
    format!("{nama} terlalu panjang (batas {NAMA_TERAP_MAKS} huruf beserta isinya)")
}

/// Tipe yang dirujuk setiap alias. Rantai alias dapat sangat panjang, jadi
/// ditelusuri dengan perulangan, bukan rekursi.
fn selesaikan_alias(
    ruang: &Ruang,
    modul: &[Modul],
    gudang: &mut Gudang,
    diag: &mut Vec<Diagnostik>,
) -> Vec<Ty> {
    let mut tipe: Vec<Ty> = Vec::new();
    let mut rujuk: Vec<Vec<usize>> = Vec::new();
    let mut asal: Vec<(usize, &Alias)> = Vec::new();
    for (m, md) in modul.iter().enumerate() {
        let mut p = Penyelesai::baru(ruang, m, &[], gudang, diag);
        for a in &md.prog.alias {
            let mut ty = a.ty.clone();
            p.alias_ini = Some((&a.nama, Vec::new()));
            p.tipe(&mut ty, a.span);
            tipe.push(ty);
            rujuk.push(p.alias_ini.take().map_or(Vec::new(), |a| a.1));
            asal.push((m, a));
        }
    }
    let mut galat = |i: usize, pesan: String, kode: &str| {
        let (m, a): (usize, &Alias) = asal[i];
        diag.push(Diagnostik::galat(&modul[m].berkas, a.span, pesan, kode));
    };
    let mut selesai = vec![false; tipe.len()];
    let mut dilihat = vec![false; tipe.len()];
    for k in 0..tipe.len() {
        if selesai[k] {
            continue;
        }
        dilihat[k] = true;
        let mut jalur = vec![(k, 0)];
        while let Some((i, n)) = jalur.last_mut() {
            let i = *i;
            if let Some(&j) = rujuk[i].get(*n) {
                *n += 1;
                if selesai[j] {
                    continue;
                }
                if std::mem::replace(&mut dilihat[j], true) {
                    let pesan = format!(
                        "`jenis {}` merujuk dirinya sendiri, jadi tidak pernah sampai ke tipe yang sebenarnya",
                        asal[j].1.nama
                    );
                    galat(j, pesan, "E0204");
                    tipe[j] = Ty::Galat;
                    continue;
                }
                jalur.push((j, 0));
                continue;
            }
            jalur.pop();
            selesai[i] = true;
            let mut t = std::mem::replace(&mut tipe[i], Ty::Bil);
            let nama = &asal[i].1.nama;
            if !gudang.isi_alias(&mut t, &tipe) {
                galat(i, pesan_panjang(&format!("`jenis {nama}`")), "E0408");
            } else if dalamnya(&t) > LAPIS_ALIAS_MAKS {
                let pesan =
                    format!("`jenis {nama}` terlalu dalam (batas {LAPIS_ALIAS_MAKS} tingkat)");
                galat(i, pesan, "E0115");
                t = Ty::Galat;
            }
            tipe[i] = t;
        }
    }
    tipe
}

/// Pengganti nama di satu berkas.
struct Penyelesai<'a> {
    ruang: &'a Ruang,
    m: usize,
    alias: &'a [Ty],
    /// Alias yang sedang diselesaikan dan nomor alias yang dirujuknya. Di
    /// dalamnya alias lain menjadi [`Ty::Param`] berisi nomor itu.
    alias_ini: Option<(&'a str, Vec<usize>)>,
    /// Parameter tipe deklarasi yang sedang ditelusuri.
    param: Vec<String>,
    gudang: &'a mut Gudang,
    diag: &'a mut Vec<Diagnostik>,
    /// Hasil pencarian per nama, sehingga setiap nama yang salah dilaporkan
    /// sekali saja per berkas.
    memo: [HashMap<String, Option<Rujukan>>; 2],
    /// Nama yang bukan fungsi, dari [`Penyelesai::fungsi_dikenal`].
    bukan_fungsi: HashSet<String>,
    /// Banyaknya variabel yang terlihat per nama, dan urutan deklarasinya.
    lokal: HashMap<String, u32>,
    urut_lokal: Vec<String>,
}

/// Galat yang masih diberi saran nama terdekat: mencarinya menelusuri semua
/// nama.
const SARAN_MAKS: usize = 64;

impl<'a> Penyelesai<'a> {
    fn baru(
        ruang: &'a Ruang,
        m: usize,
        alias: &'a [Ty],
        gudang: &'a mut Gudang,
        diag: &'a mut Vec<Diagnostik>,
    ) -> Penyelesai<'a> {
        Penyelesai {
            ruang,
            m,
            alias,
            alias_ini: None,
            param: Vec::new(),
            gudang,
            diag,
            memo: Default::default(),
            bukan_fungsi: HashSet::new(),
            lokal: HashMap::new(),
            urut_lokal: Vec::new(),
        }
    }

    /// Variabel `nama` terlihat sampai [`Self::tutup`].
    fn kenalkan(&mut self, nama: &str) {
        *self.lokal.entry(nama.to_string()).or_default() += 1;
        self.urut_lokal.push(nama.to_string());
    }

    /// Akhiri semua variabel yang diperkenalkan sejak banyaknya `awal`.
    fn tutup(&mut self, awal: usize) {
        for nama in self.urut_lokal.drain(awal..) {
            if let Some(n) = self.lokal.get_mut(&nama) {
                *n -= 1;
            }
        }
    }

    fn ada_lokal(&self, nama: &str) -> bool {
        self.lokal.get(nama).is_some_and(|n| *n > 0)
    }

    /// `nama` terlihat sebagai fungsi di berkas ini. Tidak melaporkan apa pun.
    fn fungsi_dikenal(&mut self, nama: &str) -> bool {
        if let Some(r) = self.memo[Ranah::Fungsi as usize].get(nama) {
            return r.is_some();
        }
        if self.bukan_fungsi.contains(nama) {
            return false;
        }
        let dikenal = !matches!(self.ruang.cari(self.m, Ranah::Fungsi, nama), Cari::Tidak);
        if !dikenal {
            self.bukan_fungsi.insert(nama.to_string());
        }
        dikenal
    }

    /// `m::f` tanpa kurung: fungsi milik sebuah modul sebagai nilai.
    fn fungsi_modul(&self, modul: &str, nama: &str) -> Option<String> {
        let t = (*self.ruang.lingkup[self.m].modul.get(modul)?)?;
        let ada = self.ruang.isi[t].punya(Ranah::Fungsi, nama) && !self.punya_varian(modul);
        ada.then(|| self.ruang.dalam(t, nama))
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
                    ruang.isi[a].sebutan(ranah, nama)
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
                let jenis = |t: usize| ruang.isi[t].sebutan(ranah, nama);
                let (pesan, saran) = match bernama {
                    Some((&t, q)) => (
                        format!(
                            "{} `{nama}` milik modul `{}`",
                            jenis(t),
                            ruang.nama_berkas(t)
                        ),
                        format!("tulis `{q}::{nama}`"),
                    ),
                    None => (
                        format!("{} `{nama}` belum diimpor", jenis(pemilik[0])),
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

    // Tanpa `_`: tipe baru yang lupa ditelusuri menjadi galat kompilasi.
    fn tipe(&mut self, t: &mut Ty, span: Span) {
        match t {
            Ty::Array(d, _) | Ty::Irisan(d) | Ty::Daftar(d) | Ty::Himpunan(d) => self.tipe(d, span),
            Ty::Peta(k, v) => {
                self.tipe(k, span);
                self.tipe(v, span);
            }
            Ty::Ref { dalam: d, .. } => {
                let alias = matches!(**d, Ty::Nama(_));
                self.tipe(d, span);
                if alias {
                    rujuk_alias(t);
                }
            }
            Ty::Fungsi(f) => {
                f.params.iter_mut().for_each(|t| self.tipe(t, span));
                self.tipe(&mut f.hasil, span);
                if terlalu_panjang(t) {
                    self.galat(span, pesan_panjang("tipe `fungsi(…)`"), "E0408", None);
                    *t = Ty::Galat;
                }
            }
            Ty::Nama(n) => {
                let n = std::mem::take(n);
                *t = self.tipe_isian(n, Vec::new(), span);
            }
            Ty::Terap(n, isi) => {
                let (n, mut isi) = (std::mem::take(n), std::mem::take(isi));
                isi.iter_mut().for_each(|t| self.tipe(t, span));
                *t = self.tipe_isian(n, isi, span);
            }
            Ty::Bil
            | Ty::Bil32
            | Ty::Bil8
            | Ty::Nat
            | Ty::Nat8
            | Ty::Pecah
            | Ty::Log
            | Ty::Huruf
            | Ty::Teks
            | Ty::Kosong
            | Ty::Param(_)
            | Ty::Galat => {}
        }
    }

    /// `Peta<K, V>`, `Himpunan<T>`, atau `Daftar` tanpa isinya. `param`: nama
    /// parameternya untuk pesan galat.
    fn wadah(&mut self, nama: &str, param: &str, isi: Vec<Ty>, span: Span) -> Ty {
        let (butuh, dapat) = (param.split(", ").count(), isi.len());
        let mut isi = isi.into_iter().map(Box::new);
        match (nama, isi.next(), isi.next()) {
            ("Peta", Some(k), Some(v)) if dapat == butuh => Ty::Peta(k, v),
            ("Himpunan", Some(k), None) => Ty::Himpunan(k),
            _ => self.salah_isian(nama, param, butuh, dapat, span),
        }
    }

    /// Tipe `nama<param>` ditulis dengan `dapat` isi, bukan `butuh`.
    fn salah_isian(
        &mut self,
        nama: &str,
        param: &str,
        butuh: usize,
        dapat: usize,
        span: Span,
    ) -> Ty {
        let contoh = format!("`{nama}<{param}>`");
        let (pesan, saran) = if butuh == 0 {
            let pesan = format!("tipe `{nama}` tidak punya parameter tipe");
            (pesan, format!("tulis `{nama}` saja"))
        } else if dapat == 0 {
            let pesan = format!("tipe `{nama}` generik, jadi isinya harus disebut");
            (pesan, format!("tulis {contoh} dengan tipe yang sebenarnya"))
        } else {
            let pesan = format!("tipe `{nama}` memerlukan {butuh} isi, tetapi diberi {dapat}");
            (pesan, format!("bentuknya {contoh}"))
        };
        self.galat(span, pesan, "E0407", Some(saran));
        Ty::Galat
    }

    /// Tipe bernama `nama` dengan `isi` parameternya (kosong bila tidak
    /// ditulis).
    fn tipe_isian(&mut self, nama: String, isi: Vec<Ty>, span: Span) -> Ty {
        if self.param.contains(&nama) {
            if !isi.is_empty() {
                let pesan = format!("parameter tipe `{nama}` tidak dapat diberi isi");
                self.galat(span, pesan, "E0407", None);
            }
            return Ty::Param(nama);
        }
        if let Some(param) = isian_wadah(&nama) {
            // Tipe buatan sendiri yang bernama sama didahulukan.
            if matches!(self.ruang.cari(self.m, Ranah::Tipe, &nama), Cari::Tidak) {
                return self.wadah(&nama, param, isi, span);
            }
        }
        let sebelum = self.diag.len();
        let Some((t, asli)) = self.rujuk(Ranah::Tipe, &nama, span) else {
            if let (Some((alias, _)), true) = (&self.alias_ini, self.diag.len() == sebelum) {
                let pesan =
                    format!("`jenis {alias}` merujuk tipe `{nama}` yang belum dideklarasikan");
                self.galat(span, pesan, "E0203", None);
            }
            // Pemeriksa yang melaporkannya.
            return Ty::Nama(nama);
        };
        let ruang = self.ruang;
        let param = ruang.isi[t].generik.get(&asli).map_or(&[][..], |p| p);
        if param.len() != isi.len() {
            return self.salah_isian(&nama, &param.join(", "), param.len(), isi.len(), span);
        }
        if let Some(Tipe::Alias(k)) = ruang.isi[t].tipe.get(&asli) {
            if let Some((_, rujuk)) = &mut self.alias_ini {
                rujuk.push(*k);
                return Ty::Param(k.to_string());
            }
            return self.alias.get(*k).cloned().unwrap_or(Ty::Galat);
        }
        let dalam = ruang.dalam(t, &asli);
        if isi.is_empty() {
            return Ty::Nama(dalam);
        }
        if isi.iter().any(|t| t.ada(&|t| matches!(t, Ty::Param(_)))) {
            return Ty::Terap(dalam, isi);
        }
        if isi.contains(&Ty::Galat) {
            return Ty::Galat;
        }
        self.gudang.catat(&dalam, isi).unwrap_or_else(|| {
            self.galat(
                span,
                pesan_panjang(&format!("tipe `{nama}<…>`")),
                "E0408",
                None,
            );
            Ty::Galat
        })
    }

    /// Masuki deklarasi dengan parameter tipe `param`.
    fn dengan_param(&mut self, param: &[ParamTipe]) {
        self.param.clear();
        self.param.extend(param.iter().map(|p| p.nama.clone()));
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
            self.dengan_param(&s.generik);
            for f in &mut s.medan {
                self.tipe(&mut f.ty, f.span);
            }
        }
        for e in &mut p.enumerasi {
            e.nama = ruang.dalam(m, &e.nama);
            self.dengan_param(&e.generik);
            for v in &mut e.varian {
                for t in &mut v.muatan {
                    self.tipe(t, v.span);
                }
            }
        }
        for f in &mut p.fungsi {
            f.nama = ruang.dalam(m, &f.nama);
            f.modul = m as u32;
            self.dengan_param(&f.generik);
            for p in &mut f.params {
                self.tipe(&mut p.ty, p.span);
            }
            self.tipe(&mut f.hasil, f.span);
            f.params.iter().for_each(|p| self.kenalkan(&p.nama));
            for e in f.perlu.iter_mut().chain(&mut f.susut) {
                self.ekspresi(e);
            }
            let awal = self.urut_lokal.len();
            self.kenalkan("hasil");
            for e in &mut f.jamin {
                self.ekspresi(e);
            }
            self.tutup(awal);
            self.blok(&mut f.badan);
            self.tutup(0);
        }
    }

    // Tanpa `_`: simpul baru yang lupa ditelusuri menjadi galat kompilasi.
    fn blok(&mut self, b: &mut Block) {
        let awal = self.urut_lokal.len();
        for s in &mut b.stmts {
            self.pernyataan(s);
        }
        if let Some(n) = &mut b.nilai {
            self.ekspresi(n);
        }
        self.tutup(awal);
    }

    /// Badan loop, dan invarian yang boleh menyebut variabelnya.
    fn badan_loop(&mut self, nama: &str, invarian: &mut [Expr], badan: &mut Block) {
        let awal = self.urut_lokal.len();
        self.kenalkan(nama);
        for i in invarian {
            self.ekspresi(i);
        }
        self.blok(badan);
        self.tutup(awal);
    }

    fn pernyataan(&mut self, s: &mut Stmt) {
        match s {
            Stmt::Ikat {
                nama,
                ty,
                nilai,
                span,
                ..
            } => {
                if let Some(t) = ty {
                    self.tipe(t, *span);
                }
                self.ekspresi(nilai);
                self.kenalkan(nama);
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
                nama,
                dari,
                sampai,
                invarian,
                badan,
                ..
            } => {
                self.ekspresi(dari);
                self.ekspresi(sampai);
                self.badan_loop(nama, invarian, badan);
            }
            Stmt::UntukIsi {
                nama,
                kedua,
                wadah,
                invarian,
                badan,
                ..
            } => {
                self.ekspresi(wadah);
                for i in invarian {
                    self.ekspresi(i);
                }
                let awal = self.urut_lokal.len();
                if let Some(n) = kedua {
                    self.kenalkan(n);
                }
                self.badan_loop(nama, &mut [], badan);
                self.tutup(awal);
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
            let awal = self.urut_lokal.len();
            self.pola(&mut k.pola);
            self.blok(&mut k.badan);
            self.tutup(awal);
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
            // Mungkin nama varian; pemeriksa yang membedakannya.
            JenisPola::Nama(n) => self.kenalkan(n),
            JenisPola::Abai
            | JenisPola::Bulat(_)
            | JenisPola::Huruf(_)
            | JenisPola::Log(_)
            | JenisPola::Teks(_) => {}
        }
    }

    fn ekspresi(&mut self, e: &mut Expr) {
        let span = e.span;
        match &mut e.kind {
            ExprKind::Panggil { nama, lokal, args } => {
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
                    if self.ada_lokal(nama) {
                        *lokal = Some(nama.as_str().into());
                    }
                    let wadah = match nama.as_str() {
                        "peta" => Some(PETA_BARU),
                        "himpunan" => Some(HIMPUNAN_BARU),
                        _ => None,
                    };
                    let lunak = match nama.as_str() {
                        "lama" => Some(LAMA),
                        _ => wadah.filter(|_| args.is_empty()),
                    };
                    match lunak {
                        // Fungsi buatan sendiri yang bernama sama didahulukan.
                        Some(baru) if !self.fungsi_dikenal(nama) => *nama = baru.into(),
                        _ if lokal.is_none() || self.fungsi_dikenal(nama) => {
                            self.fungsi(nama, span)
                        }
                        _ => {}
                    }
                }
            }
            ExprKind::PanggilNilai { fungsi, args } => {
                self.ekspresi(fungsi);
                for a in args {
                    self.ekspresi(a);
                }
            }
            ExprKind::Closure(c) => {
                let awal = self.urut_lokal.len();
                for p in &mut c.params {
                    if let Some(t) = &mut p.ty {
                        self.tipe(t, p.span);
                    }
                }
                if let Some(t) = &mut c.hasil {
                    self.tipe(t, span);
                }
                c.params.iter().for_each(|p| self.kenalkan(&p.nama));
                self.blok(&mut c.badan);
                self.tutup(awal);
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
                if muatan.is_empty() {
                    if let Some(f) = self.fungsi_modul(enumerasi, varian) {
                        e.kind = ExprKind::Var(f);
                        return;
                    }
                }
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
            // Nama fungsi yang tidak dipanggil adalah nilai fungsinya.
            ExprKind::Var(nama) => {
                if !self.ada_lokal(nama) && self.fungsi_dikenal(nama) {
                    self.fungsi(nama, span);
                }
            }
            ExprKind::Bil(_)
            | ExprKind::Huruf(_)
            | ExprKind::Pecah(_)
            | ExprKind::Teks(_)
            | ExprKind::Log(_) => {}
        }
    }
}
