//! Model struk, enumerasi bermuatan, dan larik berisi keduanya.
//!
//! Tipe bernama menjadi sort SMT kosong, dan isinya dibaca lewat fungsi tak
//! tertafsir: medan `T3.Titik.x(t)`, varian `T4.Opsi!varian(o)`, muatan
//! `T4.Opsi.Ada.0(o)`. Seperti definisi fungsi, faktanya ditulis sebagai
//! contoh konkret untuk suku yang benar-benar dibaca, dibuat, atau
//! dibandingkan. Biayanya mengikuti pemakaian, bukan ukuran tipenya: struk
//! seribu medan yang hanya dibaca satu medannya menghasilkan satu fakta.
//!
//! Setiap fakta benar untuk nilai Nusa yang sebenarnya: pohon berhingga dengan
//! bilangan bulat tanpa batas. Bahwa bilangan di dalamnya muat di tipenya
//! dinyatakan terpisah oleh `T!sah`, sebab nilai di kontrak dihitung tanpa
//! batas, dan nilai di jalur yang tidak pernah ditempuh boleh apa saja.
//!
//! Struk di variabel disimpan terurai ([`Isi`]): penugasan satu medan tidak
//! menulis ulang medan lain, dan rentang tiap medan tetap diketahui. Begitu
//! juga varian yang muatannya diubah lewat `cocok &ubah`. Suku utuhnya baru
//! dibuat bila diperlukan ([`Vc::utuh`]).

use super::*;
use crate::graf;
use std::cell::OnceCell;
use std::rc::Rc;

/// Komponen yang boleh ditulis untuk membuat dan membandingkan nilai utuh, di
/// luar bagian yang sebanding dengan ukuran fungsi yang dibuktikan.
const ANGGARAN_BENTUK: usize = 1 << 14;
const ANGGARAN_PER_SIMPUL: usize = 16;
/// Komponen yang diuraikan untuk satu perbandingan.
const JATAH_SAMA: usize = 256;
/// Lapis tipe rekursif yang diuraikan untuk satu perbandingan.
const LAPIS_REKURSIF: u32 = 3;
/// Struk di dalam struk yang masih ditulis sebagai satu suku.
const LAPIS_MAKS: u32 = 128;
/// Awal suku yang belum ditulis. Tidak pernah dideklarasikan, jadi pemakaian
/// yang terlewat menjadi galat Z3, bukan bukti yang salah.
const TERURAI: char = '!';
/// Akhir nama simbol yang berisi nomor varian sebuah nilai.
const VARIAN: &str = ".varian";

/// Sifat setiap tipe bernama, dihitung sekali untuk seluruh program.
pub(super) struct Bentuk {
    nomor: HashMap<String, usize>,
    /// `==` atas nilainya sama dengan kesamaan suku modelnya.
    identik: Vec<bool>,
    /// Isinya tidak dapat berubah tanpa diketahui verifier.
    terlacak: Vec<bool>,
    /// Memuat dirinya sendiri, atau tipe yang memuat dirinya sendiri.
    rekursif: Vec<bool>,
}

/// Isi struk yang diketahui medan demi medan, atau isi sebuah varian yang
/// diketahui muatan demi muatan.
pub(super) struct Isi {
    varian: Option<usize>,
    /// Asal medan yang tidak ada di `medan`; `None` untuk literal.
    dasar: Option<Rc<Nl>>,
    /// Menurut nama medannya, atau nomor muatannya. Setiap nilainya atomik.
    medan: Peta<Nl>,
    utuh: OnceCell<String>,
}

impl Isi {
    fn baru(varian: Option<usize>, dasar: Option<Rc<Nl>>, medan: Peta<Nl>) -> Self {
        Isi {
            varian,
            dasar,
            medan,
            utuh: OnceCell::new(),
        }
    }

    fn dari(n: &Nl) -> Self {
        match &n.isi {
            Some(i) => Isi::baru(i.varian, i.dasar.clone(), i.medan.clone()),
            None => Isi::baru(None, Some(Rc::new(n.clone())), Peta::new()),
        }
    }
}

/// Nilai yang dibuat dari komponennya.
pub(super) struct Rakitan {
    varian: Option<usize>,
    /// `None`: sama dengan komponen `dasar`.
    isi: Vec<Option<Nl>>,
    dasar: Option<Rc<Nl>>,
}

/// Keadaan model selama satu fungsi dibuktikan.
pub(super) struct Model {
    /// Komponen yang sudah dibaca, menurut sukunya.
    komponen: HashMap<String, Nl>,
    rakitan: HashMap<String, Rakitan>,
    /// Simbol komponen tiap nilai, untuk contoh penyangkal.
    pub(super) anak: HashMap<String, Vec<String>>,
    /// Simbol yang nilainya nomor varian enumerasi ini.
    pub(super) bervarian: HashMap<String, String>,
    /// Nama nilai yang seluruh isinya literal.
    pasti: HashSet<String>,
    /// Fakta yang sudah ditulis.
    diuraikan: HashSet<String>,
    anggaran: usize,
    jatah: usize,
    nomor: usize,
    /// Rekursi diukur dengan besarnya pohon.
    pub(super) struktural: bool,
}

impl Model {
    pub(super) fn baru(simpul: u32) -> Self {
        let tambahan = (simpul as usize).saturating_mul(ANGGARAN_PER_SIMPUL);
        Model {
            komponen: HashMap::new(),
            rakitan: HashMap::new(),
            anak: HashMap::new(),
            bervarian: HashMap::new(),
            pasti: HashSet::new(),
            diuraikan: HashSet::new(),
            anggaran: ANGGARAN_BENTUK.saturating_add(tambahan),
            jatah: 0,
            nomor: 0,
            struktural: false,
        }
    }

    /// `kunci` belum pernah ditanyakan.
    pub(super) fn sekali(&mut self, kunci: String) -> bool {
        self.diuraikan.insert(kunci)
    }

    /// `suku` adalah nama sebuah literal.
    pub(super) fn catat_pasti(&mut self, suku: &str) {
        self.pasti.insert(suku.to_string());
    }

    /// Simbol varian semua nilai yang memuat `nama`, dari yang terluar.
    pub(super) fn varian_pemuat<'a>(&'a self, nama: &'a str) -> impl Iterator<Item = String> + 'a {
        nama.match_indices('.')
            .map(|(i, _)| format!("{}{VARIAN}", &nama[..i]))
            .filter(|v| self.bervarian.contains_key(v))
    }

    /// Contoh penyangkal dari jawaban Z3 `teks`, dengan nama varian di tempat
    /// nomornya. Muatan varian yang tidak terpilih tidak ikut, karena memang
    /// tidak ada.
    pub(super) fn sebutkan(&self, teks: &str, sema: &Sema) -> Option<String> {
        let semua = contoh::baca(teks);
        let varian = |nama: &str, nilai: &str| {
            let e = sema.enumerasi.get(self.bervarian.get(nama)?)?;
            e.varian.get(nilai.parse::<usize>().ok()?)
        };
        let mut terpilih: HashMap<&str, String> = HashMap::new();
        for (nama, nilai) in &semua {
            if let (Some(x), Some(v)) = (nama.strip_suffix(VARIAN), varian(nama, nilai)) {
                terpilih.insert(x, nama_simbol(v));
            }
        }
        let ada = |nama: &str| {
            nama.match_indices('.').all(|(i, _)| {
                let bagian = nama[i + 1..].split('.').next();
                let v = terpilih.get(&nama[..i]);
                v.is_none_or(|v| nama[i..] == *VARIAN || bagian == Some(v))
            })
        };
        let hasil: Vec<String> = (semua.iter())
            .filter(|(nama, _)| ada(nama))
            .filter_map(|(nama, nilai)| match varian(nama, nilai) {
                Some(v) => Some(format!(
                    "{} = {v}",
                    nama.strip_suffix(VARIAN).unwrap_or(nama)
                )),
                None => Some(format!("{nama} = {}", contoh::tampilkan(nilai)?)),
            })
            .collect();
        (!hasil.is_empty()).then(|| hasil.join(", "))
    }
}

/// Tipe nilai yang dilihat lewat `&`. Selama pinjaman itu hidup nilainya tidak
/// berubah, jadi `&T` dimodelkan sebagai nilainya sendiri.
pub(super) fn lihat(t: &Ty) -> &Ty {
    match t {
        Ty::Ref { ubah: false, dalam } => lihat(dalam),
        t => t,
    }
}

/// Tipe isi sebuah parameter: `T` untuk `T`, `&T`, dan `&ubah T`.
pub(super) fn isi_param(t: &Ty) -> &Ty {
    match t {
        Ty::Ref { dalam, .. } => isi_param(dalam),
        t => t,
    }
}

impl Bentuk {
    pub(super) fn telaah(sema: &Sema) -> Self {
        let mut nama: Vec<&str> = (sema.struk.keys().chain(sema.enumerasi.keys()))
            .map(String::as_str)
            .collect();
        nama.sort_unstable();
        let nomor: HashMap<String, usize> = (nama.iter().enumerate())
            .map(|(i, n)| (n.to_string(), i))
            .collect();
        let mut sisi = vec![Vec::new(); nama.len()];
        let mut beda = vec![false; nama.len()];
        let mut lepas = vec![false; nama.len()];
        for (i, n) in nama.iter().enumerate() {
            for mut t in sema.isi_tipe(n) {
                // Elemen larik di luar panjangnya tidak ikut dibandingkan.
                while let Ty::Array(d, _) = t {
                    beda[i] = true;
                    t = d;
                }
                match t {
                    Ty::Nama(m) => sisi[i].extend(nomor.get(m)),
                    Ty::Pecah => beda[i] = true,
                    t if yg_bulat(t) || bool_ty(t) || *t == Ty::Teks => {}
                    _ => {
                        beda[i] = true;
                        lepas[i] = true;
                    }
                }
            }
        }
        let balik = |v: Vec<bool>| v.into_iter().map(|b| !b).collect();
        Bentuk {
            nomor,
            identik: balik(logika::mencapai(&sisi, beda)),
            terlacak: balik(logika::mencapai(&sisi, lepas)),
            rekursif: logika::mencapai(&sisi, graf::dalam_siklus(&sisi)),
        }
    }

    fn sifat(&self, daftar: &[bool], nama: &str) -> bool {
        self.nomor.get(nama).is_some_and(|&i| daftar[i])
    }

    /// `==` atas nilai bertipe `t` sama dengan kesamaan suku modelnya.
    pub(super) fn identik(&self, t: &Ty) -> bool {
        match lihat(t) {
            Ty::Nama(n) => self.sifat(&self.identik, n),
            t => yg_bulat(t) || bool_ty(t) || *t == Ty::Teks,
        }
    }

    /// Nilai yang seluruh isinya dimodelkan: selama sukunya sama, isinya
    /// sama.
    pub(super) fn terlacak(&self, t: &Ty) -> bool {
        match lihat(t) {
            Ty::Nama(n) => self.sifat(&self.terlacak, n),
            t => yg_bulat(t) || bool_ty(t) || *t == Ty::Teks,
        }
    }

    pub(super) fn rekursif(&self, t: &Ty) -> bool {
        matches!(lihat(t), Ty::Nama(n) if self.sifat(&self.rekursif, n))
    }
}

/// Struk, atau enumerasi yang ada variannya bermuatan.
pub(super) fn bertingkat(sema: &Sema, t: &Ty) -> bool {
    match lihat(t) {
        Ty::Nama(n) => match sema.enumerasi.get(n) {
            Some(e) => e.bermuatan,
            None => sema.struk.contains_key(n),
        },
        _ => false,
    }
}

/// Satu komponen: medan struk, atau muatan sebuah varian.
struct Komponen<'a> {
    label: String,
    ty: &'a Ty,
    varian: Option<usize>,
    posisi: usize,
}

impl<'a> Vc<'a> {
    pub(super) fn bertingkat(&self, t: &Ty) -> bool {
        bertingkat(self.sema, t)
    }

    /// Larik yang elemennya punya syarat sah: struk, enumerasi bermuatan, atau
    /// teks (panjangnya).
    fn larik_bentuk(&self, t: &Ty) -> bool {
        match lihat(t) {
            Ty::Array(d, _) | Ty::Irisan(d) => {
                self.bertingkat(d) || *lihat(d) == Ty::Teks || self.larik_bentuk(d)
            }
            _ => false,
        }
    }

    /// Enumerasi tanpa muatan: nilainya nomor variannya.
    pub(super) fn banyak_varian(&self, t: &Ty) -> Option<usize> {
        match lihat(t) {
            Ty::Nama(n) => {
                let e = self.sema.enumerasi.get(n).filter(|e| !e.bermuatan)?;
                Some(e.varian.len())
            }
            _ => None,
        }
    }

    pub(super) fn sort(&mut self, t: &Ty) -> Cow<'static, str> {
        match lihat(t) {
            Ty::Log => "Bool".into(),
            Ty::Array(d, _) | Ty::Irisan(d) => format!("(Array Int {})", self.sort(d)).into(),
            t if self.bertingkat(t) => self.nama_tipe(t).into(),
            _ => "Int".into(),
        }
    }

    /// Awalan fungsi SMT milik tipe `t`. Bernomor, karena dua nama Nusa dapat
    /// sama setelah dibersihkan.
    fn nama_tipe(&mut self, t: &Ty) -> String {
        match lihat(t) {
            Ty::Array(d, _) | Ty::Irisan(d) => format!("{}.larik", self.nama_tipe(d)),
            Ty::Nama(n) => {
                let nomor = self.bentuk.nomor.get(n).copied().unwrap_or(0);
                let nama = format!("T{}.{}", nomor, nama_simbol(n));
                if self.fungsi_smt.insert(nama.clone()) {
                    self.skrip.push_str(&format!("(declare-sort {nama} 0)\n"));
                }
                nama
            }
            _ => "teks".into(),
        }
    }

    /// Deklarasikan fungsi tak tertafsir `nama` sekali saja.
    pub(super) fn fungsi_smt(&mut self, nama: String, param: &[&str], hasil: &str) -> String {
        if self.fungsi_smt.insert(nama.clone()) {
            self.skrip.push_str(&format!(
                "(declare-fun {} ({}) {})\n",
                nama,
                param.join(" "),
                hasil
            ));
        }
        nama
    }

    /// `(T!sah suku)` atau `(T!besar suku)`.
    fn sifat_nilai(&mut self, t: &Ty, sifat: &str, hasil: &str, suku: &str) -> String {
        let nama = format!("{}!{}", self.nama_tipe(t), sifat);
        let srt = self.sort(t);
        let f = self.fungsi_smt(nama, &[&srt], hasil);
        format!("({f} {suku})")
    }

    /// `n` sebuah literal: angka, teks, atau struk dan varian berisi literal.
    pub(super) fn pasti(&self, n: &Nl) -> bool {
        n.literal() || self.model.pasti.contains(&n.term)
    }

    /// Muat tidaknya nilai bertipe `t` dinyatakan oleh `T!sah`.
    pub(super) fn punya_sah(&self, t: &Ty) -> bool {
        self.bertingkat(t) || self.larik_bentuk(t)
    }

    /// Syarat agar `suku` berupa nilai bertipe `t` yang sebenarnya: setiap
    /// bilangan di dalamnya muat di tipenya. `None` bila tidak ada syaratnya.
    pub(super) fn syarat_tipe(&mut self, t: &Ty, suku: &str) -> Option<String> {
        let t = lihat(t);
        if *t == Ty::Teks {
            return Some(rentang_panjang(&self.panjang_isi(suku)));
        }
        if let Some(n) = self.banyak_varian(t) {
            return Some(format!("(and (<= 0 {suku}) (< {suku} {n}))"));
        }
        if self.punya_sah(t) {
            return Some(self.sifat_nilai(t, "sah", "Bool", suku));
        }
        domain(t, suku)
    }

    /// Ukuran pohon `suku` untuk rekursi: bagian selalu lebih kecil daripada
    /// yang memuatnya.
    pub(super) fn besar(&mut self, t: &Ty, suku: &str) -> String {
        self.sifat_nilai(t, "besar", "Int", suku)
    }

    /// Bilangan di dalam `n` pasti muat di tipenya.
    pub(super) fn muat(&self, n: &Nl) -> bool {
        match &n.ty {
            t if yg_bulat(t) => di_dalam(n.batas(), batas128(t)),
            t if self.bertingkat(t) => n.rentang.is_none(),
            _ => true,
        }
    }

    /// Rentang nilai bertipe `t` yang mungkin tidak muat di tipenya.
    pub(super) fn tak_terbatas(&self, t: &Ty) -> Option<Rentang> {
        (yg_bulat(t) || self.bertingkat(t)).then_some(TAK_BERBATAS)
    }

    /// Nama atomik untuk `suku`; suku yang sama mendapat nama yang sama.
    pub(super) fn nama_suku(&mut self, dasar: &str, ty: &Ty, suku: &str) -> String {
        if atomik(suku) {
            return suku.to_string();
        }
        if let Some(c) = self.atom_suku.get(suku) {
            return c.clone();
        }
        let c = self.definisi(dasar, ty, suku.to_string());
        self.atom_suku.insert(suku.to_string(), c.clone());
        c
    }

    fn fakta(&mut self, isi: &str) {
        self.skrip.push_str(&format!("(assert {isi})\n"));
    }

    /// `n` komponen boleh ditulis.
    fn bayar(&mut self, n: usize) -> bool {
        match self.model.anggaran.checked_sub(n + 1) {
            Some(sisa) => {
                self.model.anggaran = sisa;
                true
            }
            None => false,
        }
    }

    /// Tipe dan nama komponen nilai bertipe `t` (dan bervarian `varian`).
    fn komponen_tipe(&self, t: &Ty, varian: Option<usize>) -> Vec<Komponen<'a>> {
        let sema = self.sema;
        let Ty::Nama(n) = lihat(t) else {
            return Vec::new();
        };
        if let Some(v) = varian {
            let isi = sema.enumerasi.get(n).and_then(|e| e.muatan.get(v));
            return (0..isi.map_or(0, Vec::len))
                .filter_map(|i| self.muatan_tipe(t, v, i))
                .collect();
        }
        let isi = sema.struk.get(n).map_or(&[][..], |s| s.medan.as_slice());
        (isi.iter().enumerate())
            .map(|(i, (nama, ty))| Komponen {
                label: nama_simbol(nama),
                ty,
                varian,
                posisi: i,
            })
            .collect()
    }

    /// Muatan ke-`i` varian ke-`v`.
    fn muatan_tipe(&self, t: &Ty, v: usize, i: usize) -> Option<Komponen<'a>> {
        let Ty::Nama(n) = lihat(t) else {
            return None;
        };
        let e = self.sema.enumerasi.get(n)?;
        Some(Komponen {
            label: format!("{}.{}", nama_simbol(&e.varian[v]), i),
            ty: e.muatan.get(v)?.get(i)?,
            varian: Some(v),
            posisi: i,
        })
    }

    fn medan_tipe(&self, t: &Ty, nama: &str) -> Option<Komponen<'a>> {
        let Ty::Nama(n) = lihat(t) else {
            return None;
        };
        let s = self.sema.struk.get(n)?;
        let posisi = *s.indeks.get(nama)?;
        Some(Komponen {
            label: nama_simbol(nama),
            ty: &s.medan.get(posisi)?.1,
            varian: None,
            posisi,
        })
    }

    fn pemilih(&mut self, t: &Ty, k: &Komponen) -> String {
        let nama = format!("{}.{}", self.nama_tipe(t), k.label);
        let srt = self.sort(t);
        let hasil = self.sort(k.ty);
        self.fungsi_smt(nama, &[&srt], &hasil)
    }

    /// Syarat agar komponen `k` milik `d` ada: variannya cocok.
    fn ada_komponen(&mut self, t: &Ty, d: &str, k: &Komponen) -> Option<String> {
        k.varian
            .map(|v| format!("(= {} {v})", self.suku_varian(t, d)))
    }

    fn suku_varian(&mut self, t: &Ty, d: &str) -> String {
        self.sifat_nilai(t, "varian", "Int", d)
    }

    /// Komponen `k` dari nilai `dasar`. Suku yang sama hanya diperkenalkan
    /// sekali; faktanya benar untuk nilai apa pun, jadi berlaku di semua
    /// jalur.
    fn komponen(&mut self, dasar: &Nl, k: Komponen) -> Nl {
        let mut n = self.komponen_muat(dasar, k);
        // Yang tercatat berlaku bila isinya muat di tipenya.
        if dasar.rentang.is_some() && n.konstan().is_none() {
            n.rentang = self.tak_terbatas(&n.ty);
        }
        n
    }

    fn komponen_muat(&mut self, dasar: &Nl, k: Komponen) -> Nl {
        let mut d = self.nama_suku("nilai", &dasar.ty, &dasar.term);
        while let Some(r) = self.model.rakitan.get(&d) {
            if r.varian != k.varian {
                break;
            }
            match (r.isi.get(k.posisi).cloned().flatten(), r.dasar.clone()) {
                (Some(n), _) => return n,
                (None, Some(asal)) => d = self.nama_suku("nilai", &asal.ty, &asal.term),
                _ => break,
            }
        }
        let f = self.pemilih(&dasar.ty, &k);
        let kunci = format!("({f} {d})");
        if let Some(n) = self.model.komponen.get(&kunci) {
            return n.clone();
        }
        let n = self.komponen_baru(&dasar.ty, &d, &k, &kunci);
        self.model.komponen.insert(kunci, n.clone());
        n
    }

    fn komponen_baru(&mut self, t: &Ty, d: &str, k: &Komponen, suku: &str) -> Nl {
        let ty = lihat(k.ty).clone();
        let c = format!("{d}.{}", k.label);
        let srt = self.sort(&ty);
        self.deklarasi(&c, &srt);
        self.sajikan(&c, &ty);
        self.fakta(&format!("(= {c} {suku})"));
        let saudara = self.model.anak.entry(d.to_string()).or_default();
        if saudara.len() < z3::MAKS_SIMBOL_MODEL {
            saudara.push(c.clone());
        }
        let ada = self.ada_komponen(t, d, k);
        if let Some(s) = self.syarat_tipe(&ty, &c) {
            let sah = self.sifat_nilai(t, "sah", "Bool", d);
            self.fakta(&match &ada {
                Some(a) => format!("(=> (and {sah} {a}) {s})"),
                None => format!("(=> {sah} {s})"),
            });
        }
        if let Some(b) = self.lebih_kecil_dari(&ty, &c, t, d) {
            self.fakta(&match &ada {
                Some(a) => format!("(=> {a} {b})"),
                None => b,
            });
        }
        self.nilai_dibaca(c, ty)
    }

    /// Nilai di balik nama `c`, beserta panjangnya.
    fn nilai_dibaca(&mut self, c: String, ty: Ty) -> Nl {
        let panjang = match &ty {
            Ty::Teks => {
                let l = format!("{c}.panjang");
                self.deklarasi(&l, "Int");
                let isi = self.panjang_isi(&c);
                self.fakta(&format!("(= {l} {isi})"));
                Some(l)
            }
            t => panjang_tipe(t),
        };
        Nl::baru(c, ty).berpanjang(panjang)
    }

    /// `bagian` lebih kecil daripada `induk` yang memuatnya.
    fn lebih_kecil_dari(&mut self, tb: &Ty, bagian: &str, ti: &Ty, induk: &str) -> Option<String> {
        if !self.model.struktural || !self.punya_sah(tb) {
            return None;
        }
        let b = self.besar(tb, bagian);
        let i = self.besar(ti, induk);
        Some(format!("(and (<= 0 {b}) (< {b} {i}))"))
    }

    /// Elemen ke-`i` larik `d`.
    pub(super) fn elemen_larik(&mut self, d: &Nl, i: &str) -> Nl {
        let ty = lihat(&elemen(&d.ty)).clone();
        let suku = format!("(select {} {})", d.term, i);
        if !self.larik_bentuk(&d.ty) {
            return Nl::baru(suku, ty.clone()).berpanjang(panjang_tipe(&ty));
        }
        if let Some(n) = self.model.komponen.get(&suku) {
            return n.clone();
        }
        let c = self.nama_suku("elemen", &ty, &suku);
        if let Some(s) = self.syarat_tipe(&ty, &c) {
            let sah = self.sifat_nilai(&d.ty, "sah", "Bool", &d.term);
            self.fakta(&format!("(=> {sah} {s})"));
        }
        if let Some(b) = self.lebih_kecil_dari(&ty, &c, &d.ty, &d.term) {
            self.fakta(&b);
        }
        let n = self.nilai_dibaca(c, ty);
        self.model.komponen.insert(suku, n.clone());
        n
    }

    /// Medan `nama` dari struk `n`.
    pub(super) fn medan(&mut self, n: &Nl, nama: &str) -> Option<Nl> {
        if let Some(isi) = &n.isi {
            if let Some(v) = isi.medan.get(nama) {
                return Some(v.clone());
            }
            let dasar = isi.dasar.clone()?;
            return self.medan(&dasar, nama);
        }
        let k = self.medan_tipe(&n.ty, nama)?;
        Some(self.komponen(n, k))
    }

    /// Muatan ke-`i` varian ke-`varian` dari enumerasi `n`.
    pub(super) fn muatan(&mut self, n: &Nl, varian: usize, i: usize) -> Option<Nl> {
        if let Some(isi) = &n.isi {
            if isi.varian != Some(varian) {
                let n = self.jadikan_utuh(n);
                return self.muatan(&n, varian, i);
            }
            if let Some(v) = isi.medan.get(&i.to_string()) {
                return Some(v.clone());
            }
            let dasar = isi.dasar.clone()?;
            return self.muatan(&dasar, varian, i);
        }
        let k = self.muatan_tipe(&n.ty, varian, i)?;
        Some(self.komponen(n, k))
    }

    /// Nomor varian `n`: sukunya, dan nilainya bila sudah pasti.
    pub(super) fn varian(&mut self, n: &Nl) -> (String, Option<usize>) {
        if !self.bertingkat(&n.ty) {
            let pasti = n.konstan().and_then(|k| usize::try_from(k).ok());
            return (n.term.clone(), pasti);
        }
        if let Some(v) = n.isi.as_ref().and_then(|i| i.varian) {
            return (v.to_string(), Some(v));
        }
        let d = self.nama_suku("nilai", &n.ty, &n.term);
        if let Some(v) = self.model.rakitan.get(&d).and_then(|r| r.varian) {
            return (v.to_string(), Some(v));
        }
        let suku = self.suku_varian(&n.ty, &d);
        if let Some(n) = self.model.komponen.get(&suku) {
            return (n.term.clone(), None);
        }
        let c = format!("{d}{VARIAN}");
        self.deklarasi(&c, "Int");
        self.fakta(&format!("(= {c} {suku})"));
        if let Ty::Nama(e) = &n.ty {
            let banyak = self.sema.enumerasi.get(e).map_or(1, |e| e.varian.len());
            self.fakta(&format!("(and (<= 0 {c}) (< {c} {banyak}))"));
            self.model.bervarian.insert(c.clone(), e.clone());
        }
        let anak = self.model.anak.entry(d).or_default();
        anak.insert(0, c.clone());
        let nl = Nl::baru(c.clone(), Ty::Bil);
        self.model.komponen.insert(suku, nl);
        (c, None)
    }

    /// Simbol `s` bertipe `ty` hanya ditampilkan di contoh penyangkal bila
    /// nilainya dapat dibaca orang.
    pub(super) fn sajikan(&mut self, s: &str, ty: &Ty) {
        let mut dalam = lihat(ty);
        while let Ty::Array(d, _) | Ty::Irisan(d) = dalam {
            dalam = lihat(d);
        }
        if !yg_bulat(dalam) && !bool_ty(dalam) && self.banyak_varian(dalam).is_none() {
            self.simbol.remove(s);
        }
        if let (Ty::Nama(e), Some(_)) = (lihat(ty), self.banyak_varian(ty)) {
            self.model.bervarian.insert(s.to_string(), e.clone());
        }
    }

    /// Nilai bertipe `ty` yang isinya diketahui bagian demi bagian.
    fn terurai(&mut self, ty: Ty, isi: Isi, muat: bool) -> Nl {
        self.model.nomor += 1;
        let mut n = Nl::baru(format!("{TERURAI}{}", self.model.nomor), ty);
        if !muat {
            n.rentang = Some(TAK_BERBATAS);
        }
        n.isi = Some(Rc::new(isi));
        n
    }

    /// Literal struk; setiap medannya sudah dihitung.
    pub(super) fn literal_struk(&mut self, ty: Ty, isi: Vec<(&str, Nl)>) -> Nl {
        let mut medan = Peta::new();
        let mut muat = true;
        for (nama, v) in isi {
            muat &= self.muat(&v);
            medan.insert(nama.to_string(), self.simpan_atomik(nama, v));
        }
        self.terurai(ty, Isi::baru(None, None, medan), muat)
    }

    /// `n` dengan medan `nama` diganti `v`.
    pub(super) fn setel_medan(&mut self, n: &Nl, nama: &str, v: Nl) -> Nl {
        let muat = self.muat(&v) && n.rentang.is_none();
        let v = self.simpan_atomik(nama, v);
        let mut isi = Isi::dari(n);
        isi.medan.insert(nama.to_string(), v);
        self.terurai(n.ty.clone(), isi, muat)
    }

    /// `n`, yang variannya `varian`, dengan muatan ke-`i` diganti `v`.
    pub(super) fn setel_muatan(&mut self, n: &Nl, varian: usize, i: usize, v: Nl) -> Nl {
        let muat = self.muat(&v) && n.rentang.is_none();
        let v = self.simpan_atomik("muatan", v);
        let mut isi = self.isi_varian(n, varian);
        isi.medan.insert(i.to_string(), v);
        self.terurai(n.ty.clone(), isi, muat)
    }

    /// `n`, yang variannya `varian`, sebagai nilai yang terurai.
    pub(super) fn uraikan_varian(&mut self, n: &Nl, varian: usize) -> Nl {
        let isi = self.isi_varian(n, varian);
        self.terurai(n.ty.clone(), isi, n.rentang.is_none())
    }

    fn isi_varian(&mut self, n: &Nl, varian: usize) -> Isi {
        match &n.isi {
            Some(i) if i.varian == Some(varian) => Isi::dari(n),
            _ => {
                let dasar = self.jadikan_utuh(n);
                Isi::baru(Some(varian), Some(Rc::new(dasar)), Peta::new())
            }
        }
    }

    /// Satu suku untuk seluruh nilai `n`.
    pub(super) fn utuh(&mut self, n: &Nl) -> String {
        self.utuh_lapis(n, 0)
    }

    /// Seperti [`Self::utuh`], sebagai nilai.
    pub(super) fn jadikan_utuh(&mut self, n: &Nl) -> Nl {
        let term = self.utuh(n);
        Nl {
            term,
            isi: None,
            ..n.clone()
        }
    }

    fn utuh_lapis(&mut self, n: &Nl, lapis: u32) -> String {
        let Some(isi) = n.isi.clone() else {
            return n.term.clone();
        };
        if let Some(t) = isi.utuh.get() {
            return t.clone();
        }
        if let (Some(d), true) = (&isi.dasar, isi.medan.kosong()) {
            return d.term.clone();
        }
        let komponen = self.komponen_tipe(&n.ty, isi.varian);
        let suku = if lapis > LAPIS_MAKS || !self.bayar(komponen.len()) {
            self.segar("nilai", &n.ty)
        } else {
            let nama: Vec<String> = match (&n.ty, isi.varian) {
                (_, Some(_)) => (0..komponen.len()).map(|i| i.to_string()).collect(),
                (Ty::Nama(s), None) => self.sema.struk.get(s).map_or_else(Vec::new, |s| {
                    s.medan.iter().map(|(n, _)| n.clone()).collect()
                }),
                _ => Vec::new(),
            };
            let mut diketahui = Vec::with_capacity(komponen.len());
            for nama in &nama {
                diketahui.push(isi.medan.get(nama).cloned().map(|mut v| {
                    v.term = self.utuh_lapis(&v, lapis + 1);
                    v.isi = None;
                    v
                }));
            }
            self.rakit(&n.ty, isi.varian, komponen, diketahui, isi.dasar.clone())
        };
        let _ = isi.utuh.set(suku.clone());
        suku
    }

    /// `E::V(isi…)`.
    pub(super) fn literal_varian(&mut self, ty: Ty, varian: usize, isi: Vec<Nl>) -> Nl {
        let komponen = self.komponen_tipe(&ty, Some(varian));
        let muat = isi.iter().all(|v| self.muat(v));
        let term = if self.bayar(komponen.len()) {
            let mut utuh = Vec::with_capacity(isi.len());
            for v in &isi {
                let v = self.simpan_atomik("muatan", v.clone());
                utuh.push(Some(self.jadikan_utuh(&v)));
            }
            self.rakit(&ty, Some(varian), komponen, utuh, None)
        } else {
            self.segar("nilai", &ty)
        };
        Nl::baru(term, ty.clone()).berentang(match muat {
            true => None,
            false => self.tak_terbatas(&ty),
        })
    }

    /// Nama untuk nilai yang dibuat dari komponennya, beserta faktanya. Nilai
    /// yang komponennya sama mendapat nama yang sama.
    fn rakit(
        &mut self,
        ty: &Ty,
        varian: Option<usize>,
        komponen: Vec<Komponen>,
        isi: Vec<Option<Nl>>,
        dasar: Option<Rc<Nl>>,
    ) -> String {
        let sebutan = match (lihat(ty), varian) {
            (Ty::Nama(n), Some(v)) => {
                let e = self.sema.enumerasi.get(n);
                let nama = e.and_then(|e| e.varian.get(v)).map(|v| nama_simbol(v));
                format!(".{}", nama.unwrap_or_default())
            }
            _ => String::new(),
        };
        let srt = self.sort(ty);
        let mut suku = String::new();
        let mut sorts = Vec::with_capacity(komponen.len());
        let mut nilai = Vec::with_capacity(komponen.len());
        let asal = match &dasar {
            Some(d) => self.nama_suku("nilai", &d.ty, &d.term),
            None => String::new(),
        };
        for (k, v) in komponen.iter().zip(&isi) {
            let f = self.pemilih(ty, k);
            let s = match v {
                Some(v) => v.term.clone(),
                None => format!("({f} {asal})"),
            };
            suku.push(' ');
            suku.push_str(&s);
            sorts.push(self.sort(k.ty));
            nilai.push((f, s));
        }
        let pembuat = format!("{}{}!", self.nama_tipe(ty), sebutan);
        let sorts: Vec<&str> = sorts.iter().map(|s| &**s).collect();
        let pembuat = self.fungsi_smt(pembuat, &sorts, &srt);
        let suku = match nilai.is_empty() {
            true => pembuat,
            false => format!("({pembuat}{suku})"),
        };
        if let Some(c) = self.atom_suku.get(&suku) {
            return c.clone();
        }
        let c = self.definisi("nilai", ty, suku.clone());
        self.atom_suku.insert(suku, c.clone());
        if isi
            .iter()
            .all(|v| v.as_ref().is_some_and(|v| self.pasti(v)))
        {
            self.model.catat_pasti(&c);
        }
        if let Some(v) = varian {
            let suku = self.suku_varian(ty, &c);
            self.fakta(&format!("(= {suku} {v})"));
        }
        let mut sah = Vec::new();
        let mut sah_asal = Vec::new();
        for ((k, v), (f, s)) in komponen.iter().zip(&isi).zip(&nilai) {
            self.fakta(&format!("(= ({f} {c}) {s})"));
            if let Some(v) = v {
                self.tautkan_panjang(v);
            }
            if let Some(syarat) = self.syarat_tipe(k.ty, s) {
                if v.is_none() {
                    sah_asal.push(syarat.clone());
                }
                sah.push(syarat);
            }
            if let Some(b) = self.lebih_kecil_dari(k.ty, s, ty, &c) {
                self.fakta(&b);
            }
        }
        let ini = self.sifat_nilai(ty, "sah", "Bool", &c);
        self.fakta(&match sah.is_empty() {
            true => ini,
            false => format!("(= {ini} (and {}))", sah.join(" ")),
        });
        if !sah_asal.is_empty() {
            let mut syarat = self.sifat_nilai(ty, "sah", "Bool", &asal);
            if let Some(v) = varian {
                // Selain di jalur ini, varian asalnya boleh yang lain.
                syarat = format!("(and {syarat} (= {} {v}))", self.suku_varian(ty, &asal));
            }
            self.fakta(&format!("(=> {syarat} (and {}))", sah_asal.join(" ")));
        }
        // Rentang di sini hanya berlaku di jalur ini, sedangkan namanya dapat
        // muncul lagi di jalur lain.
        let isi = isi.into_iter().map(|v| {
            v.map(|mut v| {
                v.rentang = match () {
                    _ if v.literal() => v.rentang,
                    _ if self.muat(&v) => None,
                    _ => self.tak_terbatas(&v.ty),
                };
                v
            })
        });
        let isi = isi.collect();
        let r = Rakitan { varian, isi, dasar };
        self.model.rakitan.insert(c.clone(), r);
        c
    }

    /// Nilai yang baru dihitung program selalu muat di tipenya.
    pub(super) fn catat_sah(&mut self, n: &Nl, j: &mut Jalur) {
        if !self.spek {
            self.catat_larik(n, j);
        }
    }

    /// `n` muat di tipenya, juga bila dihitung tanpa batas: larik baru, yang
    /// isinya lihat [`Vc::catat_elemen`].
    pub(super) fn catat_larik(&mut self, n: &Nl, j: &mut Jalur) {
        if self.punya_sah(&n.ty) {
            let s = self.sifat_nilai(&n.ty, "sah", "Bool", &n.term);
            j.pc.push(s);
        }
    }

    /// Rumus `a == b`.
    pub(super) fn sama(&mut self, a: &Nl, b: &Nl) -> String {
        self.model.jatah = JATAH_SAMA;
        self.samakan(a, b, 0)
    }

    fn banding_buram(&mut self) -> String {
        self.buram("banding", &Ty::Log).term
    }

    fn samakan(&mut self, a: &Nl, b: &Nl, lapis: u32) -> String {
        let ty = a.ty.clone();
        if let (Some(x), Some(y)) = (a.konstan(), b.konstan()) {
            return (x == y).to_string();
        }
        if ty == Ty::Teks {
            self.tautkan_panjang(a);
            self.tautkan_panjang(b);
            // Hanya ada satu teks kosong.
            if [a, b].iter().any(|n| n.panjang.as_deref() == Some("0")) {
                let (x, y) = (self.panjang_isi(&a.term), self.panjang_isi(&b.term));
                self.fakta(&format!("(=> (= {x} {y}) (= {} {}))", a.term, b.term));
            }
        }
        if ty == Ty::Kosong {
            return "true".into();
        }
        if matches!(ty, Ty::Array(..) | Ty::Irisan(_)) {
            return self.sama_larik(a, b, lapis);
        }
        if self.bentuk.identik(&ty) {
            let (x, y) = (self.utuh(a), self.utuh(b));
            if x == y {
                return "true".into();
            }
            if self.bertingkat(&ty) {
                self.uraikan_sama(&ty, &x, &y, lapis);
            }
            return format!("(= {x} {y})");
        }
        if !self.bertingkat(&ty) || lapis > LAPIS_MAKS {
            return self.banding_buram();
        }
        self.sama_isi(a, b, lapis)
            .unwrap_or_else(|| self.banding_buram())
    }

    /// Komponen dua nilai yang sama letaknya, dibandingkan.
    fn sama_komponen(&mut self, a: &Nl, b: &Nl, isi: Vec<Komponen>, lapis: u32) -> Vec<String> {
        let mut hasil = Vec::new();
        let sema = self.sema;
        for k in isi {
            let nama = match (&a.ty, k.varian) {
                (Ty::Nama(n), None) => sema.struk.get(n).map(|s| &s.medan[k.posisi].0),
                _ => None,
            };
            let mut baca = |n: &Nl| match (nama, k.varian) {
                (Some(m), _) => self.medan(n, m),
                (None, Some(v)) => self.muatan(n, v, k.posisi),
                _ => None,
            };
            let (Some(x), Some(y)) = (baca(a), baca(b)) else {
                hasil.push(self.banding_buram());
                continue;
            };
            let s = self.samakan(&x, &y, lapis + 1);
            if s != "true" {
                hasil.push(s);
            }
        }
        hasil
    }

    /// `a == b` menurut isinya, satu lapis. `None` bila terlalu besar.
    fn sama_isi(&mut self, a: &Nl, b: &Nl, lapis: u32) -> Option<String> {
        let batas = match self.bentuk.rekursif(&a.ty) {
            true => LAPIS_REKURSIF,
            false => LAPIS_MAKS,
        };
        if lapis >= batas {
            return None;
        }
        let gabung = |isi: Vec<String>| match isi.len() {
            0 => "true".to_string(),
            1 => isi[0].clone(),
            _ => format!("(and {})", isi.join(" ")),
        };
        let Ty::Nama(n) = &a.ty else {
            return None;
        };
        let Some(e) = self.sema.enumerasi.get(n).cloned() else {
            let isi = self.komponen_tipe(&a.ty, None);
            self.kurangi_jatah(isi.len())?;
            return Some(gabung(self.sama_komponen(a, b, isi, lapis)));
        };
        let ((va, ka), (vb, kb)) = (self.varian(a), self.varian(b));
        if let (Some(x), Some(y)) = (ka, kb) {
            if x != y {
                return Some("false".into());
            }
        }
        let mut hasil = Vec::new();
        if va != vb {
            hasil.push(format!("(= {va} {vb})"));
        }
        // Satu varian sudah pasti: hanya muatannya yang perlu dibandingkan.
        let semua = match ka.or(kb) {
            Some(v) => v..v + 1,
            None => 0..e.varian.len(),
        };
        let pasti = semua.len() == 1;
        for v in semua {
            let isi = self.komponen_tipe(&a.ty, Some(v));
            if isi.is_empty() {
                continue;
            }
            self.kurangi_jatah(isi.len())?;
            let isi = self.sama_komponen(a, b, isi, lapis);
            match (isi.is_empty(), pasti) {
                (true, _) => {}
                (_, true) => hasil.extend(isi),
                _ => hasil.push(format!("(=> (= {va} {v}) {})", gabung(isi))),
            }
        }
        Some(gabung(hasil))
    }

    fn kurangi_jatah(&mut self, n: usize) -> Option<()> {
        self.model.jatah = self.model.jatah.checked_sub(n)?;
        self.bayar(n).then_some(())
    }

    /// Dua nilai yang seluruh isinya sama adalah nilai yang sama.
    fn uraikan_sama(&mut self, ty: &Ty, x: &str, y: &str, lapis: u32) {
        if !self.model.sekali(format!("{x} {y}")) {
            return;
        }
        let nilai = |s: &str| Nl::baru(s, ty.clone()).berentang(Some(TAK_BERBATAS));
        if let Some(isi) = self.sama_isi(&nilai(x), &nilai(y), lapis) {
            self.fakta(&match isi.as_str() {
                "true" => format!("(= {x} {y})"),
                isi => format!("(=> {isi} (= {x} {y}))"),
            });
        }
    }

    /// Dua larik sama bila panjangnya sama dan elemen di dalam panjang itu
    /// sama.
    fn sama_larik(&mut self, x: &Nl, y: &Nl, lapis: u32) -> String {
        let panjang = |n: &Nl| match &n.ty {
            Ty::Array(_, k) => Some(k.to_string()),
            _ => n.panjang.clone(),
        };
        let (Some(lx), Some(ly)) = (panjang(x), panjang(y)) else {
            return self.banding_buram();
        };
        let e = lihat(&elemen(&x.ty)).clone();
        let tetap = match (lx.parse::<usize>(), ly.parse::<usize>()) {
            (Ok(n), Ok(m)) if n != m => return "false".into(),
            (Ok(n), Ok(_)) => Some(n),
            _ => None,
        };
        let satu = self.skalar_smt(&e);
        let mut hasil = Vec::new();
        if lx != ly {
            hasil.push(format!("(= {lx} {ly})"));
        }
        match tetap {
            Some(n) if n <= 256 && (satu || self.kurangi_jatah(n).is_some()) => {
                for i in 0..n {
                    let i = i.to_string();
                    let (a, b) = (self.elemen_larik(x, &i), self.elemen_larik(y, &i));
                    let s = self.samakan(&a, &b, lapis + 1);
                    if s != "true" {
                        hasil.push(s);
                    }
                }
            }
            _ if self.bentuk.identik(&e) => hasil.push(format!(
                "(forall ((__i Int)) (=> (and (<= 0 __i) (< __i {})) (= (select {} __i) (select {} __i))))",
                lx, x.term, y.term
            )),
            _ => hasil.push(self.banding_buram()),
        }
        match hasil.len() {
            0 => "true".into(),
            1 => hasil.remove(0),
            _ => format!("(and {})", hasil.join(" ")),
        }
    }

    /// Tipe yang nilainya satu bilangan atau logika SMT.
    pub(super) fn skalar_smt(&self, t: &Ty) -> bool {
        yg_bulat(t) || bool_ty(t) || self.banyak_varian(t).is_some()
    }

    /// Nilai `nama` sesudah percabangan: `a` bila `k`, selain itu `b`.
    pub(super) fn gabung_nilai(
        &mut self,
        nama: &str,
        k: &str,
        a: &Nl,
        b: &Nl,
        fakta: &mut Vec<String>,
    ) -> Nl {
        if a.isi.is_some() || b.isi.is_some() {
            let (mut isi, lain) = (Isi::dari(a), Isi::dari(b));
            let seasal = match (&isi.dasar, &lain.dasar) {
                (Some(x), Some(y)) => x.term == y.term && x.rentang == y.rentang,
                (None, None) => true,
                _ => false,
            };
            if !seasal || isi.varian != lain.varian {
                let (a, b) = (self.jadikan_utuh(a), self.jadikan_utuh(b));
                return self.gabung_nilai(nama, k, &a, &b, fakta);
            }
            // Hanya bagian yang berbeda yang digabung.
            let varian = isi.varian;
            for f in Peta::beda(&isi.medan, &lain.medan) {
                let mut baca = |n: &Nl| match varian {
                    Some(v) => self.muatan(n, v, f.parse().ok()?),
                    None => self.medan(n, &f),
                };
                if let (Some(x), Some(y)) = (baca(a), baca(b)) {
                    let nama = match varian {
                        Some(_) => "muatan",
                        None => &f,
                    };
                    let n = self.gabung_nilai(nama, k, &x, &y, fakta);
                    isi.medan.insert(f, n);
                }
            }
            let muat = a.rentang.is_none() && b.rentang.is_none();
            return self.terurai(a.ty.clone(), isi, muat);
        }
        let term = if a.term == b.term {
            a.term.clone()
        } else {
            let ite = format!("(ite {} {} {})", k, a.term, b.term);
            self.definisi(nama, &a.ty, ite)
        };
        let rentang = match self.bertingkat(&a.ty) {
            true => a.rentang.or(b.rentang),
            false if a.ty == b.ty => rentang_hull(a.batas(), b.batas()),
            false => None,
        };
        let panjang = self.gabung_panjang(nama, k, a, b, fakta);
        Nl::baru(term, a.ty.clone())
            .berpanjang(panjang)
            .berentang(rentang)
    }

    fn gabung_panjang(
        &mut self,
        nama: &str,
        k: &str,
        a: &Nl,
        b: &Nl,
        fakta: &mut Vec<String>,
    ) -> Option<String> {
        if let (Ty::Array(_, n), _) | (_, Ty::Array(_, n)) = (&a.ty, &b.ty) {
            if a.panjang.is_none() || b.panjang.is_none() {
                return Some(n.to_string());
            }
        }
        // Panjang irisan yang belum diketahui: sembarang.
        let mut panjang = |n: &Nl| match (&n.panjang, &n.ty) {
            (Some(p), _) => Some(p.clone()),
            (None, Ty::Irisan(_)) => {
                let l = self.segar(&format!("{}__gabung", nama), &Ty::Bil);
                fakta.push(rentang_panjang(&l));
                Some(l)
            }
            _ => None,
        };
        let (pa, pb) = (panjang(a)?, panjang(b)?);
        if pa == pb {
            return Some(pa);
        }
        let ite = format!("(ite {} {} {})", k, pa, pb);
        Some(self.definisi(&format!("{}_panjang", nama), &Ty::Bil, ite))
    }
}
