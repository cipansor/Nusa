//! Fungsi yang disebut di dalam kontrak, dan urutan pembuktiannya.
//!
//! Kontrak tidak dijalankan, jadi `f(x)` di dalamnya berarti nilai
//! *matematis* `f`: fungsi total atas bilangan bulat tanpa batas. Verifier
//! hanya mempercayai fakta tentang nilai itu yang dibuktikannya sendiri:
//!
//! * Fungsi murni yang badannya berupa ekspresi (`tetap`, `jika`, `kembali`,
//!   rekursi) memiliki *definisi*: `f(x)` sama dengan isi badannya. Definisi
//!   rekursif hanya bermakna bila rekursinya berakhir, jadi setiap panggilan
//!   rekursifnya menjadi tugas "ukurannya berkurang" (lihat [`Ukuran`]).
//! * Fungsi murni lain (memakai loop, `cocok`, …) hanya diketahui selalu
//!   memberi hasil sama untuk argumen sama. `jamin`-nya tidak dipakai di
//!   kontrak lain: ia berlaku bila fungsinya selesai, dan itu tidak
//!   dibuktikan.
//! * Fungsi yang membaca masukan tidak diketahui apa-apanya.
//!
//! Fungsi berdefinisi dan lemma dibuktikan menurut urutan: yang dipakai
//! lebih dulu. Di dalam satu kelompok yang saling memanggil, fakta tentang
//! yang lain hanya berlaku untuk ukuran yang lebih kecil. Itulah induksinya.

use super::*;
use crate::graf;
use crate::sistem::Sistem;

/// Fungsi yang lebih besar dari ini (banyaknya simpul ekspresi) tidak dibuka
/// definisinya.
const BATAS_DEFINISI: u32 = 1024;
/// Domain fungsi rekursif satu parameter yang seluruh nilainya dihitung.
const DOMAIN_KECIL: i128 = 128;

/// Ukuran yang harus berkurang pada panggilan rekursif.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Ukuran {
    /// Klausa `susut`.
    Ditulis,
    /// Parameter bilangan yang tampaknya mengecil.
    Param(usize),
    Tidak,
}

pub(super) struct Info {
    /// Hasilnya hanya bergantung pada argumennya, dan semuanya dimodelkan.
    pub(super) murni: bool,
    /// Badannya definisi nilainya; bila tidak, alasannya.
    pub(super) definisi: Result<(), &'static str>,
    /// Definisinya (atau yang dipakainya) memakai `gagal`, `tegas`, atau
    /// fungsi tanpa definisi. `jamin`-nya hanya berlaku bila fungsinya
    /// benar-benar selesai, bukan untuk nilai matematisnya.
    pub(super) sebagian: bool,
    /// Disebut di kontrak (langsung atau lewat definisi lain).
    pub(super) dipakai: bool,
    /// Kelompok yang saling memanggil. Yang dipakai bernomor lebih kecil.
    pub(super) kelompok: usize,
    /// Kelompok rekursi saat program berjalan.
    pub(super) kelompok_jalan: usize,
    pub(super) rekursif: bool,
    pub(super) ukuran: Ukuran,
    /// Semua masukan yang memenuhi `perlu`, bila sedikit.
    pub(super) kecil: Option<Rentang>,
}

impl Info {
    /// Badannya dibuktikan sebagai definisi.
    pub(super) fn matematis(&self) -> bool {
        self.dipakai && self.definisi.is_ok()
    }

    /// `jamin`-nya berlaku untuk nilai matematisnya.
    pub(super) fn jamin_matematis(&self) -> bool {
        self.matematis() && !self.sebagian
    }
}

/// Fungsi yang disebut sebuah fungsi, menurut tempatnya.
#[derive(Default)]
struct Sebutan {
    jalan: Vec<usize>,
    kontrak: Vec<usize>,
    lemma: Vec<usize>,
    /// Yang menentukan domain dan ukurannya: `perlu` dan `susut`.
    syarat: Vec<usize>,
    /// Membaca masukan atau memanggil lewat nilai.
    tak_tentu: bool,
}

struct Pengumpul<'a> {
    sema: &'a Sema,
    indeks: &'a HashMap<String, usize>,
    isi: Sebutan,
}

impl Pengumpul<'_> {
    fn fungsi(mut self, f: &Fungsi) -> Sebutan {
        for e in f.perlu.iter().chain(&f.susut) {
            self.ekspresi(e, true);
        }
        self.isi.syarat = self.isi.kontrak.clone();
        for e in &f.jamin {
            self.ekspresi(e, true);
        }
        self.blok(&f.badan, f.lemma);
        self.isi
    }

    fn blok(&mut self, b: &Block, kontrak: bool) {
        for s in &b.stmts {
            match s {
                Stmt::Ekspresi(e) if self.sema.panggil_lemma(e) => self.ekspresi(e, true),
                Stmt::Selama {
                    kond: a, invarian, ..
                }
                | Stmt::UntukIsi {
                    wadah: a, invarian, ..
                } => {
                    self.ekspresi(a, kontrak);
                    invarian.iter().for_each(|i| self.ekspresi(i, true));
                }
                Stmt::UntukRentang {
                    dari,
                    sampai,
                    invarian,
                    ..
                } => {
                    self.ekspresi(dari, kontrak);
                    self.ekspresi(sampai, kontrak);
                    invarian.iter().for_each(|i| self.ekspresi(i, true));
                }
                lain => lain.ekspresi_langsung(&mut |e| self.ekspresi(e, kontrak)),
            }
            s.blok_langsung(&mut |b| self.blok(b, kontrak));
        }
        if let Some(n) = &b.nilai {
            self.ekspresi(n, kontrak);
        }
    }

    fn ekspresi(&mut self, e: &Expr, kontrak: bool) {
        let mut blok = Vec::new();
        e.telusuri_dangkal(&mut |x| self.simpul(x, kontrak), &mut |b| blok.push(b));
        for b in blok {
            self.blok(b, kontrak);
        }
    }

    fn simpul(&mut self, e: &Expr, kontrak: bool) {
        self.isi.tak_tentu |=
            matches!(e.kind, ExprKind::PanggilNilai { .. } | ExprKind::Closure(_))
                || self.sema.fungsi_nilai.contains_key(&e.id);
        let tujuan = |n: &String| self.indeks.get(n).copied();
        match self.sema.panggil.get(&e.id) {
            Some(Panggilan::Fungsi(n)) => {
                let ke = match kontrak {
                    true => &mut self.isi.kontrak,
                    false => &mut self.isi.jalan,
                };
                ke.extend(tujuan(n));
            }
            Some(Panggilan::Lemma(n)) => self.isi.lemma.extend(tujuan(n)),
            Some(Panggilan::Bawaan(n)) => self.isi.tak_tentu |= Sistem::dari_nama(n).is_some(),
            Some(Panggilan::Nilai) => self.isi.tak_tentu = true,
            Some(Panggilan::Pustaka(_)) | None => {}
        }
    }
}

/// Simpul yang mencapai salah satu `awal` lewat `sisi`.
fn mencapai(sisi: &[Vec<usize>], awal: Vec<bool>) -> Vec<bool> {
    let mut balik = vec![Vec::new(); sisi.len()];
    for (v, ke) in sisi.iter().enumerate() {
        for &w in ke {
            balik[w].push(v);
        }
    }
    let mut capai = awal;
    let mut antre: Vec<usize> = (0..sisi.len()).filter(|&v| capai[v]).collect();
    while let Some(v) = antre.pop() {
        for &w in &balik[v] {
            if !std::mem::replace(&mut capai[w], true) {
                antre.push(w);
            }
        }
    }
    capai
}

pub(super) fn telaah(prog: &Prog, sema: &Sema, indeks: &HashMap<String, usize>) -> Vec<Info> {
    let sebutan: Vec<Sebutan> = prog
        .fungsi
        .iter()
        .map(|f| {
            let isi = Sebutan::default();
            Pengumpul { sema, indeks, isi }.fungsi(f)
        })
        .collect();
    let jalan: Vec<Vec<usize>> = sebutan.iter().map(|s| s.jalan.clone()).collect();
    let tak_tentu = (sebutan.iter().zip(&prog.fungsi))
        .map(|(s, f)| s.tak_tentu || f.luar)
        .collect();
    let tak_tentu = mencapai(&jalan, tak_tentu);
    let murni: Vec<bool> = (prog.fungsi.iter().zip(&tak_tentu))
        .map(|(f, tak_tentu)| {
            !tak_tentu
                && !f.lemma
                && boleh_verifikasi(&f.hasil)
                && skalar(sema, &f.hasil)
                && f.params
                    .iter()
                    .all(|p| boleh_verifikasi(&p.ty) && (skalar(sema, &p.ty) || wadah(sema, &p.ty)))
        })
        .collect();
    let mut info: Vec<Info> = Vec::with_capacity(prog.fungsi.len());
    let kelompok_jalan = graf::komponen(&jalan);
    for (i, f) in prog.fungsi.iter().enumerate() {
        let mut p = PeriksaBadan {
            sema,
            indeks,
            murni: &murni,
            sebagian: false,
        };
        let definisi = match () {
            _ if f.lemma => Err("lemma tidak punya nilai"),
            _ if tak_tentu[i] => Err("hasilnya tidak hanya bergantung pada argumennya"),
            _ if !murni[i] => Err("tipe parameter atau hasilnya belum dimodelkan"),
            _ if f.nomor.1 - f.nomor.0 > BATAS_DEFINISI => Err("badannya terlalu panjang"),
            _ => p.blok(&f.badan),
        };
        info.push(Info {
            murni: murni[i],
            definisi,
            sebagian: p.sebagian,
            dipakai: f.lemma || !f.susut.is_empty() || tabel_sendiri(sema, indeks, f, i),
            kelompok: 0,
            kelompok_jalan: kelompok_jalan[i],
            rekursif: false,
            ukuran: Ukuran::Tidak,
            kecil: None,
        });
    }
    // Sisi pembuktian: yang faktanya dipakai untuk membuktikan `i`.
    let sisi_bukti = |i: usize, info: &[Info]| -> Vec<usize> {
        if !prog.fungsi[i].lemma && info[i].definisi.is_err() {
            return Vec::new();
        }
        let s = &sebutan[i];
        s.jalan
            .iter()
            .chain(&s.kontrak)
            .chain(&s.lemma)
            .copied()
            .collect()
    };
    let mut antre: Vec<usize> = (0..info.len()).filter(|&i| info[i].dipakai).collect();
    for s in &sebutan {
        for &k in &s.kontrak {
            if !std::mem::replace(&mut info[k].dipakai, true) {
                antre.push(k);
            }
        }
    }
    while let Some(i) = antre.pop() {
        for k in sisi_bukti(i, &info) {
            if !std::mem::replace(&mut info[k].dipakai, true) {
                antre.push(k);
            }
        }
    }
    let sisi: Vec<Vec<usize>> = (0..info.len())
        .map(|i| match info[i].dipakai {
            true => sisi_bukti(i, &info),
            false => Vec::new(),
        })
        .collect();
    let sebagian = (info.iter())
        .map(|i| i.sebagian || i.definisi.is_err())
        .collect();
    for (i, s) in mencapai(&jalan, sebagian).into_iter().enumerate() {
        info[i].sebagian = s;
    }
    let kelompok = graf::komponen(&sisi);
    let siklus = graf::dalam_siklus(&sisi);
    for (i, f) in prog.fungsi.iter().enumerate() {
        info[i].kelompok = kelompok[i];
        info[i].rekursif = siklus[i];
        // Domain dan ukuran harus sudah diketahui sebelum nilainya dihitung.
        // Kalau tidak, dua fungsi dapat saling menyangkal lewat `perlu`-nya.
        let melingkar =
            (sebutan[i].syarat.iter()).any(|&k| siklus[i] && kelompok[k] == kelompok[i]);
        if melingkar && info[i].definisi.is_ok() {
            info[i].definisi = Err("`perlu` atau `susut`-nya bergantung pada fungsi itu sendiri");
        }
        info[i].ukuran = match () {
            _ if melingkar => Ukuran::Tidak,
            _ if !f.susut.is_empty() => Ukuran::Ditulis,
            _ if siklus[i] => dugaan(sema, indeks, f, i).1,
            _ => Ukuran::Tidak,
        };
        if info[i].matematis() && siklus[i] {
            info[i].kecil = domain_kecil(f);
        }
    }
    info
}

fn skalar(sema: &Sema, t: &Ty) -> bool {
    match t {
        Ty::Nama(n) => sema.enumerasi.get(n).is_some_and(|e| !e.bermuatan),
        t => yg_bulat(t) || bool_ty(t),
    }
}

/// Larik atau irisan yang panjang semua lapis dalamnya tetap.
fn wadah(sema: &Sema, t: &Ty) -> bool {
    fn tetap(sema: &Sema, t: &Ty) -> bool {
        match t {
            Ty::Array(d, _) => tetap(sema, d),
            t => skalar(sema, t),
        }
    }
    match t {
        Ty::Array(d, _) | Ty::Irisan(d) => tetap(sema, d),
        _ => false,
    }
}

/// Apakah sebuah badan fungsi berupa definisi.
struct PeriksaBadan<'a> {
    sema: &'a Sema,
    indeks: &'a HashMap<String, usize>,
    murni: &'a [bool],
    sebagian: bool,
}

impl PeriksaBadan<'_> {
    fn blok(&mut self, b: &Block) -> Result<(), &'static str> {
        b.stmts.iter().try_for_each(|s| self.pernyataan(s))
    }

    fn pernyataan(&mut self, s: &Stmt) -> Result<(), &'static str> {
        match s {
            Stmt::Ikat { nilai, .. } => self.ekspresi(nilai),
            Stmt::Kembali(Some(e), _) => self.ekspresi(e),
            Stmt::Jika {
                kond, maka, lain, ..
            } => {
                self.ekspresi(kond)?;
                self.blok(maka)?;
                lain.iter().try_for_each(|b| self.blok(b))
            }
            Stmt::Blok(b) => self.blok(b),
            // Tidak mengubah nilai yang dikembalikan.
            s if self.sema.hanya_bukti(s) => Ok(()),
            // Kondisinya tetap dijalankan, jadi rekursi di dalamnya harus
            // mengecil juga.
            Stmt::Tegas { kond, pesan, .. } => {
                self.sebagian = true;
                self.ekspresi(kond)?;
                self.pesan(pesan.as_ref())
            }
            Stmt::Ekspresi(e) if e.panggil_gagal() => {
                self.sebagian = true;
                match &e.kind {
                    ExprKind::Panggil { args, .. } => self.pesan(args.first()),
                    _ => Ok(()),
                }
            }
            Stmt::Selama { .. } | Stmt::UntukRentang { .. } | Stmt::UntukIsi { .. } => {
                Err("badannya memakai loop")
            }
            Stmt::Tugas { .. } => Err("badannya mengubah variabel"),
            Stmt::Cocok { .. } => Err("badannya memakai `cocok`"),
            _ => Err("badannya memakai pernyataan yang tidak dimodelkan"),
        }
    }

    fn pesan(&self, p: Option<&Expr>) -> Result<(), &'static str> {
        match p.is_none_or(Expr::tanpa_panggilan) {
            true => Ok(()),
            false => Err("pesan `tegas` atau `gagal`-nya memanggil fungsi"),
        }
    }

    fn ekspresi(&mut self, e: &Expr) -> Result<(), &'static str> {
        const LAIN: &str = "badannya memakai nilai yang belum dimodelkan";
        let t = self.sema.tipe.get(&e.id).ok_or(LAIN)?;
        if !skalar(self.sema, t) && !wadah(self.sema, t) {
            return Err(LAIN);
        }
        match &e.kind {
            ExprKind::Bil(_) | ExprKind::Huruf(_) | ExprKind::Log(_) | ExprKind::Var(_) => Ok(()),
            ExprKind::Varian { muatan, .. } if muatan.is_empty() => Ok(()),
            ExprKind::Biner(BinOp::GeserKiri | BinOp::GeserKanan, ..) => {
                Err("badannya memakai operator geser")
            }
            ExprKind::Biner(_, a, b)
            | ExprKind::Indeks {
                dasar: a,
                indeks: b,
            } => {
                self.ekspresi(a)?;
                self.ekspresi(b)
            }
            ExprKind::Uner(_, a) | ExprKind::Sebagai { nilai: a, .. } => self.ekspresi(a),
            ExprKind::Jika(p) => {
                self.ekspresi(&p.kond)?;
                self.cabang(&p.maka)?;
                self.cabang(&p.lain)
            }
            ExprKind::Cocok(_) => Err("badannya memakai `cocok`"),
            ExprKind::Panggil { args, .. } => {
                let boleh = match self.sema.panggil.get(&e.id) {
                    Some(Panggilan::Fungsi(n)) => {
                        self.indeks.get(n).is_some_and(|&i| self.murni[i])
                    }
                    Some(Panggilan::Bawaan(n)) => n == "panjang",
                    _ => false,
                };
                if !boleh {
                    return Err("badannya memanggil fungsi yang belum dimodelkan");
                }
                args.iter().try_for_each(|a| self.ekspresi(a))
            }
            _ => Err(LAIN),
        }
    }

    fn cabang(&mut self, b: &Block) -> Result<(), &'static str> {
        match &b.nilai {
            Some(n) if b.stmts.is_empty() => self.ekspresi(n),
            _ => Err("cabang `jika` di dalam ekspresinya berisi pernyataan"),
        }
    }
}

/// Fungsi rekursif yang seluruh nilainya dapat dihitung, mis. faktorial
/// sampai 20. Tabelnya membuktikan perkaliannya tidak luber, walau fungsinya
/// tidak disebut di kontrak.
fn tabel_sendiri(sema: &Sema, indeks: &HashMap<String, usize>, f: &Fungsi, diri: usize) -> bool {
    domain_kecil(f).is_some() && dugaan(sema, indeks, f, diri).0 == MENGECIL
}

/// Panggilannya berbentuk `n - k`, `n / k`, atau `… % k`.
const MENGECIL: u8 = 2;

/// Parameter yang tampaknya mengecil di setiap panggilan `f` ke dirinya
/// sendiri. Hanya dugaan: pengecilannya sendiri selalu dibuktikan.
/// Hasilnya disertai tingkat keyakinannya.
fn dugaan(sema: &Sema, indeks: &HashMap<String, usize>, f: &Fungsi, diri: usize) -> (u8, Ukuran) {
    let mut panggilan: Vec<&[Expr]> = Vec::new();
    kumpul_panggilan(&f.badan, &mut |e, args| {
        let (Some(Panggilan::Fungsi(n)) | Some(Panggilan::Lemma(n))) = sema.panggil.get(&e.id)
        else {
            return;
        };
        if indeks.get(n) == Some(&diri) {
            panggilan.push(args);
        }
    });
    let nilai = |i: usize, p: &Param| {
        let satu = |args: &&[Expr]| match args.get(i).map(|a| &a.kind) {
            Some(ExprKind::Var(n)) if *n == p.nama => 0,
            Some(ExprKind::Biner(BinOp::Sisa, ..)) => MENGECIL,
            Some(ExprKind::Biner(BinOp::Kurang | BinOp::Bagi, a, _)) if matches!(&a.kind, ExprKind::Var(n) if *n == p.nama) => {
                MENGECIL
            }
            _ => 1,
        };
        panggilan.iter().map(satu).min().unwrap_or(1)
    };
    let mut terbaik = (0, Ukuran::Tidak);
    for (i, p) in f.params.iter().enumerate() {
        if yg_bulat(&p.ty) {
            let n = nilai(i, p);
            if n > terbaik.0 {
                terbaik = (n, Ukuran::Param(i));
            }
        }
    }
    terbaik
}

fn kumpul_panggilan<'a>(b: &'a Block, f: &mut dyn FnMut(&'a Expr, &'a [Expr])) {
    let mut anak = Vec::new();
    let mut ekspresi = |e: &'a Expr| {
        e.telusuri_dangkal(
            &mut |x| {
                if let ExprKind::Panggil { args, .. } = &x.kind {
                    f(x, args);
                }
            },
            &mut |b| anak.push(b),
        )
    };
    for s in &b.stmts {
        s.ekspresi_langsung(&mut ekspresi);
    }
    if let Some(n) = &b.nilai {
        ekspresi(n);
    }
    for s in &b.stmts {
        s.blok_langsung(&mut |b| anak.push(b));
    }
    for b in anak {
        kumpul_panggilan(b, f);
    }
}

/// Rentang parameter tunggal `f` menurut `perlu`-nya, bila sempit.
fn domain_kecil(f: &Fungsi) -> Option<Rentang> {
    let [p] = &f.params[..] else {
        return None;
    };
    if !yg_bulat(&p.ty) {
        return None;
    }
    let mut j = Jalur {
        env: Env::new(),
        pc: Pc::default(),
        hidup: true,
    };
    let nilai = Nl {
        term: String::new(),
        ty: p.ty.clone(),
        panjang: None,
        rentang: None,
    };
    j.env.insert(p.nama.clone(), nilai);
    for e in &f.perlu {
        persempit(&mut j, e, true);
    }
    let (lo, hi) = j.env.get(&p.nama)?.batas()?;
    (hi.checked_sub(lo)? < DOMAIN_KECIL).then_some((lo, hi))
}
