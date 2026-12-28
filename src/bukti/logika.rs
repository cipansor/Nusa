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
//! * Fungsi murni lain (memakai loop, `Daftar`, …) hanya diketahui selalu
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
    /// Parameter yang tampaknya mengecil: bilangan, atau bagian dari struk
    /// atau enumerasi rekursif.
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
    /// Ada ukuran di kelompoknya yang berupa besarnya sebuah pohon.
    pub(super) struktural: bool,
    /// Semua masukan yang memenuhi `perlu`, bila sedikit.
    pub(super) kecil: Option<Rentang>,
}

impl Info {
    /// Badannya dibuktikan sebagai definisi.
    pub(super) fn matematis(&self) -> bool {
        self.dipakai && self.definisi.is_ok()
    }

    /// Definisinya punya sesuatu yang perlu dibuktikan sendiri.
    pub(super) fn dibuktikan(&self, f: &Fungsi) -> bool {
        self.matematis() && (self.rekursif || !f.jamin.is_empty())
    }

    /// `jamin`-nya berlaku untuk nilai matematisnya.
    pub(super) fn jamin_matematis(&self) -> bool {
        self.matematis() && !self.sebagian
    }

    /// Nilai matematisnya terbukti muat di tipenya. Hanya struk, enumerasi,
    /// dan larik yang diperiksa: bilangan di kontrak dihitung tanpa batas.
    pub(super) fn hasil_muat(&self, f: &Fungsi) -> bool {
        self.dibuktikan(f) && !self.sebagian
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
pub(super) fn mencapai(sisi: &[Vec<usize>], awal: Vec<bool>) -> Vec<bool> {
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

pub(super) fn telaah(
    prog: &Prog,
    sema: &Sema,
    indeks: &HashMap<String, usize>,
    bentuk: &Bentuk,
) -> Vec<Info> {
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
                && f.hasil != Ty::Kosong
                && termodel(bentuk, &f.hasil)
                && f.params.iter().all(|p| termodel(bentuk, &p.ty))
        })
        .collect();
    let mut info: Vec<Info> = Vec::with_capacity(prog.fungsi.len());
    let kelompok_jalan = graf::komponen(&jalan);
    for (i, f) in prog.fungsi.iter().enumerate() {
        let mut p = PeriksaBadan {
            sema,
            indeks,
            bentuk,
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
            dipakai: f.lemma || !f.susut.is_empty() || tabel_sendiri(sema, bentuk, indeks, f, i),
            kelompok: 0,
            kelompok_jalan: kelompok_jalan[i],
            rekursif: false,
            ukuran: Ukuran::Tidak,
            struktural: false,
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
            _ if siklus[i] => dugaan(sema, bentuk, indeks, f, i).1,
            _ => Ukuran::Tidak,
        };
        if info[i].matematis() && siklus[i] {
            info[i].kecil = domain_kecil(f);
        }
    }
    let mut struktural = vec![false; info.len()];
    for (i, f) in info.iter().zip(&prog.fungsi) {
        if let Ukuran::Param(p) = i.ukuran {
            struktural[i.kelompok] |= bentuk::bertingkat(sema, &f.params[p].ty);
        }
    }
    for i in &mut info {
        i.struktural = struktural[i.kelompok];
    }
    info
}

/// Nilai yang seluruh isinya ada di dalam sukunya: suku yang sama berarti isi
/// yang sama. Irisan hanya di lapis terluar, karena panjangnya disertakan.
fn termodel(bentuk: &Bentuk, t: &Ty) -> bool {
    fn tetap(bentuk: &Bentuk, t: &Ty) -> bool {
        match lihat(t) {
            Ty::Array(d, _) => tetap(bentuk, d),
            t => bentuk.terlacak(t),
        }
    }
    match lihat(t) {
        Ty::Irisan(d) => tetap(bentuk, d),
        t => tetap(bentuk, t),
    }
}

/// Apakah sebuah badan fungsi berupa definisi.
struct PeriksaBadan<'a> {
    sema: &'a Sema,
    indeks: &'a HashMap<String, usize>,
    bentuk: &'a Bentuk,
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
            Stmt::Cocok {
                nilai,
                kasus,
                lainnya,
                ..
            } => {
                self.dilihat(nilai)?;
                let semua = kasus.iter().map(|k| &k.badan).chain(lainnya);
                semua.into_iter().try_for_each(|b| self.blok(b))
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
        if !termodel(self.bentuk, t) {
            return Err(LAIN);
        }
        match &e.kind {
            ExprKind::Bil(_)
            | ExprKind::Huruf(_)
            | ExprKind::Log(_)
            | ExprKind::Teks(_)
            | ExprKind::Var(_) => Ok(()),
            ExprKind::Varian { muatan, .. } => muatan.iter().try_for_each(|m| self.ekspresi(m)),
            ExprKind::StrukLit { medan, .. } => {
                medan.iter().try_for_each(|(_, m)| self.ekspresi(m))
            }
            ExprKind::Alamat { ubah: false, dasar } => self.dilihat(dasar),
            ExprKind::Medan { dasar, .. } => self.dilihat(dasar),
            ExprKind::Biner(BinOp::GeserKiri | BinOp::GeserKanan, ..) => {
                Err("badannya memakai operator geser")
            }
            ExprKind::Indeks { dasar, indeks } => {
                self.dilihat(dasar)?;
                self.ekspresi(indeks)
            }
            ExprKind::Biner(_, a, b) => {
                self.ekspresi(a)?;
                self.ekspresi(b)
            }
            ExprKind::Uner(_, a) | ExprKind::Sebagai { nilai: a, .. } => self.ekspresi(a),
            ExprKind::Jika(p) => {
                self.ekspresi(&p.kond)?;
                self.cabang(&p.maka)?;
                self.cabang(&p.lain)
            }
            ExprKind::Cocok(p) => {
                self.dilihat(&p.nilai)?;
                p.blok().try_for_each(|b| self.cabang(b))
            }
            ExprKind::Panggil { args, .. } => {
                let boleh = match self.sema.panggil.get(&e.id) {
                    Some(Panggilan::Fungsi(n)) => {
                        self.indeks.get(n).is_some_and(|&i| self.murni[i])
                    }
                    Some(Panggilan::Bawaan(n)) if n == "panjang" => {
                        return args.iter().try_for_each(|a| self.dilihat(a));
                    }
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

    /// `e` hanya dibaca isinya: dasar `e.x`, `e[i]`, atau `cocok e`.
    fn dilihat(&mut self, e: &Expr) -> Result<(), &'static str> {
        match &e.kind {
            ExprKind::Var(_) => Ok(()),
            ExprKind::Alamat { ubah: false, dasar } => self.dilihat(dasar),
            _ => self.ekspresi(e),
        }
    }

    fn cabang(&mut self, b: &Block) -> Result<(), &'static str> {
        match &b.nilai {
            Some(n) if b.stmts.is_empty() => self.ekspresi(n),
            _ => Err("cabang `jika` atau `cocok` di dalam ekspresinya berisi pernyataan"),
        }
    }
}

/// Fungsi rekursif yang seluruh nilainya dapat dihitung, mis. faktorial
/// sampai 20. Tabelnya membuktikan perkaliannya tidak luber, walau fungsinya
/// tidak disebut di kontrak.
fn tabel_sendiri(
    sema: &Sema,
    bentuk: &Bentuk,
    indeks: &HashMap<String, usize>,
    f: &Fungsi,
    diri: usize,
) -> bool {
    domain_kecil(f).is_some() && dugaan(sema, bentuk, indeks, f, diri).0 == MENGECIL
}

/// Panggilannya berbentuk `n - k`, `n / k`, atau `… % k`.
const MENGECIL: u8 = 2;
/// Struk atau enumerasi rekursif yang diganti isi variabel atau medan lain,
/// biasanya bagiannya.
const BAGIAN: u8 = 3;

/// Parameter yang tampaknya mengecil di setiap panggilan `f` ke dirinya
/// sendiri. Hanya dugaan: pengecilannya sendiri selalu dibuktikan.
/// Hasilnya disertai tingkat keyakinannya.
fn dugaan(
    sema: &Sema,
    bentuk: &Bentuk,
    indeks: &HashMap<String, usize>,
    f: &Fungsi,
    diri: usize,
) -> (u8, Ukuran) {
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
        let sendiri = |e: &Expr| matches!(&e.kind, ExprKind::Var(n) if *n == p.nama);
        let bulat = |args: &&[Expr]| match args.get(i).map(|a| (a, &a.kind)) {
            Some((a, _)) if sendiri(a) => 0,
            Some((_, ExprKind::Biner(BinOp::Sisa, ..))) => MENGECIL,
            Some((_, ExprKind::Biner(BinOp::Kurang | BinOp::Bagi, a, _))) if sendiri(a) => MENGECIL,
            _ => 1,
        };
        let bagian = |args: &&[Expr]| match args.get(i).map(|a| (a, &a.kind)) {
            Some((_, ExprKind::Alamat { dasar, .. })) if sendiri(dasar) => 0,
            Some((a, _)) if sendiri(a) => 0,
            Some((_, ExprKind::Var(_) | ExprKind::Medan { .. } | ExprKind::Alamat { .. })) => {
                BAGIAN
            }
            _ => 1,
        };
        let semua = panggilan.iter();
        match yg_bulat(&p.ty) {
            true => semua.map(bulat).min().unwrap_or(1),
            false => semua.map(bagian).min().unwrap_or(1),
        }
    };
    let mut terbaik = (0, Ukuran::Tidak);
    for (i, p) in f.params.iter().enumerate() {
        if yg_bulat(&p.ty) || bentuk.rekursif(&p.ty) {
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
        env: Env::default(),
        pc: Pc::default(),
        hidup: true,
    };
    let nilai = Nl::baru(String::new(), p.ty.clone());
    j.env.setel(p.nama.clone(), nilai);
    for e in &f.perlu {
        persempit(&mut j, e, true);
    }
    let (lo, hi) = j.env.get(&p.nama)?.batas()?;
    (hi.checked_sub(lo)? < DOMAIN_KECIL).then_some((lo, hi))
}
