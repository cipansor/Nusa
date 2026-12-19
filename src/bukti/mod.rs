//! Verifikasi formal: membangkitkan kondisi verifikasi (VC) dari kontrak
//! `perlu`/`jamin`/`invarian`/`tegas` dan pemeriksaan keamanan (batas indeks,
//! luber bilangan, bagi nol), lalu memeriksanya dengan Z3 melalui SMT-LIB2.

use crate::analisis::{Panggilan, Sema};
use crate::sintaks::ast::*;
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::process::{Command, Stdio};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Hasil {
    Terbukti,
    Gagal,
    TidakDiketahui,
}

pub struct Tugas {
    pub deskripsi: String,
    pub baris: u32,
    pub hasil: Hasil,
    pub model: Option<String>,
}

pub struct HasilFungsi {
    pub nama: String,
    pub tugas: Vec<Tugas>,
    pub dilewati: Option<String>,
    pub catatan: Vec<String>,
}

pub struct Laporan {
    pub fungsi: Vec<HasilFungsi>,
    pub terbukti: usize,
    pub gagal: usize,
    pub tidak_diketahui: usize,
    pub dilewati: usize,
}

impl Laporan {
    /// Benar bila semua tugas terbukti dan tidak ada fungsi yang dilewati.
    pub fn semua_terbukti(&self) -> bool {
        self.gagal == 0 && self.tidak_diketahui == 0 && self.dilewati == 0
    }

    pub fn cetak(&self) {
        outln!("verifikasi formal Nusa (SMT-LIB2 + Z3)");
        for f in &self.fungsi {
            if let Some(alasan) = &f.dilewati {
                outln!("  [lewat] {}: {}", f.nama, alasan);
                continue;
            }
            if f.tugas.is_empty() && f.catatan.is_empty() {
                outln!("  [ok]    {}: tidak ada tugas", f.nama);
                continue;
            }
            outln!(
                "  [{}] {}",
                if f.tugas.iter().all(|t| t.hasil == Hasil::Terbukti) {
                    "ok"
                } else {
                    "!!"
                },
                f.nama
            );
            for c in &f.catatan {
                outln!("          catatan: {}", c);
            }
            for t in &f.tugas {
                let label = match t.hasil {
                    Hasil::Terbukti => "terbukti ",
                    Hasil::Gagal => "TAK TERBUKTI",
                    Hasil::TidakDiketahui => "tidak tahu",
                };
                outln!("          {} baris {:<4} {}", label, t.baris, t.deskripsi);
                if let Some(m) = &t.model {
                    if t.hasil != Hasil::Terbukti {
                        outln!("                    contoh penyangkal: {}", m);
                    }
                }
            }
        }
        outln!(
            "ringkasan: {} tugas, {} terbukti, {} tak terbukti, {} tidak diketahui, {} fungsi dilewati",
            self.terbukti + self.gagal + self.tidak_diketahui,
            self.terbukti,
            self.gagal,
            self.tidak_diketahui,
            self.dilewati
        );
    }
}

#[derive(Clone)]
struct Nl {
    term: String,
    ty: Ty,
    panjang: Option<String>,
    /// Nilai eksak bila diketahui; `None` berarti simbol/ekspresi simbolik.
    konstan: Option<i128>,
}

type Env = HashMap<String, Nl>;

struct Vc<'a> {
    sema: &'a Sema,
    prog: &'a Prog,
    fungsi: &'a Fungsi,
    decl: Vec<String>,
    tugas: Vec<Tugas>,
    catatan: Vec<String>,
    versi: HashMap<String, u32>,
    spek: bool,
    lewat: Option<String>,
    pulih: Vec<Vec<(String, Option<Nl>)>>,
    bayang: Vec<HashSet<String>>,
    param_nilai: HashMap<String, Nl>,
    kontrak_aktif: Vec<String>,
    unroll_budget: usize,
}

pub fn periksa(prog: &Prog, sema: &Sema, _berkas: &str) -> Laporan {
    let mut lap = Laporan {
        fungsi: Vec::new(),
        terbukti: 0,
        gagal: 0,
        tidak_diketahui: 0,
        dilewati: 0,
    };
    for f in &prog.fungsi {
        if f.luar {
            continue;
        }
        let mut alasan = None;
        for p in &f.params {
            if !boleh_verifikasi(&p.ty) {
                alasan = Some(format!(
                    "parameter `{}` bertipe `{}` belum dimodelkan",
                    p.nama,
                    p.ty.sebutan()
                ));
            }
        }
        if !boleh_verifikasi(&f.hasil) {
            alasan = Some(format!(
                "tipe hasil `{}` belum dimodelkan",
                f.hasil.sebutan()
            ));
        }
        if let Some(a) = &alasan {
            lap.fungsi.push(HasilFungsi {
                nama: f.nama.clone(),
                tugas: vec![],
                dilewati: Some(a.clone()),
                catatan: vec![],
            });
            lap.dilewati += 1;
            continue;
        }
        let mut vc = Vc {
            sema,
            prog,
            fungsi: f,
            decl: Vec::new(),
            tugas: Vec::new(),
            catatan: Vec::new(),
            versi: HashMap::new(),
            spek: false,
            lewat: None,
            pulih: Vec::new(),
            bayang: Vec::new(),
            param_nilai: HashMap::new(),
            kontrak_aktif: Vec::new(),
            unroll_budget: ANGGARAN_UNROLL,
        };
        let hasil = vc.jalankan();
        if hasil.dilewati.is_some() {
            lap.dilewati += 1;
        } else {
            lap.terbukti += hasil
                .tugas
                .iter()
                .filter(|t| t.hasil == Hasil::Terbukti)
                .count();
            lap.gagal += hasil
                .tugas
                .iter()
                .filter(|t| t.hasil == Hasil::Gagal)
                .count();
            lap.tidak_diketahui += hasil
                .tugas
                .iter()
                .filter(|t| t.hasil == Hasil::TidakDiketahui)
                .count();
        }
        lap.fungsi.push(hasil);
    }
    lap
}

fn boleh_verifikasi(t: &Ty) -> bool {
    match t {
        Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Nat | Ty::Nat8 | Ty::Huruf | Ty::Log | Ty::Kosong => {
            true
        }
        Ty::Array(d, _) => boleh_verifikasi(d),
        Ty::Irisan(d) => boleh_verifikasi(d),
        _ => false,
    }
}

fn sort(t: &Ty) -> &'static str {
    match t {
        Ty::Log => "Bool",
        Ty::Array(d, _) | Ty::Irisan(d) => match &**d {
            Ty::Log => "(Array Int Bool)",
            _ => "(Array Int Int)",
        },
        _ => "Int",
    }
}

fn bool_ty(t: &Ty) -> bool {
    matches!(t, Ty::Log)
}

impl Vc<'_> {
    fn spek_mulai(&mut self) -> bool {
        let lama = self.spek;
        self.spek = true;
        lama
    }

    fn spek_selesai(&mut self, lama: bool) {
        self.spek = lama;
    }

    fn segar(&mut self, nama: &str, ty: &Ty) -> String {
        let v = self.versi.entry(nama.to_string()).or_insert(0);
        *v += 1;
        let bersih: String = nama
            .chars()
            .map(|c| {
                if c.is_alphanumeric() || c == '_' {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        let s = format!("{}_{}", bersih, *v);
        let srt = sort(ty);
        self.decl.push(format!("(declare-fun {} () {})", s, srt));
        if matches!(ty, Ty::Array(_, _) | Ty::Irisan(_)) {
            let l = format!("{}_len", s);
            self.decl.push(format!("(declare-fun {} () Int)", l));
        }
        s
    }

    fn panj(&self, n: Nl) -> String {
        match &n.panjang {
            Some(p) => p.clone(),
            None => "0".into(),
        }
    }

    fn lengkapi_panjang(&mut self, n: &mut Nl, j: &mut Jalur) {
        if n.panjang.is_some() {
            return;
        }
        match &n.ty {
            Ty::Array(_, k) => n.panjang = Some(k.to_string()),
            Ty::Irisan(_) => {
                let l = self.segar(&format!("{}_panjang", n.term), &Ty::Bil);
                j.pc.push(rentang_panjang(&l));
                n.panjang = Some(l);
            }
            _ => {}
        }
    }

    fn binder_mulai(&mut self, nama: &str, j: &Jalur) {
        let sudah_bayang = self.bayang.iter().any(|f| f.contains(nama));
        if !sudah_bayang && self.param_nilai.contains_key(nama) {
            if let Some(v) = j.env.get(nama).cloned() {
                self.param_nilai.insert(nama.to_string(), v);
            }
        }
    }

    fn binder_blok(&mut self, nama: &str, badan: &Block, j: &mut Jalur) {
        self.bayang.push(HashSet::new());
        if let Some(f) = self.bayang.last_mut() {
            f.insert(nama.to_string());
        }
        self.blok(badan, j);
        self.bayang.pop();
    }

    fn tertanda(k: i128, t: &Ty) -> i128 {
        match t {
            Ty::Nat => (k as u64 as i64) as i128,
            Ty::Nat8 | Ty::Huruf => (k as u8) as i128,
            Ty::Bil8 => (k as i8) as i128,
            Ty::Bil32 => (k as i32) as i128,
            _ => k,
        }
    }

    fn ukuran_rentang(a: i128, b: i128, inklusif: bool) -> Option<i128> {
        if inklusif {
            b.checked_sub(a)?.checked_add(1)
        } else {
            b.checked_sub(a)
        }
    }

    fn nilai_konstan(&self, e: &Expr, j: &Jalur) -> Option<i128> {
        match &e.kind {
            ExprKind::Bil(v) => {
                let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
                Some(Self::tertanda(*v as i128, &t))
            }
            ExprKind::Var(n) => j
                .env
                .get(n)
                .and_then(|v| v.konstan.map(|k| Self::tertanda(k, &v.ty))),
            ExprKind::Uner(UnOp::Neg, x) => match &x.kind {
                ExprKind::Bil(v) => {
                    let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
                    Some(Self::tertanda(-(*v as i128), &t))
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn term_tertanda(n: &Nl) -> String {
        match n.ty {
            Ty::Nat => format!(
                "(ite (<= {} {}) {} (- {} 18446744073709551616))",
                n.term,
                i64::MAX,
                n.term,
                n.term
            ),
            _ => n.term.clone(),
        }
    }

    /// Perkiraan biaya iterasi badan, dipakai agar loop bersarang tidak
    /// mengalikan pekerjaan tanpa batas.
    fn beban_badan(&self, b: &Block, j: &Jalur) -> usize {
        let mut total = 0usize;
        for st in &b.stmts {
            let biaya = match st {
                Stmt::UntukRentang {
                    dari,
                    sampai,
                    inklusif,
                    badan,
                    ..
                } => {
                    let n = match (self.nilai_konstan(dari, j), self.nilai_konstan(sampai, j)) {
                        (Some(a), Some(b)) => match Self::ukuran_rentang(a, b, *inklusif) {
                            Some(n) if n > 0 => {
                                usize::try_from(n).unwrap_or(BIAYA_MAKS).min(BIAYA_MAKS)
                            }
                            Some(_) => 0,
                            None => BIAYA_MAKS,
                        },
                        _ => 1,
                    };
                    let anak = self.beban_badan(badan, j);
                    if n > MAKS_UNROLL as usize {
                        1usize.saturating_add(anak)
                    } else {
                        1usize.saturating_add(n.saturating_mul(anak))
                    }
                }
                Stmt::UntukIsi { wadah, badan, .. } => {
                    let n = match self.sema.tipe.get(&wadah.id) {
                        Some(Ty::Array(_, n)) => (*n).min(BIAYA_MAKS),
                        _ => 1,
                    };
                    let anak = self.beban_badan(badan, j);
                    if n > MAKS_UNROLL as usize {
                        1usize.saturating_add(anak)
                    } else {
                        1usize.saturating_add(n.saturating_mul(anak))
                    }
                }
                Stmt::Jika { maka, lain, .. } => self
                    .beban_badan(maka, j)
                    .saturating_add(lain.as_ref().map_or(0, |b| self.beban_badan(b, j))),
                Stmt::Blok(b) | Stmt::Takaman(b) => self.beban_badan(b, j),
                _ => 1,
            };
            total = total.saturating_add(biaya);
            if total > ANGGARAN_UNROLL {
                break;
            }
        }
        total
    }

    /// Ganti nilai variabel yang berubah dengan simbol segar dan simpan
    /// definisinya sebagai persamaan. Ini mencegah ekspresi loop tumbuh
    /// eksponensial saat variabel dipakai berulang.
    fn segarkan_diubah(&mut self, j: &mut Jalur, d: &Diubah, suffix: i128) {
        let mut nama: Vec<String> = d.seluruh.iter().cloned().collect();
        for n in &d.elemen {
            if !d.seluruh.contains(n) {
                nama.push(n.clone());
            }
        }
        for n in nama {
            let Some(v) = j.env.get(&n).cloned() else {
                continue;
            };
            let sym = self.segar(&format!("{}__iter{}", n, suffix), &v.ty);
            j.pc.push(format!("(= {} {})", sym, v.term));
            if let Some(v) = j.env.get_mut(&n) {
                v.term = sym;
            }
        }
    }

    /// Buka loop rentang dengan batas konstan yang kecil. Ini mempertahankan
    /// nilai awal penghitung sehingga bukti luber tidak kehilangan presisi,
    /// sementara loop simbolik tetap memakai havoc.
    fn coba_unroll_rentang(
        &mut self,
        j: &mut Jalur,
        nama: &str,
        dari: &Expr,
        sampai: &Expr,
        inklusif: bool,
        badan: &Block,
    ) -> bool {
        let (Some(a), Some(b)) = (self.nilai_konstan(dari, j), self.nilai_konstan(sampai, j))
        else {
            return false;
        };
        let (lo, hi) = batas128(&Ty::Bil);
        if !(lo..=hi).contains(&a) || !(lo..=hi).contains(&b) {
            return false;
        }
        let Some(n) = Self::ukuran_rentang(a, b, inklusif) else {
            return false;
        };
        if n <= 0 {
            return true;
        }
        if !(0..=MAKS_UNROLL).contains(&n) || ada_lompat(badan) {
            return false;
        }
        let n_usize = n as usize;
        let kerja = n_usize.saturating_mul(self.beban_badan(badan, j).max(1));
        if n_usize > self.unroll_budget || kerja > self.unroll_budget {
            return false;
        }
        self.unroll_budget -= n_usize;
        let diubah = ditugaskan(badan);
        let mut jj = j.clone();
        let luar = jj.env.get(nama).cloned();
        self.binder_mulai(nama, &jj);
        for k in 0..n {
            jj.env.insert(
                nama.to_string(),
                Nl {
                    term: num(a + k),
                    ty: Ty::Bil,
                    panjang: None,
                    konstan: Some(a + k),
                },
            );
            self.binder_blok(nama, badan, &mut jj);
            if !jj.hidup {
                break;
            }
            self.segarkan_diubah(&mut jj, &diubah, k);
        }
        match luar {
            Some(v) => {
                jj.env.insert(nama.to_string(), v);
            }
            None => {
                jj.env.remove(nama);
            }
        }
        *j = jj;
        true
    }

    /// Loop koleksi dengan panjang larik tetap dapat dibuka per elemen.
    fn coba_unroll_isi(&mut self, j: &mut Jalur, nama: &str, wadah: &Nl, badan: &Block) -> bool {
        let Ty::Array(_, n) = &wadah.ty else {
            return false;
        };
        let kerja = n.saturating_mul(self.beban_badan(badan, j).max(1));
        if *n > MAKS_UNROLL as usize
            || *n > self.unroll_budget
            || kerja > self.unroll_budget
            || ada_lompat(badan)
        {
            return false;
        }
        self.unroll_budget -= *n;
        let diubah = ditugaskan(badan);
        let mut jj = j.clone();
        let luar = jj.env.get(nama).cloned();
        self.binder_mulai(nama, &jj);
        for k in 0..*n {
            let el = Nl {
                term: format!("(select {} {})", wadah.term, k),
                ty: elemen(&wadah.ty),
                panjang: None,
                konstan: None,
            };
            jj.env.insert(nama.to_string(), el);
            self.binder_blok(nama, badan, &mut jj);
            if !jj.hidup {
                break;
            }
            self.segarkan_diubah(&mut jj, &diubah, k as i128);
        }
        match luar {
            Some(v) => {
                jj.env.insert(nama.to_string(), v);
            }
            None => {
                jj.env.remove(nama);
            }
        }
        *j = jj;
        true
    }

    fn panjang_nl(&self, n: &Nl) -> String {
        match &n.ty {
            Ty::Array(_, k) => k.to_string(),
            _ => self.panj(n.clone()),
        }
    }

    fn sama_koleksi(&self, x: &Nl, y: &Nl) -> Option<String> {
        let elemen_x = elemen(&x.ty);
        let elemen_y = elemen(&y.ty);
        let skalar = |t: &Ty| {
            matches!(
                t,
                Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Nat | Ty::Nat8 | Ty::Huruf | Ty::Log
            )
        };
        if !skalar(&elemen_x) || !skalar(&elemen_y) {
            return None;
        }
        if matches!(x.ty, Ty::Irisan(_)) && x.panjang.is_none() {
            return None;
        }
        if matches!(y.ty, Ty::Irisan(_)) && y.panjang.is_none() {
            return None;
        }
        let lx = self.panjang_nl(x);
        let ly = self.panjang_nl(y);
        let len = if lx == ly {
            "true".to_string()
        } else {
            format!("(= {} {})", lx, ly)
        };
        let elems = match (lx.parse::<i128>().ok(), ly.parse::<i128>().ok()) {
            (Some(n), Some(m)) if n == m && (0..=256).contains(&n) => {
                let bagian: Vec<String> = (0..n)
                    .map(|i| {
                        format!(
                            "(= (select {} {}) (select {} {}))",
                            x.term, i, y.term, i
                        )
                    })
                    .collect();
                if bagian.is_empty() {
                    "true".into()
                } else {
                    format!("(and {})", bagian.join(" "))
                }
            }
            _ => format!(
                "(forall ((__i Int)) (=> (and (<= 0 __i) (< __i {})) (= (select {} __i) (select {} __i))))",
                lx, x.term, y.term
            ),
        };
        Some(if len == "true" {
            elems
        } else {
            format!("(and {} {})", len, elems)
        })
    }

    fn tugas(&mut self, deskripsi: String, baris: u32, harus: String, asumsi: &[String]) {
        let skrip = self.skrip(&harus, asumsi);
        let (hasil, model) = jalankan_z3(&skrip);
        self.tugas.push(Tugas {
            deskripsi,
            baris,
            hasil,
            model,
        });
    }

    fn skrip(&self, harus: &str, asumsi: &[String]) -> String {
        let mut s = String::new();
        s.push_str("(set-logic ALL)\n");
        s.push_str("(set-option :produce-models true)\n");
        s.push_str("(set-option :timeout 8000)\n");
        s.push_str("(set-option :smt.arith.solver 6)\n");
        for d in &self.decl {
            s.push_str(d);
            s.push('\n');
        }
        let mut pre = asumsi.to_vec();
        pre.retain(|x| x != "true");
        if pre.is_empty() {
            s.push_str("(assert (not ");
            s.push_str(harus);
            s.push_str("))\n");
        } else {
            s.push_str("(assert (not (=> (and ");
            for a in &pre {
                s.push_str(a);
                s.push(' ');
            }
            s.push_str(") ");
            s.push_str(harus);
            s.push_str(")))\n");
        }
        s.push_str("(check-sat)\n(get-model)\n");
        s
    }

    fn jalankan(&mut self) -> HasilFungsi {
        let f = self.fungsi;
        let mut env = Env::new();
        let mut pc: Vec<String> = Vec::new();
        for p in &f.params {
            let s = self.segar(&p.nama, &p.ty);
            let panjang = match &p.ty {
                Ty::Array(_, n) => Some(n.to_string()),
                Ty::Irisan(_) => {
                    let l = self.segar(&format!("{}_len", s), &Ty::Bil);
                    pc.push(rentang_panjang(&l));
                    Some(l)
                }
                _ => None,
            };
            if let Some(d) = domain(&p.ty, &s) {
                pc.push(d);
            }
            let nilai = Nl {
                term: s,
                ty: p.ty.clone(),
                panjang,
                konstan: None,
            };
            env.insert(p.nama.clone(), nilai.clone());
            self.param_nilai.insert(p.nama.clone(), nilai);
        }
        let mut j = Jalur {
            env,
            pc,
            hidup: true,
        };
        if ada_lompat(&f.badan) {
            return HasilFungsi {
                nama: f.nama.clone(),
                tugas: vec![],
                dilewati: Some("memakai `henti`/`lanjut`; belum dimodelkan".into()),
                catatan: vec![],
            };
        }
        let perlu = f.perlu.clone();
        let lama_spek = self.spek_mulai();
        for e in &perlu {
            let n = self.eks(e, &mut j);
            j.pc.push(n.term);
        }
        self.spek_selesai(lama_spek);
        let badan = f.badan.clone();
        self.blok(&badan, &mut j);
        HasilFungsi {
            nama: f.nama.clone(),
            tugas: std::mem::take(&mut self.tugas),
            dilewati: self.lewat.clone(),
            catatan: std::mem::take(&mut self.catatan),
        }
    }

    fn blok(&mut self, b: &Block, j: &mut Jalur) {
        self.pulih.push(Vec::new());
        self.bayang.push(HashSet::new());
        for s in &b.stmts {
            if !j.hidup {
                break;
            }
            self.stmt(s, j);
        }
        if let Some(lama) = self.pulih.pop() {
            for (n, v) in lama.into_iter().rev() {
                match v {
                    Some(v) => {
                        j.env.insert(n, v);
                    }
                    None => {
                        j.env.remove(&n);
                    }
                }
            }
        }
        self.bayang.pop();
    }

    fn stmt(&mut self, st: &Stmt, j: &mut Jalur) {
        match st {
            Stmt::Ikat {
                nama, nilai, ty, ..
            } => {
                let mut n = self.eks(nilai, j);
                let nilai_ty = n.ty.clone();
                if let Some(t) = ty {
                    n.ty = t.clone();
                    if let Ty::Array(_, k) = t {
                        n.panjang = Some(k.to_string());
                    } else if n.panjang.is_none() {
                        if let Ty::Array(_, k) = &nilai_ty {
                            n.panjang = Some(k.to_string());
                        }
                    }
                } else if let Ty::Array(_, k) = &n.ty {
                    n.panjang = Some(k.to_string());
                }
                let lama = j.env.get(nama).cloned();
                let sudah_bayang = self.bayang.iter().any(|f| f.contains(nama));
                if !sudah_bayang && self.param_nilai.contains_key(nama) {
                    if let Some(v) = lama.clone() {
                        self.param_nilai.insert(nama.clone(), v);
                    }
                }
                if let Some(frame) = self.pulih.last_mut() {
                    frame.push((nama.clone(), lama));
                }
                if let Some(frame) = self.bayang.last_mut() {
                    frame.insert(nama.clone());
                }
                j.env.insert(nama.clone(), n);
            }
            Stmt::Tugas { target, nilai, .. } => match &target.kind {
                ExprKind::Var(nama) => {
                    let mut n = self.eks(nilai, j);
                    let nilai_ty = n.ty.clone();
                    // Tipe deklarasi (mis. irisan) harus dipertahankan;
                    // panjang tetap mengikuti nilai yang baru ditugaskan.
                    if let Some(lama) = j.env.get(nama) {
                        n.ty = lama.ty.clone();
                        if let Ty::Array(_, k) = &n.ty {
                            n.panjang = Some(k.to_string());
                        } else if n.panjang.is_none() {
                            if let Ty::Array(_, k) = &nilai_ty {
                                n.panjang = Some(k.to_string());
                            }
                        }
                    }
                    j.env.insert(nama.clone(), n);
                }
                ExprKind::Indeks { dasar, indeks } => {
                    if let ExprKind::Var(nama) = &dasar.kind {
                        let dasar_n = match j.env.get(nama).cloned() {
                            Some(x) => x,
                            None => return,
                        };
                        let i = self.eks(indeks, j);
                        let v = self.eks(nilai, j);
                        let len = self.panj(dasar_n.clone());
                        let pc = j.pc.clone();
                        self.tugas(
                            format!("batas indeks pada penugasan `{}[...]`", nama),
                            target.span.baris,
                            format!("(and (<= 0 {}) (< {} {}))", i.term, i.term, len),
                            &pc,
                        );
                        let baru = Nl {
                            term: format!("(store {} {} {})", dasar_n.term, i.term, v.term),
                            ty: dasar_n.ty.clone(),
                            panjang: dasar_n.panjang.clone(),
                            konstan: None,
                        };
                        j.env.insert(nama.clone(), baru);
                    }
                }
                _ => {
                    self.eks(nilai, j);
                }
            },
            Stmt::Jika {
                kond, maka, lain, ..
            } => {
                let k = self.eks(kond, j);
                let mut a = j.clone();
                a.pc.push(k.term.clone());
                self.blok(maka, &mut a);
                let mut b = j.clone();
                b.pc.push(format!("(not {})", k.term));
                if let Some(l) = lain {
                    self.blok(l, &mut b);
                }
                *j = self.gabung(&k.term, a, b);
            }
            Stmt::Selama {
                kond,
                invarian,
                badan,
                ..
            } => {
                let lama_spek = self.spek_mulai();
                let inv: Vec<String> = invarian.iter().map(|e| self.eks(e, j).term).collect();
                self.spek_selesai(lama_spek);
                let pc0 = j.pc.clone();
                for i in &inv {
                    self.tugas(
                        "invarian berlaku saat masuk loop".into(),
                        st_span(st).baris,
                        i.clone(),
                        &pc0,
                    );
                }
                let diubah = ditugaskan(badan);
                let mut h = j.clone();
                self.havok_diubah(&mut h, &diubah, None);
                let lama_spek = self.spek_mulai();
                let inv_h: Vec<String> =
                    invarian.iter().map(|e| self.eks(e, &mut h).term).collect();
                self.spek_selesai(lama_spek);
                for i in &inv_h {
                    h.pc.push(i.clone());
                }
                let mut bj = h.clone();
                let k = self.eks(kond, &mut bj);
                bj.pc.push(k.term.clone());
                self.blok(badan, &mut bj);
                let lama_spek = self.spek_mulai();
                let inv2: Vec<String> = invarian
                    .iter()
                    .map(|e| self.eks(e, &mut bj.clone()).term)
                    .collect();
                self.spek_selesai(lama_spek);
                for i in &inv2 {
                    self.tugas(
                        "invarian dipertahankan oleh badan loop".into(),
                        st_span(st).baris,
                        i.clone(),
                        &bj.pc,
                    );
                }
                let mut keluar_ = h;
                let k_keluar = self.eks(kond, &mut keluar_);
                keluar_.pc.push(format!("(not {})", k_keluar.term));
                *j = keluar_;
            }
            Stmt::UntukRentang {
                nama,
                dari,
                sampai,
                inklusif,
                badan,
                span,
            } => {
                let a = self.eks(dari, j);
                let b = self.eks(sampai, j);
                if self.coba_unroll_rentang(j, nama, dari, sampai, *inklusif, badan) {
                    return;
                }
                let awal = self.segar(&format!("{}_awal", nama), &Ty::Bil);
                let akhir = self.segar(&format!("{}_akhir", nama), &Ty::Bil);
                let a_term = Self::term_tertanda(&a);
                let b_term = Self::term_tertanda(&b);
                let mut h = j.clone();
                h.pc.push(format!("(= {} {})", awal, a_term));
                h.pc.push(format!("(= {} {})", akhir, b_term));
                self.binder_mulai(nama, j);
                let i_sym = self.segar(nama, &Ty::Bil);
                h.env.insert(
                    nama.clone(),
                    Nl {
                        term: i_sym.clone(),
                        ty: Ty::Bil,
                        panjang: None,
                        konstan: None,
                    },
                );
                let batas = if *inklusif {
                    format!("(< {} (+ {} 1))", i_sym, akhir)
                } else {
                    format!("(< {} {})", i_sym, akhir)
                };
                let inv = vec![format!("(<= {} {})", awal, i_sym), batas];
                for i in &inv {
                    h.pc.push(i.clone());
                }
                let diubah = ditugaskan(badan);
                self.havok_diubah(&mut h, &diubah, Some(nama));
                let mut bj = h.clone();
                let kond = if *inklusif {
                    format!("(<= {} {})", i_sym, akhir)
                } else {
                    format!("(< {} {})", i_sym, akhir)
                };
                bj.pc.push(kond.clone());
                self.binder_blok(nama, badan, &mut bj);
                for i in &inv {
                    self.tugas(
                        "invarian `untuk` dipertahankan".into(),
                        span.baris,
                        i.clone(),
                        &bj.pc,
                    );
                }
                // Keadaan keluar bukan keadaan badan iterasi terakhir:
                // indeks akhir bebas yang menyangkal kondisi loop, dan lokal
                // yang diubah badan di-havok. Jangan sertakan `batas` badan,
                // karena `i < akhir` bersama `i >= akhir` membuat asumsi palsu.
                let mut keluar_ = j.clone();
                keluar_.pc.push(format!("(= {} {})", akhir, b_term));
                let diubah = ditugaskan(badan);
                self.havok_diubah(&mut keluar_, &diubah, Some(nama));
                // Simbol keluar privat: jangan menimpa binding luar yang
                // mungkin dibayangi oleh variabel loop.
                let i_keluar = self.segar(nama, &Ty::Bil);
                let kond_keluar = if *inklusif {
                    format!("(<= {} {})", i_keluar, akhir)
                } else {
                    format!("(< {} {})", i_keluar, akhir)
                };
                keluar_.pc.push(format!("(not {})", kond_keluar));
                *j = keluar_;
            }
            Stmt::UntukIsi {
                nama, wadah, badan, ..
            } => {
                let w = self.eks(wadah, j);
                if self.coba_unroll_isi(j, nama, &w, badan) {
                    return;
                }
                let len = self.panj(w.clone());
                let i_sym = self.segar(&format!("{}_i", nama), &Ty::Bil);
                let mut h = j.clone();
                h.pc.push(format!("(<= 0 {})", i_sym));
                h.pc.push(format!("(< {} {})", i_sym, len));
                let el = Nl {
                    term: format!("(select {} {})", w.term, i_sym),
                    ty: elemen(&w.ty),
                    panjang: None,
                    konstan: None,
                };
                self.binder_mulai(nama, j);
                h.env.insert(nama.clone(), el);
                let diubah = ditugaskan(badan);
                self.havok_diubah(&mut h, &diubah, Some(nama));
                let mut bj = h.clone();
                bj.pc.push(format!("(< {} {})", i_sym, len));
                self.binder_blok(nama, badan, &mut bj);
                // Tidak ada kondisi indeks internal setelah loop. Badan
                // di-havok; wadah tidak boleh berubah karena sema meminjamnya
                // selama iterasi.
                let mut keluar_ = j.clone();
                let diubah = ditugaskan(badan);
                self.havok_diubah(&mut keluar_, &diubah, Some(nama));
                *j = keluar_;
            }
            Stmt::Kembali(nilai, _) => {
                if let Some(e) = nilai {
                    let mut n = self.eks(e, j);
                    self.lengkapi_panjang(&mut n, j);
                    let jamin = self.fungsi.jamin.clone();
                    if !jamin.is_empty() {
                        let nama_fungsi = self.fungsi.nama.clone();
                        if self.kontrak_aktif.contains(&nama_fungsi) {
                            self.lewat = Some("kontrak rekursif belum dimodelkan".into());
                        } else {
                            self.kontrak_aktif.push(nama_fungsi);
                            let mut jj = j.clone();
                            jj.env.insert("hasil".into(), n.clone());
                            for p in &self.fungsi.params {
                                let tersembunyi = self.bayang.iter().any(|f| f.contains(&p.nama));
                                let v = if tersembunyi {
                                    self.param_nilai.get(&p.nama).cloned()
                                } else {
                                    j.env.get(&p.nama).cloned()
                                };
                                if let Some(v) = v {
                                    jj.env.insert(p.nama.clone(), v);
                                }
                            }
                            let lama_spek = self.spek_mulai();
                            for c in &jamin {
                                let t = self.eks(c, &mut jj);
                                let pc = jj.pc.clone();
                                self.tugas(
                                    "jamin (postcondition) pada `kembali`".into(),
                                    e.span.baris,
                                    t.term,
                                    &pc,
                                );
                            }
                            self.spek_selesai(lama_spek);
                            self.kontrak_aktif.pop();
                        }
                    }
                    if !yg_bulat(&n.ty) && !bool_ty(&n.ty) {
                        j.hidup = false;
                        return;
                    }
                }
                j.hidup = false;
            }
            Stmt::Tegas { kond, .. } => {
                let k = self.eks(kond, j);
                let pc = j.pc.clone();
                self.tugas(
                    "`tegas` harus selalu benar".into(),
                    st_span(st).baris,
                    k.term,
                    &pc,
                );
            }
            Stmt::Ekspresi(e) => {
                self.eks(e, j);
                if let ExprKind::Panggil { nama, .. } = &e.kind {
                    if nama == "gagal" {
                        j.hidup = false;
                    }
                }
            }
            Stmt::Henti(_) | Stmt::Lanjut(_) => {
                j.hidup = false;
            }
            Stmt::Cocok { .. } => {
                self.lewat = Some("`cocok` belum dimodelkan oleh verifier".into());
                j.hidup = false;
            }
            Stmt::Blok(b) | Stmt::Takaman(b) => self.blok(b, j),
        }
    }

    /// Ganti nilai lokal dengan simbol segar. Ini overapproximation yang
    /// sound: nilai setelah loop boleh apa saja, bukan salinan keadaan badan
    /// iterasi terakhir.
    fn havok(&mut self, j: &mut Jalur, nama: &str) {
        let Some(lama) = j.env.get(nama).cloned() else {
            return;
        };
        let baru = self.segar(nama, &lama.ty);
        if let Some(d) = domain(&lama.ty, &baru) {
            j.pc.push(d);
        }
        let panjang = match &lama.ty {
            Ty::Array(_, n) => Some(n.to_string()),
            Ty::Irisan(_) => {
                let l = self.segar(&format!("{}__len", nama), &Ty::Bil);
                j.pc.push(format!("(and (>= {} 0) (<= {} 9223372036854775807))", l, l));
                Some(l)
            }
            _ => None,
        };
        j.env.insert(
            nama.to_string(),
            Nl {
                term: baru,
                ty: lama.ty,
                panjang,
                konstan: None,
            },
        );
    }

    /// Elemen yang berubah tidak boleh mengubah panjang wadah.
    fn havok_elemen(&mut self, j: &mut Jalur, nama: &str) {
        let Some(lama) = j.env.get(nama).cloned() else {
            return;
        };
        let baru = self.segar(nama, &lama.ty);
        if let Some(d) = domain(&lama.ty, &baru) {
            j.pc.push(d);
        }
        let panjang = match &lama.ty {
            Ty::Array(_, n) => Some(n.to_string()),
            _ => lama.panjang.clone(),
        };
        let elemen_domain = match &lama.ty {
            Ty::Array(t, n) => Some((t.as_ref(), n.to_string())),
            Ty::Irisan(t) => Some((t.as_ref(), panjang.clone().unwrap_or_else(|| "0".into()))),
            _ => None,
        };
        if let Some((t, len)) = elemen_domain {
            if matches!(t, Ty::Nat | Ty::Nat8 | Ty::Huruf) {
                let sel = format!("(select {} i)", baru);
                if let Some(d) = domain(t, &sel) {
                    j.pc.push(format!(
                        "(forall ((i Int)) (=> (and (>= i 0) (< i {})) {}))",
                        len, d
                    ));
                }
            }
        }
        j.env.insert(
            nama.to_string(),
            Nl {
                term: baru,
                ty: lama.ty,
                panjang,
                konstan: None,
            },
        );
    }

    fn havok_diubah(&mut self, j: &mut Jalur, d: &Diubah, kecuali: Option<&str>) {
        for n in &d.seluruh {
            if Some(n.as_str()) != kecuali {
                self.havok(j, n);
            }
        }
        for n in &d.elemen {
            if Some(n.as_str()) != kecuali && !d.seluruh.contains(n) {
                self.havok_elemen(j, n);
            }
        }
    }

    fn gabung(&mut self, k: &str, a: Jalur, b: Jalur) -> Jalur {
        match (a.hidup, b.hidup) {
            (true, false) => a,
            (false, true) => b,
            (false, false) => Jalur {
                env: a.env,
                pc: a.pc,
                hidup: false,
            },
            (true, true) => {
                let mut env = Env::new();
                let mut panjang_pc = Vec::new();
                for (nama, na) in &a.env {
                    if let Some(nb) = b.env.get(nama) {
                        let term = if na.term == nb.term {
                            na.term.clone()
                        } else {
                            format!("(ite {} {} {})", k, na.term, nb.term)
                        };
                        let panjang = match (&na.panjang, &nb.panjang) {
                            (Some(pa), Some(pb)) if pa == pb => Some(pa.clone()),
                            (Some(pa), Some(pb)) => Some(format!("(ite {} {} {})", k, pa, pb)),
                            (Some(pa), None) => match &nb.ty {
                                Ty::Irisan(_) => {
                                    let l = self.segar(&format!("{}__gabung", nama), &Ty::Bil);
                                    panjang_pc.push(rentang_panjang(&l));
                                    Some(format!("(ite {} {} {})", k, pa, l))
                                }
                                Ty::Array(_, n) => Some(n.to_string()),
                                _ => None,
                            },
                            (None, Some(pb)) => match &na.ty {
                                Ty::Irisan(_) => {
                                    let l = self.segar(&format!("{}__gabung", nama), &Ty::Bil);
                                    panjang_pc.push(rentang_panjang(&l));
                                    Some(format!("(ite {} {} {})", k, l, pb))
                                }
                                Ty::Array(_, n) => Some(n.to_string()),
                                _ => None,
                            },
                            (None, None) => match (&na.ty, &nb.ty) {
                                (Ty::Irisan(_), Ty::Irisan(_)) => {
                                    let la = self.segar(&format!("{}__gabung", nama), &Ty::Bil);
                                    let lb = self.segar(&format!("{}__gabung", nama), &Ty::Bil);
                                    panjang_pc.push(rentang_panjang(&la));
                                    panjang_pc.push(rentang_panjang(&lb));
                                    Some(format!("(ite {} {} {})", k, la, lb))
                                }
                                (Ty::Array(_, n), _) | (_, Ty::Array(_, n)) => Some(n.to_string()),
                                _ => None,
                            },
                        };
                        env.insert(
                            nama.clone(),
                            Nl {
                                term,
                                ty: na.ty.clone(),
                                panjang,
                                konstan: if na.konstan == nb.konstan {
                                    na.konstan
                                } else {
                                    None
                                },
                            },
                        );
                    } else {
                        env.insert(nama.clone(), na.clone());
                    }
                }
                let mut pc = Vec::new();
                for x in &a.pc {
                    if b.pc.contains(x) {
                        pc.push(x.clone());
                    }
                }
                for x in &a.pc {
                    if !b.pc.contains(x) {
                        pc.push(format!("(=> {} {})", k, x));
                    }
                }
                for x in &b.pc {
                    if !a.pc.contains(x) {
                        pc.push(format!("(=> (not {}) {})", k, x));
                    }
                }
                pc.extend(panjang_pc);
                Jalur {
                    env,
                    pc,
                    hidup: true,
                }
            }
        }
    }

    fn eks(&mut self, e: &Expr, j: &mut Jalur) -> Nl {
        let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
        match &e.kind {
            ExprKind::Bil(v) => Nl {
                term: num(*v as i128),
                ty: t,
                panjang: None,
                konstan: Some(*v as i128),
            },
            ExprKind::Huruf(v) => Nl {
                term: v.to_string(),
                ty: Ty::Huruf,
                panjang: None,
                konstan: Some(*v as i128),
            },
            ExprKind::Log(b) => Nl {
                term: b.to_string(),
                ty: Ty::Log,
                panjang: None,
                konstan: Some(*b as i128),
            },
            ExprKind::Pecah(_) => Nl {
                term: "0".into(),
                ty: Ty::Pecah,
                panjang: None,
                konstan: None,
            },
            ExprKind::Teks(t) => {
                let n = t.len();
                Nl {
                    term: "0".into(),
                    ty: Ty::Teks,
                    panjang: Some(n.to_string()),
                    konstan: None,
                }
            }
            ExprKind::Var(n) => match j.env.get(n) {
                Some(x) => x.clone(),
                None => Nl {
                    term: "0".into(),
                    ty: t,
                    panjang: None,
                    konstan: None,
                },
            },
            ExprKind::Biner(op, a, b) => {
                let x = self.eks(a, j);
                let y = self.eks(b, j);
                if matches!(op, BinOp::Sama | BinOp::TidakSama)
                    && matches!(x.ty, Ty::Array(_, _) | Ty::Irisan(_))
                    && matches!(y.ty, Ty::Array(_, _) | Ty::Irisan(_))
                {
                    let Some(eq) = self.sama_koleksi(&x, &y) else {
                        self.lewat = Some(
                            "kesamaan koleksi bersarang atau elemen pecah belum dimodelkan".into(),
                        );
                        return Nl {
                            term: "false".into(),
                            ty: Ty::Log,
                            panjang: None,
                            konstan: None,
                        };
                    };
                    return Nl {
                        term: if *op == BinOp::TidakSama {
                            format!("(not {})", eq)
                        } else {
                            eq
                        },
                        ty: Ty::Log,
                        panjang: None,
                        konstan: None,
                    };
                }
                if bool_ty(&t) {
                    let ins = match op {
                        BinOp::Dan => "and",
                        BinOp::Atau => "or",
                        BinOp::Sama => "=",
                        BinOp::TidakSama => "distinct",
                        BinOp::Kecil => "<",
                        BinOp::KecilSama => "<=",
                        BinOp::Besar => ">",
                        BinOp::BesarSama => ">=",
                        _ => "=",
                    };
                    return Nl {
                        term: format!("({} {} {})", ins, x.term, y.term),
                        ty: Ty::Log,
                        panjang: None,
                        konstan: None,
                    };
                }
                let pc = j.pc.clone();
                match op {
                    BinOp::Tambah | BinOp::Kurang | BinOp::Kali => {
                        let ins = match op {
                            BinOp::Tambah => "+",
                            BinOp::Kurang => "-",
                            _ => "*",
                        };
                        let res = format!("({} {} {})", ins, x.term, y.term);
                        let konstan = match (x.konstan, y.konstan, op) {
                            (Some(a), Some(b), BinOp::Tambah) => a.checked_add(b),
                            (Some(a), Some(b), BinOp::Kurang) => a.checked_sub(b),
                            (Some(a), Some(b), BinOp::Kali) => a.checked_mul(b),
                            _ => None,
                        };
                        let (lo, hi) = batas128(&x.ty);
                        if self.spek {
                            return Nl {
                                term: res,
                                ty: x.ty,
                                panjang: None,
                                konstan,
                            };
                        }
                        self.tugas(
                            format!("tidak luber pada `{}`", op.simbol()),
                            e.span.baris,
                            format!("(and (<= {} {}) (<= {} {}))", num(lo), res, res, num(hi)),
                            &pc,
                        );
                        Nl {
                            term: res,
                            ty: x.ty,
                            panjang: None,
                            konstan,
                        }
                    }
                    BinOp::Bagi | BinOp::Sisa => {
                        if !self.spek {
                            self.tugas(
                                "pembagi tidak nol".into(),
                                e.span.baris,
                                format!("(not (= {} 0))", y.term),
                                &pc,
                            );
                        }
                        let q = bagi_t(&x.term, &y.term);
                        let res = if *op == BinOp::Bagi {
                            q
                        } else {
                            format!("(- {} (* {} {}))", x.term, y.term, q)
                        };
                        Nl {
                            term: res,
                            ty: x.ty,
                            panjang: None,
                            konstan: match (x.konstan, y.konstan, op) {
                                (Some(a), Some(b), BinOp::Bagi) => a.checked_div(b),
                                (Some(a), Some(b), BinOp::Sisa) => a.checked_rem(b),
                                _ => None,
                            },
                        }
                    }
                    BinOp::GeserKiri | BinOp::GeserKanan => {
                        self.lewat = Some("operator geser belum dimodelkan oleh verifier".into());
                        Nl {
                            term: x.term,
                            ty: x.ty,
                            panjang: None,
                            konstan: None,
                        }
                    }
                    _ => Nl {
                        term: "0".into(),
                        ty: t,
                        panjang: None,
                        konstan: None,
                    },
                }
            }
            ExprKind::Uner(op, a) => {
                let x = self.eks(a, j);
                match op {
                    UnOp::Bukan => Nl {
                        term: format!("(not {})", x.term),
                        ty: Ty::Log,
                        panjang: None,
                        konstan: None,
                    },
                    UnOp::Neg => {
                        let res = format!("(- 0 {})", x.term);
                        let (lo, hi) = batas128(&x.ty);
                        if self.spek {
                            return Nl {
                                term: res,
                                ty: x.ty,
                                panjang: None,
                                konstan: x.konstan.and_then(|v| v.checked_neg()),
                            };
                        }
                        let pc = j.pc.clone();
                        self.tugas(
                            "tidak luber pada `-`".into(),
                            e.span.baris,
                            format!("(and (<= {} {}) (<= {} {}))", num(lo), res, res, num(hi)),
                            &pc,
                        );
                        Nl {
                            term: res,
                            ty: x.ty,
                            panjang: None,
                            konstan: x.konstan.and_then(|v| v.checked_neg()),
                        }
                    }
                }
            }
            ExprKind::Indeks { dasar, indeks } => {
                let d = self.eks(dasar, j);
                if !matches!(d.ty, Ty::Array(_, _) | Ty::Irisan(_)) {
                    return Nl {
                        term: "0".into(),
                        ty: t,
                        panjang: None,
                        konstan: None,
                    };
                }
                let i = self.eks(indeks, j);
                let len = self.panj(d.clone());
                if self.spek {
                    return Nl {
                        term: format!("(select {} {})", d.term, i.term),
                        ty: elemen(&d.ty),
                        panjang: None,
                        konstan: None,
                    };
                }
                let pc = j.pc.clone();
                self.tugas(
                    format!("indeks dalam batas (0 <= i < {})", len),
                    e.span.baris,
                    format!("(and (<= 0 {}) (< {} {}))", i.term, i.term, len),
                    &pc,
                );
                Nl {
                    term: format!("(select {} {})", d.term, i.term),
                    ty: elemen(&d.ty),
                    panjang: None,
                    konstan: None,
                }
            }
            ExprKind::Sebagai { nilai, ty } => {
                let x = self.eks(nilai, j);
                if self.spek {
                    return Nl {
                        term: x.term,
                        ty: ty.clone(),
                        panjang: None,
                        konstan: None,
                    };
                }
                let (lo, hi) = batas128(ty);
                let pc = j.pc.clone();
                self.tugas(
                    format!("nilai muat saat `sebagai {}`", ty.sebutan()),
                    e.span.baris,
                    format!(
                        "(and (<= {} {}) (<= {} {}))",
                        num(lo),
                        x.term,
                        x.term,
                        num(hi)
                    ),
                    &pc,
                );
                Nl {
                    term: x.term,
                    ty: ty.clone(),
                    panjang: None,
                    konstan: None,
                }
            }
            ExprKind::ArrayLit(isi) => {
                let ty = t.clone();
                let nama = self.segar("larik", &ty);
                let panjang = match &ty {
                    Ty::Array(_, n) => n.to_string(),
                    _ => "0".into(),
                };
                for (i, x) in isi.iter().enumerate() {
                    let v = self.eks(x, j);
                    j.pc.push(format!("(= (select {} {}) {})", nama, i, v.term));
                }
                Nl {
                    term: nama,
                    ty,
                    panjang: Some(panjang),
                    konstan: None,
                }
            }
            ExprKind::StrukLit { medan, .. } => {
                for (_, v) in medan {
                    self.eks(v, j);
                }
                self.lewat
                    .get_or_insert_with(|| "literal struk belum dimodelkan oleh verifier".into());
                Nl {
                    term: "0".into(),
                    ty: t,
                    panjang: None,
                    konstan: None,
                }
            }
            ExprKind::Varian {
                enumerasi,
                varian,
                muatan,
            } => {
                if let Some(m) = muatan {
                    self.eks(m, j);
                    self.lewat.get_or_insert_with(|| {
                        "konstruksi enumerasi bermuatan belum dimodelkan oleh verifier".into()
                    });
                }
                let term = self
                    .sema
                    .enumerasi
                    .get(enumerasi)
                    .and_then(|e| e.varian.iter().position(|v| v == varian))
                    .map(|i| i.to_string())
                    .unwrap_or_else(|| "0".into());
                Nl {
                    term,
                    ty: t,
                    panjang: None,
                    konstan: None,
                }
            }
            ExprKind::Medan { dasar, .. } => {
                self.eks(dasar, j);
                let panjang = match &t {
                    Ty::Array(_, n) => Some(n.to_string()),
                    _ => None,
                };
                Nl {
                    term: "0".into(),
                    ty: t,
                    panjang,
                    konstan: None,
                }
            }
            ExprKind::Alamat { dasar, .. } => {
                let mut d = self.eks(dasar, j);
                self.lengkapi_panjang(&mut d, j);
                Nl {
                    term: "0".into(),
                    ty: t,
                    panjang: d.panjang,
                    konstan: None,
                }
            }
            ExprKind::Panggil { nama, args } => self.panggil_eks(e, nama, args, j),
        }
    }

    fn panggil_eks(&mut self, e: &Expr, nama: &str, args: &[Expr], j: &mut Jalur) -> Nl {
        let hasil_ty = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Kosong);
        let jenis = self.sema.panggil.get(&e.id).cloned();
        let kanonik = crate::analisis::bawaan_kanonik(nama);
        if kanonik == "gagal" {
            self.eks(&args[0], j);
            j.hidup = false;
            return Nl {
                term: "0".into(),
                ty: Ty::Kosong,
                panjang: None,
                konstan: None,
            };
        }
        if let Some(Panggilan::Bawaan(_)) = jenis {
            match kanonik {
                "panjang" => {
                    let a = self.eks(&args[0], j);
                    let Some(l) = a.panjang.clone() else {
                        self.lewat = Some("panjang nilai tanpa metadata belum dimodelkan".into());
                        return Nl {
                            term: "0".into(),
                            ty: Ty::Bil,
                            panjang: None,
                            konstan: None,
                        };
                    };
                    let konstan = l.parse::<i128>().ok();
                    return Nl {
                        term: l,
                        ty: Ty::Bil,
                        panjang: None,
                        konstan,
                    };
                }
                "ambil" => {
                    let a = self.eks(&args[0], j);
                    let i = self.eks(&args[1], j);
                    let len = self.panj(a.clone());
                    let pc = j.pc.clone();
                    self.tugas(
                        "indeks `ambil` di dalam batas".into(),
                        e.span.baris,
                        format!("(and (<= 0 {}) (< {} {}))", i.term, i.term, len),
                        &pc,
                    );
                    return Nl {
                        term: format!("(select {} {})", a.term, i.term),
                        ty: elemen(&a.ty),
                        panjang: None,
                        konstan: None,
                    };
                }
                _ => {
                    for a in args {
                        self.eks(a, j);
                    }
                    return Nl {
                        term: "0".into(),
                        ty: hasil_ty,
                        panjang: None,
                        konstan: None,
                    };
                }
            }
        }
        let sig = self.sema.sig.get(nama).cloned();
        let mut argv_nl = Vec::new();
        for a in args {
            argv_nl.push(self.eks(a, j));
        }
        let argv: Vec<String> = argv_nl.iter().map(|x| x.term.clone()).collect();
        let _ = &argv;
        let (params, hasil, bisa) = match (&sig, self.prog.fungsi.iter().find(|f| f.nama == nama)) {
            (Some(s), Some(f)) => (
                s.params.clone(),
                s.hasil.clone(),
                boleh_verifikasi(&s.hasil)
                    && s.params.iter().all(boleh_verifikasi)
                    && f.params.iter().all(|p| boleh_verifikasi(&p.ty))
                    && !ada_lompat(&f.badan),
            ),
            (Some(s), None) => (s.params.clone(), s.hasil.clone(), false),
            (None, _) => (vec![], hasil_ty.clone(), false),
        };
        let fnama = format!("f_{}_{}", nama, params.len());
        let deklarasi = format!("(declare-fun {} (", fnama);
        if !self.decl.iter().any(|d| d.starts_with(&deklarasi)) {
            let sargs: Vec<&str> = params
                .iter()
                .map(|p| if bool_ty(p) { "Bool" } else { "Int" })
                .collect();
            let shasil = if bool_ty(&hasil) { "Bool" } else { "Int" };
            let argsrt = format!(" ({})", sargs.join(" "));
            self.decl
                .push(format!("(declare-fun {}{} {})", fnama, argsrt, shasil));
        }
        let res = self.segar(&format!("{}_hasil", nama), &hasil);
        let panjang_hasil = match &hasil {
            Ty::Array(_, n) => Some(n.to_string()),
            Ty::Irisan(_) => {
                let l = self.segar(&format!("{}_len", res), &Ty::Bil);
                j.pc.push(rentang_panjang(&l));
                Some(l)
            }
            _ => None,
        };
        if bisa {
            let mut jj = j.clone();
            if let Some(f) = self.prog.fungsi.iter().find(|f| f.nama == *nama) {
                for (p, v) in f.params.iter().zip(argv_nl.iter()) {
                    jj.env.insert(
                        p.nama.clone(),
                        Nl {
                            term: v.term.clone(),
                            ty: p.ty.clone(),
                            panjang: v.panjang.clone(),
                            konstan: None,
                        },
                    );
                }
                if !f.params.iter().any(|p| p.nama == "hasil") {
                    jj.env.insert(
                        "hasil".into(),
                        Nl {
                            term: res.clone(),
                            ty: hasil.clone(),
                            panjang: panjang_hasil.clone(),
                            konstan: None,
                        },
                    );
                }
                let perlu = f.perlu.clone();
                let jamin = f.jamin.clone();
                if self.kontrak_aktif.iter().any(|x| x == nama) {
                    self.lewat = Some(format!("kontrak `{}` rekursif belum dimodelkan", nama));
                } else {
                    self.kontrak_aktif.push(nama.to_string());
                    let lama_spek = self.spek_mulai();
                    for e in &perlu {
                        let t = self.eks(e, &mut jj);
                        let pc = jj.pc.clone();
                        self.tugas(
                            format!("prasyarat `{}` saat dipanggil", nama),
                            e.span.baris,
                            t.term,
                            &pc,
                        );
                    }
                    // Kontrak hasil koleksi belum dapat dipakai sebagai asumsi
                    // pemanggil; return verifier tetap memeriksanya.
                    let koleksi = matches!(hasil, Ty::Array(_, _) | Ty::Irisan(_));
                    if !koleksi {
                        for e in &jamin {
                            let t = self.eks(e, &mut jj);
                            j.pc.push(t.term);
                        }
                    }
                    self.spek_selesai(lama_spek);
                    self.kontrak_aktif.pop();
                }
            }
        }
        Nl {
            term: res,
            ty: hasil,
            panjang: panjang_hasil,
            konstan: None,
        }
    }
}

#[derive(Clone)]
struct Jalur {
    env: Env,
    pc: Vec<String>,
    hidup: bool,
}

fn elemen(t: &Ty) -> Ty {
    match t {
        Ty::Array(d, _) | Ty::Irisan(d) | Ty::Daftar(d) => (**d).clone(),
        _ => Ty::Bil,
    }
}

fn st_span(st: &Stmt) -> Span {
    match st {
        Stmt::Jika { span, .. }
        | Stmt::Selama { span, .. }
        | Stmt::UntukRentang { span, .. }
        | Stmt::UntukIsi { span, .. }
        | Stmt::Ikat { span, .. }
        | Stmt::Tugas { span, .. }
        | Stmt::Tegas { span, .. }
        | Stmt::Cocok { span, .. }
        | Stmt::Henti(span)
        | Stmt::Lanjut(span)
        | Stmt::Kembali(_, span) => *span,
        Stmt::Ekspresi(e) => e.span,
        Stmt::Blok(b) | Stmt::Takaman(b) => b.span,
    }
}

fn rentang_panjang(l: &str) -> String {
    format!("(and (>= {} 0) (<= {} 9223372036854775807))", l, l)
}

const MAKS_UNROLL: i128 = 64;
const ANGGARAN_UNROLL: usize = 256;
const BIAYA_MAKS: usize = ANGGARAN_UNROLL + 1;

fn num(v: i128) -> String {
    if v < 0 {
        format!("(- {})", -v)
    } else {
        v.to_string()
    }
}

fn batas128(t: &Ty) -> (i128, i128) {
    match t {
        Ty::Bil => (i64::MIN as i128, i64::MAX as i128),
        Ty::Bil32 => (i32::MIN as i128, i32::MAX as i128),
        Ty::Bil8 => (i8::MIN as i128, i8::MAX as i128),
        Ty::Nat => (0, u64::MAX as i128),
        Ty::Nat8 => (0, u8::MAX as i128),
        Ty::Huruf => (0, u8::MAX as i128),
        Ty::Log => (0, 1),
        _ => (i64::MIN as i128, i64::MAX as i128),
    }
}

fn domain(t: &Ty, term: &str) -> Option<String> {
    if yg_bulat(t) {
        let (lo, hi) = batas128(t);
        Some(format!(
            "(and (<= {} {}) (<= {} {}))",
            num(lo),
            term,
            term,
            num(hi)
        ))
    } else {
        None
    }
}

fn yg_bulat(t: &Ty) -> bool {
    matches!(
        t,
        Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Nat | Ty::Nat8 | Ty::Huruf
    )
}

fn bagi_t(a: &str, b: &str) -> String {
    format!(
        "(ite (>= {a} 0) (ite (>= {b} 0) (div {a} {b}) (- (div {a} (- {b})))) (ite (>= {b} 0) (- (div (- {a}) {b})) (div (- {a}) (- {b}))))",
        a = a,
        b = b
    )
}

#[derive(Default)]
struct Diubah {
    seluruh: HashSet<String>,
    elemen: HashSet<String>,
}

fn ditugaskan(b: &Block) -> Diubah {
    let mut s = Diubah::default();
    let mut bayang = HashSet::new();
    kumpul_tugas(b, &mut s, &mut bayang);
    s
}

fn akar_tugas(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Var(n) => Some(n),
        ExprKind::Indeks { dasar, .. } | ExprKind::Medan { dasar, .. } => akar_tugas(dasar),
        _ => None,
    }
}

fn kumpul_tugas(b: &Block, s: &mut Diubah, bayang: &mut HashSet<String>) {
    for st in &b.stmts {
        match st {
            Stmt::Ikat { nama, .. } => {
                bayang.insert(nama.clone());
            }
            Stmt::Tugas { target, .. } => {
                if let Some(n) = akar_tugas(target) {
                    if !bayang.contains(n) {
                        match target.kind {
                            ExprKind::Var(_) => {
                                s.seluruh.insert(n.to_string());
                            }
                            ExprKind::Indeks { .. } => {
                                s.elemen.insert(n.to_string());
                            }
                            _ => {}
                        }
                    }
                }
            }
            Stmt::Jika { maka, lain, .. } => {
                let mut bm = bayang.clone();
                kumpul_tugas(maka, s, &mut bm);
                if let Some(l) = lain {
                    let mut bl = bayang.clone();
                    kumpul_tugas(l, s, &mut bl);
                }
            }
            Stmt::Selama { badan, .. }
            | Stmt::UntukRentang { badan, .. }
            | Stmt::UntukIsi { badan, .. } => {
                let mut bb = bayang.clone();
                kumpul_tugas(badan, s, &mut bb);
            }
            Stmt::Blok(b) | Stmt::Takaman(b) => {
                let mut bb = bayang.clone();
                kumpul_tugas(b, s, &mut bb);
            }
            _ => {}
        }
    }
}

fn ada_lompat(b: &Block) -> bool {
    b.stmts.iter().any(|s| match s {
        Stmt::Henti(_) | Stmt::Lanjut(_) => true,
        Stmt::Jika { maka, lain, .. } => {
            ada_lompat(maka) || lain.as_ref().map(ada_lompat).unwrap_or(false)
        }
        Stmt::Selama { badan, .. }
        | Stmt::UntukRentang { badan, .. }
        | Stmt::UntukIsi { badan, .. } => ada_lompat(badan),
        Stmt::Blok(b) | Stmt::Takaman(b) => ada_lompat(b),
        _ => false,
    })
}

fn jalankan_z3(skrip: &str) -> (Hasil, Option<String>) {
    if std::env::var("NUSA_SMT").is_ok() {
        errln!("{}", skrip);
    }
    // Query dikirim lewat pipa. Tidak ada berkas sementara yang bisa diganti
    // pengguna lokal lain sebelum dibaca Z3.
    let Some(z3) = crate::kompilasi::alat::z3() else {
        return (
            Hasil::TidakDiketahui,
            Some("z3 tidak ditemukan di PATH".into()),
        );
    };
    // `:timeout` di skrip hanya batas lunak pemecah; `-T:` adalah batas
    // keras proses agar VC patologis tidak menggantung `nusa bukti`.
    let mut anak = match Command::new(z3)
        .args(["-smt2", "-in", "-T:30"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(a) => a,
        Err(e) => {
            let _ = writeln!(std::io::stderr(), "nusa: tidak dapat menjalankan z3: {}", e);
            return (Hasil::TidakDiketahui, None);
        }
    };
    // Tulis di utas terpisah: skrip besar melebihi penyangga pipa, dan Z3
    // bisa mulai menulis keluaran sebelum selesai membaca (deadlock).
    let penulis = anak.stdin.take().map(|mut masuk| {
        let skrip = skrip.to_string();
        std::thread::spawn(move || masuk.write_all(skrip.as_bytes()))
    });
    let anak = anak.wait_with_output();
    if let Some(Ok(Err(e))) = penulis.map(|p| p.join()) {
        if e.kind() != std::io::ErrorKind::BrokenPipe {
            let _ = writeln!(std::io::stderr(), "nusa: gagal menulis query Z3: {}", e);
        }
    }
    match anak {
        Ok(keluaran) => {
            let teks = String::from_utf8_lossy(&keluaran.stdout).to_string();
            let baris1 = teks.lines().next().unwrap_or("").trim().to_string();
            if baris1 == "unsat" {
                (Hasil::Terbukti, None)
            } else if baris1 == "sat" {
                let model: String = teks
                    .lines()
                    .skip(1)
                    .take(16)
                    .collect::<Vec<_>>()
                    .join(" ")
                    .replace("(define-fun ", "")
                    .replace(" () ", " = ")
                    .replace(['(', ')'], " ");
                (Hasil::Gagal, Some(model.trim().to_string()))
            } else {
                (
                    Hasil::TidakDiketahui,
                    Some(teks.lines().take(3).collect::<Vec<_>>().join(" ")),
                )
            }
        }
        Err(e) => {
            let _ = writeln!(std::io::stderr(), "nusa: z3 gagal: {}", e);
            (Hasil::TidakDiketahui, None)
        }
    }
}
