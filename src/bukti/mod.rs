//! Verifikasi formal: membangkitkan kondisi verifikasi (VC) dari kontrak
//! `perlu`/`jamin`/`invarian`/`tegas` dan pemeriksaan keamanan (batas indeks,
//! luber bilangan, bagi nol), lalu memeriksanya dengan Z3 melalui SMT-LIB2.

use crate::analisis::{Panggilan, Sema};
use crate::sintaks::ast::*;
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::process::{Command, Stdio};

mod ekspresi;
mod pengulangan;
mod pernyataan;
mod z3;

use pengulangan::{ada_lompat, ditugaskan};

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
