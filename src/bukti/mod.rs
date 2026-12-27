//! Verifikasi formal: membangkitkan kondisi verifikasi (VC) dari kontrak
//! `perlu`/`jamin`/`invarian`/`tegas` dan pemeriksaan keamanan (batas indeks,
//! luber bilangan, bagi nol), lalu memeriksanya dengan Z3 melalui SMT-LIB2.

use crate::analisis::{Panggilan, Sema};
use crate::ruang::nama_aman;
use crate::sintaks::ast::*;
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::process::{Command, Stdio};
use std::rc::Rc;

mod bentuk;
mod cocok;
mod contoh;
mod definisi;
mod diubah;
mod ekspresi;
mod logika;
mod pengulangan;
mod pernyataan;
mod peta;
mod teks;
mod tempat;
mod z3;

use peta::{Pc, Peta};

use bentuk::{lihat, Bentuk, Isi, Model};
use definisi::Bukaan;
use diubah::Diubah;
use ekspresi::indeks_pasti;
use pengulangan::ada_lompat;
use tempat::{Jejak, Langkah};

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
    /// Belum berlaku selama `isi` ada; lihat [`Vc::utuh`].
    term: String,
    /// Tipe isinya: `&T` menjadi `T`, lihat [`lihat`].
    ty: Ty,
    panjang: Option<String>,
    /// Rentang nilai suku yang pasti di bawah kondisi jalur pemiliknya
    /// (analisis interval). `None` berarti rentang tipenya; titik berarti
    /// konstanta. Tugas yang sudah pasti dari rentang tidak dikirim ke Z3.
    ///
    /// Untuk struk dan enumerasi: `None` bila semua bilangan di dalamnya muat
    /// di tipenya, dan [`TAK_BERBATAS`] bila mungkin tidak.
    rentang: Option<Rentang>,
    /// Struk yang medannya disimpan satu per satu.
    isi: Option<Rc<Isi>>,
}

/// Interval tertutup `[bawah, atas]` atas bilangan bulat matematis.
type Rentang = (i128, i128);

/// Interval tanpa batas (hasil aritmetika spesifikasi yang tak terhitung).
const TAK_BERBATAS: Rentang = (i128::MIN, i128::MAX);

impl Nl {
    fn baru(term: impl Into<String>, ty: Ty) -> Self {
        Nl {
            term: term.into(),
            ty,
            panjang: None,
            rentang: None,
            isi: None,
        }
    }

    fn berpanjang(mut self, panjang: Option<String>) -> Self {
        self.panjang = panjang;
        self
    }

    fn berentang(mut self, rentang: Option<Rentang>) -> Self {
        self.rentang = rentang;
        self
    }

    /// Nilai ini disimpan di tempat bertipe `t`, mis. larik sebagai irisan.
    fn bertipe(mut self, t: &Ty) -> Self {
        let asal = std::mem::replace(&mut self.ty, lihat(t).clone());
        if let Some(p) = panjang_tipe(&self.ty) {
            self.panjang = Some(p);
        } else if self.panjang.is_none() {
            self.panjang = panjang_tipe(&asal);
        }
        self
    }

    /// Rentang nilai bila tipenya bulat atau logika.
    fn batas(&self) -> Option<Rentang> {
        if !yg_bulat(&self.ty) && !bool_ty(&self.ty) {
            return None;
        }
        Some(self.rentang.unwrap_or_else(|| batas128(&self.ty)))
    }

    fn konstan(&self) -> Option<i128> {
        match self.rentang {
            Some((a, b)) if a == b => Some(a),
            _ => None,
        }
    }

    /// Sukunya sendiri sebuah literal, jadi nilainya berlaku di semua jalur.
    fn literal(&self) -> bool {
        (self.konstan()).is_some_and(|k| self.term == suku_literal(k, &self.ty))
    }
}

/// Suku literal bernilai `k` di tipe `t`.
fn suku_literal(k: i128, t: &Ty) -> String {
    match bool_ty(t) {
        true => (k == 1).to_string(),
        false => num(k),
    }
}

fn titik(v: i128) -> Option<Rentang> {
    Some((v, v))
}

/// `r` seluruhnya di dalam `[lo, hi]`.
fn di_dalam(r: Option<Rentang>, (lo, hi): Rentang) -> bool {
    matches!(r, Some((a, b)) if lo <= a && b <= hi)
}

/// Gabungan (hull) dua interval.
fn rentang_hull(a: Option<Rentang>, b: Option<Rentang>) -> Option<Rentang> {
    let ((a0, a1), (b0, b1)) = (a?, b?);
    Some((a0.min(b0), a1.max(b1)))
}

/// Interval hasil `+`, `-`, `*`; `None` bila batasnya melampaui i128.
fn rentang_aritmetika(op: BinOp, x: Rentang, y: Rentang) -> Option<Rentang> {
    let (a0, a1) = x;
    let (b0, b1) = y;
    match op {
        BinOp::Tambah => Some((a0.checked_add(b0)?, a1.checked_add(b1)?)),
        BinOp::Kurang => Some((a0.checked_sub(b1)?, a1.checked_sub(b0)?)),
        BinOp::Kali => {
            let c = [
                a0.checked_mul(b0)?,
                a0.checked_mul(b1)?,
                a1.checked_mul(b0)?,
                a1.checked_mul(b1)?,
            ];
            Some((*c.iter().min()?, *c.iter().max()?))
        }
        _ => None,
    }
}

/// Rentang hasil operasi bulat. Di luar spesifikasi operasinya diperiksa
/// luber (tugas terpisah), jadi setelahnya nilai berada di rentang tipe.
/// Di spesifikasi bilangan bersifat matematis, jadi tidak dipotong.
fn rentang_hasil(hitung: Option<Rentang>, ty: &Ty, spek: bool) -> Option<Rentang> {
    if spek {
        return Some(hitung.unwrap_or(TAK_BERBATAS));
    }
    let (lo, hi) = batas128(ty);
    match hitung {
        Some((a, b)) if a.max(lo) <= b.min(hi) => Some((a.max(lo), b.min(hi))),
        _ => None,
    }
}

/// Rentang operand sederhana tanpa efek samping: variabel atau literal.
fn rentang_operand(j: &Jalur, e: &Expr) -> Option<Rentang> {
    match &e.kind {
        ExprKind::Bil(v) => titik(*v as i128),
        ExprKind::Huruf(v) => titik(*v as i128),
        ExprKind::Uner(UnOp::Neg, x) => match &x.kind {
            ExprKind::Bil(v) => titik(-(*v as i128)),
            _ => None,
        },
        ExprKind::Var(n) => j.env.get(n).filter(|v| yg_bulat(&v.ty)).and_then(Nl::batas),
        _ => None,
    }
}

/// Persempit rentang variabel di jalur ini dari kondisi yang diketahui
/// `benar` (atau salah). Hanya pola `x op k`, `x op y`, serta `dan`, `atau`,
/// `bukan` di atasnya. Penyempitan berlaku di bawah kondisi jalur `j`, dan
/// penggabungan cabang mengambil hull-nya, jadi tetap sehat.
///
/// Kondisi dengan panggilan dilewati: panggilan bisa mengubah variabel
/// (lewat `&ubah`), sehingga variabel di env tidak lagi sama dengan yang
/// dibandingkan sebelum panggilan.
fn persempit(j: &mut Jalur, e: &Expr, benar: bool) {
    if murni(e) {
        persempit_dalam(j, e, benar);
    }
}

/// Ekspresi yang tidak pernah menjebak dan tidak menghasilkan fakta baru:
/// variabel, literal, perbandingan, dan operator logika.
fn polos(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Bil(_) | ExprKind::Huruf(_) | ExprKind::Log(_) | ExprKind::Var(_) => true,
        ExprKind::Uner(UnOp::Bukan, a) => polos(a),
        ExprKind::Biner(op, a, b) => {
            matches!(
                op,
                BinOp::Dan
                    | BinOp::Atau
                    | BinOp::Sama
                    | BinOp::TidakSama
                    | BinOp::Kecil
                    | BinOp::KecilSama
                    | BinOp::Besar
                    | BinOp::BesarSama
            ) && polos(a)
                && polos(b)
        }
        _ => false,
    }
}

/// Ekspresi tanpa panggilan atau akses memori: hanya variabel, literal,
/// dan operator.
fn murni(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Bil(_) | ExprKind::Huruf(_) | ExprKind::Log(_) | ExprKind::Var(_) => true,
        ExprKind::Uner(_, a) => murni(a),
        ExprKind::Biner(_, a, b) => murni(a) && murni(b),
        _ => false,
    }
}

fn persempit_dalam(j: &mut Jalur, e: &Expr, benar: bool) {
    match &e.kind {
        ExprKind::Biner(BinOp::Dan, a, b) if benar => {
            persempit_dalam(j, a, true);
            persempit_dalam(j, b, true);
        }
        ExprKind::Biner(BinOp::Atau, a, b) if !benar => {
            persempit_dalam(j, a, false);
            persempit_dalam(j, b, false);
        }
        ExprKind::Uner(UnOp::Bukan, a) => persempit_dalam(j, a, !benar),
        ExprKind::Biner(op, a, b) => {
            let op = match (op, benar) {
                (
                    BinOp::Kecil
                    | BinOp::KecilSama
                    | BinOp::Besar
                    | BinOp::BesarSama
                    | BinOp::Sama
                    | BinOp::TidakSama,
                    true,
                ) => *op,
                (BinOp::Kecil, false) => BinOp::BesarSama,
                (BinOp::KecilSama, false) => BinOp::Besar,
                (BinOp::Besar, false) => BinOp::KecilSama,
                (BinOp::BesarSama, false) => BinOp::Kecil,
                (BinOp::Sama, false) => BinOp::TidakSama,
                (BinOp::TidakSama, false) => BinOp::Sama,
                _ => return,
            };
            let (Some(ra), Some(rb)) = (rentang_operand(j, a), rentang_operand(j, b)) else {
                return;
            };
            let balik = match op {
                BinOp::Kecil => BinOp::Besar,
                BinOp::KecilSama => BinOp::BesarSama,
                BinOp::Besar => BinOp::Kecil,
                BinOp::BesarSama => BinOp::KecilSama,
                lain => lain,
            };
            if let ExprKind::Var(n) = &a.kind {
                sempitkan_var(j, n, op, rb);
            }
            if let ExprKind::Var(n) = &b.kind {
                sempitkan_var(j, n, balik, ra);
            }
        }
        _ => {}
    }
}

/// `x op [b0, b1]` diketahui benar: perketat rentang `x`.
fn sempitkan_var(j: &mut Jalur, nama: &str, op: BinOp, (b0, b1): Rentang) {
    let Some(v) = j.env.get(nama) else { return };
    let Some((lo, hi)) = v.batas().filter(|_| yg_bulat(&v.ty)) else {
        return;
    };
    let (lo2, hi2) = match op {
        BinOp::Kecil => (lo, hi.min(b1.saturating_sub(1))),
        BinOp::KecilSama => (lo, hi.min(b1)),
        BinOp::Besar => (lo.max(b0.saturating_add(1)), hi),
        BinOp::BesarSama => (lo.max(b0), hi),
        BinOp::Sama => (lo.max(b0), hi.min(b1)),
        BinOp::TidakSama if b0 == b1 && b0 == lo => (lo.saturating_add(1), hi),
        BinOp::TidakSama if b0 == b1 && b0 == hi => (lo, hi.saturating_sub(1)),
        _ => return,
    };
    // Kosong berarti jalur ini mustahil; biarkan, Z3 yang memutuskan.
    if lo2 > hi2 || (lo2, hi2) == (lo, hi) {
        return;
    }
    let mut baru = v.clone();
    baru.rentang = Some((lo2, hi2));
    j.env.insert(nama.to_string(), baru);
}

/// Nilai logika yang pasti dari perbandingan dua interval bulat.
fn bandingkan_rentang(op: BinOp, x: Rentang, y: Rentang) -> Option<Rentang> {
    let (a0, a1) = x;
    let (b0, b1) = y;
    let benar = match op {
        BinOp::Kecil => (a1 < b0).then_some(true).or((a0 >= b1).then_some(false)),
        BinOp::KecilSama => (a1 <= b0).then_some(true).or((a0 > b1).then_some(false)),
        BinOp::Besar => (a0 > b1).then_some(true).or((a1 <= b0).then_some(false)),
        BinOp::BesarSama => (a0 >= b1).then_some(true).or((a1 < b0).then_some(false)),
        BinOp::Sama => {
            if a0 == a1 && b0 == b1 && a0 == b0 {
                Some(true)
            } else if a1 < b0 || b1 < a0 {
                Some(false)
            } else {
                None
            }
        }
        BinOp::TidakSama => {
            if a0 == a1 && b0 == b1 && a0 == b0 {
                Some(false)
            } else if a1 < b0 || b1 < a0 {
                Some(true)
            } else {
                None
            }
        }
        _ => None,
    }?;
    titik(benar as i128)
}

type Env = Peta<Nl>;

struct Vc<'a> {
    sema: &'a Sema,
    prog: &'a Prog,
    /// Indeks fungsi program menurut nama.
    indeks_fungsi: &'a HashMap<String, usize>,
    /// Peran setiap fungsi program di dalam kontrak.
    logika: &'a [logika::Info],
    /// Fungsi yang sedang dibuktikan dan nomornya.
    indeks: usize,
    fungsi: &'a Fungsi,
    /// Skrip SMT-LIB2 bertahap untuk seluruh fungsi: deklarasi, definisi,
    /// penjaga kondisi jalur, dan pemeriksaan tiap tugas, urut pembuatan.
    skrip: String,
    /// Simbol yang dideklarasikan `segar` (untuk contoh penyangkal).
    simbol: HashSet<String>,
    /// Fungsi tak tertafsir dan sort yang sudah dideklarasikan.
    fungsi_smt: HashSet<String>,
    /// Sifat tipe bernama, dan nilai bertingkat yang sudah diuraikan.
    bentuk: &'a Bentuk,
    model: Model,
    /// Definisi konstanta segar (`c` -> suku), untuk memperjelas deskripsi
    /// tugas dan contoh penyangkal.
    arti: HashMap<String, String>,
    /// Konstanta untuk suku panjang yang harus tetap satu nama di mana pun ia
    /// disebut, mis. argumen fungsi di kontrak.
    atom_suku: HashMap<String, String>,
    nomor_penjaga: u32,
    /// Jumlah tugas yang sudah pasti dari analisis interval.
    tugas_pasti: usize,
    tugas: Vec<Tugas>,
    versi: HashMap<String, u32>,
    spek: bool,
    lewat: Option<String>,
    /// Nama yang dideklarasikan setiap blok yang sedang berjalan, dan artinya
    /// sebelum itu.
    lingkup: Vec<Vec<(String, Option<Nl>)>>,
    /// Nilai parameter. Parameter tidak dapat diubah, hanya dibayangi.
    params: Vec<Nl>,
    bukaan: Bukaan,
    /// Variabel yang dipinjam `&ubah` sebagai argumen panggilan yang sedang
    /// dievaluasi (satu lapis per panggilan). Isinya tidak diketahui lagi
    /// setelah panggilan itu selesai.
    dipinjam_ubah: Vec<Vec<Jejak>>,
    unroll_budget: usize,
    /// Batas waktu keras untuk proses Z3 fungsi ini.
    tenggat: std::time::Instant,
}

pub fn periksa(prog: &Prog, sema: &Sema, _berkas: &str) -> Laporan {
    let mut lap = Laporan {
        fungsi: Vec::new(),
        terbukti: 0,
        gagal: 0,
        tidak_diketahui: 0,
        dilewati: 0,
    };
    // Anggaran waktu Z3 untuk seluruh program; tiap fungsi juga dibatasi
    // BATAS_FUNGSI. Setelah habis, sisa tugas menjadi "tidak diketahui".
    let mulai = std::time::Instant::now();
    let akhir_program = mulai + anggaran_program();
    let indeks_fungsi: HashMap<String, usize> = prog
        .fungsi
        .iter()
        .enumerate()
        .map(|(i, f)| (f.nama.clone(), i))
        .collect();
    let bentuk = Bentuk::telaah(sema);
    let logika = logika::telaah(prog, sema, &indeks_fungsi, &bentuk);
    for (i, f) in prog.fungsi.iter().enumerate() {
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
        let info = &logika[i];
        let mut hasil = HasilFungsi {
            nama: match f.lemma {
                true => format!("lemma {}", f.nama),
                false => f.nama.clone(),
            },
            tugas: vec![],
            dilewati: None,
            catatan: vec![],
        };
        // Definisi dan programnya dibuktikan terpisah: definisi tidak boleh
        // memakai fakta yang hanya berlaku karena program sudah berjalan.
        let bagian = [f.lemma || info.dibuktikan(f), !f.lemma];
        for (matematis, _) in [true, false].into_iter().zip(bagian).filter(|b| b.1) {
            let mut vc = Vc {
                sema,
                prog,
                indeks_fungsi: &indeks_fungsi,
                logika: &logika,
                indeks: i,
                fungsi: f,
                skrip: String::new(),
                simbol: HashSet::new(),
                fungsi_smt: HashSet::new(),
                bentuk: &bentuk,
                model: Model::baru(f.nomor.1 - f.nomor.0),
                arti: HashMap::new(),
                atom_suku: HashMap::new(),
                nomor_penjaga: 0,
                tugas_pasti: 0,
                tugas: Vec::new(),
                versi: HashMap::new(),
                spek: false,
                lewat: None,
                lingkup: Vec::new(),
                params: Vec::new(),
                bukaan: Bukaan::baru(f.nomor.1 - f.nomor.0),
                dipinjam_ubah: Vec::new(),
                unroll_budget: ANGGARAN_UNROLL,
                tenggat: akhir_program.min(std::time::Instant::now() + BATAS_FUNGSI),
            };
            match matematis {
                true => vc.jalankan_matematis(),
                false => vc.jalankan(),
            }
            vc.selesai(&mut hasil);
        }
        if hasil.dilewati.is_some() {
            hasil.tugas.clear();
        }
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
    for nama in &sema.generik_menganggur {
        lap.fungsi.push(HasilFungsi {
            nama: nama.clone(),
            tugas: vec![],
            dilewati: Some(
                "fungsi generik dibuktikan per tipe, dan belum ada yang memanggilnya".into(),
            ),
            catatan: vec![],
        });
        lap.dilewati += 1;
    }
    lap
}

/// Batas waktu Z3 per fungsi.
const BATAS_FUNGSI: std::time::Duration = std::time::Duration::from_secs(60);

/// Anggaran waktu Z3 seluruh program: `NUSA_BUKTI_DETIK` atau 300 detik.
fn anggaran_program() -> std::time::Duration {
    let detik = std::env::var("NUSA_BUKTI_DETIK")
        .ok()
        .and_then(|v| v.trim().parse::<u64>().ok())
        .unwrap_or(300);
    std::time::Duration::from_secs(detik)
}

/// Parameter dan hasil yang nilainya dapat dilacak. Isi wadah dan `pecah`
/// tidak diketahui, tetapi nilainya sendiri boleh disimpan dan diteruskan.
fn boleh_verifikasi(t: &Ty) -> bool {
    match t {
        Ty::Array(d, _) | Ty::Irisan(d) => boleh_verifikasi(d),
        Ty::Ref { ubah, dalam } => !ubah && boleh_verifikasi(dalam),
        Ty::Fungsi(_) => false,
        _ => true,
    }
}

/// Panjang yang sudah diketahui dari tipenya.
fn panjang_tipe(t: &Ty) -> Option<String> {
    match lihat(t) {
        Ty::Array(_, n) => Some(n.to_string()),
        _ => None,
    }
}

/// `nama` tanpa huruf yang tidak boleh ada di simbol SMT. Nama berbeda dapat
/// menjadi sama, jadi nomor versinya dihitung menurut hasilnya.
fn nama_simbol(nama: &str) -> String {
    let sah = |c: char| c.is_alphanumeric() || c == '_';
    nama.chars().map(|c| if sah(c) { c } else { '_' }).collect()
}

/// Nama tipe `t` sebuah nilai; `tertulis` hanya bila analisis tidak
/// mencatatnya.
fn nama_lengkap<'a>(t: &'a Ty, tertulis: &'a str) -> &'a str {
    match t {
        Ty::Nama(n) => n,
        _ => tertulis,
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
        let bersih = nama_simbol(nama);
        let v = self.versi.entry(bersih.clone()).or_insert(0);
        *v += 1;
        let s = format!("{}_{}", bersih, *v);
        let srt = self.sort(ty);
        self.deklarasi(&s, &srt);
        self.sajikan(&s, ty);
        s
    }

    /// Simbol segar untuk nilai saat jalan (hasil panggilan, nilai buram):
    /// nilai bertipe bulat selalu berada di rentang tipenya, jadi batas itu
    /// diasumsikan secara global. Tanpa ini z3 memberi contoh penyangkal
    /// mustahil seperti hasil `bil8` bernilai 2^63 - 1.
    fn segar_nilai(&mut self, nama: &str, ty: &Ty) -> String {
        let s = self.segar(nama, ty);
        if *lihat(ty) != Ty::Teks {
            if let Some(d) = self.syarat_tipe(ty, &s) {
                self.skrip.push_str(&format!("(assert {})\n", d));
            }
        }
        s
    }

    /// Panjang nilai segar bertipe `ty`: tetap untuk larik, simbol bebas
    /// yang tidak negatif untuk teks. Fakta itu selalu benar, jadi boleh
    /// diasumsikan secara global.
    fn panjang_segar(&mut self, nama: &str, ty: &Ty) -> Option<String> {
        if *lihat(ty) != Ty::Teks {
            return panjang_tipe(ty);
        }
        let l = self.segar(&format!("{}_panjang", nama), &Ty::Bil);
        self.skrip
            .push_str(&format!("(assert {})\n", rentang_panjang(&l)));
        Some(l)
    }

    fn deklarasi(&mut self, nama: &str, srt: &str) {
        self.skrip
            .push_str(&format!("(declare-fun {} () {})\n", nama, srt));
        self.simbol.insert(nama.to_string());
    }

    /// Ikat suku tak-atomik ke konstanta segar dengan definisi global
    /// `(= c suku)`. Nilai variabel di lingkungan selalu atomik, sehingga
    /// suku tidak tumbuh berlipat lewat penugasan dan penggabungan jalur
    /// (dulu `jika` berurutan menggandakan suku `ite` tiap kali).
    fn definisi(&mut self, dasar: &str, ty: &Ty, suku: String) -> String {
        if atomik(&suku) || suku.contains("forall") {
            return suku;
        }
        let srt = self.sort(ty);
        let bersih = nama_simbol(dasar);
        let v = self.versi.entry(format!("{}__d", bersih)).or_insert(0);
        *v += 1;
        let c = format!("{}__d{}", bersih, *v);
        self.deklarasi(&c, &srt);
        self.sajikan(&c, ty);
        self.skrip
            .push_str(&format!("(assert (= {} {}))\n", c, suku));
        self.arti.insert(c.clone(), suku);
        c
    }

    /// Ganti konstanta segar di teks dengan definisinya selama hasilnya
    /// tetap pendek (hanya untuk tampilan).
    fn jelaskan(&self, teks: &str) -> String {
        let mut hasil = teks.to_string();
        for _ in 0..4 {
            let mut berubah = false;
            let mut baru = String::with_capacity(hasil.len());
            let mut token = String::new();
            let mut tutup = |token: &mut String, baru: &mut String| {
                match self.arti.get(token.as_str()) {
                    Some(d) if d.len() <= 80 => {
                        baru.push_str(d);
                        berubah = true;
                    }
                    _ => baru.push_str(token),
                }
                token.clear();
            };
            for c in hasil.chars() {
                if c.is_alphanumeric() || matches!(c, '_' | '.' | '!') {
                    token.push(c);
                } else {
                    tutup(&mut token, &mut baru);
                    baru.push(c);
                }
            }
            tutup(&mut token, &mut baru);
            if !berubah || baru.len() > 200 {
                break;
            }
            hasil = baru;
        }
        hasil
    }

    /// Nilai yang akan disimpan di lingkungan: suku dan panjangnya atomik.
    fn simpan_atomik(&mut self, nama: &str, mut n: Nl) -> Nl {
        n.term = self.definisi(nama, &n.ty.clone(), std::mem::take(&mut n.term));
        if let Some(p) = n.panjang.take() {
            n.panjang = Some(self.definisi(&format!("{}_panjang", nama), &Ty::Bil, p));
        }
        n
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
        let ty = n.ty.clone();
        n.panjang = match ty {
            Ty::Irisan(_) => {
                let l = self.segar(&format!("{}_panjang", n.term), &Ty::Bil);
                j.pc.push(rentang_panjang(&l));
                Some(l)
            }
            ty => {
                let dasar = if atomik(&n.term) { &n.term } else { "teks" };
                self.panjang_segar(dasar, &ty)
            }
        };
    }

    /// Jalankan `isi` di lingkup baru yang berisi `nama`, lalu kembalikan arti
    /// nama-nama yang dibayanginya.
    fn di_lingkup<T>(
        &mut self,
        nama: Vec<(String, Nl)>,
        j: &mut Jalur,
        isi: impl FnOnce(&mut Self, &mut Jalur) -> T,
    ) -> T {
        self.lingkup.push(Vec::new());
        for (n, v) in nama {
            self.deklarasikan(n, v, j);
        }
        let hasil = isi(self, j);
        if let Some(l) = self.lingkup.pop() {
            pulihkan(&mut j.env, l);
        }
        hasil
    }

    fn deklarasikan(&mut self, nama: String, n: Nl, j: &mut Jalur) {
        if let Some(l) = self.lingkup.last_mut() {
            l.push((nama.clone(), j.env.get(&nama).cloned()));
        }
        j.env.insert(nama, n);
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
                .and_then(|v| v.konstan().map(|k| Self::tertanda(k, &v.ty))),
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

/// Nama yang dideklarasikan sebuah lingkup kembali berarti seperti di luarnya.
fn pulihkan(env: &mut Env, lama: Vec<(String, Option<Nl>)>) {
    for (n, v) in lama.into_iter().rev() {
        match v {
            Some(v) => env.insert(n, v),
            None => env.remove(&n),
        }
    }
}

#[derive(Clone)]
struct Jalur {
    env: Env,
    pc: Pc,
    hidup: bool,
}

/// Simbol, angka, atau angka negatif `(- 5)`.
fn atomik(s: &str) -> bool {
    !s.starts_with('(')
        || (s.starts_with("(- ")
            && s.ends_with(')')
            && s[3..s.len() - 1].bytes().all(|b| b.is_ascii_digit()))
}

fn elemen(t: &Ty) -> Ty {
    match lihat(t) {
        Ty::Array(d, _) | Ty::Irisan(d) | Ty::Daftar(d) => (**d).clone(),
        Ty::Teks => Ty::Huruf,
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
/// Suku yang lebih panjang dari ini diikat ke konstanta segar.
const BATAS_SUKU: usize = 256;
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
