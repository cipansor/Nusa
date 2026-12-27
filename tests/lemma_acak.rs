//! Lemma, definisi, dan induksi dibandingkan dengan evaluator kecil yang
//! ditulis terpisah di berkas ini.
//!
//! Setiap iterasi membuat fungsi rekursif dan lemma acak. Klaimnya sengaja
//! hampir benar: cocok untuk beberapa masukan pertama, dan sering salah
//! sesudahnya. Bila `nusa bukti` menyatakannya terbukti, klaim itu harus benar
//! untuk setiap masukan yang dicoba, apa pun nilai fungsi di luar `perlu`-nya.
//!
//! ```text
//! NUSA_LEMMA_ITER=2000 NUSA_LEMMA_BENIH=3 cargo test --release --test lemma_acak -- --nocapture
//! ```

mod umum;

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use umum::Acak;

const MAKS: i128 = i64::MAX as i128;
const MIN: i128 = i64::MIN as i128;
const DALAM: usize = 400;

#[derive(Clone, Debug)]
enum E {
    K(i128),
    /// Parameter ke-i.
    P(usize),
    Hasil,
    /// Variabel yang diubah loop, dan indeksnya.
    S,
    I,
    Op(char, Box<E>, Box<E>),
    Panggil(usize, Vec<E>),
    Jika(Box<C>, Box<E>, Box<E>),
}

#[derive(Clone, Debug)]
enum C {
    Banding(&'static str, E, E),
    Dan(Box<C>, Box<C>),
    Atau(Box<C>, Box<C>),
    Bukan(Box<C>),
}

#[derive(Clone, Debug)]
enum Langkah {
    /// `jika c { kembali e }`
    Kembali(C, E),
    /// `jika c { gagal("x") }`
    Gagal(C),
    Tegas(C),
    /// Lemma, di bawah syarat.
    Lemma(Option<C>, usize, Vec<E>),
}

#[derive(Clone, Debug, Default)]
struct Fungsi {
    arah: usize,
    perlu: Vec<C>,
    jamin: Vec<C>,
    susut: Vec<E>,
    badan: Vec<Langkah>,
    akhir: Option<E>,
    /// Badannya memakai loop, jadi tidak menjadi definisi.
    ulang: Option<Ulang>,
}

/// `s` mulai dari `awal`, lalu menjadi `langkah` untuk setiap `i`.
#[derive(Clone, Debug)]
struct Ulang {
    selama: bool,
    inklusif: bool,
    awal: E,
    dari: E,
    sampai: E,
    invarian: Vec<C>,
    langkah: E,
}

#[derive(Clone, Debug, Default)]
struct Program {
    fungsi: Vec<Fungsi>,
    lemma: Vec<Fungsi>,
}

const PARAM: [&str; 2] = ["n", "m"];

impl E {
    fn tulis(&self) -> String {
        match self {
            E::K(k) if *k == MIN => "(0 - 9223372036854775807 - 1)".into(),
            E::K(k) if *k < 0 => format!("(0 - {})", -k),
            E::K(k) => k.to_string(),
            E::P(i) => PARAM[*i].into(),
            E::Hasil => "hasil".into(),
            E::S => "s".into(),
            E::I => "i".into(),
            E::Op(o, a, b) => format!("({} {o} {})", a.tulis(), b.tulis()),
            E::Panggil(f, a) => format!("f{f}({})", daftar(a)),
            E::Jika(c, a, b) => {
                format!(
                    "(jika {} {{ {} }} lain {{ {} }})",
                    c.tulis(),
                    a.tulis(),
                    b.tulis()
                )
            }
        }
    }

    fn sebut(&self, s: &mut HashSet<usize>) {
        match self {
            E::K(_) | E::P(_) | E::Hasil | E::S | E::I => {}
            E::Op(_, a, b) => {
                a.sebut(s);
                b.sebut(s);
            }
            E::Panggil(f, a) => {
                s.insert(*f);
                a.iter().for_each(|x| x.sebut(s));
            }
            E::Jika(c, a, b) => {
                c.sebut(s);
                a.sebut(s);
                b.sebut(s);
            }
        }
    }
}

impl C {
    fn tulis(&self) -> String {
        match self {
            C::Banding(o, a, b) => format!("({} {o} {})", a.tulis(), b.tulis()),
            C::Dan(a, b) => format!("({} dan {})", a.tulis(), b.tulis()),
            C::Atau(a, b) => format!("({} atau {})", a.tulis(), b.tulis()),
            C::Bukan(a) => format!("(bukan {})", a.tulis()),
        }
    }

    fn sebut(&self, s: &mut HashSet<usize>) {
        match self {
            C::Banding(_, a, b) => {
                a.sebut(s);
                b.sebut(s);
            }
            C::Dan(a, b) | C::Atau(a, b) => {
                a.sebut(s);
                b.sebut(s);
            }
            C::Bukan(a) => a.sebut(s),
        }
    }
}

/// `x` dengan `s` dan `i` diganti.
fn isikan(x: &C, s: &E, i: &E) -> C {
    fn e(x: &E, s: &E, i: &E) -> E {
        let k = |x: &E| Box::new(e(x, s, i));
        match x {
            E::S => s.clone(),
            E::I => i.clone(),
            E::K(_) | E::P(_) | E::Hasil => x.clone(),
            E::Op(o, a, b) => E::Op(*o, k(a), k(b)),
            E::Panggil(f, a) => E::Panggil(*f, a.iter().map(|x| e(x, s, i)).collect()),
            E::Jika(c, a, b) => E::Jika(Box::new(isikan(c, s, i)), k(a), k(b)),
        }
    }
    let k = |x: &C| Box::new(isikan(x, s, i));
    match x {
        C::Banding(o, a, b) => C::Banding(o, e(a, s, i), e(b, s, i)),
        C::Dan(a, b) => C::Dan(k(a), k(b)),
        C::Atau(a, b) => C::Atau(k(a), k(b)),
        C::Bukan(a) => C::Bukan(k(a)),
    }
}

fn daftar(a: &[E]) -> String {
    let a: Vec<String> = a.iter().map(E::tulis).collect();
    a.join(", ")
}

impl Fungsi {
    fn tulis(&self, nama: &str, lemma: bool) -> String {
        let p: Vec<String> = PARAM[..self.arah]
            .iter()
            .map(|p| format!("{p}: bil"))
            .collect();
        let mut s = match lemma {
            true => format!("lemma {nama}({})\n", p.join(", ")),
            false => format!("fungsi {nama}({}) -> bil\n", p.join(", ")),
        };
        for c in &self.perlu {
            s += &format!("    perlu {}\n", c.tulis());
        }
        for c in &self.jamin {
            s += &format!("    jamin {}\n", c.tulis());
        }
        if !self.susut.is_empty() {
            s += &format!("    susut {}\n", daftar(&self.susut));
        }
        s += "{\n";
        if let Some(u) = &self.ulang {
            let inv: String = (u.invarian.iter())
                .map(|c| format!("        invarian {}\n", c.tulis()))
                .collect();
            let (dari, sampai, langkah) = (u.dari.tulis(), u.sampai.tulis(), u.langkah.tulis());
            s += &format!("    ubah s = {}\n", u.awal.tulis());
            s += &match u.selama {
                true => {
                    let o = if u.inklusif { "<=" } else { "<" };
                    format!("    ubah i = {dari}\n    selama i {o} {sampai}\n{inv}    {{ s = {langkah} i += 1 }}\n")
                }
                false => {
                    let o = if u.inklusif { "..=" } else { ".." };
                    format!("    untuk i dalam {dari}{o}{sampai}\n{inv}    {{ s = {langkah} }}\n")
                }
            };
        }
        for l in &self.badan {
            s += &match l {
                Langkah::Kembali(c, e) => {
                    format!("    jika {} {{ kembali {} }}\n", c.tulis(), e.tulis())
                }
                Langkah::Gagal(c) => format!("    jika {} {{ gagal(\"x\") }}\n", c.tulis()),
                Langkah::Tegas(c) => format!("    tegas {}\n", c.tulis()),
                Langkah::Lemma(None, l, a) => format!("    l{l}({})\n", daftar(a)),
                Langkah::Lemma(Some(c), l, a) => {
                    format!("    jika {} {{ l{l}({}) }}\n", c.tulis(), daftar(a))
                }
            };
        }
        if let Some(e) = &self.akhir {
            s += &format!("    kembali {}\n", e.tulis());
        }
        s + "}\n"
    }

    /// Fungsi dan lemma yang disebut di mana pun.
    fn sebut(&self) -> (HashSet<usize>, HashSet<usize>) {
        let (mut f, mut l) = (HashSet::new(), HashSet::new());
        self.perlu
            .iter()
            .chain(&self.jamin)
            .for_each(|c| c.sebut(&mut f));
        self.susut
            .iter()
            .chain(&self.akhir)
            .for_each(|e| e.sebut(&mut f));
        if let Some(u) = &self.ulang {
            [&u.awal, &u.dari, &u.sampai, &u.langkah]
                .into_iter()
                .for_each(|e| e.sebut(&mut f));
            u.invarian.iter().for_each(|c| c.sebut(&mut f));
        }
        for x in &self.badan {
            match x {
                Langkah::Kembali(c, e) => {
                    c.sebut(&mut f);
                    e.sebut(&mut f);
                }
                Langkah::Gagal(c) | Langkah::Tegas(c) => c.sebut(&mut f),
                Langkah::Lemma(c, n, a) => {
                    l.insert(*n);
                    c.iter().for_each(|c| c.sebut(&mut f));
                    a.iter().for_each(|e| e.sebut(&mut f));
                }
            }
        }
        (f, l)
    }
}

impl Program {
    fn tulis(&self) -> String {
        let mut s = String::new();
        for (i, f) in self.fungsi.iter().enumerate() {
            s += &f.tulis(&format!("f{i}"), false);
        }
        for (i, f) in self.lemma.iter().enumerate() {
            s += &f.tulis(&format!("l{i}"), true);
        }
        // Semuanya disebut di kontrak, jadi berakhirnya ikut dibuktikan.
        let semua: Vec<String> = (self.fungsi.iter().enumerate())
            .map(|(i, f)| format!("f{i}({0}) == f{i}({0})", vec!["0"; f.arah].join(", ")))
            .collect();
        s + &format!(
            "lemma pakai() jamin {} {{ }}\nfungsi utama() {{ }}\n",
            semua.join(" dan ")
        )
    }
}

#[derive(Clone, Debug, PartialEq)]
enum Henti {
    /// Rekursi terlalu dalam.
    Dalam,
    /// Program berhenti lewat `gagal`.
    Gagal,
    Langgar(String),
}

type Hasil<T> = Result<T, Henti>;

/// Penjaga dijalankan atau tidak, fungsinya, dan argumennya.
type Kunci = (bool, usize, Vec<i128>);

/// Evaluator: `jalan` menurut aturan program (berbatas `bil`, `perlu`
/// dipatuhi), selain itu menurut kontrak (bilangan tanpa batas, nilai di luar
/// `perlu` sembarang menurut `benih`).
struct Hitung<'a> {
    p: &'a Program,
    benih: u64,
    ingat: RefCell<HashMap<Kunci, Hasil<i128>>>,
}

struct Tempat<'a> {
    args: &'a [i128],
    hasil: i128,
    s: i128,
    i: i128,
    jalan: bool,
    dalam: usize,
}

fn tempat(args: &[i128], jalan: bool, dalam: usize) -> Tempat<'_> {
    Tempat {
        args,
        hasil: 0,
        s: 0,
        i: 0,
        jalan,
        dalam,
    }
}

impl Hitung<'_> {
    fn sembarang(&self, x: &str) -> i128 {
        let mut h = self.benih.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1234_5678;
        for b in x.bytes() {
            h = (h ^ u64::from(b)).wrapping_mul(0x100_0000_01B3);
        }
        i128::from(h >> 20) % 7 - 3
    }

    fn e(&self, e: &E, t: &Tempat) -> Hasil<i128> {
        let muat = |x: Option<i128>| match x {
            Some(x) if !t.jalan || (MIN..=MAKS).contains(&x) => Ok(x),
            Some(x) => Err(Henti::Langgar(format!("luber: {x} pada {}", e.tulis()))),
            // Terlalu besar untuk evaluator ini.
            None => Err(Henti::Dalam),
        };
        match e {
            E::K(k) => Ok(*k),
            E::P(i) => Ok(t.args[*i]),
            E::Hasil => Ok(t.hasil),
            E::S => Ok(t.s),
            E::I => Ok(t.i),
            E::Op(o, a, b) => {
                let (a, b) = (self.e(a, t)?, self.e(b, t)?);
                match o {
                    '+' => muat(a.checked_add(b)),
                    '-' => muat(a.checked_sub(b)),
                    '*' => muat(a.checked_mul(b)),
                    _ if b == 0 && t.jalan => Err(Henti::Langgar("bagi nol".into())),
                    // `a % b` berarti `a - b * (a / b)`, dan `a / 0`
                    // sembarang selain bahwa `(0 - a) / 0 == 0 - a / 0`.
                    '%' if b == 0 => Ok(a),
                    _ if b == 0 => Ok(a.signum() * self.sembarang(&a.abs().to_string())),
                    '/' => muat(a.checked_div(b)),
                    _ => muat(a.checked_rem(b)),
                }
            }
            E::Panggil(f, a) => {
                let mut args = Vec::new();
                for x in a {
                    args.push(self.e(x, t)?);
                }
                self.nilai(*f, args, t.jalan, t.dalam + 1)
            }
            E::Jika(c, a, b) => match self.c(c, t)? {
                true => self.e(a, t),
                false => self.e(b, t),
            },
        }
    }

    fn c(&self, c: &C, t: &Tempat) -> Hasil<bool> {
        Ok(match c {
            C::Banding(o, a, b) => {
                let (a, b) = (self.e(a, t)?, self.e(b, t)?);
                match *o {
                    "==" => a == b,
                    "!=" => a != b,
                    "<" => a < b,
                    "<=" => a <= b,
                    ">" => a > b,
                    _ => a >= b,
                }
            }
            C::Dan(a, b) => self.c(a, t)? && self.c(b, t)?,
            C::Atau(a, b) => self.c(a, t)? || self.c(b, t)?,
            C::Bukan(a) => !self.c(a, t)?,
        })
    }

    fn domain(&self, f: &Fungsi, args: &[i128], dalam: usize) -> Hasil<bool> {
        if !args.iter().all(|a| (MIN..=MAKS).contains(a)) {
            return Ok(false);
        }
        let t = tempat(args, false, dalam);
        for c in &f.perlu {
            if !self.c(c, &t)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn nilai(&self, i: usize, args: Vec<i128>, jalan: bool, dalam: usize) -> Hasil<i128> {
        if dalam > DALAM {
            return Err(Henti::Dalam);
        }
        let kunci = (jalan, i, args.clone());
        if let Some(h) = self.ingat.borrow().get(&kunci) {
            return h.clone();
        }
        let f = &self.p.fungsi[i];
        let hasil = match self.domain(f, &args, dalam) {
            Err(x) => Err(x),
            Ok(false) if jalan => Err(Henti::Langgar(format!("perlu f{i}({args:?})"))),
            Ok(false) => Ok(self.sembarang(&format!("{i}{args:?}"))),
            Ok(true) => self.badan(i, &args, jalan, dalam),
        };
        self.ingat.borrow_mut().insert(kunci, hasil.clone());
        hasil
    }

    fn badan(&self, i: usize, args: &[i128], jalan: bool, dalam: usize) -> Hasil<i128> {
        let f = &self.p.fungsi[i];
        let mut t = tempat(args, jalan, dalam);
        if let Some(u) = &f.ulang {
            self.ulang(u, &mut t)?;
        }
        let mut nilai = None;
        for l in &f.badan {
            match l {
                Langkah::Kembali(c, e) if self.c(c, &t)? => {
                    nilai = Some(self.e(e, &t)?);
                    break;
                }
                Langkah::Gagal(c) if self.c(c, &t)? => {
                    return match jalan {
                        true => Err(Henti::Gagal),
                        false => Ok(self.sembarang(&format!("{i}{args:?}"))),
                    }
                }
                Langkah::Tegas(c) if jalan && !self.c(c, &t)? => {
                    return Err(Henti::Langgar(format!("tegas f{i}({args:?})")))
                }
                _ => {}
            }
        }
        let nilai = match (nilai, &f.akhir) {
            (Some(n), _) => n,
            (None, Some(e)) => self.e(e, &t)?,
            (None, None) => 0,
        };
        if jalan {
            t.hasil = nilai;
            t.jalan = false;
            for c in &f.jamin {
                if !self.c(c, &t)? {
                    let c = c.tulis();
                    return Err(Henti::Langgar(format!(
                        "jamin f{i}({args:?}) = {nilai}: {c}"
                    )));
                }
            }
        }
        Ok(nilai)
    }
}

impl Hitung<'_> {
    fn ulang(&self, u: &Ulang, t: &mut Tempat) -> Hasil<()> {
        t.s = self.e(&u.awal, t)?;
        t.i = self.e(&u.dari, t)?;
        let batas = |t: &Tempat| -> Hasil<i128> {
            let b = self.e(&u.sampai, t)?;
            Ok(b + i128::from(u.inklusif))
        };
        let awal = batas(t)?;
        for putaran in 0.. {
            if t.jalan {
                t.jalan = false;
                for c in &u.invarian {
                    if !self.c(c, t)? {
                        let di = format!("s = {}, i = {}", t.s, t.i);
                        return Err(Henti::Langgar(format!("invarian {} ({di})", c.tulis())));
                    }
                }
                t.jalan = true;
            }
            if t.i >= if u.selama { batas(t)? } else { awal } {
                break;
            }
            if putaran > DALAM {
                return Err(Henti::Dalam);
            }
            t.s = self.e(&u.langkah, t)?;
            t.i += 1;
            if u.selama && t.jalan && t.i > MAKS {
                return Err(Henti::Langgar("luber: i".into()));
            }
        }
        Ok(())
    }
}

struct Gen {
    r: Acak,
    p: Program,
}

fn op(o: char, a: E, b: E) -> E {
    E::Op(o, Box::new(a), Box::new(b))
}

fn banding(o: &'static str, a: E, b: E) -> C {
    C::Banding(o, a, b)
}

const BANDING: [&str; 6] = ["==", "!=", "<", "<=", ">", ">="];

impl Gen {
    fn kecil(&mut self) -> E {
        E::K(self.r.bawah(6) as i128 - 1)
    }

    fn param(&mut self, arah: usize) -> E {
        match arah {
            0 => self.kecil(),
            n => E::P(self.r.bawah(n)),
        }
    }

    fn mengecil(&mut self, p: E) -> E {
        match self.r.bawah(12) {
            0 => op('-', p, E::K(2)),
            1 => op('/', p, E::K(2)),
            2 => op('+', p, E::K(1)),
            3 => p,
            4 => op('%', p, E::K(3)),
            _ => op('-', p, E::K(1)),
        }
    }

    /// Argumen panggilan ke fungsi berparameter `n`.
    fn argumen(&mut self, n: usize, arah: usize) -> Vec<E> {
        (0..n)
            .map(|i| {
                let p = match i < arah && self.r.peluang(85) {
                    true => E::P(i),
                    false => self.param(arah),
                };
                match self.r.bawah(10) {
                    0 => self.kecil(),
                    1 | 2 => p,
                    _ => self.mengecil(p),
                }
            })
            .collect()
    }

    fn ekspresi(&mut self, dalam: usize, arah: usize, boleh: &[usize]) -> E {
        if dalam == 0 || self.r.peluang(25) {
            return match self.r.bawah(20) {
                0 => E::K(*self.r.pilih(&[MAKS, MIN, 1 << 62, 1000])),
                1..=8 => self.kecil(),
                _ => self.param(arah),
            };
        }
        match self.r.bawah(20) {
            0..=6 if !boleh.is_empty() => {
                let f = *self.r.pilih(boleh);
                let n = self.p.fungsi.get(f).map_or(arah, |f| f.arah);
                E::Panggil(f, self.argumen(n, arah))
            }
            7 | 8 => {
                let c = self.kondisi(0, arah, boleh);
                let a = self.ekspresi(dalam - 1, arah, boleh);
                let b = self.ekspresi(dalam - 1, arah, boleh);
                E::Jika(Box::new(c), Box::new(a), Box::new(b))
            }
            _ => {
                let o = *self.r.pilih(&['+', '+', '+', '-', '-', '*', '/', '%']);
                let a = self.ekspresi(dalam - 1, arah, boleh);
                let b = self.ekspresi(dalam - 1, arah, boleh);
                op(o, a, b)
            }
        }
    }

    fn kondisi(&mut self, dalam: usize, arah: usize, boleh: &[usize]) -> C {
        if dalam > 0 && self.r.peluang(30) {
            let a = Box::new(self.kondisi(dalam - 1, arah, boleh));
            let b = Box::new(self.kondisi(dalam - 1, arah, boleh));
            return match self.r.bawah(5) {
                0 => C::Bukan(a),
                1 | 2 => C::Atau(a, b),
                _ => C::Dan(a, b),
            };
        }
        let o = *self.r.pilih(&BANDING);
        let a = self.ekspresi(dalam, arah, boleh);
        let b = self.ekspresi(dalam, arah, boleh);
        banding(o, a, b)
    }

    fn perlu(&mut self, arah: usize, boleh: &[usize]) -> Vec<C> {
        let mut c = Vec::new();
        for i in 0..arah {
            if self.r.peluang(92) {
                let bawah = self.r.bawah(6) as i128 / 5;
                c.push(banding(">=", E::P(i), E::K(bawah)));
            }
            if self.r.peluang(35) {
                let k = *self.r.pilih(&[3, 8, 20, 62]);
                c.push(banding("<=", E::P(i), E::K(k)));
            }
        }
        if self.r.peluang(8) {
            c.push(self.kondisi(1, arah, boleh));
        }
        c
    }

    fn susut(&mut self, arah: usize, boleh: &[usize]) -> Vec<E> {
        match self.r.bawah(20) {
            0 => vec![op('-', E::K(20), self.param(arah))],
            1 => vec![self.ekspresi(1, arah, boleh)],
            2..=4 if arah == 2 => vec![E::P(0), E::P(1)],
            _ => vec![self.param(arah)],
        }
    }

    /// Fungsi berloop. Invariannya ditebak dari beberapa putaran pertama.
    fn berloop(&mut self, sebelum: usize) -> Fungsi {
        let arah = 1 + self.r.bawah(5) / 4;
        let mut f = Fungsi {
            arah,
            perlu: self.perlu(arah, &[]),
            ..Fungsi::default()
        };
        let tambah = op('+', op('*', self.kecil(), E::I), self.kecil());
        let langkah = match self.r.bawah(8) {
            0 => op('*', E::S, E::K(2)),
            1 => op('+', E::S, self.ekspresi(1, arah, &[])),
            2 => op('-', E::I, E::S),
            3 => op('+', E::S, op('%', E::I, E::K(2))),
            _ => op('+', E::S, tambah),
        };
        let mut u = Ulang {
            selama: self.r.peluang(50),
            inklusif: self.r.peluang(25),
            awal: self.kecil(),
            dari: self.kecil(),
            sampai: match self.r.bawah(6) {
                0 => self.kecil(),
                1 => op('-', E::P(0), E::K(1)),
                _ => E::P(0),
            },
            invarian: Vec::new(),
            langkah,
        };
        let h = Hitung {
            p: &self.p,
            benih: 1,
            ingat: RefCell::default(),
        };
        let args = vec![4; arah];
        let mut t = tempat(&args, false, 0);
        t.s = h.e(&u.awal, &t).unwrap_or(0);
        t.i = h.e(&u.dari, &t).unwrap_or(0);
        // Klaim ditulis untuk indeks 0, 1, 2, …, jadi geser ke `dari`.
        let geser = t.i;
        let mut nilai = Vec::new();
        for _ in 0..5 {
            nilai.push(Some(t.s));
            t.s = h.e(&u.langkah, &t).unwrap_or(0);
            t.i += 1;
        }
        if u.selama || self.r.peluang(50) {
            let kiri = if self.r.peluang(80) {
                E::K(geser)
            } else {
                self.kecil()
            };
            u.invarian.push(banding("<=", kiri, E::I));
        }
        if self.r.peluang(70) {
            let o = *self.r.pilih(&["<=", "<=", "<"]);
            let batas = match u.inklusif {
                true => op('+', u.sampai.clone(), E::K(1)),
                false => u.sampai.clone(),
            };
            let tidak = C::Banding("<", batas.clone(), E::K(geser));
            u.invarian
                .push(C::Atau(Box::new(banding(o, E::I, batas)), Box::new(tidak)));
        }
        // Batas indeks yang hanya benar di putaran-putaran pertama.
        if self.r.peluang(12) {
            let batas = E::K(geser + 1 + self.r.bawah(6) as i128);
            let o = *self.r.pilih(&["<=", "!=", "<"]);
            u.invarian.push(banding(o, E::I, batas));
        }
        if self.r.peluang(75) {
            let indeks = op('-', E::I, E::K(geser));
            let c = self.klaim(&E::S, indeks, &nilai, arah);
            u.invarian.push(c);
        }
        if sebelum > 0 && self.r.peluang(15) {
            let k = self.r.bawah(sebelum);
            let arg = vec![E::I; self.p.fungsi[k].arah];
            u.invarian.push(banding("==", E::S, E::Panggil(k, arg)));
        }
        // Pola biasa: hasilnya invarian di akhir loop, dengan anggapan (yang
        // salah bila rentangnya kosong) indeksnya sampai di batas.
        if self.r.peluang(50) && !u.invarian.is_empty() {
            let akhir = match u.inklusif {
                true => op('+', u.sampai.clone(), E::K(1)),
                false => u.sampai.clone(),
            };
            let c = self.r.pilih(&u.invarian).clone();
            f.jamin.push(isikan(&c, &E::Hasil, &akhir));
            f.akhir = Some(E::S);
        } else {
            f.akhir = Some(match self.r.bawah(4) {
                0 => op('+', E::S, self.kecil()),
                _ => E::S,
            });
        }
        f.ulang = Some(u);
        f
    }

    fn fungsi(&mut self, i: usize, banyak: usize) -> Fungsi {
        if self.r.peluang(30) {
            return self.berloop(i);
        }
        let arah = 1 + self.r.bawah(5) / 4;
        let bisa: Vec<usize> = (0..banyak)
            .filter(|&k| k <= i || self.r.peluang(30))
            .collect();
        let mut f = Fungsi {
            arah,
            perlu: self.perlu(arah, &[]),
            ..Fungsi::default()
        };
        if self.r.peluang(3) {
            f.perlu.push(self.kondisi(1, arah, &bisa));
        }
        let dasar = self.r.bawah(3) as i128;
        let batas = banding(self.r.pilih(&["==", "<=", "<="]), E::P(0), E::K(dasar));
        let e = self.ekspresi(1, arah, &[]);
        f.badan.push(Langkah::Kembali(batas, e));
        if self.r.peluang(20) {
            let c = self.kondisi(1, arah, &bisa);
            let l = match self.r.bawah(5) {
                0 => Langkah::Gagal(c),
                1 => Langkah::Tegas(c),
                _ => Langkah::Kembali(c, self.ekspresi(1, arah, &bisa)),
            };
            let di = self.r.bawah(f.badan.len() + 1);
            f.badan.insert(di, l);
        }
        // Bentuk umum: `f(n - 1) + a * n + b`.
        f.akhir = Some(match self.r.bawah(10) {
            0..=5 => {
                let ke = match self.r.peluang(75) {
                    true => i,
                    false => *self.r.pilih(&bisa),
                };
                let n = self.p.fungsi.get(ke).map_or(arah, |f| f.arah);
                let args = match ke == i && self.r.peluang(70) {
                    true => (0..arah)
                        .map(|k| match k {
                            0 => op('-', E::P(0), E::K(1)),
                            k => E::P(k),
                        })
                        .collect(),
                    false => self.argumen(n, arah),
                };
                let (a, b) = (self.kecil(), self.kecil());
                let tambah = op('+', op('*', a, self.param(arah)), b);
                match self.r.bawah(6) {
                    0 => E::Panggil(ke, args),
                    1 => op('*', E::K(2), E::Panggil(ke, args)),
                    2 => op('-', self.param(arah), E::Panggil(ke, args)),
                    _ => op('+', E::Panggil(ke, args), tambah),
                }
            }
            _ => self.ekspresi(2, arah, &bisa),
        });
        if self.r.peluang(20) {
            f.susut = self.susut(arah, &bisa);
        }
        f
    }

    /// Klaim tentang `kiri` yang cocok untuk nilai `isi` di 0, 1, 2, ….
    fn klaim_nilai(&mut self, kiri: &E, arah: usize, isi: &E) -> C {
        let h = Hitung {
            p: &self.p,
            benih: 1,
            ingat: RefCell::default(),
        };
        let di = |n: i128| {
            let args = vec![n; arah];
            let t = tempat(&args, false, 0);
            h.e(isi, &t).ok()
        };
        let v: Vec<Option<i128>> = (0..5).map(di).collect();
        let n = E::P(self.r.bawah(arah));
        self.klaim(kiri, n, &v, arah)
    }

    /// Klaim tentang `kiri` yang bernilai `v` untuk `n` = 0, 1, 2, ….
    fn klaim(&mut self, kiri: &E, n: E, v: &[Option<i128>], arah: usize) -> C {
        let (Some(a), Some(b), Some(c)) = (v[0], v[1], v[2]) else {
            return self.kondisi(1, arah, &[]);
        };
        let ada: Vec<i128> = v.iter().flatten().copied().collect();
        // Koefisiennya ditulis sebagai literal `bil`.
        if ada.iter().any(|x| x.abs() > MAKS / 8) {
            return self.kondisi(1, arah, &[]);
        }
        let kiri = kiri.clone();
        match self.r.bawah(8) {
            0..=2 => banding("==", kiri, op('+', E::K(a), op('*', E::K(b - a), n))),
            3 | 4 => {
                // 2f = 2a + 2(b - a)n + (c - 2b + a)n(n - 1)
                let k = c - 2 * b + a;
                let kuadrat = op(
                    '*',
                    E::K(k),
                    op('*', n.clone(), op('-', n.clone(), E::K(1))),
                );
                let lurus = op('+', E::K(2 * a), op('*', E::K(2 * (b - a)), n));
                banding("==", op('*', E::K(2), kiri), op('+', lurus, kuadrat))
            }
            5 => banding(">=", kiri, E::K(*ada.iter().min().unwrap())),
            6 => banding("<=", kiri, E::K(*ada.iter().max().unwrap())),
            _ => {
                let k = self.r.bawah(3) as i128 + 2;
                banding("==", op('%', kiri, E::K(k)), E::K(a % k))
            }
        }
    }

    fn lemma(&mut self, banyak_lemma: usize) -> Fungsi {
        let semua: Vec<usize> = (0..self.p.fungsi.len()).collect();
        let k = *self.r.pilih(&semua);
        let arah = self.p.fungsi[k].arah;
        let mut f = Fungsi {
            arah,
            ..Fungsi::default()
        };
        f.perlu = match self.r.peluang(60) {
            true => self.p.fungsi[k].perlu.clone(),
            false => self.perlu(arah, &semua),
        };
        let diri = E::Panggil(k, (0..arah).map(E::P).collect());
        f.jamin.push(match self.r.bawah(10) {
            0..=6 => self.klaim_nilai(&diri, arah, &diri),
            7 => {
                let lain = E::Panggil(k, self.argumen(arah, arah));
                let selisih = op('-', diri, lain);
                self.klaim_nilai(&selisih, arah, &selisih)
            }
            8 => {
                let lain: Vec<usize> = (semua.iter().copied())
                    .filter(|&i| self.p.fungsi[i].arah == arah)
                    .collect();
                let lain = *self.r.pilih(&lain);
                let lain = E::Panggil(lain, (0..arah).map(E::P).collect());
                banding(self.r.pilih(&["==", "<=", ">="]), diri, lain)
            }
            _ => self.kondisi(1, arah, &semua),
        });
        if self.r.peluang(75) {
            f.susut = self.susut(arah, &semua);
        }
        for _ in 0..self.r.bawah(3) {
            let c = self.r.peluang(70).then(|| match self.r.peluang(70) {
                true => banding(">", E::P(0), E::K(0)),
                false => self.kondisi(0, arah, &semua),
            });
            let l = self.r.bawah(banyak_lemma);
            f.badan.push(match self.r.bawah(6) {
                0 => Langkah::Tegas(self.kondisi(1, arah, &semua)),
                // Banyaknya argumen dibetulkan setelah semua lemma ada.
                _ => Langkah::Lemma(c, l, self.argumen(2, arah)),
            });
        }
        f
    }
}

fn program(benih: u64) -> Program {
    let mut g = Gen {
        r: Acak::baru(benih),
        p: Program::default(),
    };
    let banyak = 1 + g.r.bawah(3);
    for i in 0..banyak {
        let f = g.fungsi(i, banyak);
        g.p.fungsi.push(f);
    }
    // Panggilan ke fungsi yang dibuat kemudian mungkin salah banyak
    // argumennya.
    let fa: Vec<usize> = g.p.fungsi.iter().map(|f| f.arah).collect();
    g.p.fungsi.iter_mut().for_each(|f| betulkan(f, &fa, &[]));
    for i in 0..banyak {
        if g.r.peluang(35) {
            let arah = g.p.fungsi[i].arah;
            let nilai = E::Panggil(i, (0..arah).map(E::P).collect());
            let c = g.klaim_nilai(&E::Hasil, arah, &nilai);
            g.p.fungsi[i].jamin.push(c);
        }
    }
    let lemma = 1 + g.r.bawah(3);
    for i in 0..lemma {
        let mut l = g.lemma(lemma);
        // Pernyataan lemma sebelumnya, dengan `perlu` yang mungkin lebih luas.
        if i > 0 && g.r.peluang(35) {
            let k = g.r.bawah(i);
            let asal = &g.p.lemma[k];
            l = Fungsi {
                arah: asal.arah,
                jamin: asal.jamin.clone(),
                ..Fungsi::default()
            };
            l.perlu = g.perlu(l.arah, &[]);
            let args = (0..l.arah).map(E::P).collect();
            l.badan.push(Langkah::Lemma(None, k, args));
        }
        g.p.lemma.push(l);
    }
    if g.r.peluang(25) {
        // Fungsi yang memakai lemma di badannya.
        let i = g.r.bawah(banyak);
        let arah = g.p.fungsi[i].arah;
        let l = g.r.bawah(lemma);
        let a = g.argumen(2, arah);
        g.p.fungsi[i].badan.insert(0, Langkah::Lemma(None, l, a));
    }
    let la: Vec<usize> = g.p.lemma.iter().map(|f| f.arah).collect();
    let mut p = g.p;
    for f in p.fungsi.iter_mut().chain(&mut p.lemma) {
        betulkan(f, &fa, &la);
    }
    p
}

fn betulkan(f: &mut Fungsi, fa: &[usize], la: &[usize]) {
    fn e(x: &mut E, fa: &[usize]) {
        match x {
            E::K(_) | E::P(_) | E::Hasil | E::S | E::I => {}
            E::Op(_, a, b) => {
                e(a, fa);
                e(b, fa);
            }
            E::Panggil(f, a) => {
                a.resize(fa[*f], E::K(0));
                a.iter_mut().for_each(|x| e(x, fa));
            }
            E::Jika(k, a, b) => {
                c(k, fa);
                e(a, fa);
                e(b, fa);
            }
        }
    }
    fn c(x: &mut C, fa: &[usize]) {
        match x {
            C::Banding(_, a, b) => {
                e(a, fa);
                e(b, fa);
            }
            C::Dan(a, b) | C::Atau(a, b) => {
                c(a, fa);
                c(b, fa);
            }
            C::Bukan(a) => c(a, fa),
        }
    }
    f.perlu
        .iter_mut()
        .chain(&mut f.jamin)
        .for_each(|x| c(x, fa));
    f.susut
        .iter_mut()
        .chain(&mut f.akhir)
        .for_each(|x| e(x, fa));
    for l in &mut f.badan {
        match l {
            Langkah::Kembali(k, x) => {
                c(k, fa);
                e(x, fa);
            }
            Langkah::Gagal(k) | Langkah::Tegas(k) => c(k, fa),
            Langkah::Lemma(k, n, a) => {
                k.iter_mut().for_each(|x| c(x, fa));
                a.resize(la[*n], E::K(0));
                a.iter_mut().for_each(|x| e(x, fa));
            }
        }
    }
}

/// Putusan verifier untuk satu fungsi atau lemma.
#[derive(Default, Clone, Copy)]
struct Putusan {
    /// Semua tugasnya terbukti.
    penuh: bool,
    /// Yang tidak terbukti hanya tentang jalannya program (luber, prasyarat,
    /// pembagi): nilai matematisnya tetap terbukti.
    nilai: bool,
}

fn putusan(keluaran: &str) -> HashMap<String, Putusan> {
    let mut hasil = HashMap::new();
    let mut kini = String::new();
    for b in keluaran.lines() {
        let t = b.trim_start();
        if b.starts_with("  [") {
            let (tanda, sisa) = t.split_once(']').unwrap();
            let sisa = sisa.trim();
            kini = sisa.split(": ").next().unwrap().replace("lemma ", "");
            let penuh = tanda == "[ok";
            let nilai = tanda != "[lewat";
            hasil.insert(kini.clone(), Putusan { penuh, nilai });
        } else if t.starts_with("TAK TERBUKTI") || t.starts_with("tidak diketahui") {
            let jalan = ["tidak luber", "prasyarat", "pembagi"];
            if !jalan.iter().any(|d| t.contains(d)) {
                hasil.get_mut(&kini).unwrap().nilai = false;
            }
        }
    }
    hasil
}

fn ada_z3() -> bool {
    Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

/// `(diperiksa, keluhan)` untuk satu benih.
fn satu(benih: u64) -> (usize, Option<String>) {
    let p = program(benih);
    let isi = p.tulis();
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("lemma_acak");
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join(format!("p{benih}.ns"));
    std::fs::write(&f, &isi).unwrap();
    let o = Command::new(env!("CARGO_BIN_EXE_nusa"))
        .args(["bukti", f.to_str().unwrap()])
        .env("NO_COLOR", "1")
        .env("NUSA_BUKTI_DETIK", "4")
        .output()
        .unwrap();
    let keluar = String::from_utf8_lossy(&o.stdout).into_owned();
    let keluh = |x: String| Some(format!("benih {benih}: {x}\n{isi}\n{keluar}"));
    if !keluar.contains("ringkasan:") {
        let galat = String::from_utf8_lossy(&o.stderr).into_owned();
        return (0, keluh(galat));
    }
    let _ = std::fs::remove_file(&f);
    let putus = putusan(&keluar);
    let baca = |n: String| putus.get(&n).copied().unwrap_or_default();
    let nf = p.fungsi.len();
    let semua: Vec<(&Fungsi, Putusan)> = (p.fungsi.iter().enumerate())
        .map(|(i, f)| (f, baca(format!("f{i}"))))
        .chain((p.lemma.iter().enumerate()).map(|(i, f)| (f, baca(format!("l{i}")))))
        .collect();
    let sisi: Vec<Vec<usize>> = (semua.iter())
        .map(|(f, _)| {
            let (f, l) = f.sebut();
            f.into_iter().chain(l.into_iter().map(|l| l + nf)).collect()
        })
        .collect();
    let tutup = |awal: usize| {
        let (mut lihat, mut antre) = (HashSet::from([awal]), vec![awal]);
        while let Some(v) = antre.pop() {
            for &w in &sisi[v] {
                if lihat.insert(w) {
                    antre.push(w);
                }
            }
        }
        lihat
    };
    // Bila `perlu` atau `susut` bergantung pada fungsinya sendiri, verifier
    // tidak menjanjikan bahwa ia selesai, hanya bahwa hasilnya benar bila
    // selesai; tidak ada kontrak lain yang boleh memakainya.
    let tak_dijanjikan = |awal: usize| {
        tutup(awal).iter().any(|&k| {
            let mut s = HashSet::new();
            semua[k].0.perlu.iter().for_each(|c| c.sebut(&mut s));
            semua[k].0.susut.iter().for_each(|e| e.sebut(&mut s));
            k < nf && s.iter().any(|&g| tutup(g).contains(&k))
        })
    };
    let mut diperiksa = 0;
    for (i, (f, putus)) in semua.iter().enumerate() {
        let lemma = i >= nf;
        // Putusan bersifat modular: berlaku bila yang dipakainya terbukti.
        let sah = putus.penuh
            && tutup(i).iter().all(|&k| {
                let k = &semua[k];
                match lemma {
                    true if k.0.akhir.is_some() => k.1.nilai,
                    _ => k.1.penuh,
                }
            });
        if !sah {
            continue;
        }
        diperiksa += 1;
        for benih in 1..4 {
            let h = Hitung {
                p: &p,
                benih,
                ingat: RefCell::default(),
            };
            let calon = |k: usize| -> Vec<i128> {
                match k < f.arah {
                    true if f.arah == 1 => (-6..=30).chain([61, 62, 63, MAKS, MIN]).collect(),
                    true => (-3..=9).chain([20, MAKS, MIN]).collect(),
                    false => vec![0],
                }
            };
            for n in calon(0) {
                for m in calon(1) {
                    let args = [n, m];
                    let args = &args[..f.arah];
                    let besar = args.iter().any(|a| a.abs() > 100);
                    if !matches!(h.domain(f, args, 0), Ok(true)) {
                        continue;
                    }
                    let salah = match lemma {
                        true => {
                            let t = tempat(args, false, 0);
                            let salah = |c: &C| match h.c(c, &t) {
                                Ok(true) => None,
                                Ok(false) => Some(format!("tidak benar: {}", c.tulis())),
                                Err(Henti::Dalam) if besar => None,
                                Err(x) => Some(format!("{x:?}")),
                            };
                            f.jamin.iter().find_map(salah)
                        }
                        false => match h.nilai(i, args.to_vec(), true, 0) {
                            Ok(_) | Err(Henti::Gagal) => None,
                            Err(Henti::Dalam) if besar || tak_dijanjikan(i) => None,
                            Err(x) => Some(format!("{x:?}")),
                        },
                    };
                    if let Some(s) = salah {
                        let nama = match lemma {
                            true => format!("lemma l{}", i - nf),
                            false => format!("f{i}"),
                        };
                        return (
                            diperiksa,
                            keluh(format!("{nama}{args:?} terbukti, tetapi {s}")),
                        );
                    }
                }
            }
        }
    }
    (diperiksa, None)
}

#[test]
fn yang_terbukti_selalu_benar() {
    if !ada_z3() {
        return;
    }
    let angka = |n: &str, lain: u64| {
        std::env::var(n)
            .ok()
            .and_then(|x| x.parse().ok())
            .unwrap_or(lain)
    };
    let banyak = angka("NUSA_LEMMA_ITER", 60) as usize;
    let dasar = angka("NUSA_LEMMA_BENIH", 1).wrapping_mul(1_000_003);
    let (berikut, periksa) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let keluhan = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..2 {
            s.spawn(|| loop {
                let k = berikut.fetch_add(1, Ordering::Relaxed);
                if k >= banyak || keluhan.lock().unwrap().len() >= 5 {
                    break;
                }
                let (n, x) = satu(dasar.wrapping_add(k as u64));
                periksa.fetch_add(n, Ordering::Relaxed);
                keluhan.lock().unwrap().extend(x);
            });
        }
    });
    let keluhan = keluhan.into_inner().unwrap();
    let periksa = periksa.into_inner();
    println!("{banyak} program, {periksa} klaim terbukti diperiksa");
    assert!(keluhan.is_empty(), "{}", keluhan.join("\n----\n"));
    // Pembandingnya hanya berguna bila banyak klaim memang terbukti.
    assert!(
        periksa * 4 >= banyak,
        "hanya {periksa} klaim dari {banyak} program"
    );
}
