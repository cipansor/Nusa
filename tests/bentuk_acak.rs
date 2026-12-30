//! Struk, enumerasi, dan `cocok` di `nusa bukti` dibandingkan dengan program
//! yang benar-benar dijalankan.
//!
//! * [`keadaan_nyata_tidak_dinyatakan_mustahil`]: program acak dijalankan
//!   sampai sebuah titik dan semua variabelnya dicatat. Verifier tidak boleh
//!   membuktikan bahwa keadaan itu mustahil.
//! * [`kontrak_ubah_sesuai_dengan_jalannya`]: fungsi acak berparameter `&ubah`
//!   dijalankan, dan isi parameternya sebelum dan sesudahnya dicatat. Verifier
//!   tidak boleh membuktikan bahwa perubahan itu mustahil, baik di fungsinya
//!   maupun di pemanggilnya.
//! * [`klaim_terbukti_berlaku_untuk_setiap_masukan`]: fungsi dan lemma acak
//!   atas struk dan pohon dengan klaim yang hampir benar. Yang dinyatakan
//!   terbukti dijalankan atas ribuan masukan.
//!
//! ```text
//! NUSA_BENTUK_ITER=2000 NUSA_BENTUK_BENIH=3 cargo test --release --test bentuk_acak -- --nocapture
//! ```

mod umum;

use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use umum::Acak;

fn ada_z3() -> bool {
    Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn berkas(nama: String) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("bentuk_acak");
    std::fs::create_dir_all(&d).unwrap();
    d.join(nama)
}

fn nusa(perintah: &str, berkas: &std::path::Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_nusa"))
        .arg(perintah)
        .arg(berkas)
        .env("NO_COLOR", "1")
        .env("NUSA_BUKTI_DETIK", "5")
        .output()
        .expect("menjalankan nusa")
}

fn teks(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

fn angka(nama: &str, bawaan: u64) -> u64 {
    let isi = std::env::var(nama).ok();
    isi.and_then(|v| v.parse().ok()).unwrap_or(bawaan)
}

/// Jalankan `f` untuk 0..n dengan beberapa utas; kumpulkan keluhannya.
fn paralel(n: usize, f: impl Fn(usize) -> Option<String> + Sync) -> Vec<String> {
    let berikut = AtomicUsize::new(0);
    let keluhan = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..2 {
            s.spawn(|| loop {
                let k = berikut.fetch_add(1, Ordering::Relaxed);
                if k >= n {
                    break;
                }
                if let Some(x) = f(k) {
                    keluhan.lock().unwrap().push(x);
                }
            });
        }
    });
    keluhan.into_inner().unwrap()
}

const TIPE: &str = r#"
enumerasi W { A, B, C }
struk T { x: bil, l: log }
enumerasi E { Kosong, Satu(bil), Dua(T, bil), Tiga(W, [bil; 2]) }
struk K { a: T, w: W, d: [bil; 3], e: E, n: teks }
enumerasi P { Daun, Cabang(P, bil, P) }
struk L { p: P, t: [T; 2], k: nat8 }
"#;

const ALAT: &str = r#"
fungsi geser(t: T, d: bil) -> T jamin hasil.l == t.l dan hasil.x == t.x + d { kembali T { x: t.x + d, l: t.l } }
fungsi setel_t(t: &ubah T, d: bil) { t.x = d }
fungsi setel_a(a: &ubah [bil; 3], d: bil) -> bil { a[1] = d; kembali a[0] }
fungsi setel_e(e: &ubah E, d: bil) { cocok e { kasus Satu(n) { n = d } kasus Dua(t, _) { t.x = d } kasus Tiga(w, a) { a[0] = d; w = W::A } kasus Kosong { e = E::Satu(d) } } }
fungsi setel_k(k: &ubah K, d: bil) -> bil { k.a.x += 1; k.d[2] = d; setel_e(&ubah k.e, d); kembali k.d[0] }
fungsi setel_p(p: &ubah P, d: bil) { cocok p { kasus Daun { p = P::Cabang(P::Daun, d, P::Daun) } kasus Cabang(a, n, _) { n = d; a = P::Daun } } }
fungsi isi_e(e: &E) -> bil jamin cocok e { kasus Satu(n) { hasil == n } kasus Dua(t, n) { hasil == t.x - n } lainnya { hasil == 0 } } { kembali cocok e { kasus Satu(n) { n } kasus Dua(t, n) { t.x - n } lainnya { 0 } } }
fungsi putar(w: W) -> W { cocok w { kasus A { kembali W::B } kasus B { kembali W::C } kasus C { kembali W::A } } }
fungsi balik(p: &P) -> P { kembali cocok p { kasus Daun { P::Daun } kasus Cabang(a, n, b) { P::Cabang(balik(b), n, balik(a)) } } }
fungsi salin(p: &P) -> P jamin &hasil == p { kembali cocok p { kasus Daun { P::Daun } kasus Cabang(a, n, b) { P::Cabang(salin(a), n, salin(b)) } } }
fungsi baca(k: &K, i: bil) -> bil perlu i >= 0 dan i < 3 jamin hasil == k.d[i] { kembali k.d[i] }
fungsi buat(n: bil) -> E jamin n > 3 atau hasil != E::Kosong { jika n > 3 { kembali E::Kosong } jika n == 2 { kembali E::Dua(T { x: n, l: salah }, 1) } kembali E::Satu(n) }
fungsi dini(e: E, n: bil) -> E jamin cocok hasil { kasus Satu(m) { m == n } lainnya { benar } } { ubah c = e; cocok &ubah c { kasus Satu(m) { m = n; jika n > 2 { kembali E::Satu(m) } } kasus Dua(t, m) { t.x = n; m = n; kembali E::Satu(m) } lainnya { } } cocok c { kasus Satu(_) { kembali c } lainnya { kembali e } } }
fungsi tukar_t(t: [T; 2]) -> [T; 2] jamin hasil[0] == t[1] dan hasil[1].x == t[0].x { kembali [t[1], t[0]] }
"#;

/// Menulis nilai sebagai ekspresi Nusa yang bernilai sama.
const TULIS: &str = r#"
fungsi tulis_w(w: W) -> teks { kembali "W::{w}" }
fungsi tulis_t(t: &T) -> teks { kembali "T {{ x: {t.x}, l: {t.l} }}" }
fungsi tulis_e(e: &E) -> teks { kembali cocok e { kasus Kosong { "E::Kosong" } kasus Satu(n) { "E::Satu({n})" } kasus Dua(t, n) { "E::Dua(" + tulis_t(&t) + ", {n})" } kasus Tiga(w, a) { "E::Tiga(" + tulis_w(w) + ", [{a[0]}, {a[1]}])" } } }
fungsi tulis_a(a: &[bil; 3]) -> teks { kembali "[{a[0]}, {a[1]}, {a[2]}]" }
fungsi tulis_k(k: &K) -> teks { kembali "K {{ a: " + tulis_t(&k.a) + ", w: " + tulis_w(k.w) + ", d: " + tulis_a(&k.d) + ", e: " + tulis_e(&k.e) + ", n: \"" + k.n + "\" }}" }
fungsi tulis_p(p: &P) -> teks { kembali cocok p { kasus Daun { "P::Daun" } kasus Cabang(a, n, b) { "P::Cabang(" + tulis_p(a) + ", {n}, " + tulis_p(b) + ")" } } }
fungsi tulis_d(t: &[T; 2]) -> teks { kembali "[" + tulis_t(&t[0]) + ", " + tulis_t(&t[1]) + "]" }
fungsi tulis_l(l: &L) -> teks { kembali "L {{ p: " + tulis_p(&l.p) + ", t: " + tulis_d(&l.t) + ", k: {l.k} }}" }
"#;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Tip {
    Bil,
    Log,
    W,
    T,
    E,
    K,
    P,
    L,
    /// `[bil; 3]`
    A,
    /// `[T; 2]`
    D,
}

use Tip::*;

const SEMUA: [Tip; 10] = [Bil, Log, W, T, E, K, P, L, A, D];

impl Tip {
    fn tulis(self, v: &str) -> String {
        match self {
            Bil | Log => format!("{v} sebagai teks"),
            W => format!("tulis_w({v})"),
            T => format!("tulis_t(&{v})"),
            E => format!("tulis_e(&{v})"),
            K => format!("tulis_k(&{v})"),
            P => format!("tulis_p(&{v})"),
            L => format!("tulis_l(&{v})"),
            A => format!("tulis_a(&{v})"),
            D => format!("tulis_d(&{v})"),
        }
    }

    /// Bagian yang dapat dibaca dan ditulis lewat nama `v`.
    fn bagian(self, v: &str) -> Vec<(String, Tip)> {
        let isi: &[(&str, Tip)] = match self {
            T => &[(".x", Bil), (".l", Log)],
            K => &[
                (".a", T),
                (".w", W),
                (".d", A),
                (".e", E),
                (".a.x", Bil),
                (".d[1]", Bil),
            ],
            L => &[(".p", P), (".t", D), (".t[1]", T), (".t[0].x", Bil)],
            A => &[("[0]", Bil), ("[2]", Bil)],
            D => &[("[0]", T), ("[1].l", Log), ("[1].x", Bil)],
            _ => &[],
        };
        isi.iter().map(|(m, t)| (format!("{v}{m}"), *t)).collect()
    }
}

#[derive(Clone, Debug)]
struct Var {
    nama: String,
    ty: Tip,
    ubah: bool,
}

enum Potong {
    Baris(String),
    Titik(Vec<Var>),
}

struct Gen {
    r: Acak,
    keluar: Vec<Potong>,
    dalam: usize,
    nomor: usize,
    /// Yang sedang dipinjam `&ubah`.
    kunci: Vec<String>,
    /// Hasil kali jumlah putaran loop yang mengurungnya.
    putaran: usize,
    /// Yang dibuat badan fungsi berparameter `&ubah`, bukan `utama`.
    fungsi: bool,
}

type Lingkup = Vec<Var>;

impl Gen {
    fn k(&mut self, s: impl Into<String>) {
        self.keluar.push(Potong::Baris(s.into()));
    }

    fn baru(&mut self, p: &str) -> String {
        // Sesekali nama lama, supaya ada yang terbayangi.
        if self.r.peluang(12) {
            return format!("{p}{}", self.r.bawah(self.nomor + 1));
        }
        if self.fungsi && self.r.peluang(8) {
            return self.r.pilih(&["p", "q", "s", "n"]).to_string();
        }
        self.nomor += 1;
        format!("{p}{}", self.nomor)
    }

    fn titik(&mut self, sc: &Lingkup) {
        let v = self.terlihat(sc);
        self.keluar.push(Potong::Titik(v));
    }

    /// Variabel yang tidak terbayangi dan tidak terkunci.
    fn terlihat(&self, sc: &Lingkup) -> Vec<Var> {
        let mut hasil: Vec<Var> = Vec::new();
        for v in sc.iter().rev() {
            if !hasil.iter().any(|x| x.nama == v.nama) {
                hasil.push(v.clone());
            }
        }
        hasil.retain(|v| !self.kunci.contains(&v.nama));
        hasil
    }

    /// Variabel atau bagiannya yang bertipe `ty`.
    fn tempat(&mut self, sc: &Lingkup, ty: Tip, ubah: bool) -> Option<String> {
        let mut semua = Vec::new();
        for v in self.terlihat(sc) {
            if ubah && !v.ubah {
                continue;
            }
            if v.ty == ty {
                semua.push(v.nama.clone());
                semua.push(v.nama.clone());
            }
            for (n, t) in v.ty.bagian(&v.nama) {
                if t == ty {
                    semua.push(n.clone());
                }
                if ty == Bil && t == T {
                    semua.push(format!("{n}.x"));
                }
            }
        }
        match semua.is_empty() {
            true => None,
            false => Some(self.r.pilih(&semua).clone()),
        }
    }

    fn e(&mut self, sc: &Lingkup, ty: Tip, d: usize) -> String {
        // Pohon yang memuat dirinya dua kali tumbuh eksponensial di dalam loop.
        let tumbuh = matches!(ty, P | L) && self.putaran > 3;
        if !tumbuh && self.r.peluang(if d == 0 { 75 } else { 45 }) {
            if let Some(t) = self.tempat(sc, ty, false) {
                // Pohon berpindah saat dipakai, jadi biasanya disalin.
                return match ty == P && self.r.peluang(80) {
                    true => format!("salin(&{t})"),
                    false => t,
                };
            }
        }
        let d1 = d.saturating_sub(1);
        let mut pilihan = self.r.bawah(if d == 0 { 4 } else { 10 });
        if ty == P && d == 0 {
            pilihan = 0;
        }
        match ty {
            Bil => match pilihan {
                0..=3 => (self.r.bawah(9) as i64 - 3).to_string(),
                4 | 5 => {
                    let o = *self.r.pilih(&["+", "-", "*"]);
                    format!("({} {o} {})", self.e(sc, Bil, d1), self.e(sc, Bil, d1))
                }
                6 => match self.tempat(sc, E, false) {
                    Some(e) => format!("isi_e(&{e})"),
                    None => "4".into(),
                },
                7 => match self.tempat(sc, K, false) {
                    Some(k) => format!("baca(&{k}, {})", self.r.bawah(3)),
                    None => "5".into(),
                },
                8 => {
                    let e = self.e(sc, E, d1);
                    let (a, b) = (self.e(sc, Bil, d1), self.e(sc, Bil, d1));
                    format!("(cocok {e} {{ kasus Satu(z) {{ z + 1 }} kasus Dua(_, z) {{ {a} }} lainnya {{ {b} }} }})")
                }
                _ => {
                    let (k, a) = (self.e(sc, Log, d1), self.e(sc, Bil, d1));
                    format!("(jika {k} {{ {a} }} lain {{ {} }})", self.e(sc, Bil, d1))
                }
            },
            Log => match pilihan {
                0 | 1 => self.r.pilih(&["benar", "salah"]).to_string(),
                2..=4 => {
                    let o = *self.r.pilih(&["<", "==", ">="]);
                    format!("({} {o} {})", self.e(sc, Bil, d1), self.e(sc, Bil, d1))
                }
                5..=7 => {
                    let t = *self.r.pilih(&[W, T, E, K, P, A, D]);
                    let o = *self.r.pilih(&["==", "!="]);
                    format!("({} {o} {})", self.e(sc, t, d1), self.e(sc, t, d1))
                }
                _ => format!("(bukan {})", self.e(sc, Log, d1)),
            },
            W => match pilihan {
                0..=6 => format!("W::{}", self.r.pilih(&["A", "B", "C"])),
                _ => format!("putar({})", self.e(sc, W, d1)),
            },
            T => match pilihan {
                0..=6 => format!(
                    "T {{ x: {}, l: {} }}",
                    self.e(sc, Bil, d1),
                    self.e(sc, Log, d1)
                ),
                _ => format!("geser({}, {})", self.e(sc, T, d1), self.e(sc, Bil, d1)),
            },
            E => match pilihan {
                0 => "E::Kosong".into(),
                1 | 2 => format!("E::Satu({})", self.e(sc, Bil, d1)),
                3 => format!("E::Tiga({}, [{}, 2])", self.e(sc, W, 0), self.e(sc, Bil, 0)),
                4 | 5 => format!("E::Dua({}, {})", self.e(sc, T, d1), self.e(sc, Bil, d1)),
                6 => format!("buat({})", self.e(sc, Bil, d1)),
                7 => format!("dini({}, {})", self.e(sc, E, d1), self.e(sc, Bil, d1)),
                _ => {
                    let w = self.e(sc, W, d1);
                    let (a, b) = (self.e(sc, E, d1), self.e(sc, E, d1));
                    format!(
                        "(cocok {w} {{ kasus A {{ {a} }} kasus B {{ {b} }} kasus C {{ E::Kosong }} }})"
                    )
                }
            },
            K => format!(
                "K {{ a: {}, w: {}, d: {}, e: {}, n: \"{}\" }}",
                self.e(sc, T, d1),
                self.e(sc, W, 0),
                self.e(sc, A, d1),
                self.e(sc, E, d1),
                self.r.pilih(&["", "ab", "c"])
            ),
            P => match pilihan {
                0..=3 => "P::Daun".into(),
                9 => match self.tempat(sc, P, false).filter(|_| !tumbuh) {
                    Some(p) => format!("balik(&{p})"),
                    None => "P::Daun".into(),
                },
                _ => format!(
                    "P::Cabang({}, {}, {})",
                    self.e(sc, P, d1),
                    self.e(sc, Bil, d1),
                    self.e(sc, P, d1)
                ),
            },
            L => format!(
                "L {{ p: {}, t: {}, k: {} }}",
                self.e(sc, P, d1),
                self.e(sc, D, d1),
                self.r.bawah(256)
            ),
            A => match pilihan {
                0 => format!("[{}; 3]", self.e(sc, Bil, d1)),
                _ => {
                    let isi: Vec<String> = (0..3).map(|_| self.e(sc, Bil, 0)).collect();
                    format!("[{}]", isi.join(", "))
                }
            },
            D => match pilihan {
                0 => format!("[{}; 2]", self.e(sc, T, d1)),
                9 => format!("tukar_t({})", self.e(sc, D, d1)),
                _ => format!("[{}, {}]", self.e(sc, T, d1), self.e(sc, T, d1)),
            },
        }
    }

    fn blok(&mut self, sc: &Lingkup, tambahan: Vec<Var>, n: usize) {
        let mut sc = sc.clone();
        sc.extend(tambahan);
        self.dalam += 1;
        for _ in 0..1 + self.r.bawah(n) {
            self.stmt(&mut sc);
            if self.r.peluang(40) {
                self.titik(&sc);
            }
        }
        if self.fungsi && self.r.peluang(12) {
            let e = self.e(&sc, Bil, 1);
            self.k(format!("kembali {e};"));
        }
        self.dalam -= 1;
    }

    /// Pola acak untuk tipe `ty` dan variabel yang diikatnya.
    fn pola(&mut self, ty: Tip, ubah: bool, d: usize, ikat: &mut Vec<Var>) -> String {
        let jenis = self.r.bawah(10);
        // Anak pohon cukup sering diikat, supaya polanya cukup sering cocok.
        let bernama = if ty == P { 7 } else { 8 };
        if d > 0 && jenis < bernama && !matches!(ty, W | E) {
            // Nama di satu pola harus berbeda.
            self.nomor += 1;
            let nama = format!("m{}", self.nomor);
            ikat.push(Var {
                nama: nama.clone(),
                ty,
                ubah,
            });
            return nama;
        }
        match ty {
            _ if d > 0 && jenis == 9 => "_".into(),
            Bil => (self.r.bawah(6) as i64 - 1).to_string(),
            Log => self.r.pilih(&["benar", "salah"]).to_string(),
            W => self.r.pilih(&["A", "B", "C"]).to_string(),
            E => match self.r.bawah(5) {
                0 => "Kosong".into(),
                1 | 2 => format!("Satu({})", self.pola(Bil, ubah, d + 1, ikat)),
                3 => format!(
                    "Dua({}, {})",
                    self.pola(T, ubah, d + 1, ikat),
                    self.pola(Bil, ubah, d + 1, ikat)
                ),
                _ => format!("Tiga({}, _)", self.pola(W, ubah, d + 1, ikat)),
            },
            P => match d > 2 || self.r.peluang(30) {
                true => "Daun".into(),
                false => format!(
                    "Cabang({}, {}, {})",
                    self.pola(P, ubah, d + 1, ikat),
                    self.pola(Bil, ubah, d + 1, ikat),
                    self.pola(P, ubah, d + 1, ikat)
                ),
            },
            _ => "_".into(),
        }
    }

    fn cocok(&mut self, sc: &Lingkup) {
        let ty = *self.r.pilih(&[E, E, E, P, P, W, Bil]);
        let tempat = self.tempat(sc, ty, false);
        let ditulis = self.tempat(sc, ty, true).filter(|_| self.r.peluang(50));
        let (kepala, akar, ubah) = match (ditulis, tempat) {
            (Some(t), _) if matches!(ty, E | P) => (format!("&ubah {t}"), Some(t), true),
            (_, Some(t)) if self.r.peluang(40) => (format!("&{t}"), Some(t), false),
            (_, Some(t)) => (t, None, false),
            _ => (self.e(sc, ty, 1), None, false),
        };
        self.k(format!("cocok {kepala} {{"));
        let akar = akar.map(|a| a.split(['.', '[']).next().unwrap_or("").to_string());
        let dikunci = akar.clone().filter(|_| ubah);
        for _ in 0..1 + self.r.bawah(3) {
            let mut ikat = Vec::new();
            let p = self.pola(ty, ubah, 0, &mut ikat);
            self.k(format!("kasus {p} {{"));
            self.kunci.extend(dikunci.clone());
            for v in ikat.iter().filter(|v| v.ubah) {
                if self.r.peluang(60) {
                    let mut dalam = sc.clone();
                    dalam.extend(ikat.iter().cloned());
                    self.tugas(&dalam, &v.nama, v.ty, 1);
                }
            }
            self.blok(sc, ikat, 2);
            if dikunci.is_some() {
                self.kunci.pop();
            }
            self.k("}");
        }
        self.k("lainnya {");
        self.blok(sc, Vec::new(), 1);
        self.k("} }");
    }

    /// `t = …`, sebisanya bukan `t = t`.
    fn tugas(&mut self, sc: &Lingkup, t: &str, ty: Tip, d: usize) {
        let mut e = self.e(sc, ty, d);
        for _ in 0..3 {
            if e == t {
                e = self.e(sc, ty, d);
            }
        }
        self.k(format!("{t} = {e};"));
    }

    fn stmt(&mut self, sc: &mut Lingkup) {
        match self.r.bawah(100) {
            0..=24 => {
                let ty = *self.r.pilih(&SEMUA);
                let e = self.e(sc, ty, 2);
                let n = self.baru("v");
                self.k(format!("ubah {n} = {e};"));
                sc.push(Var {
                    nama: n,
                    ty,
                    ubah: true,
                });
            }
            25..=49 => {
                let ty = *self.r.pilih(&SEMUA);
                if let Some(t) = self.tempat(sc, ty, true) {
                    self.tugas(sc, &t, ty, 2);
                }
            }
            50..=66 if self.dalam < 4 => self.cocok(sc),
            67..=74 if self.dalam < 4 => {
                let k = self.e(sc, Log, 2);
                self.k(format!("jika {k} {{"));
                self.blok(sc, Vec::new(), 2);
                self.k("} lain {");
                self.blok(sc, Vec::new(), 2);
                self.k("}");
            }
            75..=80 if self.dalam < 3 => {
                let n = self.baru("i");
                let k = *self.r.pilih(&[2, 3, 90]);
                self.k(format!("untuk {n} dalam 0..{k} {{"));
                let i = Var {
                    nama: n,
                    ty: Bil,
                    ubah: false,
                };
                self.putaran *= k;
                self.blok(sc, vec![i], 2);
                self.putaran /= k;
                self.k("}");
            }
            81..=90 => {
                let (ty, f) = *self.r.pilih(&[
                    (T, "setel_t"),
                    (A, "setel_a"),
                    (E, "setel_e"),
                    (E, "setel_e"),
                    (K, "setel_k"),
                    (P, "setel_p"),
                ]);
                let Some(t) = self.tempat(sc, ty, true) else {
                    return;
                };
                let e = self.e(sc, Bil, 0);
                if matches!(f, "setel_a" | "setel_k") {
                    let n = self.baru("v");
                    self.k(format!("ubah {n} = {f}(&ubah {t}, {e});"));
                    sc.push(Var {
                        nama: n,
                        ty: Bil,
                        ubah: true,
                    });
                } else {
                    self.k(format!("{f}(&ubah {t}, {e});"));
                }
            }
            91..=96 if self.dalam < 4 => {
                let ty = *self.r.pilih(&[T, K, E, A, L]);
                let Some(t) = self.tempat(sc, ty, true) else {
                    return;
                };
                let akar = t.split(['.', '[']).next().unwrap_or("").to_string();
                self.nomor += 1;
                let n = format!("r{}", self.nomor);
                self.k(format!("{{ tetap {n} = &ubah {t};"));
                self.kunci.push(akar);
                let r = Var {
                    nama: n,
                    ty,
                    ubah: true,
                };
                self.blok(sc, vec![r], 2);
                self.kunci.pop();
                self.k("}");
            }
            _ => {
                let e = self.e(sc, Bil, 2);
                self.k(format!("cetak({e});"));
            }
        }
    }
}

fn program(benih: u64) -> Gen {
    let mut g = Gen {
        r: Acak::baru(benih),
        keluar: Vec::new(),
        dalam: 1,
        nomor: 0,
        kunci: Vec::new(),
        putaran: 1,
        fungsi: false,
    };
    g.k("fungsi utama() {");
    let mut sc = Vec::new();
    for (nama, ty) in [("p", E), ("q", K), ("s", P)] {
        let e = g.e(&Vec::new(), ty, 2);
        g.k(format!("ubah {nama} = {e};"));
        sc.push(Var {
            nama: nama.into(),
            ty,
            ubah: true,
        });
    }
    for _ in 0..3 + g.r.bawah(6) {
        g.stmt(&mut sc);
        g.titik(&sc);
    }
    g.k("}");
    g
}

/// Programnya dengan `sisipan` di titik ke-`t`, dan nomor baris sisipan itu.
fn rakit(g: &Gen, t: usize, alat: &str, sisipan: &str) -> (String, usize) {
    let mut s = format!("{TIPE}{ALAT}{alat}");
    let mut letak = 0;
    for (i, x) in g.keluar.iter().enumerate() {
        match x {
            Potong::Baris(b) => s += b,
            Potong::Titik(_) if i == t => {
                letak = s.lines().count() + 1;
                s += sisipan;
            }
            Potong::Titik(_) => continue,
        };
        s.push('\n');
    }
    (s, letak)
}

enum Hasil {
    /// Yang kedua: keadaan sebenarnya juga dapat dibuktikan.
    Benar(bool),
    /// Program ditolak, titiknya tak tercapai, atau di luar model verifier.
    Lewat(String),
    Lubang(String),
}

/// Program yang ditolak analisis (nilai yang sudah dipindahkan, `kasus` yang
/// tak terjangkau) diganti yang berikutnya.
fn satu(benih: u64) -> Hasil {
    let mut alasan = String::new();
    for k in 0..20 {
        let benih = benih + (k << 24);
        let hasil = coba(benih);
        if !matches!(hasil, Hasil::Lubang(_)) {
            let _ = std::fs::remove_file(berkas(format!("acak{benih}.ns")));
        }
        match hasil {
            Hasil::Lewat(a) if a.contains("galat[") => alasan = a,
            hasil => return hasil,
        }
    }
    Hasil::Lewat(alasan)
}

fn coba(benih: u64) -> Hasil {
    let mut g = program(benih);
    let f = berkas(format!("acak{benih}.ns"));
    let titik: Vec<usize> = (0..g.keluar.len())
        .filter(|i| matches!(g.keluar[*i], Potong::Titik(_)))
        .collect();
    for _ in 0..6 {
        let t = *g.r.pilih(&titik);
        let Potong::Titik(vars) = &g.keluar[t] else {
            unreachable!()
        };
        let rekam: Vec<String> = (vars.iter())
            .map(|v| format!("cetak(\"@{}@\" + {});", v.nama, v.ty.tulis(&v.nama)))
            .collect();
        let rekam = format!("cetak(\"@mulai\"); {}", rekam.join(" "));
        std::fs::write(&f, rakit(&g, t, TULIS, &rekam).0).unwrap();
        let o = nusa("jalan", &f);
        let galat = teks(&o.stderr);
        if galat.contains("galat[") {
            return Hasil::Lewat(galat);
        }
        let keluar = teks(&o.stdout);
        let mut baris = keluar.lines().skip_while(|l| !l.ends_with("@mulai"));
        if baris.next().is_none() {
            continue;
        }
        let sama: Vec<String> = (baris.take(vars.len()))
            .filter_map(|l| {
                let (n, v) = l.strip_prefix('@')?.split_once('@')?;
                Some(format!("{n} == {v}"))
            })
            .collect();
        assert_eq!(sama.len(), vars.len(), "{keluar}");
        let mut hasil = [false; 2];
        for (i, isi) in [
            format!("tegas(bukan ({}));", sama.join(" dan ")),
            format!("tegas({});", sama.join(" dan ")),
        ]
        .iter()
        .enumerate()
        {
            let (isi, baris) = rakit(&g, t, "", isi);
            std::fs::write(&f, &isi).unwrap();
            let o = teks(&nusa("bukti", &f).stdout);
            if o.contains("[lewat] utama") || o.contains("(error") {
                return Hasil::Lewat(o);
            }
            // Loop pendek dibuka gulungannya, jadi satu baris bisa punya
            // beberapa kewajiban; cukup satu yang tidak terbukti.
            let tanda = format!("baris {baris}");
            hasil[i] = !o.lines().any(|l| {
                let di_sini = l.find(&tanda).is_some_and(|i| {
                    !l[i + tanda.len()..].starts_with(|c: char| c.is_ascii_digit())
                });
                di_sini && l.contains("tegas") && !l.trim_start().starts_with("terbukti")
            });
            if i == 0 && hasil[0] {
                return Hasil::Lubang(format!("benih {benih}, baris {baris}:\n{isi}\n{o}"));
            }
        }
        if std::env::var("NUSA_BENTUK_SIMPAN").is_ok() {
            let _ = std::fs::copy(&f, berkas(format!("simpan{benih}.ns")));
        }
        return Hasil::Benar(hasil[1]);
    }
    Hasil::Lewat("titiknya tidak tercapai".into())
}

/// Periksa `n` program acak. Tidak satu pun boleh dinyatakan mustahil.
fn periksa_semua(judul: &str, n: usize, satu: impl Fn(usize) -> Hasil + Sync) {
    let rinci = std::env::var("NUSA_BENTUK_RINCI").is_ok();
    let (benar, tepat) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let keluhan = paralel(n, |k| match satu(k) {
        Hasil::Benar(t) => {
            benar.fetch_add(1, Ordering::Relaxed);
            tepat.fetch_add(t as usize, Ordering::Relaxed);
            None
        }
        Hasil::Lewat(alasan) => {
            if rinci {
                eprintln!(
                    "{k}: {}",
                    alasan.lines().take(7).collect::<Vec<_>>().join("\n")
                );
            }
            None
        }
        Hasil::Lubang(s) => Some(s),
    });
    let (benar, tepat) = (benar.into_inner(), tepat.into_inner());
    eprintln!(
        "{judul}: {n} program, {benar} diperiksa penuh ({tepat} keadaannya terbukti tepat), {} lubang",
        keluhan.len()
    );
    assert!(
        keluhan.is_empty(),
        "{} keadaan nyata dinyatakan mustahil; contoh:\n{}",
        keluhan.len(),
        keluhan[0]
    );
    // Generator yang hampir selalu dilewati tidak menguji apa pun.
    assert!(benar * 2 >= n, "hanya {benar} dari {n} program terpakai");
}

#[test]
fn keadaan_nyata_tidak_dinyatakan_mustahil() {
    if !ada_z3() {
        return;
    }
    let n = angka("NUSA_BENTUK_ITER", 60) as usize;
    let benih = angka("NUSA_BENTUK_BENIH", 2027).wrapping_mul(1 << 32);
    periksa_semua("bentuk acak", n, |k| satu(benih + k as u64));
}

/// Badan acak `fungsi acak(p: &ubah E, q: &ubah K, s: &ubah P, n: bil) -> bil`,
/// dan nilai awal ketiga argumennya.
fn badan_ubah(benih: u64) -> (String, Vec<String>) {
    let mut g = Gen {
        r: Acak::baru(benih),
        keluar: Vec::new(),
        dalam: 1,
        nomor: 0,
        kunci: Vec::new(),
        putaran: 1,
        fungsi: true,
    };
    let awal = [E, K, P].map(|t| g.e(&Vec::new(), t, 2)).to_vec();
    let mut sc: Lingkup = [
        ("p", E, true),
        ("q", K, true),
        ("s", P, true),
        ("n", Bil, false),
    ]
    .map(|(n, ty, ubah)| Var {
        nama: n.into(),
        ty,
        ubah,
    })
    .to_vec();
    for _ in 0..3 + g.r.bawah(5) {
        g.stmt(&mut sc);
    }
    let e = g.e(&sc, Bil, 2);
    g.k(format!("kembali {e};"));
    let baris = g.keluar.iter().filter_map(|x| match x {
        Potong::Baris(b) => Some(b.as_str()),
        Potong::Titik(_) => None,
    });
    (baris.collect::<Vec<_>>().join("\n"), awal)
}

/// Tugas di antara `keluar` yang deskripsinya memuat `apa` terbukti semua.
fn semua_terbukti(keluar: &str, apa: &str) -> bool {
    let mut tugas = keluar.lines().filter(|l| l.contains(apa));
    tugas.all(|l| l.trim_start().starts_with("terbukti"))
}

fn satu_ubah(benih: u64) -> Hasil {
    let mut alasan = String::new();
    for k in 0..20 {
        let benih = benih + (k << 24);
        let f = berkas(format!("ubah{benih}.ns"));
        let hasil = coba_ubah(benih, &f);
        if !matches!(hasil, Hasil::Lubang(_)) {
            let _ = std::fs::remove_file(f);
        }
        match hasil {
            Hasil::Lewat(a) if a.contains("galat[") => alasan = a,
            hasil => return hasil,
        }
    }
    Hasil::Lewat(alasan)
}

fn coba_ubah(benih: u64, f: &std::path::Path) -> Hasil {
    let (badan, awal) = badan_ubah(benih);
    let siap = format!(
        "ubah p = {}; ubah q = {}; ubah s = {};",
        awal[0], awal[1], awal[2]
    );
    let program = |alat: &str, kontrak: &str, sesudah: &str| {
        format!(
            "{TIPE}{ALAT}{alat}fungsi acak(p: &ubah E, q: &ubah K, s: &ubah P, n: bil) -> bil\n{kontrak}\n{{\n{badan}\n}}\nfungsi utama() {{\n{siap}\n{sesudah}\n}}\n"
        )
    };
    let catat = |tanda: &str| {
        let semua = [("p", E), ("q", K), ("s", P)];
        let satu = semua.map(|(n, t)| format!("cetak(\"{tanda}{n}@\" + {});", t.tulis(n)));
        satu.join(" ")
    };
    let rekam = format!(
        "{} tetap h = acak(&ubah p, &ubah q, &ubah s, 2); {} cetak(\"@akhir@h@{{h}}\");",
        catat("@awal@"),
        catat("@akhir@")
    );
    std::fs::write(f, program(TULIS, "", &rekam)).unwrap();
    let o = nusa("jalan", f);
    let galat = teks(&o.stderr);
    if galat.contains("galat[") || !o.status.success() {
        return Hasil::Lewat(galat);
    }
    let keluar = teks(&o.stdout);
    let nilai = |tanda: &str, nama: &str| {
        let awalan = format!("{tanda}{nama}@");
        let isi = keluar.lines().find_map(|l| l.strip_prefix(&*awalan));
        isi.unwrap().to_string()
    };
    let sama = |tanda: &str, sebut: &dyn Fn(&str) -> String| {
        let satu = ["p", "q", "s"].map(|n| format!("{} == {}", sebut(n), nilai(tanda, n)));
        satu.join(" dan ")
    };
    let h = nilai("@akhir@", "h");
    let akhir = sama("@akhir@", &|n| n.to_string());
    let perlu = format!("perlu {} dan n == 2", sama("@awal@", &|n| n.to_string()));
    let lama = sama("@awal@", &|n| format!("lama({n})"));
    // Pemanggilnya tidak boleh dapat menyangkal yang sebenarnya terjadi.
    let sesudah =
        |klaim: &str| format!("tetap h = acak(&ubah p, &ubah q, &ubah s, 2);\ntegas({klaim});");
    let nyata = format!("{akhir} dan h == {h}");
    let mut tepat = true;
    for (salah, kontrak, klaim) in [
        (
            true,
            format!("jamin bukan ({akhir} dan {lama} dan hasil == {h})"),
            "benar".to_string(),
        ),
        (
            false,
            format!("jamin {akhir} dan {lama} dan hasil == {h}"),
            nyata.clone(),
        ),
        (true, format!("jamin {akhir}"), format!("bukan ({nyata})")),
    ] {
        let isi = program("", &format!("{perlu}\n{kontrak}"), &sesudah(&klaim));
        std::fs::write(f, &isi).unwrap();
        let o = teks(&nusa("bukti", f).stdout);
        if o.contains("[lewat] acak") || o.contains("[lewat] utama") || o.contains("(error") {
            return Hasil::Lewat(o);
        }
        let fungsi = o.split("  [").find(|b| b.contains("] acak\n")).unwrap();
        let (jamin, tegas) = (
            semua_terbukti(fungsi, "jamin"),
            semua_terbukti(&o, "`tegas`"),
        );
        match salah {
            true if klaim == "benar" && jamin || klaim != "benar" && tegas => {
                return Hasil::Lubang(format!("benih {benih}:\n{isi}\n{o}"));
            }
            true => {}
            false => tepat = jamin && tegas,
        }
        if !salah && std::env::var("NUSA_BENTUK_SIMPAN").is_ok() {
            let _ = std::fs::copy(f, berkas(format!("simpan_ubah{benih}.ns")));
        }
    }
    Hasil::Benar(tepat)
}

#[test]
fn kontrak_ubah_sesuai_dengan_jalannya() {
    if !ada_z3() {
        return;
    }
    let n = angka("NUSA_BENTUK_ITER", 60) as usize;
    let benih = angka("NUSA_BENTUK_BENIH", 2027).wrapping_mul(1 << 32);
    periksa_semua("kontrak &ubah acak", n, |k| satu_ubah(benih + k as u64));
}

// ---------------------------------------------------------------------------
// Fungsi dan lemma acak
// ---------------------------------------------------------------------------

const BENTUK: &str = r#"
enumerasi W { A, B, C }
struk T { x: bil, k: nat8, l: log }
enumerasi E { Kosong, Satu(bil), Dua(T, bil), Tiga(W) }
enumerasi P { Daun, Cabang(P, bil, P) }
fungsi salin(p: &P) -> P { kembali cocok p { kasus Daun { P::Daun } kasus Cabang(a, n, b) { P::Cabang(salin(a), n, salin(b)) } } }
"#;

/// Tanda tangan sebuah fungsi: parameter pertamanya, ada tidaknya `n: bil`,
/// dan hasilnya. Hanya `P`, `E`, `T`, `Bil`, dan `Log` yang dipakai.
#[derive(Clone)]
struct Fungsi {
    par: Tip,
    n: bool,
    hasil: Tip,
    awal: String,
    badan: String,
    jamin: Option<String>,
}

struct Lemma {
    par: Tip,
    perlu: Option<String>,
    jamin: String,
    badan: String,
}

fn huruf(t: Tip) -> &'static str {
    match t {
        P => "p",
        E => "e",
        T => "t",
        _ => "n",
    }
}

fn nama_tipe(t: Tip) -> &'static str {
    match t {
        P => "P",
        E => "E",
        T => "T",
        Log => "log",
        _ => "bil",
    }
}

fn parameter(par: Tip, n: bool) -> String {
    let amp = if par == P { "&" } else { "" };
    let n = if n { ", n: bil" } else { "" };
    format!("{}: {amp}{}{n}", huruf(par), nama_tipe(par))
}

struct Klaim {
    r: Acak,
    fungsi: Vec<Fungsi>,
    /// Tempat yang sedang dibuat punya parameter `n`.
    ada_n: bool,
}

impl Klaim {
    fn k(&mut self) -> i64 {
        self.r.bawah(5) as i64 - 1
    }

    /// Bilangan dari suku-suku `s`.
    fn bil(&mut self, s: &[String], d: usize) -> String {
        if d == 0 || self.r.peluang(20) {
            return match s.is_empty() || self.r.peluang(20) {
                true => self.k().to_string(),
                false => self.r.pilih(s).clone(),
            };
        }
        let (a, b) = (self.bil(s, d - 1), self.bil(s, d - 1));
        match self.r.bawah(8) {
            0..=3 => format!("({a} + {b})"),
            4 => format!("({a} - {b})"),
            5 => format!("(jika {a} < {b} {{ {b} }} lain {{ {a} }})"),
            6 => format!("(jika {a} == {b} {{ 1 }} lain {{ {a} }})"),
            _ => format!("({a} % 3)"),
        }
    }

    fn log(&mut self, s: &[String], logika: &[String], d: usize) -> String {
        if !logika.is_empty() && self.r.peluang(50) {
            let a = self.r.pilih(logika).clone();
            return match self.r.bawah(4) {
                0 => a,
                1 => format!("(bukan {a})"),
                2 => format!("({a} dan {})", self.log(s, &[], d)),
                _ => format!("({a} atau {})", self.log(s, &[], d)),
            };
        }
        let o = *self.r.pilih(&["==", "<", "<=", "!="]);
        format!("({} {o} {})", self.bil(s, d), self.bil(s, 0))
    }

    /// Pemanggilan `f{i}` atas `x`, yang bertipe parameter pertamanya.
    fn panggil(&mut self, i: usize, x: &str, n: &str) -> String {
        match self.fungsi[i].n {
            true => format!("f{i}({x}, {n})"),
            false => format!("f{i}({x})"),
        }
    }

    /// Nilai bertipe `ty` atas `x: par`, dari fungsi yang sudah ada.
    fn nilai(&mut self, par: Tip, x: &str, ty: Tip) -> Option<String> {
        let cocok = |f: &Fungsi| f.par == par && f.hasil == ty;
        let semua: Vec<usize> = (0..self.fungsi.len())
            .filter(|&i| cocok(&self.fungsi[i]))
            .collect();
        (!semua.is_empty()).then(|| {
            let (i, n) = (*self.r.pilih(&semua), self.k().to_string());
            let n = if self.r.peluang(70) && self.ada_n {
                "n"
            } else {
                &n
            };
            self.panggil(i, x, n)
        })
    }

    fn t(&mut self, x: &str, bil: &[String]) -> String {
        let k = match self.r.bawah(4) {
            0 => "255".into(),
            _ => format!("{x}.k"),
        };
        let l = match self.r.bawah(4) {
            0 => format!("(bukan {x}.l)"),
            1 => "benar".into(),
            _ => format!("{x}.l"),
        };
        format!("T {{ x: {}, k: {k}, l: {l} }}", self.bil(bil, 1))
    }

    fn e(&mut self, bil: &[String]) -> String {
        match self.r.bawah(5) {
            0 => "E::Kosong".into(),
            1 | 2 => format!("E::Satu({})", self.bil(bil, 1)),
            3 => format!("E::Tiga(W::{})", self.r.pilih(&["A", "B", "C"])),
            _ => {
                let (x, m) = (self.bil(bil, 0), self.bil(bil, 1));
                format!("E::Dua(T {{ x: {x}, k: 7, l: benar }}, {m})")
            }
        }
    }

    /// Badan satu `kasus`, dengan bilangan dan pohon yang terikat di sana.
    fn hasil_kasus(&mut self, i: usize, f: &Fungsi, bil: &[String], pohon: &[&str]) -> String {
        let n = match self.r.bawah(5) {
            0 => "(n + 1)",
            1 => "0",
            _ => "n",
        };
        let diri = |x: &str| match f.n {
            true => format!("f{i}({x}, {n})"),
            false => format!("f{i}({x})"),
        };
        let mut angka = bil.to_vec();
        if f.n {
            angka.push("n".into());
        }
        // Sesekali rekursinya tidak atas bagian pohonnya.
        let bagian: Vec<String> = (pohon.iter())
            .map(|a| match self.r.bawah(25) {
                0 => "p".into(),
                _ => a.to_string(),
            })
            .collect();
        match f.hasil {
            Log => {
                let l: Vec<String> = bagian.iter().map(|a| diri(a)).collect();
                self.log(&angka, &l, 1)
            }
            P => {
                let mut anak = Vec::new();
                for (a, b) in pohon.iter().zip(&bagian) {
                    anak.push(diri(b));
                    anak.push(diri(b));
                    anak.push(format!("salin({a})"));
                }
                if anak.is_empty() || self.r.peluang(12) {
                    return "P::Daun".into();
                }
                let (a, b) = (self.r.pilih(&anak).clone(), self.r.pilih(&anak).clone());
                let m = match self.r.peluang(60) {
                    true => bil[0].clone(),
                    false => self.bil(&angka, 1),
                };
                format!("P::Cabang({a}, {m}, {b})")
            }
            E => self.e(&angka),
            T => format!("T {{ x: {}, k: 9, l: salah }}", self.bil(&angka, 1)),
            _ => {
                angka.extend(bagian.iter().map(|a| diri(a)));
                angka.extend(bagian.iter().map(|a| diri(a)));
                let mut lain = Vec::new();
                for a in pohon {
                    lain.extend(self.nilai(P, a, Bil));
                }
                angka.extend(lain);
                match pohon.is_empty() {
                    true => self.bil(&angka, 1),
                    false => self.bil(&angka, 2),
                }
            }
        }
    }

    /// Pernyataan yang membayangi sebuah parameter sebelum `kembali`.
    /// Kontraknya tetap tentang parameter itu, bukan bayangannya.
    fn bayangan(&mut self, f: &Fungsi) -> String {
        let nama = match f.par {
            E => "e",
            T => "t",
            _ => "p",
        };
        let ada: Vec<String> = f.n.then(|| "n".to_string()).into_iter().collect();
        match self.r.bawah(6) {
            0 | 1 if f.n => format!("tetap n = {}; ", self.bil(&ada, 1)),
            2 if f.par == E => format!("tetap {nama} = {}; ", self.e(&ada)),
            2 if f.par == T => format!("tetap {nama} = {}; ", self.t(nama, &ada)),
            _ => String::new(),
        }
    }

    fn fungsi(&mut self) {
        let i = self.fungsi.len();
        let par = *self.r.pilih(&[P, P, P, E, E, T]);
        let hasil = match par {
            P => *self.r.pilih(&[Bil, Bil, P, P, Log]),
            E => *self.r.pilih(&[Bil, Bil, E, T]),
            _ => *self.r.pilih(&[Bil, T, T, E]),
        };
        let mut f = Fungsi {
            par,
            n: self.r.peluang(30),
            hasil,
            awal: String::new(),
            badan: String::new(),
            jamin: None,
        };
        self.ada_n = f.n;
        f.awal = self.bayangan(&f);
        let s = |x: &[&str]| x.iter().map(|x| x.to_string()).collect::<Vec<_>>();
        f.badan = match par {
            P => {
                let mut k = Vec::new();
                if self.r.peluang(20) {
                    let e = self.hasil_kasus(i, &f, &s(&["m"]), &["b"]);
                    k.push(format!("kasus Cabang(Daun, m, b) {{ {e} }}"));
                }
                if self.r.peluang(12) {
                    let e = self.hasil_kasus(i, &f, &s(&["m"]), &["a"]);
                    k.push(format!(
                        "kasus Cabang(a, 0, _) {{ {} }}",
                        e.replace('m', "0")
                    ));
                }
                let e = self.hasil_kasus(i, &f, &s(&["m"]), &["a", "b"]);
                k.push(format!("kasus Cabang(a, m, b) {{ {e} }}"));
                let e = match hasil {
                    P => "P::Daun".into(),
                    _ => self.hasil_kasus(i, &f, &[], &[]),
                };
                k.push(format!("kasus Daun {{ {e} }}"));
                format!("cocok p {{ {} }}", k.join(" "))
            }
            E => {
                let mut k = Vec::new();
                if self.r.peluang(25) {
                    let e = self.hasil_kasus(i, &f, &[], &[]);
                    k.push(format!("kasus Satu({}) {{ {e} }}", self.k()));
                }
                if self.r.peluang(70) {
                    let e = self.hasil_kasus(i, &f, &s(&["m"]), &[]);
                    k.push(format!("kasus Satu(m) {{ {e} }}"));
                }
                if self.r.peluang(70) {
                    let e = match hasil == T && self.r.peluang(60) {
                        true => self.t("d", &s(&["m", "d.x"])),
                        false => {
                            let k = s(&["m", "d.x", "(d.k sebagai bil)"]);
                            self.hasil_kasus(i, &f, &k, &[])
                        }
                    };
                    k.push(format!("kasus Dua(d, m) {{ {e} }}"));
                }
                if self.r.peluang(40) {
                    let e = self.hasil_kasus(i, &f, &[], &[]);
                    k.push(format!("kasus Tiga(B) {{ {e} }}"));
                }
                let e = match hasil == E && self.r.peluang(60) {
                    true => "e".into(),
                    false => self.hasil_kasus(i, &f, &[], &[]),
                };
                k.push(format!("lainnya {{ {e} }}"));
                format!("cocok e {{ {} }}", k.join(" "))
            }
            _ => match hasil {
                T => self.t("t", &s(&["t.x", "t.x", "(t.k sebagai bil)"])),
                _ => {
                    let k = s(&["t.x", "t.x", "(t.k sebagai bil)"]);
                    let (a, b) = (
                        self.hasil_kasus(i, &f, &k, &[]),
                        self.hasil_kasus(i, &f, &k, &[]),
                    );
                    format!("jika t.l {{ {a} }} lain {{ {b} }}")
                }
            },
        };
        self.fungsi.push(f);
    }

    /// Klaim tentang `diri`, sebuah nilai bertipe `ty` atas parameter `par`.
    fn klaim(&mut self, par: Tip, diri: &str, ty: Tip) -> String {
        let x = huruf(par);
        let banding = ["==", "==", "<=", ">=", "!=", "<"];
        match ty {
            Log => match self.nilai(par, x, Log).filter(|_| self.r.peluang(60)) {
                Some(b) => format!("{diri} == {b}"),
                None => format!("{}{diri}", self.r.pilih(&["", "bukan "])),
            },
            P | E | T => {
                let amp = if ty == P { "&" } else { "" };
                match self.r.bawah(6) {
                    0 | 1 if ty == par => format!("{amp}{diri} == {x}"),
                    2 | 3 => match self.nilai(par, x, ty) {
                        Some(b) => format!("{diri} == {b}"),
                        None => format!("{diri} == {diri}"),
                    },
                    _ => {
                        let luar = self.nilai(ty, &format!("{amp}{diri}"), Bil);
                        match luar {
                            Some(b) => self.klaim(par, &b, Bil),
                            None if ty == T => {
                                let o = self.r.pilih(&banding);
                                format!("{diri}.x {o} {}", self.k())
                            }
                            None if ty == E => format!("{diri} != E::Kosong"),
                            None => format!("{diri} != P::Daun"),
                        }
                    }
                }
            }
            _ => {
                let o = *self.r.pilih(&banding);
                let mut suku = vec![self.k().to_string(), self.k().to_string()];
                suku.extend(self.nilai(par, x, Bil));
                suku.extend(self.nilai(par, x, Bil));
                for perantara in [P, E, T] {
                    if let Some(y) = self.nilai(par, x, perantara) {
                        let y = if perantara == P { format!("&{y}") } else { y };
                        suku.extend(self.nilai(perantara, &y, Bil));
                    }
                }
                if par == T {
                    suku.extend(["t.x".into(), "t.k sebagai bil".into()]);
                }
                let mut kanan = self.r.pilih(&suku).clone();
                match self.r.bawah(5) {
                    0 => kanan = format!("{kanan} + {}", self.k()),
                    1 => return format!("({diri} - ({kanan})) % 2 == {}", self.r.bawah(2)),
                    _ => {}
                }
                let k = format!("{diri} {o} {kanan}");
                match par == E && self.r.peluang(35) {
                    true => match self.r.peluang(50) {
                        true => format!(
                            "cocok e {{ kasus Satu(m) {{ {diri} {o} m }} lainnya {{ benar }} }}"
                        ),
                        false => format!(
                            "cocok e {{ kasus Dua(d, m) {{ {k} }} kasus Kosong {{ benar }} lainnya {{ {diri} >= 0 }} }}"
                        ),
                    },
                    false => k,
                }
            }
        }
    }

    /// Klaim tentang sembarang nilai atas `par`.
    fn klaim_bebas(&mut self, par: Tip) -> String {
        let x = huruf(par);
        for ty in [Bil, Bil, P, E, T, Log, Bil, P, T, E] {
            if self.r.peluang(35) {
                if let Some(d) = self.nilai(par, x, ty) {
                    return self.klaim(par, &d, ty);
                }
            }
        }
        match par {
            P => format!("p {} &P::Daun", self.r.pilih(&["==", "!="])),
            E => format!("e != E::Satu({})", self.k()),
            _ => format!("t.k sebagai bil < {}", self.r.pilih(&[200, 256])),
        }
    }

    fn perlu(&mut self, par: Tip) -> Option<String> {
        self.r.peluang(35).then(|| match self.r.bawah(3) {
            0 => "n >= 0".into(),
            1 if par == P => "p != &P::Daun".into(),
            1 if par == E => "e != E::Kosong".into(),
            1 => "t.l".into(),
            _ => self.klaim_bebas(par),
        })
    }

    fn badan_lemma(&mut self, i: usize, par: Tip, lain: &[Lemma]) -> String {
        let mut s = String::new();
        for (j, l) in lain.iter().enumerate() {
            if l.par == par && self.r.peluang(40) {
                s += &format!("l{j}({}, n) ", huruf(par));
            }
        }
        if par == P && self.r.peluang(85) {
            let mut dalam = String::new();
            for x in ["a", "b"] {
                if self.r.peluang(85) {
                    let x = match self.r.bawah(20) {
                        0 => "p".into(),
                        1 => (self.nilai(P, x, P)).map_or_else(|| x.into(), |y| format!("&{y}")),
                        _ => x.to_string(),
                    };
                    dalam += &format!("l{i}({x}, {}) ", self.r.pilih(&["n", "n", "n", "n + 1"]));
                }
            }
            for (j, l) in lain.iter().enumerate() {
                if l.par == P && self.r.peluang(35) {
                    dalam += &format!("l{j}({}, n) ", self.r.pilih(&["a", "b"]));
                }
            }
            s += &format!("cocok p {{ kasus Cabang(a, m, b) {{ {dalam}}} lainnya {{ }} }} ");
        }
        s
    }

    fn tulis_fungsi(&self, jamin: bool) -> String {
        let mut s = BENTUK.to_string();
        for (i, f) in self.fungsi.iter().enumerate() {
            let j = f.jamin.as_ref().filter(|_| jamin);
            s += &format!(
                "fungsi f{i}({}) -> {}{} {{ {}kembali {} }}\n",
                parameter(f.par, f.n),
                nama_tipe(f.hasil),
                j.map_or(String::new(), |j| format!(" jamin {j}")),
                f.awal,
                f.badan
            );
        }
        s
    }

    /// `g{i}`: `f{i}` atas pohon yang diserahkan, bukan dipinjam.
    fn tulis_nilai(&self) -> String {
        let mut s = String::from(
            "fungsi sama(a: P, b: &P) -> log { kembali &a == b }\nfungsi daun(p: &P) -> log { kembali cocok p { kasus Daun { benar } lainnya { salah } } }\n",
        );
        for (i, f) in self.fungsi.iter().enumerate().filter(|f| f.1.par == P) {
            let (p, n) = match f.n {
                true => ("p: P, n: bil", ", n"),
                false => ("p: P", ""),
            };
            let hasil = nama_tipe(f.hasil);
            s += &format!("fungsi g{i}({p}) -> {hasil} {{ kembali f{i}(&p{n}) }}\n");
        }
        s
    }

    /// Klaim yang berlaku untuk masukan kecil, dari beberapa calon.
    fn saring(&mut self, i: usize, mut calon: Vec<(Tip, Option<String>, String)>) -> Vec<usize> {
        let mut s = self.tulis_fungsi(false) + &self.tulis_nilai();
        for (k, (par, perlu, jamin)) in calon.drain(..).enumerate() {
            s += &periksa(&format!("c{k}"), par, perlu.as_deref(), &jamin);
        }
        s += &masukan(
            &mut self.r,
            12,
            2,
            s.matches("fungsi c").count(),
            &s.clone(),
        );
        let f = berkas(format!("calon{i}.ns"));
        std::fs::write(&f, s).unwrap();
        let o = nusa("jalan", &f);
        let galat = teks(&o.stderr);
        assert!(!galat.contains("galat["), "{galat}");
        let _ = std::fs::remove_file(&f);
        let keluar = teks(&o.stdout);
        let salah: Vec<&str> = keluar.lines().collect();
        (0..100)
            .filter(|k| o.status.success() && !salah.contains(&format!("c{k}").as_str()))
            .collect()
    }
}

/// `k` sebagai ekspresi yang dapat dijalankan. Hanya kontrak yang boleh
/// meminjam nilai sementara, jadi `f0(&f1(p))` menjadi `g0(f1(p))`.
fn dijalankan(k: &str) -> String {
    let k = match k.strip_prefix('&').and_then(|x| x.strip_suffix(" == p")) {
        Some(x) => format!("sama({x}, p)"),
        None => k.to_string(),
    };
    let k = k.replace("p == &P::Daun", "daun(p)");
    let k = k.replace("p != &P::Daun", "(bukan daun(p))");
    let mut hasil = String::new();
    let mut sisa = k.as_str();
    while let Some(i) = sisa.find("(&f") {
        let mulai = sisa[..i].rfind('f').unwrap();
        hasil += &sisa[..mulai];
        hasil += "g";
        hasil += &sisa[mulai + 1..=i];
        sisa = &sisa[i + 2..];
    }
    hasil + sisa
}

/// Fungsi yang mencetak `nama` bila klaimnya tidak berlaku untuk argumennya.
fn periksa(nama: &str, par: Tip, perlu: Option<&str>, jamin: &str) -> String {
    let (p, jamin) = (parameter(par, true), dijalankan(jamin));
    let perlu = dijalankan(perlu.unwrap_or("benar"));
    format!("fungsi {nama}({p}) {{ jika {perlu} {{ jika bukan ({jamin}) {{ cetak(\"{nama}\") }} }} }}\n")
}

fn pohon(r: &mut Acak, d: usize) -> String {
    match d == 0 || r.peluang(25) {
        true => "P::Daun".into(),
        false => {
            let k = *r.pilih(&[-2, -1, 0, 0, 1, 1, 2, 3, 7]);
            let (a, b) = (pohon(r, d - 1), pohon(r, d - 1));
            format!("P::Cabang({a}, {k}, {b})")
        }
    }
}

/// `utama` yang memanggil setiap pemeriksa `c0..` atas banyak masukan.
fn masukan(r: &mut Acak, banyak: usize, dalam: usize, pemeriksa: usize, sumber: &str) -> String {
    let par = |k: usize| {
        let awal = format!("fungsi c{k}(");
        let i = sumber.find(&awal).unwrap() + awal.len();
        sumber[i..].chars().next().unwrap()
    };
    let panggil = |x: char| -> String {
        (0..pemeriksa)
            .filter(|&k| par(k) == x)
            .map(|k| format!("c{k}({x}, n) "))
            .collect()
    };
    let mut s = format!(
        "fungsi semua(p: &P, e: E, t: T) {{ untuk n dalam -2..4 {{ {}{}{} }} }}\nfungsi utama() {{\n",
        panggil('p'),
        panggil('e'),
        panggil('t')
    );
    for i in 0..banyak {
        let p = pohon(r, i.min(dalam));
        let mut angka = || *r.pilih(&[-3, -1, 0, 0, 1, 2, 3, 5]);
        let (x, m) = (angka(), angka());
        let (k, l) = (*r.pilih(&[0, 1, 7, 9, 255]), *r.pilih(&["benar", "salah"]));
        let t = format!("T {{ x: {x}, k: {k}, l: {l} }}");
        let e = match i % 5 {
            0 => "E::Kosong".into(),
            1 | 2 => format!("E::Satu({m})"),
            3 => format!("E::Dua({t}, {m})"),
            _ => format!("E::Tiga(W::{})", r.pilih(&["A", "B", "C"])),
        };
        s += &format!("{{ tetap p = {p}; semua(&p, {e}, {t}); }}\n");
    }
    s + "}\n"
}

/// `(diperiksa, keluhan)` untuk satu benih.
fn klaim(benih: u64, i: usize) -> (usize, Option<String>) {
    let mut g = Klaim {
        r: Acak::baru(benih),
        fungsi: Vec::new(),
        ada_n: true,
    };
    for _ in 0..2 + g.r.bawah(3) {
        g.fungsi();
    }
    g.ada_n = true;
    let mut calon = Vec::new();
    // Calon `jamin` fungsi, lalu calon lemma.
    for k in 0..g.fungsi.len() {
        let f = g.fungsi[k].clone();
        for _ in 0..4 {
            let diri = g.panggil(k, huruf(f.par), "n");
            let c = g.klaim(f.par, "hasil", f.hasil);
            calon.push((f.par, None, c.replace("hasil", &diri), Some((k, c))));
        }
    }
    for _ in 0..16 {
        let par = g.fungsi[g.r.bawah(g.fungsi.len())].par;
        let perlu = g.perlu(par);
        calon.push((par, perlu, g.klaim_bebas(par), None));
    }
    let lolos = g.saring(
        i,
        (calon.iter())
            .map(|(a, b, c, _)| (*a, b.clone(), c.clone()))
            .collect(),
    );
    let mut lemma: Vec<Lemma> = Vec::new();
    // Fungsi yang tidak berhenti menggagalkan penyaringan: pakai sebarang.
    let pakai: Vec<usize> = match lolos.is_empty() {
        true => (0..calon.len()).rev().take(3).collect(),
        false => lolos.into_iter().filter(|&k| k < calon.len()).collect(),
    };
    for k in pakai {
        let (par, perlu, jamin, f) = &calon[k];
        match f {
            Some((k, c)) if g.fungsi[*k].jamin.is_none() && g.r.peluang(25) => {
                // `n` hanya ada bila fungsinya punya.
                if g.fungsi[*k].n || !c.contains('n') {
                    g.fungsi[*k].jamin = Some(c.clone());
                }
            }
            None if lemma.len() < 4 => {
                let badan = g.badan_lemma(lemma.len(), *par, &lemma);
                lemma.push(Lemma {
                    par: *par,
                    perlu: perlu.clone(),
                    jamin: jamin.clone(),
                    badan,
                });
            }
            _ => {}
        }
    }
    let mut isi = g.tulis_fungsi(true);
    for (j, l) in lemma.iter().enumerate() {
        isi += &format!(
            "lemma l{j}({}){} jamin {} {{ {}}}\n",
            parameter(l.par, true),
            (l.perlu.as_ref()).map_or(String::new(), |p| format!(" perlu {p}")),
            l.jamin,
            l.badan
        );
    }
    // Semuanya disebut di kontrak, jadi menjadi definisi dan berakhirnya
    // ikut dibuktikan.
    let contoh = |t: Tip| match t {
        P => "&P::Daun",
        E => "E::Kosong",
        _ => "T { x: 0, k: 0, l: salah }",
    };
    let sebut: Vec<String> = (0..g.fungsi.len())
        .map(|k| {
            let p = g.panggil(k, contoh(g.fungsi[k].par), "0");
            format!("{p} == {p}")
        })
        .collect();
    isi += &format!(
        "lemma pakai() jamin {} {{ }}\nfungsi utama() {{ }}\n",
        sebut.join(" dan ")
    );
    let f = berkas(format!("klaim{i}.ns"));
    std::fs::write(&f, &isi).unwrap();
    let o = nusa("bukti", &f);
    let keluar = teks(&o.stdout);
    let keluh = |x: String| Some(format!("benih {benih}: {x}\n{isi}\n{keluar}"));
    if !keluar.contains("ringkasan:") {
        return (0, keluh(teks(&o.stderr)));
    }
    let _ = std::fs::remove_file(&f);
    // `penuh`: semua tugasnya terbukti; `nilai`: yang gagal hanya tentang
    // jalannya program, jadi nilai matematisnya tetap terbukti.
    let mut putus: Vec<(String, bool, bool)> = Vec::new();
    for b in keluar.lines() {
        let t = b.trim_start();
        if b.starts_with("  [") {
            let (tanda, sisa) = t.split_once(']').unwrap();
            let nama = sisa.trim().split(": ").next().unwrap();
            let nama = nama.replace("lemma ", "");
            putus.push((nama, tanda == "[ok", tanda != "[lewat"));
        } else if (t.starts_with("TAK TERBUKTI") || t.starts_with("tidak diketahui"))
            && !(["tidak luber", "prasyarat"].iter()).any(|d| t.contains(d))
        {
            putus.last_mut().unwrap().2 = false;
        }
    }
    let baca = |n: &str| {
        let p = putus.iter().find(|p| p.0 == n);
        p.map_or((false, false), |p| (p.1, p.2))
    };
    // Putusan bersifat modular. Agar sederhana: semua fungsi dan lemma
    // sebelumnya harus terbukti.
    if !(0..g.fungsi.len()).all(|k| baca(&format!("f{k}")).1) {
        return (0, None);
    }
    let mut s = g.tulis_fungsi(false) + &g.tulis_nilai();
    let mut nama = Vec::new();
    for (k, f) in g.fungsi.iter().enumerate() {
        if let Some(j) = &f.jamin {
            let diri = if g.fungsi[k].n { ", n" } else { "" };
            let diri = format!("f{k}({}{diri})", huruf(f.par));
            s += &periksa(
                &format!("c{}", nama.len()),
                f.par,
                None,
                &j.replace("hasil", &diri),
            );
            nama.push(format!("jamin f{k}"));
        }
    }
    let dipakai = |j: usize| {
        let mut lihat = vec![j];
        let mut k = 0;
        while k < lihat.len() {
            let b = &lemma[lihat[k]].badan;
            for x in 0..lemma.len() {
                if b.contains(&format!("l{x}(")) && !lihat.contains(&x) {
                    lihat.push(x);
                }
            }
            k += 1;
        }
        lihat
    };
    for (j, l) in lemma.iter().enumerate() {
        if dipakai(j).iter().all(|x| baca(&format!("l{x}")).0) {
            s += &periksa(
                &format!("c{}", nama.len()),
                l.par,
                l.perlu.as_deref(),
                &l.jamin,
            );
            nama.push(format!("lemma l{j}"));
        }
    }
    if nama.is_empty() {
        return (0, None);
    }
    s += &masukan(&mut g.r, 220, 4, nama.len(), &s.clone());
    let f = berkas(format!("uji{i}.ns"));
    std::fs::write(&f, &s).unwrap();
    let o = nusa("jalan", &f);
    if !o.status.success() {
        return (0, keluh(format!("berhenti: {}", teks(&o.stderr))));
    }
    let _ = std::fs::remove_file(&f);
    let salah = teks(&o.stdout);
    if let Some(c) = salah.lines().next() {
        let k: usize = c[1..].parse().unwrap();
        return (
            0,
            keluh(format!("{} terbukti, tetapi tidak benar", nama[k])),
        );
    }
    (nama.len(), None)
}

#[test]
fn klaim_terbukti_berlaku_untuk_setiap_masukan() {
    if !ada_z3() {
        return;
    }
    let n = angka("NUSA_BENTUK_ITER", 60) as usize;
    let benih = angka("NUSA_BENTUK_BENIH", 2027).wrapping_mul(1 << 32);
    let periksa = AtomicUsize::new(0);
    let keluhan = paralel(n, |k| {
        let (banyak, x) = klaim(benih + k as u64, k);
        periksa.fetch_add(banyak, Ordering::Relaxed);
        x
    });
    let periksa = periksa.into_inner();
    eprintln!("klaim acak: {n} program, {periksa} klaim terbukti diperiksa");
    assert!(
        keluhan.is_empty(),
        "{} keluhan; contoh:\n{}",
        keluhan.len(),
        keluhan[0]
    );
    // Pembandingnya hanya berguna bila banyak klaim memang terbukti.
    assert!(periksa * 2 >= n, "hanya {periksa} klaim dari {n} program");
}
