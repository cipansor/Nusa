//! Bagian generik program acak.
//!
//! Generator menulis program dengan penanda, bukan generik langsung, supaya
//! program yang sama dapat ditulis dalam dua gaya:
//!
//! | penanda          | generik         | polos           |
//! |------------------|-----------------|-----------------|
//! | `nama@!{A;B}`    | `nama<A, B>`    | `nama_bil_teks` |
//! | `Kotak@{T}`      | `Kotak<T>`      | `Kotak_bil`     |
//! | `nama@.{T}`      | `nama`          | `nama_bil`      |
//! | `3@#{T}`         | `3`             | `3` atau `3.0`  |
//!
//! Gaya polos menulis satu salinan untuk setiap susunan tipe yang dipakai,
//! seperti yang dikerjakan pemakai bahasa tanpa generik. Kedua program harus
//! berperilaku sama persis.

use super::{Acak, Generator, BULAT, SKALAR, T};
use std::collections::{BTreeMap, BTreeSet};

/// Deklarasi generik yang selalu tersedia; yang tidak dipakai tidak ditulis di
/// gaya polos.
const PEMBANTU: &str = "\
struk Kotak@!{T} { isi: T, n: bil }

struk Pasang@!{A;B} { a: A, b: B }

enumerasi Mungkin@!{T} { Ada(T), Tidak }

enumerasi Hasil@!{T;G} { Oke(T), Gagal(G, bil) }

enumerasi Senarai@!{T} { Ujung, Sambung(T, Senarai@{T}) }

fungsi kenal@!{T}(x: T) -> T { kembali x }

fungsi dorong@!{T}(s: &ubah Senarai@{T}, x: T) {
    tetap lama = s;
    s = Senarai@.{T}::Sambung(x, lama);
}

fungsi cabut@!{T}(s: &ubah Senarai@{T}, lain_: T) -> T {
    ubah h = lain_;
    tetap lama = s;
    s = cocok lama {
        kasus Sambung(x, ekor) -> { h = x; ekor }
        kasus Ujung -> Senarai@.{T}::Ujung,
    };
    kembali h
}

fungsi balikkan@!{T}(s: Senarai@{T}) -> Senarai@{T} {
    ubah sisa = s;
    ubah h: Senarai@{T} = Senarai@.{T}::Ujung;
    selama sisa != Senarai@.{T}::Ujung {
        sisa = cocok sisa {
            kasus Sambung(x, ekor) -> { dorong@.{T}(&ubah h, x); ekor }
            kasus Ujung -> Senarai@.{T}::Ujung,
        }
    }
    kembali h
}

fungsi banyak_simpul@!{T}(s: &Senarai@{T}) -> bil {
    kembali cocok s { kasus Ujung -> 0, kasus Sambung(_, ekor) -> 1 + banyak_simpul@.{T}(ekor) }
}

fungsi pilih@!{T}(c: log, a: T, b: T) -> T {
    jika c { kembali a }
    kembali b
}

fungsi bungkus@!{T}(x: T, n: bil) -> Kotak@{T} {
    kembali Kotak@.{T} { isi: x, n: n }
}

fungsi lapis@!{T}(x: T) -> T {
    tetap k = bungkus@.{Kotak@{T}}(bungkus@.{T}(x, 1), 2);
    kembali k.isi.isi
}

fungsi pasang@!{A;B}(a: A, b: B) -> Pasang@{A;B} {
    kembali Pasang@.{A;B} { b: b, a: a }
}

fungsi balik@!{A;B}(p: Pasang@{A;B}) -> Pasang@{B;A} {
    kembali pasang@.{B;A}(p.b, p.a)
}

fungsi bila@!{T}(c: log, x: T) -> Mungkin@{T} {
    jika c { kembali Mungkin@.{T}::Ada(x) }
    kembali Mungkin@.{T}::Tidak
}

fungsi atau_lain@!{T}(m: Mungkin@{T}, b: T) -> T {
    cocok m {
        kasus Ada(x) { kembali x }
        kasus Tidak { kembali b }
    }
}

fungsi coba@!{T;G}(c: log, x: T, g: G) -> Hasil@{T;G} {
    kembali jika c { Hasil@.{T;G}::Oke(x) } lain { Hasil@.{T;G}::Gagal(g, 7) }
}

fungsi oke@!{T;G}(h: Hasil@{T;G}, b: T) -> T {
    kembali cocok h { kasus Oke(x) -> x, kasus Gagal(_, _) -> b }
}

fungsi larik@!{T}(a: T, b: T, i: bil) -> T {
    ubah l = [a, b, a];
    l[1] = pilih@.{T}(i == 0, a, b);
    kembali l[(i % 3 + 3) % 3]
}

fungsi ganti_isi@!{T}(k: &ubah Kotak@{T}, x: T) -> T {
    tetap lama = k.isi;
    k.isi = x;
    k.n = k.n % 100 + 1;
    kembali lama
}

fungsi tumpuk@!{T}(d: &ubah Daftar<T>, x: T, n: bil) -> bil {
    untuk i dalam 0..n { jika d.panjang() < 9 { d.tambah(x) } }
    kembali d.panjang()
}

fungsi akhir@!{T}(d: &Daftar<T>, b: T) -> T {
    jika d.panjang() == 0 { kembali b }
    kembali d[d.panjang() - 1]
}

fungsi lewat_daftar@!{T}(a: T, b: T, i: bil) -> T {
    ubah d: Daftar<T> = daftar();
    tetap n = tumpuk@.{T}(&ubah d, a, i % 4);
    d.tambah(b);
    ubah p = bungkus@.{Daftar<T>}(d, n);
    p.isi.tambah(a);
    p.isi[0] = pilih@.{T}(n > 1, b, akhir@.{T}(&p.isi, b));
    kembali p.isi[p.n]
}

fungsi sama@!{T}(a: T, b: T) -> log {
    kembali a == b dan bungkus@.{T}(a, 1) == bungkus@.{T}(b, 1)
}

fungsi maks@!{T}(a: T, b: T) -> T {
    jika a > b { kembali a }
    kembali b
}

fungsi jepit@!{T}(x: T, a: T, b: T) -> T {
    kembali jika x < a { a } lain jika x >= b { b } lain { maks@.{T}(x, a) }
}

fungsi jumlah@!{T}(d: [T]) -> T {
    ubah h: T = 0@#{T};
    untuk x dalam d { h += x }
    kembali h
}

fungsi hitung_lebih@!{T}(d: [T], b: T) -> bil {
    ubah n = 0;
    untuk x dalam d { jika x > b dan x != 3@#{T} { n += 1 } }
    kembali n
}

fungsi sebut@!{T}(x: T) -> teks {
    kembali \"<{x}>\"
}

";

/// Isi parameter tipe yang nilainya dapat disalin.
const ISI: [T; 11] = [
    T::Bil,
    T::Bil8,
    T::Bil32,
    T::Nat,
    T::Nat8,
    T::Log,
    T::Pecah,
    T::Teks,
    T::Struk,
    T::Larik,
    T::Rupa,
];

fn huruf_nama(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// Isi kurung kurawal di awal `s`, dan sisanya sesudah `}`.
fn kurung(s: &str) -> (&str, &str) {
    let mut dalam = 0;
    for (i, c) in s.char_indices() {
        match c {
            '{' => dalam += 1,
            '}' => dalam -= 1,
            _ => {}
        }
        if dalam == 0 {
            return (&s[1..i], &s[i + 1..]);
        }
    }
    panic!("penanda tidak tertutup: {s}");
}

/// Potong `A;B` di tingkat terluar.
fn argumen(s: &str) -> Vec<&str> {
    let (mut hasil, mut dalam, mut awal) = (Vec::new(), 0, 0);
    for (i, c) in s.char_indices() {
        match c {
            '{' => dalam += 1,
            '}' => dalam -= 1,
            ';' if dalam == 0 => {
                hasil.push(&s[awal..i]);
                awal = i + 1;
            }
            _ => {}
        }
    }
    hasil.push(&s[awal..]);
    hasil
}

/// Satu salinan yang diminta gaya polos: nama deklarasi dan isinya.
type Salinan = (String, Vec<String>);

fn nama_polos(nama: &str, isi: &[String]) -> String {
    let isi = isi.join("_");
    let bersih = |c: char| if huruf_nama(c) { c } else { '_' };
    format!("{nama}_{}", isi.chars().map(bersih).collect::<String>())
}

/// Tulis `s` tanpa penanda. `polos` mengumpulkan salinan yang diminta; `isi`
/// berisi parameter tipe deklarasi yang sedang disalin.
fn tulis(
    mut s: &str,
    isi: &BTreeMap<&str, String>,
    polos: &mut Option<&mut Vec<Salinan>>,
) -> String {
    let mut h = String::new();
    while let Some(c) = s.chars().next() {
        if !huruf_nama(c) {
            h.push(c);
            s = &s[c.len_utf8()..];
            continue;
        }
        let (kata, sisa) = s.split_at(s.find(|c| !huruf_nama(c)).unwrap_or(s.len()));
        s = sisa;
        let Some(penanda) = sisa.strip_prefix('@') else {
            h.push_str(isi.get(kata).map_or(kata, |t| t));
            continue;
        };
        let jenis = penanda.chars().next().unwrap();
        let (dalam, sisa) = kurung(penanda.trim_start_matches(['!', '.', '#']));
        s = sisa;
        let args = argumen(dalam);
        let args: Vec<String> = args.iter().map(|a| tulis(a, isi, polos)).collect();
        h.push_str(&match (polos.as_mut(), jenis) {
            (Some(_), '#') if args[0] == "pecah" => format!("{kata}.0"),
            (_, '#') => kata.to_string(),
            (Some(antre), _) => {
                antre.push((kata.to_string(), args.clone()));
                nama_polos(kata, &args)
            }
            (None, '.') => kata.to_string(),
            (None, _) => format!("{kata}<{}>", args.join(", ")),
        });
    }
    h
}

/// Deklarasi tingkat atas `src` beserta pemisahnya.
fn deklarasi(src: &str) -> Vec<String> {
    let mut hasil: Vec<String> = Vec::new();
    for baris in src.split_inclusive('\n') {
        let awal = ["fungsi ", "struk ", "enumerasi ", "jenis "];
        if awal.iter().any(|a| baris.starts_with(a)) || hasil.is_empty() {
            hasil.push(String::new());
        }
        hasil.last_mut().unwrap().push_str(baris);
    }
    hasil
}

/// `src` berpenanda sebagai program generik.
pub fn generik(src: &str) -> String {
    tulis(src, &BTreeMap::new(), &mut None)
}

/// `src` berpenanda sebagai program tanpa generik.
pub fn polos(src: &str) -> String {
    let mut hasil = String::new();
    let mut antre: Vec<Salinan> = Vec::new();
    let mut pola: BTreeMap<String, String> = BTreeMap::new();
    let mut utama = Vec::new();
    for d in deklarasi(src) {
        let kepala = d.split(['(', '\n']).next().unwrap();
        match kepala.split_once("@!") {
            Some((awal, _)) => {
                let nama = awal.split(' ').nth(1).unwrap().to_string();
                pola.insert(nama, d);
            }
            None => utama.push(d),
        }
    }
    for d in &utama {
        hasil.push_str(&tulis(d, &BTreeMap::new(), &mut Some(&mut antre)));
    }
    let mut sudah: BTreeSet<Salinan> = BTreeSet::new();
    // Fungsi acak yang tidak terpanggil tetap ditulis, supaya kesalahan di
    // badannya terlihat di kedua gaya.
    let acak = |n: &&String| {
        n.strip_prefix('f')
            .is_some_and(|n| n.parse::<u32>().is_ok())
    };
    let sisa = pola
        .keys()
        .filter(acak)
        .map(|n| (n.clone(), vec!["bil".to_string()]));
    antre.extend(sisa);
    while let Some(salinan) = antre.pop() {
        if !sudah.insert(salinan.clone()) {
            continue;
        }
        let (nama, isi) = salinan;
        let d = &pola[&nama];
        let param = argumen(kurung(&d[d.find("@!").unwrap() + 2..]).0);
        let isi: BTreeMap<&str, String> = param.into_iter().zip(isi).collect();
        hasil.push_str(&tulis(d, &isi, &mut Some(&mut antre)));
    }
    hasil
}

impl Generator<'_> {
    pub(super) fn pembantu_generik(&mut self) {
        self.keluar.push_str(PEMBANTU);
    }

    /// Tipe untuk mengisi parameter; di fungsi generik kadang parameternya
    /// sendiri.
    fn isi_acak(&mut self) -> T {
        if self.param.is_some() && self.r.peluang(40) {
            return T::Param;
        }
        *self.r.pilih(&ISI)
    }

    fn isi_angka(&mut self) -> T {
        if self.param == Some(true) && self.r.peluang(40) {
            return T::Param;
        }
        *self
            .r
            .pilih(&SKALAR.map(|t| if t == T::Log { T::Bil } else { t }))
    }

    pub(super) fn angka(&self, t: T) -> bool {
        t.bulat() || t == T::Pecah || t == T::Param && self.param == Some(true)
    }

    /// Nilai yang tipenya pasti `ty` tanpa melihat tempatnya: `T` disimpulkan
    /// dari sini.
    pub(super) fn eks_pasti(&mut self, ty: T, d: usize) -> String {
        let e = self.eks(ty, d);
        match ty {
            T::Bil => e,
            t if BULAT.contains(&t) => format!("({e} sebagai {})", t.nama()),
            _ => e,
        }
    }

    /// Nilai bertipe parameter tipe fungsi yang sedang dibangkitkan.
    pub(super) fn eks_param(&mut self, d: usize) -> String {
        // Selalu ada: parameter pertama fungsinya.
        let v = self.nilai_utuh(T::Param);
        let v = self.r.pilih(&v).nama.clone();
        if d < 3 && self.param == Some(true) && self.r.peluang(30) {
            let k = self.r.bawah(4);
            let op = *self.r.pilih(&["+", "+", "*", "-"]);
            return format!("({v} {op} {k}@#{{T}})");
        }
        v
    }

    /// Ekspresi bertipe `ty` lewat fungsi atau tipe generik.
    pub(super) fn eks_generik(&mut self, ty: T, d: usize) -> String {
        let d = d + 1;
        let t = ty.nama();
        if ty == T::Teks && self.r.peluang(20) {
            let s = *self.r.pilih(&SKALAR);
            return format!("sebut@.{{{}}}({})", s.nama(), self.eks_pasti(s, d));
        }
        if ty == T::Log && self.r.peluang(40) {
            let s = self.isi_acak();
            let (a, b) = (self.eks_pasti(s, d), self.eks(s, d));
            return format!("sama@.{{{}}}({a}, {b})", s.nama());
        }
        if ty == T::Bil && self.r.peluang(15) {
            let s = self.isi_angka();
            let (a, b, c) = (self.eks_pasti(s, d), self.eks(s, d), self.eks(s, d));
            return format!("hitung_lebih@.{{{}}}([{a}, {b}], {c})", s.nama());
        }
        // Salah satu argumen cukup untuk menyimpulkan `T`.
        let (mut a, mut b) = (self.eks_pasti(ty, d), self.eks(ty, d));
        if self.r.peluang(40) {
            std::mem::swap(&mut a, &mut b);
        }
        let pasti = match a.ends_with(&format!(" sebagai {t})")) || !ty.bulat() || ty == T::Bil {
            true => a.clone(),
            false => b.clone(),
        };
        if self.angka(ty) && self.r.peluang(35) {
            let c = self.eks(ty, d);
            return match self.r.bawah(3) {
                0 => format!("maks@.{{{t}}}({a}, {b})"),
                1 => format!("jepit@.{{{t}}}({a}, {c}, {b})"),
                _ => format!("jumlah@.{{{t}}}([{pasti}, {c}, {b}])"),
            };
        }
        match self.r.bawah(11) {
            0 => format!("kenal@.{{{t}}}({pasti})"),
            1 | 2 => format!("pilih@.{{{t}}}({}, {a}, {b})", self.eks(T::Log, d)),
            3 => format!("lapis@.{{{t}}}({pasti})"),
            4 => format!("bungkus@.{{{t}}}({pasti}, {}).isi", self.eks(T::Bil, d)),
            5 => {
                let l = self.isi_acak();
                let (x, l) = (self.eks_pasti(l, d), l.nama());
                match self.r.peluang(50) {
                    true => format!("pasang@.{{{t};{l}}}({pasti}, {x}).a"),
                    false => {
                        format!("balik@.{{{l};{t}}}(pasang@.{{{l};{t}}}({x}, {pasti})).a")
                    }
                }
            }
            6 => {
                let c = self.eks(T::Log, d);
                format!("atau_lain@.{{{t}}}(bila@.{{{t}}}({c}, {pasti}), {b})")
            }
            7 => format!("larik@.{{{t}}}({a}, {b}, {})", self.eks(T::Bil, d)),
            8 => format!("lewat_daftar@.{{{t}}}({a}, {b}, {})", self.eks(T::Bil, d)),
            9 => format!(
                "(Kotak@.{{{t}}} {{ n: {}, isi: {pasti} }}.isi)",
                self.eks(T::Bil, d)
            ),
            _ => {
                let l = self.isi_acak();
                let (x, l) = (self.eks_pasti(l, d), l.nama());
                let c = self.eks(T::Log, d);
                format!("oke@.{{{t};{l}}}(coba@.{{{t};{l}}}({c}, {pasti}, {x}), {b})")
            }
        }
    }

    /// Variabel, `cocok`, dan daftar bertipe generik.
    pub(super) fn stmt_generik(&mut self, d: usize) {
        let ty = self.isi_acak();
        let t = ty.nama();
        let k = self.baru("g");
        match self.r.bawah(5) {
            4 => {
                self.baris(&format!(
                    "ubah {k}: Senarai@{{{t}}} = Senarai@.{{{t}}}::Ujung;"
                ));
                for _ in 0..1 + self.r.bawah(4) {
                    let e = self.eks(ty, 1);
                    self.baris(&format!("dorong@.{{{t}}}(&ubah {k}, {e});"));
                }
                if self.r.peluang(50) {
                    self.baris(&format!("{k} = balikkan@.{{{t}}}({k});"));
                }
                let l = self.baru("v");
                let e = self.eks(ty, 1);
                self.baris(&format!("ubah {l}: {t} = cabut@.{{{t}}}(&ubah {k}, {e});"));
                self.ikat(l, ty, true);
                self.baris(&format!("cetak(banyak_simpul@.{{{t}}}(&{k}))"));
            }
            0 => {
                let e = self.eks(ty, 1);
                let nilai = match self.r.peluang(50) {
                    true => format!("Kotak@.{{{t}}} {{ isi: {e}, n: 1 }}"),
                    false => format!("bungkus@.{{{t}}}({e}, 1)"),
                };
                self.baris(&format!("ubah {k}: Kotak@{{{t}}} = {nilai};"));
                let l = self.baru("v");
                let e = self.eks(ty, 1);
                self.baris(&format!("tetap {l} = ganti_isi@.{{{t}}}(&ubah {k}, {e});"));
                self.ikat(l, ty, false);
                let l = self.baru("v");
                self.baris(&format!("ubah {l}: {t} = {k}.isi;"));
                self.ikat(l, ty, true);
                self.baris(&format!("cetak({k}.n)"));
            }
            1 => {
                let e = self.eks_pasti(ty, 1);
                let c = self.eks(T::Log, 1);
                let n = self.r.bawah(8);
                let q = self.baru("g");
                // Daftarnya berpindah ke dalam kotak, lalu ke pasangan.
                self.baris(&format!("ubah {k}: Daftar<{t}> = daftar();"));
                self.baris(&format!("cetak(tumpuk@.{{{t}}}(&ubah {k}, {e}, {n}))"));
                self.baris(&format!(
                    "tetap {q} = pasang@.{{bil;Daftar<{t}>}}({n}, kenal@.{{Daftar<{t}>}}({k}));"
                ));
                let l = self.baru("v");
                let e = self.eks(ty, 1);
                self.baris(&format!(
                    "tetap {l} = pilih@.{{{t}}}({c}, akhir@.{{{t}}}(&{q}.b, {e}), {e});"
                ));
                self.baris(&format!("cetak(panjang({q}.b), {q}.a)"));
                self.ikat(l, ty, false);
            }
            2 if d < 3 => {
                let (c, e) = (self.eks(T::Log, 1), self.eks_pasti(ty, 1));
                let varian = match self.r.peluang(50) {
                    true => format!("Mungkin@.{{{t}}}::"),
                    false => String::new(),
                };
                self.baris(&format!("cocok bila@.{{{t}}}({c}, {e}) {{"));
                self.indent += 1;
                self.baris(&format!("kasus {varian}Ada({k}) {{"));
                self.lingkup.push(Vec::new());
                self.ikat(k, ty, false);
                self.blok(2, d + 1);
                self.lingkup.pop();
                self.baris("}");
                self.baris(&format!("kasus {varian}Tidak {{ cetak(\"tidak\") }}"));
                self.indent -= 1;
                self.baris("}");
            }
            _ => {
                let (a, b) = (self.eks_pasti(ty, 1), self.eks_pasti(ty, 1));
                let i = self.r.bawah(9);
                self.baris(&format!("ubah {k}: Daftar<Kotak@{{{t}}}> = daftar();"));
                self.baris(&format!("{k}.tambah(bungkus@.{{{t}}}({a}, {i}))"));
                self.baris(&format!("{k}.tambah(Kotak@.{{{t}}} {{ isi: {b}, n: 2 }})"));
                let x = self.baru("g");
                self.baris(&format!(
                    "untuk {x} dalam {k} {{ cetak({x}.n, sama@.{{{t}}}({x}.isi, {k}[0].isi)) }}"
                ));
            }
        }
    }

    /// Isi `T` untuk memanggil fungsi generik acak.
    pub(super) fn isi_panggilan(&mut self, angka: bool) -> T {
        match angka {
            true => self.isi_angka(),
            false => self.isi_acak(),
        }
    }
}

/// Program acak dengan generik, sebelum gayanya dipilih.
pub fn program(r: &mut Acak) -> String {
    super::berpenanda(r, true)
}
