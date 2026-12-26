//! Pola bersarang dan pola literal di `cocok`.
//!
//! Bagian pertama membandingkan pohon keputusan dengan pembanding yang naif:
//! tipe dan pola acak, semua nilai yang mungkin, dan kasus pertama yang cocok
//! dicari satu per satu. Pilihan kasus, isi yang diikat, penulisan lewat
//! `&ubah`, kasus yang tidak tercapai, dan nilai yang belum ditangani harus
//! sama dengan pembanding itu, di penafsir maupun di biner.

#[path = "umum/mesin.rs"]
mod mesin;
#[path = "umum/mod.rs"]
mod umum;

use mesin::{nusa, teks, tulis};
use std::collections::BTreeSet;
use std::fmt::Write;
use umum::Acak;

const KELOMPOK: &str = "pola";

fn berjalan(nama: &str, isi: &str, harap: &str) {
    mesin::berjalan(KELOMPOK, nama, isi, b"", harap);
}

// ---- pembanding naif --------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Debug)]
enum T {
    Enum(usize),
    Bil,
    Bil8,
    Huruf,
    Log,
    Teks,
    /// `Daftar<bil>`: dapat diikat, tidak dapat diuji.
    Daftar,
}

#[derive(Clone, PartialEq, Debug)]
enum V {
    Varian(usize, Vec<V>),
    Bulat(i64),
    Huruf(char),
    Log(bool),
    Teks(String),
    Daftar(i64),
}

#[derive(Clone, Debug)]
enum P {
    Apa,
    Nama(String),
    /// `None`: ditulis tanpa kurung, jadi muatannya diabaikan.
    Varian(usize, Option<Vec<P>>),
    Tepat(V),
}

/// Enumerasi ke-i: tipe muatan tiap variannya. Hanya merujuk yang sebelumnya.
type Dunia = Vec<Vec<Vec<T>>>;

fn nama_tipe(t: T) -> String {
    match t {
        T::Enum(e) => format!("E{e}"),
        T::Bil => "bil".into(),
        T::Bil8 => "bil8".into(),
        T::Huruf => "huruf".into(),
        T::Log => "log".into(),
        T::Teks => "teks".into(),
        T::Daftar => "Daftar<bil>".into(),
    }
}

/// Nama varian sengaja sama di semua enumerasi.
fn varian(i: usize) -> char {
    (b'A' + i as u8) as char
}

/// Literal yang dipakai pola, dan satu nilai yang tidak pernah disebutnya.
fn literal(t: T) -> Vec<V> {
    match t {
        T::Bil => [-1, 0, i64::MAX, 41].map(V::Bulat).to_vec(),
        T::Bil8 => [-128, 3, 41].map(V::Bulat).to_vec(),
        T::Huruf => ['a', '\'', 'z'].map(V::Huruf).to_vec(),
        T::Log => [false, true].map(V::Log).to_vec(),
        T::Teks => ["", "a", "ab", "zz"].map(|s| V::Teks(s.into())).to_vec(),
        T::Daftar => vec![V::Daftar(6)],
        T::Enum(_) => Vec::new(),
    }
}

/// Semua nilai `t` yang dapat dibedakan pola.
fn semua(d: &Dunia, t: T) -> Vec<V> {
    let T::Enum(e) = t else {
        return literal(t);
    };
    let mut hasil = Vec::new();
    for (i, muatan) in d[e].iter().enumerate() {
        let mut isi = vec![Vec::new()];
        for m in muatan {
            let pilihan = semua(d, *m);
            isi = isi
                .into_iter()
                .flat_map(|awal: Vec<V>| {
                    pilihan.iter().map(move |v| {
                        let mut a = awal.clone();
                        a.push(v.clone());
                        a
                    })
                })
                .collect();
        }
        hasil.extend(isi.into_iter().map(|m| V::Varian(i, m)));
    }
    hasil
}

fn cocok<'v>(p: &P, v: &'v V, ikat: &mut Vec<(String, &'v V)>) -> bool {
    match (p, v) {
        (P::Apa, _) => true,
        (P::Nama(n), v) => {
            ikat.push((n.clone(), v));
            true
        }
        (P::Tepat(a), b) => a == b,
        (P::Varian(i, isi), V::Varian(j, m)) => {
            i == j
                && isi
                    .as_ref()
                    .is_none_or(|isi| isi.iter().zip(m).all(|(p, v)| cocok(p, v, ikat)))
        }
        _ => false,
    }
}

/// Banyaknya `semua(d, t)`, tanpa menyusunnya.
fn banyak(d: &Dunia, t: T) -> usize {
    match t {
        T::Enum(e) => d[e]
            .iter()
            .map(|m| m.iter().map(|m| banyak(d, *m)).product::<usize>())
            .sum(),
        _ => literal(t).len(),
    }
}

fn dunia(r: &mut Acak) -> Dunia {
    let mut d: Dunia = Vec::new();
    while d.len() < 4 {
        let e = d.len();
        let v = (0..1 + r.bawah(4))
            .map(|_| {
                (0..r.bawah(4))
                    .map(|_| match r.bawah(9) {
                        0..=3 if e > 0 => T::Enum(r.bawah(e)),
                        4 => T::Bil8,
                        5 => T::Huruf,
                        6 => T::Log,
                        7 => T::Teks,
                        8 => T::Daftar,
                        _ => T::Bil,
                    })
                    .collect()
            })
            .collect();
        d.push(v);
        if banyak(&d, T::Enum(e)) > 1500 {
            d.pop();
        }
    }
    d
}

/// `nama`: penghitung nama ikatan; di akar tidak boleh ada nama atau `_`.
fn pola(r: &mut Acak, d: &Dunia, t: T, akar: bool, nama: &mut usize) -> P {
    if !akar && (t == T::Daftar || r.peluang(35)) {
        if r.peluang(40) {
            return P::Apa;
        }
        *nama += 1;
        return P::Nama(format!("x{nama}"));
    }
    match t {
        T::Enum(e) => {
            let i = r.bawah(d[e].len());
            let m = &d[e][i];
            if m.is_empty() || r.peluang(10) {
                return P::Varian(i, None);
            }
            let isi = m.iter().map(|m| pola(r, d, *m, false, nama)).collect();
            P::Varian(i, Some(isi))
        }
        _ => {
            let mut l = literal(t);
            if t != T::Log {
                l.pop();
            }
            P::Tepat(r.pilih(&l).clone())
        }
    }
}

fn tulis_nilai(d: &Dunia, t: T, v: &V, ekspresi: bool) -> String {
    match (v, t) {
        (V::Varian(i, m), T::Enum(e)) => {
            let mut s = format!("E{e}::{}", varian(*i));
            for (k, v) in m.iter().enumerate() {
                let isi = tulis_nilai(d, d[e][*i][k], v, ekspresi);
                s += &format!("{}{isi}", if k == 0 { "(" } else { ", " });
            }
            s + if m.is_empty() { "" } else { ")" }
        }
        (V::Bulat(n), _) => n.to_string(),
        (V::Huruf(c), _) => format!("{c:?}"),
        (V::Log(b), _) => if *b { "benar" } else { "salah" }.into(),
        // Penggabungan membuat teksnya tinggal di heap.
        (V::Teks(s), _) if ekspresi && s.len() > 1 => format!("({:?} + {:?})", &s[..1], &s[1..]),
        (V::Teks(s), _) => format!("{s:?}"),
        (V::Daftar(n), _) => format!("satu({n})"),
        _ => unreachable!(),
    }
}

fn tulis_pola(r: &mut Acak, d: &Dunia, t: T, p: &P) -> String {
    match (p, t) {
        (P::Apa, _) => "_".into(),
        (P::Nama(n), _) => n.clone(),
        (P::Varian(i, isi), T::Enum(e)) => {
            let mut s = match r.peluang(20) {
                true => format!("E{e}::{}", varian(*i)),
                false => varian(*i).to_string(),
            };
            for (k, p) in isi.iter().flatten().enumerate() {
                let isi = tulis_pola(r, d, d[e][*i][k], p);
                s += &format!("{}{isi}", if k == 0 { "(" } else { ", " });
            }
            s + if isi.is_some() { ")" } else { "" }
        }
        (P::Tepat(v), _) => tulis_nilai(d, t, v, false),
        _ => unreachable!(),
    }
}

/// Yang dicetak program untuk sebuah nilai.
fn cetakan(v: &V) -> String {
    match v {
        V::Varian(i, m) => {
            let isi: Vec<String> = m.iter().map(cetakan).collect();
            format!("{}[{}]", varian(*i), isi.join(";"))
        }
        V::Bulat(n) => n.to_string(),
        V::Huruf(c) => c.to_string(),
        V::Log(b) => if *b { "benar" } else { "salah" }.into(),
        V::Teks(s) => format!("<{s}>"),
        V::Daftar(n) => format!("#{n}"),
    }
}

/// Potongan teks berinterpolasi yang mencetak `x`.
fn pencetak(t: T, x: &str) -> String {
    match t {
        T::Enum(e) => format!("{{t{e}(&{x})}}"),
        T::Teks => format!("<{{{x}}}>"),
        T::Daftar => format!("#{{{x}[0]}}"),
        _ => format!("{{{x}}}"),
    }
}

/// Deklarasi semua enumerasi dan fungsi `tN` yang mencetaknya.
fn deklarasi(d: &Dunia) -> String {
    let mut s = String::from(
        "fungsi satu(n: bil) -> Daftar<bil> { ubah d: Daftar<bil> = daftar(); d.tambah(n); kembali d }\n",
    );
    for (e, v) in d.iter().enumerate() {
        let (mut isi, mut kasus) = (Vec::new(), String::new());
        for (i, m) in v.iter().enumerate() {
            let tipe: Vec<String> = m.iter().map(|m| nama_tipe(*m)).collect();
            let nama: Vec<String> = (0..m.len()).map(|k| format!("m{k}")).collect();
            let cetak: Vec<String> = (0..m.len()).map(|k| pencetak(m[k], &nama[k])).collect();
            let kurung = |s: String| match m.is_empty() {
                true => String::new(),
                false => format!("({s})"),
            };
            isi.push(format!("{}{}", varian(i), kurung(tipe.join(", "))));
            let _ = write!(
                kasus,
                " kasus {}{} -> \"{0}[{}]\",",
                varian(i),
                kurung(nama.join(", ")),
                cetak.join(";")
            );
        }
        let _ = writeln!(s, "enumerasi E{e} {{ {} }}", isi.join(", "));
        let _ = writeln!(
            s,
            "fungsi t{e}(e: &E{e}) -> teks {{ kembali cocok e {{{kasus} }} }}"
        );
    }
    s
}

/// Tipe tempat tiap nama yang diikat `p`.
fn tipe_ikatan(d: &Dunia, t: T, p: &P, hasil: &mut Vec<(String, T)>) {
    match (p, t) {
        (P::Nama(n), _) => hasil.push((n.clone(), t)),
        (P::Varian(i, Some(isi)), T::Enum(e)) => {
            for (p, m) in isi.iter().zip(&d[e][*i]) {
                tipe_ikatan(d, *m, p, hasil);
            }
        }
        _ => {}
    }
}

/// Nilai yang ditulis lewat ikatan `&ubah`.
fn pengganti(d: &Dunia, t: T) -> V {
    match t {
        T::Bil | T::Bil8 => V::Bulat(77),
        T::Huruf => V::Huruf('W'),
        T::Log => V::Log(true),
        T::Teks => V::Teks("baru".into()),
        T::Daftar => V::Daftar(9),
        T::Enum(_) => semua(d, t).pop().unwrap(),
    }
}

/// `v` sesudah semua ikatan `p` ditulisi.
fn tertulis(d: &Dunia, t: T, p: &P, v: &V) -> V {
    match (p, v, t) {
        (P::Nama(_), _, _) => pengganti(d, t),
        (P::Varian(_, Some(isi)), V::Varian(i, m), T::Enum(e)) => V::Varian(
            *i,
            isi.iter()
                .zip(m)
                .zip(&d[e][*i])
                .map(|((p, v), t)| tertulis(d, *t, p, v))
                .collect(),
        ),
        _ => v.clone(),
    }
}

struct Soal {
    t: T,
    kasus: Vec<P>,
    lainnya: bool,
}

impl Soal {
    fn acak(r: &mut Acak, d: &Dunia) -> Soal {
        let t = match r.bawah(12) {
            0 => T::Bil,
            1 => T::Teks,
            2 => T::Huruf,
            3 => *r.pilih(&[T::Log, T::Bil8]),
            4 => T::Enum(r.bawah(d.len())),
            _ => T::Enum(d.len() - 1),
        };
        let maks = *r.pilih(&[3, 9]);
        let n = 1 + r.bawah(maks);
        Soal {
            t,
            kasus: (0..n).map(|_| pola(r, d, t, true, &mut 0)).collect(),
            lainnya: r.peluang(30),
        }
    }

    /// Kasus pertama yang cocok.
    fn terpilih(&self, v: &V) -> Option<usize> {
        self.kasus.iter().position(|p| cocok(p, v, &mut Vec::new()))
    }
}

/// Pola di pesan E0382, mis. `A(1, B(_))`.
fn baca_contoh(s: &mut &str) -> P {
    fn sampai<'a>(s: &mut &'a str, henti: impl Fn(char) -> bool) -> &'a str {
        let n = s.find(henti).unwrap_or(s.len());
        let (a, b) = s.split_at(n);
        *s = b;
        a
    }
    let awal = s.chars().next().unwrap();
    match awal {
        '_' => {
            *s = &s[1..];
            P::Apa
        }
        '"' => {
            *s = &s[1..];
            let isi = sampai(s, |c| c == '"').to_string();
            *s = &s[1..];
            P::Tepat(V::Teks(isi))
        }
        '\'' => {
            let (c, n) = match s.starts_with("'\\''") {
                true => ('\'', 4),
                false => (s.chars().nth(1).unwrap(), 3),
            };
            *s = &s[n..];
            P::Tepat(V::Huruf(c))
        }
        _ => {
            let kata = sampai(s, |c| "(),".contains(c)).to_string();
            match kata.as_str() {
                "benar" => return P::Tepat(V::Log(true)),
                "salah" => return P::Tepat(V::Log(false)),
                _ => {}
            }
            if let Ok(n) = kata.parse() {
                return P::Tepat(V::Bulat(n));
            }
            let i = (kata.as_bytes()[0] - b'A') as usize;
            if !s.starts_with('(') {
                return P::Varian(i, None);
            }
            let mut isi = Vec::new();
            while !s.starts_with(')') {
                *s = s[1..].trim_start();
                isi.push(baca_contoh(s));
            }
            *s = &s[1..];
            P::Varian(i, Some(isi))
        }
    }
}

/// `(kode, baris, pesan)` tiap galat.
fn galat(keluaran: &str) -> Vec<(String, usize, String)> {
    let mut hasil = Vec::new();
    let mut baris = keluaran.lines();
    while let Some(b) = baris.next() {
        let Some(sisa) = b.strip_prefix("galat[") else {
            continue;
        };
        let (kode, pesan) = sisa.split_once("]: ").unwrap();
        let letak = baris.next().unwrap();
        let n = letak.rsplit(':').nth(1).unwrap().parse().unwrap();
        hasil.push((kode.to_string(), n, pesan.to_string()));
    }
    hasil
}

#[test]
fn kasus_yang_salah_sama_dengan_pembanding_naif() {
    let mut r = Acak::baru(20240917);
    let (mut lengkap, mut kurang, mut percuma, mut utuh) = (0, 0, 0, 0);
    for putaran in 0..400 {
        let d = dunia(&mut r);
        let s = Soal::acak(&mut r, &d);
        let nilai = semua(&d, s.t);
        let pilihan: Vec<Option<usize>> = nilai.iter().map(|v| s.terpilih(v)).collect();

        let mut isi = deklarasi(&d);
        let _ = writeln!(isi, "fungsi f(e: &{}) {{\n    cocok e {{", nama_tipe(s.t));
        let awal = isi.lines().count() + 1;
        for p in &s.kasus {
            let _ = writeln!(
                isi,
                "        kasus {} {{ }}",
                tulis_pola(&mut r, &d, s.t, p)
            );
        }
        if s.lainnya {
            isi += "        lainnya { }\n";
        }
        isi += "    }\n}\nfungsi utama() { }\n";
        let f = tulis(KELOMPOK, "naif", &isi);
        let o = nusa(&["periksa", f.to_str().unwrap()]);
        let g = galat(&teks(&o.stderr));
        let jelas = || format!("putaran {putaran}\n{isi}\n{}", teks(&o.stderr));

        // Kasus yang tidak pernah menjadi yang pertama cocok.
        let harap: BTreeSet<usize> = (0..s.kasus.len())
            .filter(|i| !pilihan.contains(&Some(*i)))
            .map(|i| awal + i)
            .collect();
        let dapat: BTreeSet<usize> = g
            .iter()
            .filter(|(k, ..)| k == "E0381")
            .map(|(_, b, _)| *b)
            .collect();
        assert_eq!(dapat, harap, "{}", jelas());

        // Nilai yang belum ditangani, dan contohnya di pesan.
        let sisa: Vec<&V> = nilai
            .iter()
            .zip(&pilihan)
            .filter(|(_, p)| p.is_none() && !s.lainnya)
            .map(|(v, _)| v)
            .collect();
        let pesan: Vec<&String> = g
            .iter()
            .filter(|(k, ..)| k == "E0382")
            .map(|(.., p)| p)
            .collect();
        assert_eq!(pesan.len(), usize::from(!sisa.is_empty()), "{}", jelas());
        assert_eq!(g.len(), dapat.len() + pesan.len(), "{}", jelas());
        assert_eq!(o.status.success(), g.is_empty(), "{}", jelas());
        if let Some(p) = pesan.first() {
            kurang += 1;
            if !p.contains("semua nilai") {
                let (_, daftar) = p.split_once(": ").unwrap();
                let contoh: Vec<P> = match p.contains("belum menangani varian") {
                    true => daftar
                        .split(", ")
                        .map(|v| baca_contoh(&mut { v }))
                        .collect(),
                    false => daftar
                        .split('`')
                        .skip(1)
                        .step_by(2)
                        .filter(|c| !c.contains('…'))
                        .map(|c| baca_contoh(&mut { c }))
                        .collect(),
                };
                for c in &contoh {
                    assert!(
                        sisa.iter().any(|v| cocok(c, v, &mut Vec::new())),
                        "contoh {c:?} sudah ditangani\n{}",
                        jelas()
                    );
                }
                if !p.contains('…') {
                    utuh += 1;
                    assert!(
                        sisa.iter()
                            .all(|v| contoh.iter().any(|c| cocok(c, v, &mut Vec::new()))),
                        "contohnya tidak mencakup semua\n{}",
                        jelas()
                    );
                }
            }
        }
        percuma += usize::from(!harap.is_empty());
        lengkap += usize::from(g.is_empty());
    }
    // Uji ini tidak berarti bila semua soalnya berakhir sama.
    assert!(
        lengkap > 40 && kurang > 100 && percuma > 100 && utuh > 60,
        "{lengkap} {kurang} {percuma} {utuh}"
    );
}

/// Program berisi beberapa `cocok` acak yang sah atas nilai, `&`, dan `&ubah`,
/// beserta keluaran menurut pembanding naif.
fn program_acak(r: &mut Acak) -> (String, String) {
    let d = dunia(r);
    let (mut fungsi, mut utama, mut harap) = (deklarasi(&d), String::new(), String::new());
    for n in 0..6 {
        let mut s = Soal::acak(r, &d);
        let nilai = semua(&d, s.t);
        let pilihan: Vec<Option<usize>> = nilai.iter().map(|v| s.terpilih(v)).collect();
        let tercapai: Vec<bool> = (0..s.kasus.len())
            .map(|i| pilihan.contains(&Some(i)))
            .collect();
        let mut i = 0;
        s.kasus.retain(|_| {
            i += 1;
            tercapai[i - 1]
        });
        s.lainnya |= pilihan.contains(&None);

        let tipe = nama_tipe(s.t);
        let (mut milik, mut rujuk, mut ubah) = (String::new(), String::new(), String::new());
        for (i, p) in s.kasus.iter().enumerate() {
            let mut ikat = Vec::new();
            tipe_ikatan(&d, s.t, p, &mut ikat);
            let p = tulis_pola(r, &d, s.t, p);
            let isi: String = ikat
                .iter()
                .map(|(n, t)| format!(" {}", pencetak(*t, n)))
                .collect();
            let _ = writeln!(milik, "        kasus {p} -> \"{i}{isi}\",");
            let _ = writeln!(rujuk, "        kasus {p} -> \"{i}{isi}\",");
            let tulisan: String = ikat
                .iter()
                .map(|(n, t)| match t {
                    T::Daftar => format!("{n}[0] = 9; "),
                    _ => {
                        let v = tulis_nilai(&d, *t, &pengganti(&d, *t), true);
                        format!("{n} = {v}; ")
                    }
                })
                .collect();
            let _ = writeln!(ubah, "        kasus {p} {{ {tulisan}}}");
        }
        if s.lainnya {
            milik += "        lainnya -> \"lain\",\n";
            rujuk += "        lainnya -> \"lain\",\n";
            ubah += "        lainnya { }\n";
        }
        let _ = write!(
            fungsi,
            "fungsi v{n}(e: {tipe}) -> teks {{\n    kembali cocok e {{\n{milik}    }}\n}}\n\
             fungsi r{n}(e: &{tipe}) -> teks {{\n    kembali cocok e {{\n{rujuk}    }}\n}}\n\
             fungsi u{n}(e: &ubah {tipe}) {{\n    cocok e {{\n{ubah}    }}\n}}\n"
        );
        for _ in 0..10 {
            let v = r.pilih(&nilai);
            let mut ikat = Vec::new();
            let i = s.terpilih(v);
            let pilih = match i {
                Some(i) => {
                    cocok(&s.kasus[i], v, &mut ikat);
                    i.to_string()
                }
                None => "lain".into(),
            };
            let isi: String = ikat
                .iter()
                .map(|(_, v)| format!(" {}", cetakan(v)))
                .collect();
            let akhir = i.map_or(v.clone(), |i| tertulis(&d, s.t, &s.kasus[i], v));
            let _ = writeln!(harap, "{pilih}{isi} = {pilih}{isi} = {}", cetakan(&akhir));
            let _ = writeln!(
                utama,
                "    {{ ubah e: {tipe} = {}; tulis(r{n}(&e), \" = \"); u{n}(&ubah e); ubah f: {tipe} = {0}; tetap a = \"{}\"; cetak(v{n}(f), \" = \", a) }}",
                tulis_nilai(&d, s.t, v, true),
                pencetak(s.t, "e"),
            );
        }
    }
    let _ = write!(fungsi, "fungsi utama() {{\n{utama}}}\n");
    (fungsi, harap)
}

fn acak_di_semua_mesin(benih: u64) {
    let mut r = Acak::baru(benih);
    for i in 0..4 {
        let (isi, harap) = program_acak(&mut r);
        berjalan(&format!("acak{benih}-{i}"), &isi, &harap);
    }
}

#[test]
fn pilihan_dan_isinya_sama_di_semua_mesin_1() {
    acak_di_semua_mesin(11);
}

#[test]
fn pilihan_dan_isinya_sama_di_semua_mesin_2() {
    acak_di_semua_mesin(22);
}

#[test]
fn pilihan_dan_isinya_sama_di_penafsir() {
    let mut r = Acak::baru(33);
    for i in 0..60 {
        let (isi, harap) = program_acak(&mut r);
        let f = tulis(KELOMPOK, "tafsir", &isi);
        let o = nusa(&["jalan", f.to_str().unwrap()]);
        assert_eq!(
            teks(&o.stdout),
            harap,
            "program {i}\n{}\n{isi}",
            teks(&o.stderr)
        );
    }
}

// ---- kepemilikan, pesan galat, dan REPL -------------------------------------

const ALAT: &str = "\
enumerasi Warna { Merah, Hijau, Biru }
enumerasi Isi { Nol, Satu(bil8), Daf(Daftar<bil>, log) }
enumerasi Bentuk { Kosong, Kotak(bil, Warna), Kata(teks, huruf), Dua(Isi, Isi) }
struk Titik { x: bil }
enumerasi Lain { Titik(Titik), Pecah(pecah), Larik([bil; 2]) }
struk Induk { b: Bentuk, n: bil }
fungsi satu(n: bil) -> Daftar<bil> { ubah d: Daftar<bil> = daftar(); d.tambah(n); kembali d }
fungsi dua() -> Bentuk { kembali Bentuk::Dua(Isi::Daf(satu(1), benar), Isi::Daf(satu(2), salah)) }
";

#[test]
fn pola_yang_salah_ditunjuk_dengan_satu_galat() {
    const BADAN: &[(&str, &str)] = &[
        // Isi yang sudah berpindah, sekalipun dari tingkat yang dalam.
        ("E0331", "tetap b = dua(); cocok b { kasus Dua(Daf(d, _), _) { cetak(d[0]) } lainnya { } } cocok &b { lainnya { } }"),
        ("E0320", "tetap b = dua(); untuk i dalam 0..2 { cocok b { kasus Dua(_, Daf(d, _)) { cetak(d[0]) } lainnya { } } }"),
        ("E0307", "ubah b = dua(); cocok &b { kasus Dua(Daf(d, _), _) { b = Bentuk::Kosong; cetak(d[0]) } lainnya { } }"),
        ("E0377", "tetap s = Induk { b: dua(), n: 1 }; tetap r = &s; tetap d = cocok r.b { kasus Dua(Daf(d, _), _) -> { ubah e = d; e.tambah(1); e } lainnya -> satu(3) }; cetak(d[0]);"),
        ("E0305", "cocok dua() { kasus Kotak(n, _) { cetak(n) } kasus Dua(Satu(a), Satu(a)) { } lainnya { } }"),
        // Varian dan jumlah muatan, di tingkat mana pun.
        ("E0380", "cocok dua() { kasus Dua(Tiga(a), _) { cetak(a) } lainnya { } }"),
        ("E0380", "cocok dua() { kasus Kotak(_, Ungu) { } lainnya { } }"),
        ("E0380", "cocok dua() { kasus Apa { } lainnya { } }"),
        ("E0390", "cocok dua() { kasus Dua(Daf(a), _) { cetak(a) } lainnya { } }"),
        ("E0390", "cocok dua() { kasus Dua(Nol(a), _) { cetak(a) } lainnya { } }"),
        // Jenis pola yang tidak mungkin cocok dengan isinya.
        ("E0405", "cocok dua() { kasus Kotak(\"a\", _) { } lainnya { } }"),
        ("E0405", "cocok dua() { kasus Kotak(1, benar) { } lainnya { } }"),
        ("E0405", "cocok dua() { kasus Kata('a', _) { } lainnya { } }"),
        ("E0405", "cocok dua() { kasus Kata(_, \"a\") { } lainnya { } }"),
        ("E0405", "cocok dua() { kasus Kotak(Satu(a), _) { cetak(a) } lainnya { } }"),
        ("E0405", "cocok dua() { kasus Kotak(1, Isi::Nol) { } lainnya { } }"),
        ("E0405", "cocok dua() { kasus Isi::Nol { } lainnya { } }"),
        ("E0405", "cocok dua() { kasus Dua(Daf(1, _), _) { } lainnya { } }"),
        ("E0405", "cocok Lain::Pecah(1.0) { kasus Pecah(1) { } lainnya { } }"),
        ("E0405", "cocok Lain::Pecah(1.0) { kasus Titik(Titik(1)) { } lainnya { } }"),
        ("E0405", "cocok 3 { kasus n { cetak(n) } }"),
        ("E0380", "cocok dua() { kasus n { cetak(n) } lainnya { } }"),
        ("E0405", "cocok 3 { kasus _ { } }"),
        ("E0405", "cocok 3 { kasus benar { } lainnya { } }"),
        ("E0405", "cocok dua() { kasus 3 { } lainnya { } }"),
        ("E0319", "cocok dua() { kasus Dua(Satu(128), _) { } lainnya { } }"),
        ("E0319", "tetap n: nat = 1; cocok n { kasus -1 { } lainnya { } }"),
        ("E0379", "cocok 1.5 { lainnya { } }"),
        ("E0379", "cocok [1, 2] { lainnya { } }"),
        ("E0379", "cocok (Titik { x: 1 }) { lainnya { } }"),
        // Kelengkapan dan kasus yang percuma.
        ("E0382", "cocok 3 { kasus 1 { } kasus 2 { } }"),
        ("E0382", "cocok benar { kasus benar { } }"),
        ("E0382", "cocok \"a\" { }"),
        ("E0382", "cocok dua() { kasus Kosong { } kasus Kotak { } kasus Kata { } kasus Dua(Nol, _) { } kasus Dua(_, Nol) { } }"),
        ("E0381", "cocok 'a' { kasus 97 { } kasus 'a' { } lainnya { } }"),
        ("E0381", "cocok benar { kasus benar { } kasus salah { } kasus benar { } }"),
        ("E0381", "cocok dua() { kasus Dua(a, _) { cetak(a) } kasus Dua(Nol, Nol) { } lainnya { } }"),
        // Bentuk yang tidak dikenal.
        ("E0004", "cocok 3 { kasus 9223372036854775808 { } lainnya { } }"),
        ("E0101", "cocok dua() { kasus Kotak(1 { } lainnya { } }"),
        ("E0101", "cocok 3 { kasus 1 cetak(1) lainnya { } }"),
        ("E0102", "cocok 3 { kasus { } lainnya { } }"),
        ("E0102", "cocok Lain::Larik([1, 2]) { kasus Larik([a, _]) { cetak(a) } lainnya { } }"),
        ("E0127", "cocok 3 { kasus 1..5 { } lainnya { } }"),
        ("E0127", "cocok 3 { kasus 1 atau 2 { } lainnya { } }"),
        ("E0127", "cocok 3 { kasus 1 jika benar { } lainnya { } }"),
        ("E0127", "cocok 3 { kasus lainnya { } }"),
        ("E0127", "cocok 3 { kasus -x { } lainnya { } }"),
        ("E0127", "cocok dua() { kasus Kotak(lainnya, _) { } lainnya { } }"),
        ("E0127", "cocok Lain::Titik(Titik { x: 1 }) { kasus Titik(Titik { x: 1 }) { } lainnya { } }"),
        ("E0127", "cocok Lain::Pecah(1.0) { kasus Pecah(1.0) { } lainnya { } }"),
        ("E0127", "tetap n = 1; cocok \"a\" { kasus \"{n}\" { } lainnya { } }"),
    ];
    let mut salah = Vec::new();
    for (kode, badan) in BADAN {
        let f = tulis(
            KELOMPOK,
            "tolak",
            &format!("{ALAT}fungsi utama() {{ {badan} }}\n"),
        );
        let o = nusa(&["periksa", "--boleh-takaman", f.to_str().unwrap()]);
        let k = teks(&o.stderr);
        let g = galat(&k);
        if o.status.success() || g.len() != 1 || g[0].0 != *kode {
            salah.push(format!("{kode} {badan}\n{k}"));
        }
    }
    assert!(salah.is_empty(), "{}", salah.join("\n"));
}

#[test]
fn pesan_menyebut_nilai_yang_belum_ditangani() {
    const SOAL: &[(&str, &str)] = &[
        ("cocok dua() { kasus Kata { } kasus Dua { } }", "`cocok` belum menangani varian: Kosong, Kotak"),
        ("cocok dua() { kasus Kosong { } kasus Kotak(1, _) { } kasus Kata(_, _) { } kasus Dua(_, _) { } }", "`cocok` belum menangani: `Kotak(_, _)`"),
        ("cocok dua() { kasus Kosong { } kasus Kotak(_, Merah) { } kasus Kata(\"a\", 'b') { } kasus Dua(_, _) { } }", "`cocok` belum menangani: `Kotak(_, Hijau)`, `Kotak(_, Biru)`, `Kata(\"a\", _)`, `Kata(_, _)`"),
        ("cocok Isi::Nol { kasus Nol { } kasus Satu(_) { } kasus Daf(_, benar) { } }", "`cocok` belum menangani: `Daf(_, salah)`"),
        ("cocok salah { kasus salah { } }", "`cocok` belum menangani: `benar`"),
        ("cocok 'a' { kasus 'a' { } }", "`cocok` belum menangani semua nilai `huruf`"),
    ];
    for (badan, harap) in SOAL {
        let f = tulis(
            KELOMPOK,
            "kurang",
            &format!("{ALAT}fungsi utama() {{ {badan} }}\n"),
        );
        let o = nusa(&["periksa", f.to_str().unwrap()]);
        let g = galat(&teks(&o.stderr));
        assert_eq!(g.len(), 1, "{badan}\n{}", teks(&o.stderr));
        assert_eq!(g[0].2, *harap, "{badan}");
    }
}

/// Semua 256 nilai disebut: `lainnya` tidak diperlukan.
#[test]
fn tipe_sempit_dapat_ditangani_tuntas() {
    let mut isi = String::from("fungsi f(n: bil8) -> bil {\n    kembali cocok n {\n");
    let mut huruf = String::from("fungsi g(c: huruf) -> bil {\n    kembali cocok c {\n");
    for i in -128..128 {
        let _ = writeln!(isi, "        kasus {i} -> {},", i * 2);
        let _ = writeln!(huruf, "        kasus {} -> {i},", i + 128);
    }
    isi += "    }\n}\n";
    huruf += "    }\n}\n";
    isi += &huruf;
    isi += "fungsi utama() { cetak(f(-128), \" \", f(127), \" \", f(0), \" \", g('\\0'), \" \", g('a')) }\n";
    berjalan("tuntas", &isi, "-256 254 0 -128 -31\n");
}

#[test]
fn isi_bersarang_dipindahkan_dirujuk_dan_ditulis() {
    const SAH: &[(&str, &str)] = &[
        // Hanya bagian yang diikat berpindah; sisanya dibuang sekali.
        ("cocok dua() { kasus Dua(Daf(a, _), Daf(b, k)) { ubah c = a; c.tambah(b[0]); cetak(c[0], c[1], k) } lainnya { } }", "12salah"),
        ("tetap b = dua(); cocok b { kasus Dua(Daf(_, benar), x) -> cetak(cocok x { kasus Daf(d, _) -> d[0], lainnya -> 0 }), lainnya { } }", "2"),
        // Yang hanya menguji atau menyalin tidak memindahkan apa pun.
        ("tetap b = dua(); cocok b { kasus Dua(Daf(_, k), _) -> tulis(k), lainnya { } } cocok b { kasus Dua(Daf(d, _), _) -> cetak(d[0]), lainnya { } }", "benar1"),
        ("tetap b = Bentuk::Kata(\"a\" + \"b\", 'c'); cocok b { kasus Kata(\"ab\", c) -> tulis(c), lainnya { } } cocok b { kasus Kata(s, 'c') -> cetak(s), lainnya { } }", "cab"),
        // Lewat `&ubah`, sampai muatan terdalam.
        ("ubah b = dua(); cocok &ubah b { kasus Dua(Daf(d, k), Daf(e, _)) { d.tambah(e[0]); e[0] = 7; k = salah } lainnya { } } cocok b { kasus Dua(Daf(d, k), Daf(e, _)) -> cetak(d[1], e[0], k), lainnya { } }", "27salah"),
        ("ubah s = Induk { b: dua(), n: 1 }; cocok &ubah s.b { kasus Dua(x, Daf(_, salah)) { x = Isi::Satu(5) } lainnya { } } cocok &s.b { kasus Dua(Satu(5), _) -> cetak(\"lima\"), lainnya { } }", "lima"),
        ("ubah b = Bentuk::Kotak(1, Warna::Merah); cocok &ubah b { kasus Kotak(n, w) { n += 4; w = Warna::Biru } lainnya { } } cocok b { kasus Kotak(5, Biru) -> cetak(\"ya\"), lainnya -> cetak(\"tidak\") }", "ya"),
        // Bagian yang dirujuk tidak menghalangi penulisan di kasus lain.
        ("ubah b = dua(); cocok &b { kasus Dua(Daf(d, _), _) -> tulis(d[0]), lainnya { b = Bentuk::Kosong } } cetak(b);", "1Dua"),
        // Literal pada bilangan, teks sementara, huruf, dan pinjaman.
        ("untuk i dalam 0..4 { tulis(cocok i * i { kasus 0 -> \"nol\", kasus 4 -> \"empat\", lainnya -> \"-\" }) } cetak();", "nol-empat-"),
        ("tetap s = \"ya\"; tetap r = &s; cetak(cocok r { kasus \"tidak\" -> 0, kasus \"ya\" -> 1, lainnya -> 2 }, cocok s + \"!\" { kasus \"ya!\" -> 1, lainnya -> 2 });", "11"),
        ("ubah n = 3; cocok &ubah n { kasus 3 { n = 4 } lainnya { } } cetak(cocok &n { kasus 4 -> benar, lainnya -> salah });", "benar"),
        ("tetap d = satu(5); cetak(cocok d[0] { kasus 5 -> \"lima\", lainnya -> \"?\" }, cocok panjang(d) == 1 { kasus benar -> 'y', kasus salah -> 'n' });", "limay"),
        ("untuk c dalam \"a1 \" { tulis(cocok c { kasus 'a' -> 1, kasus ' ' -> 2, lainnya -> 3 }) } cetak();", "132"),
        ("tetap n: bil8 = -128; cetak(cocok n { kasus -128 -> \"min\", lainnya -> \"?\" }, cocok Isi::Satu(-128) { kasus Satu(-128) -> \"min\", lainnya -> \"?\" });", "minmin"),
        // `{{` di pola teks adalah satu kurung kurawal.
        ("cetak(cocok \"{{}}\" { kasus \"{{}}\" -> 1, lainnya -> 0 });", "1"),
        // `E::V` dan `V` sama; koma akhir boleh.
        ("cocok dua() { kasus Bentuk::Dua(Isi::Daf(d, _,), _,) -> cetak(d[0]), lainnya { } }", "1"),
        // `cocok` di dalam kasus atas bagian yang diikat.
        ("cocok &dua2 { kasus Dua(a, b) { cocok a { kasus Daf(d, benar) { cocok b { kasus Daf(e, _) -> cetak(d[0] + e[0]), lainnya { } } } lainnya { } } } lainnya { } }", "3"),
    ];
    let mut isi = String::from(ALAT);
    let (mut utama, mut harap) = (String::new(), String::new());
    for (i, (badan, keluar)) in SAH.iter().enumerate() {
        let awal = match badan.contains("dua2") {
            true => "tetap dua2 = dua(); ",
            false => "",
        };
        let _ = writeln!(isi, "fungsi kasus{i}() {{ {awal}{badan} }}");
        let _ = writeln!(utama, "    tulis(\"{i}: \"); kasus{i}();");
        let _ = writeln!(harap, "{i}: {keluar}");
    }
    let _ = write!(isi, "fungsi utama() {{\n{utama}}}\n");
    berjalan("sah", &isi, &harap);
}

#[test]
fn repl_memakai_pola_bersarang() {
    let masukan = "\
enumerasi W { M, H }
enumerasi E { K, A(bil, W), T(teks) }
ubah e = E::A(1, W::M)
cocok e { kasus A(1, M) -> \"satu\", kasus A(n, _) -> \"{n}\", lainnya -> \"-\" }
cocok &ubah e { kasus A(n, H) { n = 0 } kasus A(n, w) { n = 2; w = W::H } lainnya { } }
e
cocok e { kasus A(3, _) { } }
cocok \"ab\" { kasus \"ab\" -> 1, lainnya -> 0 }
";
    let o = mesin::jalankan(
        env!("CARGO_BIN_EXE_nusa").as_ref(),
        &["repl"],
        masukan.as_bytes(),
    );
    let k = teks(&o.stdout);
    let k: Vec<&str> = k.lines().filter(|b| !b.starts_with("ok: ")).collect();
    let g = teks(&o.stderr);
    assert_eq!(k, ["\"satu\"", "A(2, H)", "1"], "{g}");
    assert!(g.contains("belum menangani: `A(_, _)`, `K`, `T`"), "{g}");
}
