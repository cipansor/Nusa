//! Ketahanan terhadap masukan jahat yang memicu kerja superlinear.
//!
//! Setiap tahap (urai, analisis, IR, verifikasi, penafsir) harus bekerja
//! sebanding dengan ukuran program. Uji di sini membangun program besar
//! dengan pola yang dulu kuadratik atau eksponensial lalu memastikan
//! waktunya tetap jauh di bawah batas, serta bahwa batas sumber daya
//! (pinjaman serentak, medan terpindah) dilaporkan sebagai galat biasa.

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

fn nusa() -> &'static str {
    env!("CARGO_BIN_EXE_nusa")
}

fn tulis(nama: &str, isi: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("nusa-skala-{}", std::process::id()));
    fs::create_dir_all(&d).unwrap();
    let p = d.join(nama);
    fs::write(&p, isi).unwrap();
    p
}

fn jalankan(args: &[&str]) -> Output {
    Command::new(nusa()).args(args).output().unwrap()
}

fn galat(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

#[test]
fn pinjaman_serentak_dibatasi() {
    let mut s = String::from("fungsi utama() {\n    tetap a: bil = 1;\n");
    for i in 0..300 {
        s += &format!("    tetap r{i} = &a;\n");
    }
    s += "    cetak(a);\n}\n";
    let f = tulis("pinjaman_serentak.ns", &s);
    let o = jalankan(&["periksa", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let g = galat(&o);
    assert!(g.contains("E0392"), "{g}");
    assert!(g.contains("batas 256"), "{g}");
}

#[test]
fn medan_terpindah_dibatasi() {
    let n = 300;
    let medan: Vec<String> = (0..n).map(|i| format!("m{i}: Daftar<bil>")).collect();
    let isi: Vec<String> = (0..n).map(|i| format!("m{i}: daftar()")).collect();
    let mut s = format!(
        "struk S {{ {} }}\nfungsi utama() {{\n    tetap s = S {{ {} }};\n",
        medan.join(", "),
        isi.join(", ")
    );
    for i in 0..n {
        s += &format!("    tetap a{i} = s.m{i};\n");
    }
    s += "}\n";
    let f = tulis("medan_terpindah.ns", &s);
    let o = jalankan(&["periksa", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let g = galat(&o);
    assert!(g.contains("E0393"), "{g}");
}

#[test]
fn memindah_banyak_medan_di_bawah_batas_tetap_sah() {
    let n = 200;
    let medan: Vec<String> = (0..n).map(|i| format!("m{i}: Daftar<bil>")).collect();
    let isi: Vec<String> = (0..n).map(|i| format!("m{i}: daftar()")).collect();
    let mut s = format!(
        "struk S {{ {} }}\nfungsi utama() {{\n    tetap s = S {{ {} }};\n",
        medan.join(", "),
        isi.join(", ")
    );
    for i in 0..n {
        s += &format!("    tetap a{i} = s.m{i};\n");
    }
    s += "    cetak(panjang(a7));\n}\n";
    let f = tulis("medan_sah.ns", &s);
    let o = jalankan(&["jalan", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", galat(&o));
    assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), "0");
}
