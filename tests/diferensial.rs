//! Uji diferensial: program acak bertipe dijalankan oleh penafsir dan oleh
//! biner hasil LLVM; kode keluar, stdout, dan pesan galat runtime harus sama
//! persis. Dilewati bila `llc`/`clang` tidak tersedia.
//!
//! Sesi panjang:
//!
//! ```text
//! NUSA_DIF_ITER=2000 NUSA_DIF_BENIH=3 cargo test --release --test diferensial -- --nocapture
//! ```

mod umum;

use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn nusa(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_nusa"))
        .args(args)
        .env("NO_COLOR", "1")
        .output()
        .expect("menjalankan nusa")
}

/// Jalankan dengan berkas `masukan` sebagai stdin dan `tujuan` (yang belum
/// ada) sebagai berkas yang boleh ditulis program. Isi akhirnya ikut kembali.
fn jalankan(
    program: &Path,
    args: &[&str],
    masukan: &Path,
    tujuan: &Path,
) -> (Output, Option<Vec<u8>>) {
    let _ = std::fs::remove_file(tujuan);
    let o = Command::new(program)
        .args(args)
        .arg(tujuan)
        .args(umum::ARGUMEN)
        .env("NO_COLOR", "1")
        .stdin(File::open(masukan).unwrap())
        .output()
        .expect("menjalankan program uji");
    (o, std::fs::read(tujuan).ok())
}

fn ada_perakit() -> bool {
    ["llc-19", "llc-18", "llc", "clang-19", "clang"]
        .iter()
        .any(|t| {
            Command::new(t)
                .arg("--version")
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false)
        })
}

/// Ringkasan perilaku yang dibandingkan: kode keluar, stdout, baris galat
/// runtime (`Nusa: ...`), dan berkas yang ditulis. Peringatan kompilasi tidak
/// ikut.
type Perilaku = (Option<i32>, String, Vec<String>, Option<Vec<u8>>);

fn perilaku((o, tertulis): (Output, Option<Vec<u8>>)) -> Perilaku {
    let galat = String::from_utf8_lossy(&o.stderr)
        .lines()
        .filter(|l| l.starts_with("Nusa:"))
        .map(str::to_string)
        .collect();
    (
        o.status.code(),
        String::from_utf8_lossy(&o.stdout).into_owned(),
        galat,
        tertulis,
    )
}

#[test]
fn penafsir_dan_biner_setara_pada_program_acak() {
    if !ada_perakit() {
        eprintln!("dilewati: llc/clang tidak tersedia");
        return;
    }
    let iterasi: usize = std::env::var("NUSA_DIF_ITER")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(25);
    let benih: u64 = std::env::var("NUSA_DIF_BENIH")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(2026);
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("diferensial-{benih}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let mut r = umum::Acak::baru(benih);
    let mut ditolak = Vec::new();
    let mut beda = Vec::new();
    for k in 0..iterasi {
        let src = umum::program(&mut r);
        let f = dir.join(format!("p{k}.ns"));
        std::fs::write(&f, &src).unwrap();
        let fs = f.to_str().unwrap();
        let cek = nusa(&["periksa", "--boleh-takaman", fs]);
        if !cek.status.success() {
            ditolak.push((src, String::from_utf8_lossy(&cek.stderr).into_owned()));
            continue;
        }
        let masukan = f.with_extension("in");
        std::fs::write(&masukan, umum::masukan(&mut r)).unwrap();
        let penafsir = Path::new(env!("CARGO_BIN_EXE_nusa"));
        let tujuan = f.with_extension("tulis");
        let args = ["jalan", "--boleh-takaman", fs, "--"];
        let tafsir = perilaku(jalankan(penafsir, &args, &masukan, &tujuan));
        let bin = dir.join(format!("p{k}"));
        let b = nusa(&["bangun", "--boleh-takaman", fs, "-o", bin.to_str().unwrap()]);
        assert!(
            b.status.success(),
            "bangun gagal untuk program yang lolos periksa:\n{src}\n{}",
            String::from_utf8_lossy(&b.stderr)
        );
        let biner = perilaku(jalankan(&bin, &[], &masukan, &tujuan));
        if tafsir != biner {
            let simpan = dir.join(format!("beda{}.ns", beda.len()));
            let _ = std::fs::write(&simpan, &src);
            let _ = std::fs::copy(&masukan, simpan.with_extension("in"));
            eprintln!("berbeda: {}", simpan.display());
            beda.push((src, tafsir, biner));
        }
    }
    eprintln!(
        "diferensial: {iterasi} program, {} ditolak generator, {} berbeda",
        ditolak.len(),
        beda.len()
    );
    if let Some((src, t, b)) = beda.first() {
        panic!(
            "penafsir != biner pada {} program; contoh:\n{src}\n--- penafsir: {t:?}\n--- biner:    {b:?}",
            beda.len()
        );
    }
    // Generator seharusnya hampir selalu menghasilkan program sah; banyak
    // penolakan berarti generator (atau analisis) perlu diperiksa.
    if ditolak.len() * 5 > iterasi {
        let (src, d) = &ditolak[0];
        panic!(
            "{} dari {iterasi} program acak ditolak; contoh:\n{src}\n{d}",
            ditolak.len()
        );
    }
}
