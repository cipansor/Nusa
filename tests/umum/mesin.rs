//! Pembantu uji yang menjalankan satu program di semua mesin: penafsir, biner
//! biasa, dan (bila clang ada) biner ber-AddressSanitizer + LeakSanitizer.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

/// Tulis `isi` ke `target/tmp/<kelompok>/<nama>.ns`.
pub fn tulis(kelompok: &str, nama: &str, isi: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(kelompok);
    std::fs::create_dir_all(&d).unwrap();
    let f = d.join(format!("{nama}.ns"));
    std::fs::write(&f, isi).unwrap();
    f
}

/// Jalankan `program` dengan `masukan` sebagai stdin-nya.
pub fn jalankan(program: &Path, args: &[&str], masukan: &[u8]) -> Output {
    let mut c = Command::new(program);
    c.args(args)
        .env("NO_COLOR", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    // LeakSanitizer tidak tersedia di macOS; ASan tetap memeriksa memori.
    if cfg!(target_os = "linux") {
        c.env("ASAN_OPTIONS", "detect_leaks=1");
    }
    let mut p = c.spawn().expect("menjalankan program uji");
    let mut stdin = p.stdin.take().unwrap();
    std::thread::scope(|s| {
        // Program boleh berhenti sebelum membaca semuanya.
        s.spawn(move || drop(stdin.write_all(masukan)));
        p.wait_with_output().unwrap()
    })
}

pub fn nusa(args: &[&str]) -> Output {
    jalankan(env!("CARGO_BIN_EXE_nusa").as_ref(), args, b"")
}

pub fn teks(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

fn ada(alat: &[&str]) -> Option<String> {
    alat.iter()
        .find(|t| {
            Command::new(t)
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success())
        })
        .map(|t| t.to_string())
}

/// Biner biasa dan, bila clang ada, biner ASan untuk program ini.
pub fn biner(f: &Path) -> Vec<PathBuf> {
    let jalur = f.to_str().unwrap();
    let mut semua = Vec::new();
    if ada(&["llc-19", "llc-18", "llc"]).is_some() && ada(&["cc", "clang-19", "clang"]).is_some() {
        let b = f.with_extension("biner");
        let o = nusa(&[
            "bangun",
            "--boleh-takaman",
            jalur,
            "-o",
            b.to_str().unwrap(),
        ]);
        assert!(o.status.success(), "{}", teks(&o.stderr));
        semua.push(b);
    }
    if let Some(clang) = ada(&["clang-19", "clang"]) {
        let ir = nusa(&["ir", "--boleh-takaman", jalur]);
        assert!(ir.status.success(), "{}", teks(&ir.stderr));
        let ll = f.with_extension("ll");
        std::fs::write(&ll, &ir.stdout).unwrap();
        let b = f.with_extension("asan");
        let rt = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("runtime/nusa_rt.c");
        let c = Command::new(clang)
            .args(["-fsanitize=address", "-w", "-g", "-o"])
            .args([&b, &ll, &rt])
            .arg("-lm")
            .output()
            .unwrap();
        assert!(c.status.success(), "{}", teks(&c.stderr));
        semua.push(b);
    }
    semua
}

/// Program sah: semua mesin mencetak `harap` lalu keluar dengan kode 0.
pub fn berjalan(kelompok: &str, nama: &str, isi: &str, masukan: &[u8], harap: &str) {
    let f = tulis(kelompok, nama, isi);
    let o = jalankan(
        env!("CARGO_BIN_EXE_nusa").as_ref(),
        &["jalan", "--boleh-takaman", f.to_str().unwrap()],
        masukan,
    );
    assert_eq!(teks(&o.stdout), harap, "penafsir\n{}", teks(&o.stderr));
    assert!(o.status.success(), "{}", teks(&o.stderr));
    for b in biner(&f) {
        let o = jalankan(&b, &[], masukan);
        let galat = teks(&o.stderr);
        assert_eq!(teks(&o.stdout), harap, "{}\n{galat}", b.display());
        assert!(o.status.success(), "{}: {galat}", b.display());
    }
}
