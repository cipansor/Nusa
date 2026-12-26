//! Pembantu uji yang menjalankan satu program di semua mesin: penafsir, biner
//! biasa, dan (bila clang ada) biner ber-AddressSanitizer + LeakSanitizer.

#![allow(dead_code)] // tiap berkas uji memakai sebagian saja

use std::ffi::{OsStr, OsString};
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
    let args: Vec<&OsStr> = args.iter().map(OsStr::new).collect();
    jalankan_os(program, &args, masukan)
}

fn jalankan_os(program: &Path, args: &[&OsStr], masukan: &[u8]) -> Output {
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

/// Satu cara menjalankan sebuah program: penafsir atau salah satu binernya.
pub struct Mesin {
    pub nama: String,
    program: PathBuf,
    awal: Vec<OsString>,
}

impl Mesin {
    pub fn jalan(&self, masukan: &[u8]) -> Output {
        self.jalan_argumen(&[] as &[&str], masukan)
    }

    /// `args` menjadi `argumen()` program.
    pub fn jalan_argumen(&self, args: &[impl AsRef<OsStr>], masukan: &[u8]) -> Output {
        let semua: Vec<&OsStr> = self
            .awal
            .iter()
            .map(OsString::as_os_str)
            .chain(args.iter().map(AsRef::as_ref))
            .collect();
        jalankan_os(&self.program, &semua, masukan)
    }

    /// Perintah yang belum dijalankan, untuk uji yang mengatur pipanya sendiri.
    pub fn perintah(&self) -> Command {
        let mut c = Command::new(&self.program);
        c.args(&self.awal);
        c
    }
}

/// Penafsir dan semua biner untuk program ini.
pub fn semua_mesin(f: &Path) -> Vec<Mesin> {
    let mut semua = vec![Mesin {
        nama: "penafsir".into(),
        program: env!("CARGO_BIN_EXE_nusa").into(),
        awal: [
            "jalan".as_ref(),
            "--boleh-takaman".as_ref(),
            f.as_os_str(),
            "--".as_ref(),
        ]
        .map(OsStr::to_os_string)
        .to_vec(),
    }];
    semua.extend(biner(f).into_iter().map(|b| Mesin {
        nama: b.display().to_string(),
        program: b,
        awal: Vec::new(),
    }));
    semua
}

/// Program sah: semua mesin mencetak `harap` lalu keluar dengan kode 0.
pub fn berjalan(kelompok: &str, nama: &str, isi: &str, masukan: &[u8], harap: &str) {
    let f = tulis(kelompok, nama, isi);
    for m in semua_mesin(&f) {
        let o = m.jalan(masukan);
        let galat = teks(&o.stderr);
        assert_eq!(teks(&o.stdout), harap, "{}\n{galat}", m.nama);
        assert!(o.status.success(), "{}: {galat}", m.nama);
    }
}
