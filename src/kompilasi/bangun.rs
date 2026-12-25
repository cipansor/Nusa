//! Pipeline bangun: program → LLVM IR → objek → biner native.
//!
//! Langkah termahal pada pipeline lama adalah merakit runtime C setiap kali
//! membangun (±70 ms, lebih lama daripada merakit program itu sendiri).
//! Objek runtime kini disimpan di cache pribadi pengguna
//! (`$XDG_CACHE_HOME/nusa` atau `~/.cache/nusa`) dengan pemeriksaan ketat:
//! direktori harus milik pengguna yang sama dan tidak dapat ditulis orang
//! lain. Bila syarat itu tidak terpenuhi, cache dilewati dan runtime dirakit
//! di direktori build sementara yang privat, persis seperti sebelumnya.
//! Setel `NUSA_TANPA_CACHE=1` untuk mematikan cache sepenuhnya.

use super::alat::{self, Perakit};
use super::tmp;
use super::Program;
use crate::llvm;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

/// Sumber runtime C yang ditautkan ke setiap biner Nusa.
pub const RUNTIME_C: &str = include_str!("../../runtime/nusa_rt.c");

/// Opsi pembangunan biner.
#[derive(Clone, Debug)]
pub struct OpsiBangun {
    /// Jalur biner keluaran.
    pub keluaran: PathBuf,
    /// Tingkat optimasi LLVM, 0..=3.
    pub opt: u8,
    /// Sisipkan penjaga runtime. `false` hanya sah setelah semua tugas
    /// terbukti (lihat `--bebas-jaga`).
    pub jaga: bool,
    /// Simpan IR di samping biner sebagai `<keluaran>.ll`.
    pub simpan_ir: bool,
}

/// Ringkasan hasil pembangunan.
#[derive(Clone, Debug)]
pub struct HasilBangun {
    pub keluaran: PathBuf,
    pub ukuran: u64,
    pub milidetik: u128,
}

/// Bangkitkan LLVM IR tekstual untuk program.
pub fn ir(p: &Program, jaga: bool, opt: u8) -> String {
    llvm::Codegen::baru(&p.ast, &p.sema, llvm::Opsi { jaga, opt }).hasil()
}

/// Jalur keluaran bawaan untuk `berkas`: nama yang sama tanpa `.ns`.
/// Bila berkas tidak berakhiran `.ns`, `.bin` ditambahkan agar sumber tidak
/// pernah tertimpa biner.
pub fn keluaran_bawaan(berkas: &str) -> PathBuf {
    let p = Path::new(berkas);
    if p.extension().map(|e| e == "ns").unwrap_or(false) {
        p.with_extension("")
    } else {
        let mut s = p.as_os_str().to_owned();
        s.push(".bin");
        PathBuf::from(s)
    }
}

fn sama_berkas(a: &Path, b: &Path) -> bool {
    match (std::fs::canonicalize(a), std::fs::canonicalize(b)) {
        (Ok(x), Ok(y)) => x == y,
        _ => false,
    }
}

/// Bangun biner native dari program yang sudah dimuat.
pub fn bangun(p: &Program, o: &OpsiBangun) -> Result<HasilBangun, String> {
    let t0 = Instant::now();
    if o.opt > 3 {
        return Err(format!("tingkat optimasi `{}` tidak sah (0..3)", o.opt));
    }
    if sama_berkas(&o.keluaran, Path::new(&p.berkas)) {
        return Err(format!(
            "keluaran `{}` sama dengan berkas sumber; pilih nama lain dengan `-o`",
            o.keluaran.display()
        ));
    }
    let teks_ir = ir(p, o.jaga, o.opt);
    let dir = tmp::TempDir::baru("nusa-bangun")
        .map_err(|e| format!("gagal membuat direktori build sementara: {}", e))?;
    let ir_path = dir.path().join("program.ll");
    tmp::tulis_privat(&ir_path, teks_ir.as_bytes())
        .map_err(|e| format!("gagal menulis IR sementara: {}", e))?;
    if o.simpan_ir {
        let mut s = o.keluaran.as_os_str().to_owned();
        s.push(".ll");
        std::fs::write(PathBuf::from(&s), &teks_ir)
            .map_err(|e| format!("gagal menyimpan IR: {}", e))?;
    }
    let perakit = alat::perakit().ok_or(
        "butuh `llc` atau `clang` di PATH (atau setel NUSA_LLC); pasang LLVM, mis. `apt install llvm`",
    )?;
    let cc = alat::cc().ok_or("butuh `cc`/`gcc`/`clang` di PATH (atau setel NUSA_CC)")?;
    let obj = dir.path().join("program.o");
    let ir_path = match &perakit {
        Perakit::Llc(llc) if o.opt > 0 => {
            optimasi(llc, &ir_path, teks_ir.len(), o.opt, dir.path()).unwrap_or(ir_path)
        }
        _ => ir_path,
    };
    let mut cmd = Command::new(perakit.jalur());
    let opt = format!("-O{}", o.opt);
    match &perakit {
        Perakit::Llc(_) => {
            cmd.args(["-filetype=obj", "-relocation-model=pic", &opt]);
        }
        Perakit::Clang(_) => {
            cmd.args([opt.as_str(), "-c", "-Wno-override-module"]);
            if teks_ir.len() > OPT_PENUH_MAKS {
                // Lihat `PASS_LINEAR`: tanpa ini clang super-linear.
                cmd.args(["-fno-unroll-loops", "-mllvm", "-inline-threshold=0"]);
            }
        }
    }
    cmd.arg(&ir_path).arg("-o").arg(&obj);
    jalankan(&mut cmd, "perakitan LLVM")?;
    let rt = objek_runtime(dir.path(), &cc)?;
    let mut taut = Command::new(&cc);
    // `-lm`: `%` pada pecah diturunkan LLVM menjadi `fmod`.
    taut.arg(&obj)
        .arg(&rt)
        .arg("-lm")
        .arg("-pthread")
        .args(BUANG_TAK_TERPAKAI)
        .arg("-o")
        .arg(&o.keluaran);
    jalankan(&mut taut, "penautan")?;
    let ukuran = std::fs::metadata(&o.keluaran).map(|m| m.len()).unwrap_or(0);
    Ok(HasilBangun {
        keluaran: o.keluaran.clone(),
        ukuran,
        milidetik: t0.elapsed().as_millis(),
    })
}

/// IR sampai ukuran ini (byte) memakai pipeline `opt` penuh.
const OPT_PENUH_MAKS: usize = 512 << 10;

/// Pipeline untuk IR besar: hanya pass per fungsi yang waktunya linear.
/// Pipeline penuh menumpuk semua pemanggil ke satu fungsi lalu pembukaan
/// loop-nya menjadi super-linear (800 fungsi kecil: lebih dari semenit).
const PASS_LINEAR: &str = "function(sroa,early-cse<memssa>,instcombine,simplifycfg,\
                           loop-mssa(loop-rotate,licm),loop(indvars),gvn,instcombine,simplifycfg)";

/// Tata letak data target (= mesin ini, sama dengan bawaan `llc`). IR sengaja
/// tidak memuatnya supaya tetap portabel, tetapi `opt` wajib tahu: bawaannya
/// meratakan `i64` ke 4 byte, sehingga ofset medan yang dilipatnya berbeda
/// dari yang dipakai `llc`. Target yang tidak dikenal melewati `opt`.
fn tata_letak() -> Option<&'static str> {
    match std::env::consts::ARCH {
        "x86_64" => Some("e-i64:64-i128:128-f80:128-n8:16:32:64-S128"),
        "aarch64" | "riscv64" => Some("e-i64:64-i128:128-n32:64-S128"),
        _ => None,
    }
}

/// Jalankan `opt` bila tersedia. `llc` sendiri tidak memindahkan variabel ke
/// register, meng-inline, atau mengeluarkan kode dari loop. Gagal di sini
/// tidak fatal: IR aslinya tetap sah untuk `llc`.
fn optimasi(llc: &Path, ir: &Path, ukuran: usize, tingkat: u8, dir: &Path) -> Option<PathBuf> {
    let tata = tata_letak()?;
    let opt = alat::opt(llc)?;
    let keluar = dir.join("program.bc");
    let pipa = if ukuran <= OPT_PENUH_MAKS {
        format!("-O{}", tingkat)
    } else {
        format!("-passes={}", PASS_LINEAR)
    };
    let status = Command::new(opt)
        .arg(pipa)
        .arg(format!("--data-layout={}", tata))
        .arg(ir)
        .arg("-o")
        .arg(&keluar)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status();
    matches!(status, Ok(s) if s.success()).then_some(keluar)
}

fn jalankan(cmd: &mut Command, langkah: &str) -> Result<(), String> {
    match cmd.status() {
        Ok(s) if s.success() => Ok(()),
        Ok(s) => Err(format!(
            "{} gagal (`{}` keluar dengan {})",
            langkah,
            cmd.get_program().to_string_lossy(),
            s.code()
                .map(|k| k.to_string())
                .unwrap_or_else(|| "sinyal".into())
        )),
        Err(e) => Err(format!(
            "{} gagal: tidak dapat menjalankan `{}`: {}",
            langkah,
            cmd.get_program().to_string_lossy(),
            e
        )),
    }
}

/// Setiap fungsi runtime di seksi sendiri, supaya penaut bisa membuang yang
/// tidak dipakai program.
const OPSI_RUNTIME: &[&str] = &["-O2", "-ffunction-sections", "-fdata-sections", "-c"];

const BUANG_TAK_TERPAKAI: &[&str] = if cfg!(target_os = "linux") {
    &["-Wl,--gc-sections"]
} else if cfg!(target_os = "macos") {
    &["-Wl,-dead_strip"]
} else {
    &[]
};

/// Objek runtime: dari cache pribadi bila sah, selain itu dirakit di `dir`
/// (direktori build privat) lalu disimpan ke cache bila memungkinkan.
fn objek_runtime(dir: &Path, cc: &Path) -> Result<PathBuf, String> {
    let kunci = kunci_runtime(cc);
    let cache = cache::Cache::buka(dir);
    if let Some(c) = &cache {
        if let Some(p) = c.ambil(&kunci) {
            return Ok(p);
        }
    }
    let c_path = dir.join("nusa_rt.c");
    let obj = dir.join("nusa_rt.o");
    tmp::tulis_privat(&c_path, RUNTIME_C.as_bytes())
        .map_err(|e| format!("gagal menulis runtime: {}", e))?;
    let mut cmd = Command::new(cc);
    cmd.args(OPSI_RUNTIME).arg(&c_path).arg("-o").arg(&obj);
    jalankan(&mut cmd, "perakitan runtime C")?;
    if let Some(c) = &cache {
        c.simpan(&kunci, &obj);
    }
    Ok(obj)
}

/// FNV-1a 64-bit: stabil lintas versi Rust, cukup untuk kunci cache.
fn fnv1a(bagian: &[&[u8]]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in bagian {
        for x in b.iter() {
            h ^= *x as u64;
            h = h.wrapping_mul(0x0100_0000_01b3);
        }
        h ^= 0xff;
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

fn kunci_runtime(cc: &Path) -> String {
    let cc_s = cc.to_string_lossy();
    let mtime = std::fs::metadata(cc)
        .and_then(|m| m.modified())
        .ok()
        .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
        .map(|d| d.as_secs().to_string())
        .unwrap_or_default();
    format!(
        "rt-{:016x}.o",
        fnv1a(&[
            RUNTIME_C.as_bytes(),
            cc_s.as_bytes(),
            mtime.as_bytes(),
            crate::VERSI.as_bytes(),
            OPSI_RUNTIME.join(" ").as_bytes(),
        ])
    )
}

#[cfg(unix)]
mod cache {
    use super::super::tmp;
    use std::fs;
    use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
    use std::path::{Path, PathBuf};

    pub struct Cache {
        dir: PathBuf,
        uid: u32,
    }

    /// Direktori dianggap aman bila bukan symlink, milik `uid`, dan tidak
    /// dapat ditulis grup/orang lain.
    fn dir_aman(p: &Path, uid: u32) -> bool {
        match fs::symlink_metadata(p) {
            Ok(m) => m.is_dir() && m.uid() == uid && m.permissions().mode() & 0o022 == 0,
            Err(_) => false,
        }
    }

    fn akar() -> Option<PathBuf> {
        if std::env::var_os("NUSA_TANPA_CACHE").is_some_and(|v| !v.is_empty() && v != "0") {
            return None;
        }
        let mutlak = |v: std::ffi::OsString| {
            let p = PathBuf::from(v);
            p.is_absolute().then_some(p)
        };
        if let Some(p) = std::env::var_os("NUSA_CACHE").and_then(mutlak) {
            return Some(p);
        }
        if let Some(p) = std::env::var_os("XDG_CACHE_HOME").and_then(mutlak) {
            return Some(p.join("nusa"));
        }
        std::env::var_os("HOME")
            .and_then(mutlak)
            .map(|h| h.join(".cache").join("nusa"))
    }

    impl Cache {
        /// `privat` adalah direktori yang baru dibuat proses ini, dipakai
        /// untuk mengetahui uid efektif tanpa pustaka C.
        pub fn buka(privat: &Path) -> Option<Cache> {
            let uid = fs::metadata(privat).ok()?.uid();
            let dir = akar()?;
            fs::DirBuilder::new()
                .recursive(true)
                .mode(0o700)
                .create(&dir)
                .ok()?;
            let induk_aman = dir.parent().map(|p| dir_aman(p, uid)).unwrap_or(false);
            if !induk_aman || !dir_aman(&dir, uid) {
                return None;
            }
            Some(Cache { dir, uid })
        }

        pub fn ambil(&self, kunci: &str) -> Option<PathBuf> {
            let p = self.dir.join(kunci);
            let m = fs::symlink_metadata(&p).ok()?;
            let sah = m.is_file()
                && m.uid() == self.uid
                && m.permissions().mode() & 0o022 == 0
                && m.len() > 0;
            sah.then_some(p)
        }

        /// Simpan objek secara atomik: tulis berkas baru lalu ganti nama.
        /// Kegagalan diabaikan; cache hanya percepatan.
        pub fn simpan(&self, kunci: &str, obj: &Path) {
            let Ok(isi) = fs::read(obj) else {
                return;
            };
            let sementara = self
                .dir
                .join(format!(".{}.{}.tmp", kunci, std::process::id()));
            let _ = fs::remove_file(&sementara);
            if tmp::tulis_privat(&sementara, &isi).is_ok()
                && fs::rename(&sementara, self.dir.join(kunci)).is_err()
            {
                let _ = fs::remove_file(&sementara);
            }
        }
    }
}

#[cfg(not(unix))]
mod cache {
    use std::path::{Path, PathBuf};

    pub struct Cache;

    impl Cache {
        pub fn buka(_: &Path) -> Option<Cache> {
            None
        }
        pub fn ambil(&self, _: &str) -> Option<PathBuf> {
            None
        }
        pub fn simpan(&self, _: &str, _: &Path) {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keluaran_bawaan_tidak_menimpa_sumber() {
        assert_eq!(keluaran_bawaan("a/b.ns"), PathBuf::from("a/b"));
        assert_eq!(keluaran_bawaan("prog"), PathBuf::from("prog.bin"));
        assert_eq!(keluaran_bawaan("x.txt"), PathBuf::from("x.txt.bin"));
    }

    /// `Sema::ukuran` menentukan ruang muatan di `%enum.E`. Bila hasilnya di
    /// bawah susunan LLVM, menulis muatan merusak memori di sebelahnya.
    #[test]
    fn ukuran_tipe_sama_dengan_susunan_llvm() {
        let (Some(alat::Perakit::Llc(llc)), Some(tata)) = (alat::perakit(), tata_letak()) else {
            return;
        };
        let Some(opt) = alat::opt(&llc) else {
            return;
        };
        let p = crate::kompilasi::muat_teks(
            "ukuran.ns",
            "struk A { a: bil8, b: bil, c: log }
             struk B { a: [A; 3], b: huruf, c: [nat8; 5], d: teks }
             struk C { d: Daftar<A>, b: log, e: E, w: W }
             struk D { a: log, b: W, c: nat8 }
             enumerasi W { P, Q }
             enumerasi E { N, A(bil8, A, bil8), B(log, bil32, log), T(huruf, teks), W(W, W, W) }
             enumerasi F { B(B, E, bil8), D(D, D, D, D), C([D; 3], pecah), Satu(log) }
             enumerasi G { C(log, C, bil32), D(Daftar<bil>), L([[F; 2]; 3]), K(nat8, nat8) }
             enumerasi H { B(log) }
             fungsi utama() -> bil { kembali 0 }",
            crate::kompilasi::OpsiMuat::default(),
        )
        .unwrap_or_else(|_| panic!("program uji harus sah"));
        let mut isi = ir(&p, true, 0);
        let mut harap = Vec::new();
        for n in ["A", "B", "C", "D", "E", "F", "G", "H"] {
            let jenis = match p.sema.struk.contains_key(n) {
                true => "struk",
                false => "enum",
            };
            let (ukuran, _) = p.sema.ukuran(&crate::sintaks::ast::Ty::Nama(n.into()));
            harap.push((format!("%{jenis}.{n}"), ukuran, true));
            for (i, m) in p
                .sema
                .enumerasi
                .get(n)
                .iter()
                .flat_map(|e| e.muatan.iter().enumerate())
            {
                if !m.is_empty() {
                    let ruang = p.sema.kata_muatan(n) * 8;
                    harap.push((format!("%muatan.{n}.{i}"), ruang, false));
                }
            }
        }
        for (i, (t, _, _)) in harap.iter().enumerate() {
            isi.push_str(&format!(
                "define i64 @ukur{i}() {{\n  ret i64 ptrtoint ({t}* getelementptr ({t}, {t}* null, i32 1) to i64)\n}}\n"
            ));
        }
        let dir = tmp::TempDir::baru("nusa-ukuran").unwrap();
        let berkas = dir.path().join("ukuran.ll");
        std::fs::write(&berkas, isi).unwrap();
        let o = Command::new(opt)
            .args(["-S", "-O1", &format!("--data-layout={tata}")])
            .arg(&berkas)
            .output()
            .unwrap();
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        let teks = String::from_utf8_lossy(&o.stdout);
        for (i, (t, ukuran, tepat)) in harap.iter().enumerate() {
            let badan = teks.split(&format!("@ukur{i}()")).nth(1).unwrap();
            let llvm: u64 = badan
                .split("ret i64 ")
                .nth(1)
                .and_then(|s| s.lines().next())
                .and_then(|s| s.trim().parse().ok())
                .unwrap_or_else(|| panic!("{t}: {}", &badan[..120]));
            assert!(
                llvm == *ukuran || !tepat && llvm < *ukuran,
                "{t}: LLVM {llvm} byte, `Sema` {ukuran}"
            );
        }
    }

    #[test]
    fn kunci_runtime_stabil_dan_peka_kompiler() {
        let a = kunci_runtime(Path::new("/usr/bin/cc"));
        assert_eq!(a, kunci_runtime(Path::new("/usr/bin/cc")));
        assert_ne!(a, kunci_runtime(Path::new("/usr/bin/gcc")));
        assert!(a.starts_with("rt-") && a.ends_with(".o"));
    }
}
