//! Pencarian alat eksternal (`llc`, `clang`, `cc`, `z3`).
//!
//! Alat dicari dengan memindai `PATH` secara langsung, bukan dengan
//! menjalankan `alat --version` satu per satu: setiap proses anak berharga
//! belasan milidetik, dan pemindaian berkas jauh lebih murah. Setiap alat
//! dapat ditimpa lewat variabel lingkungan (`NUSA_LLC`, `NUSA_CC`, `NUSA_Z3`)
//! untuk sistem dengan nama alat tak lazim.

use std::ffi::OsStr;
use std::path::{Path, PathBuf};

/// Jenis perakit LLVM IR yang ditemukan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Perakit {
    /// `llc`: IR → objek.
    Llc(PathBuf),
    /// `clang`: IR → objek (cadangan bila `llc` tidak ada).
    Clang(PathBuf),
}

impl Perakit {
    pub fn jalur(&self) -> &Path {
        match self {
            Perakit::Llc(p) | Perakit::Clang(p) => p,
        }
    }
}

fn dapat_dieksekusi(p: &Path) -> bool {
    let Ok(m) = std::fs::metadata(p) else {
        return false;
    };
    if !m.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        m.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

/// Cari `nama` di `PATH`. Nama yang memuat pemisah jalur dipakai apa adanya.
pub fn cari(nama: &str) -> Option<PathBuf> {
    if nama.is_empty() {
        return None;
    }
    let p = Path::new(nama);
    if p.components().count() > 1 {
        return dapat_dieksekusi(p).then(|| p.to_path_buf());
    }
    let path = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path) {
        if dir.as_os_str().is_empty() {
            continue;
        }
        let calon = dir.join(nama);
        if dapat_dieksekusi(&calon) {
            return Some(calon);
        }
        #[cfg(windows)]
        {
            let calon = dir.join(format!("{}.exe", nama));
            if dapat_dieksekusi(&calon) {
                return Some(calon);
            }
        }
    }
    None
}

/// Alat dari variabel lingkungan `env` bila diisi, selain itu kandidat
/// pertama yang ditemukan di `PATH`.
pub fn pertama(env: &str, kandidat: &[&str]) -> Option<PathBuf> {
    if let Some(v) = std::env::var_os(env).filter(|v| !v.is_empty()) {
        return cari_os(&v);
    }
    kandidat.iter().find_map(|k| cari(k))
}

fn cari_os(v: &OsStr) -> Option<PathBuf> {
    cari(&v.to_string_lossy())
}

/// Perakit IR: `NUSA_LLC`, lalu `llc-19`, `llc-18`, `llc`, lalu `clang`.
pub fn perakit() -> Option<Perakit> {
    if let Some(v) = std::env::var_os("NUSA_LLC").filter(|v| !v.is_empty()) {
        let p = cari_os(&v)?;
        let nama = p
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        return Some(if nama.starts_with("clang") {
            Perakit::Clang(p)
        } else {
            Perakit::Llc(p)
        });
    }
    if let Some(p) = ["llc-19", "llc-18", "llc"].iter().find_map(|k| cari(k)) {
        return Some(Perakit::Llc(p));
    }
    ["clang-19", "clang"]
        .iter()
        .find_map(|k| cari(k))
        .map(Perakit::Clang)
}

/// `opt` pasangan `llc`: `NUSA_OPT`, atau berkas di direktori yang sama
/// dengan akhiran versi yang sama (`llc-18` → `opt-18`), supaya bitcode-nya
/// pasti dapat dibaca. `NUSA_OPT` kosong mematikannya.
pub fn opt(llc: &Path) -> Option<PathBuf> {
    if let Some(v) = std::env::var_os("NUSA_OPT") {
        return if v.is_empty() { None } else { cari_os(&v) };
    }
    let pasangan = |p: &Path| {
        let nama = p.file_name()?.to_str()?.strip_prefix("llc")?;
        let calon = p.with_file_name(format!("opt{}", nama));
        dapat_dieksekusi(&calon).then_some(calon)
    };
    pasangan(llc).or_else(|| pasangan(&std::fs::canonicalize(llc).ok()?))
}

/// Kompiler C/penaut: `NUSA_CC`, lalu `cc`, `gcc`, `clang`.
pub fn cc() -> Option<PathBuf> {
    pertama("NUSA_CC", &["cc", "gcc", "clang"])
}

/// Pembukti SMT: `NUSA_Z3`, lalu `z3`.
pub fn z3() -> Option<PathBuf> {
    pertama("NUSA_Z3", &["z3"])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nama_kosong_dan_jalur_tak_ada_tidak_ditemukan() {
        assert!(cari("").is_none());
        assert!(cari("/jalur/yang/pasti/tidak/ada/nusa-xyz").is_none());
        assert!(cari("alat-nusa-yang-tidak-mungkin-ada-123").is_none());
    }

    #[cfg(unix)]
    #[test]
    fn sh_ditemukan_di_path() {
        assert!(cari("sh").is_some());
    }
}
