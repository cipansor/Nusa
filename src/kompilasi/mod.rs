//! Penggerak kompilasi: memuat berkas beserta modul `impor`, memeriksa
//! semantik, lalu menyerahkan program yang sudah sah ke penafsir, pembangkit
//! LLVM, atau pembukti Z3.
//!
//! Modul ini tidak mencetak apa pun sendiri. Kegagalan dikembalikan sebagai
//! [`Gagal`] dan pemanggil (CLI, REPL, atau pustaka lain) memutuskan cara
//! menampilkannya lewat [`Gagal::laporkan`].

pub mod alat;
pub mod bangun;
pub mod tmp;

use crate::analisis::{self, Sema};
use crate::diag::{self, Diagnostik};
use crate::sintaks::{ast, lex, urai};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

/// Batas modul yang dimuat lewat `impor`, agar rantai impor jahat tidak
/// menghabiskan memori atau tumpukan.
const MODUL_MAKS: usize = 512;

/// Diagnostik terbanyak yang dicetak sekali jalan; sisanya hanya dihitung.
pub const MAKS_DIAG_CETAK: usize = 100;

/// Teks sumber setiap berkas yang dimuat, untuk menampilkan diagnostik
/// dengan baris yang benar walau galatnya berada di modul impor.
#[derive(Default, Clone)]
pub struct PetaSumber {
    isi: HashMap<String, String>,
}

impl PetaSumber {
    pub fn tambah(&mut self, berkas: &str, teks: &str) {
        self.isi.insert(berkas.to_string(), teks.to_string());
    }

    pub fn teks(&self, berkas: &str) -> &str {
        self.isi.get(berkas).map(String::as_str).unwrap_or("")
    }

    /// Cetak diagnostik ke stderr, masing-masing dengan sumber berkasnya
    /// sendiri. Baris tiap berkas diindeks sekali, dan hanya
    /// [`MAKS_DIAG_CETAK`] diagnostik pertama yang ditampilkan.
    pub fn cetak(&self, diags: &[Diagnostik]) {
        let warna = diag::warna_stderr();
        let mut indeks: HashMap<&str, Vec<&str>> = HashMap::new();
        for d in diags.iter().take(MAKS_DIAG_CETAK) {
            let baris = indeks
                .entry(d.berkas.as_str())
                .or_insert_with(|| self.teks(&d.berkas).lines().collect());
            let teks = baris.get((d.span.baris as usize).wrapping_sub(1)).copied();
            d.cetak_baris(teks, warna);
        }
        if diags.len() > MAKS_DIAG_CETAK {
            errln!(
                "nusa: {} diagnostik lain tidak ditampilkan",
                diags.len() - MAKS_DIAG_CETAK
            );
        }
    }
}

/// Opsi pemuatan program.
#[derive(Clone, Copy, Debug, Default)]
pub struct OpsiMuat {
    /// Izinkan blok `takaman` (mematikan penjaga runtime di dalamnya).
    pub boleh_takaman: bool,
}

/// Program yang sudah lolos pemeriksaan tipe, kepemilikan, dan peminjaman.
pub struct Program {
    /// Berkas utama (titik masuk).
    pub berkas: String,
    pub ast: ast::Prog,
    pub sema: Sema,
    pub sumber: PetaSumber,
    /// Diagnostik non-galat (peringatan/catatan) yang tetap layak ditampilkan.
    pub peringatan: Vec<Diagnostik>,
}

impl Program {
    pub fn laporkan_peringatan(&self) {
        self.sumber.cetak(&self.peringatan);
    }
}

/// Alasan pemuatan gagal.
pub enum Gagal {
    /// Berkas tidak dapat dibaca (kode keluar 2).
    Baca { berkas: String, pesan: String },
    /// Program ditolak dengan diagnostik (kode keluar 1).
    Diagnostik {
        diag: Vec<Diagnostik>,
        sumber: PetaSumber,
    },
}

impl Gagal {
    /// Kode keluar proses yang dipakai CLI untuk kegagalan ini.
    pub fn kode_keluar(&self) -> i32 {
        match self {
            Gagal::Baca { .. } => 2,
            Gagal::Diagnostik { .. } => 1,
        }
    }

    /// Cetak kegagalan ke stderr.
    pub fn laporkan(&self) {
        match self {
            Gagal::Baca { berkas, pesan } => {
                errln!("nusa: tidak dapat membaca `{}`: {}", berkas, pesan);
            }
            Gagal::Diagnostik { diag, sumber } => sumber.cetak(diag),
        }
    }

    /// Diagnostik galat, bila kegagalannya berupa diagnostik.
    pub fn diagnostik(&self) -> &[Diagnostik] {
        match self {
            Gagal::Diagnostik { diag, .. } => diag,
            Gagal::Baca { .. } => &[],
        }
    }
}

/// Muat berkas `.ns` beserta seluruh modul yang di-`impor` secara rekursif,
/// lalu periksa semantiknya.
pub fn muat(berkas: &str, opsi: OpsiMuat) -> Result<Program, Gagal> {
    let mut m = Pemuat::default();
    let teks = std::fs::read_to_string(berkas).map_err(|e| Gagal::Baca {
        berkas: berkas.to_string(),
        pesan: e.to_string(),
    })?;
    m.dikunjungi.insert(kunci_berkas(Path::new(berkas)));
    m.muat_sumber(berkas, &teks)?;
    m.selesai(berkas, opsi)
}

/// Muat program dari teks di memori. `impor` dicari relatif terhadap
/// direktori kerja.
pub fn muat_teks(nama: &str, teks: &str, opsi: OpsiMuat) -> Result<Program, Gagal> {
    let mut m = Pemuat::default();
    m.muat_sumber(nama, teks)?;
    m.selesai(nama, opsi)
}

#[derive(Default)]
struct Pemuat {
    prog: ast::Prog,
    sumber: PetaSumber,
    dikunjungi: HashSet<PathBuf>,
    id_berikut: u32,
}

fn kunci_berkas(p: &Path) -> PathBuf {
    std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf())
}

impl Pemuat {
    fn gagal(&self, diag: Vec<Diagnostik>) -> Gagal {
        Gagal::Diagnostik {
            diag,
            sumber: self.sumber.clone(),
        }
    }

    fn muat_sumber(&mut self, berkas: &str, teks: &str) -> Result<(), Gagal> {
        if self.id_berikut == 0 {
            self.id_berikut = 1;
        }
        self.sumber.tambah(berkas, teks);
        let h = lex::lentik(teks, berkas);
        let mut d = h.diag;
        let u = urai::urai_mulai(&h.token, berkas, self.id_berikut);
        self.id_berikut = u.id_berikut;
        d.extend(u.diag);
        if diag::ada_galat(&d) {
            return Err(self.gagal(d));
        }
        let induk = Path::new(berkas)
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        for imp in &u.prog.impor {
            let mentah = Path::new(&imp.nama);
            let jalur = if mentah.is_absolute() {
                mentah.to_path_buf()
            } else {
                induk.join(mentah)
            };
            let jalur = if jalur.extension().is_some() {
                jalur
            } else {
                jalur.with_extension("ns")
            };
            if !jalur.is_file() {
                let g = Diagnostik::galat(
                    berkas,
                    imp.span,
                    format!(
                        "modul `{}` tidak ditemukan (dicari di `{}`)",
                        imp.nama,
                        jalur.display()
                    ),
                    "E0116",
                )
                .saran("tulis nama berkas tanpa `.ns`, relatif terhadap berkas yang mengimpor");
                return Err(self.gagal(vec![g]));
            }
            if !self.dikunjungi.insert(kunci_berkas(&jalur)) {
                continue;
            }
            if self.dikunjungi.len() > MODUL_MAKS {
                let g = Diagnostik::galat(
                    berkas,
                    imp.span,
                    format!("terlalu banyak modul diimpor (batas {})", MODUL_MAKS),
                    "E0117",
                );
                return Err(self.gagal(vec![g]));
            }
            let nama_jalur = jalur.to_string_lossy().into_owned();
            let teks_modul = std::fs::read_to_string(&jalur).map_err(|e| Gagal::Baca {
                berkas: nama_jalur.clone(),
                pesan: e.to_string(),
            })?;
            self.muat_sumber(&nama_jalur, &teks_modul)?;
        }
        self.prog.fungsi.extend(u.prog.fungsi);
        self.prog.struk.extend(u.prog.struk);
        self.prog.enumerasi.extend(u.prog.enumerasi);
        self.prog.alias.extend(u.prog.alias);
        Ok(())
    }

    fn selesai(self, berkas: &str, opsi: OpsiMuat) -> Result<Program, Gagal> {
        let mut s = analisis::periksa(&self.prog, berkas, opsi.boleh_takaman, false);
        let semua = std::mem::take(&mut s.diag);
        if diag::ada_galat(&semua) {
            return Err(Gagal::Diagnostik {
                diag: semua,
                sumber: self.sumber,
            });
        }
        Ok(Program {
            berkas: berkas.to_string(),
            ast: self.prog,
            sema: s,
            sumber: self.sumber,
            peringatan: semua,
        })
    }
}
