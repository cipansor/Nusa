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
use crate::ruang::{self, Modul};
use crate::sintaks::{ast, lex, urai};
use std::collections::HashMap;
use std::path::{Path, PathBuf};

/// Batas modul yang dimuat lewat `impor`, agar rantai impor jahat tidak
/// menghabiskan memori atau tumpukan. Nomor berkas harus muat di atas
/// [`ast::BIT_BARIS`].
const MODUL_MAKS: usize = 511;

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
    /// Terima berkas tanpa `utama`, yaitu modul yang diperiksa sendirian.
    /// Program seperti ini tidak dapat dijalankan atau dibangun.
    pub boleh_modul: bool,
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
    let teks = baca(berkas)?;
    m.indeks.insert(kunci_berkas(Path::new(berkas)), 0);
    m.muat_sumber(berkas, &teks)?;
    m.selesai(berkas, opsi)
}

/// Teks modul yang pernah dibaca satu sesi REPL. Program sintetisnya disusun
/// ulang di setiap masukan, dan modul yang berubah di tengah sesi tidak boleh
/// membuat riwayatnya tiba-tiba salah.
#[derive(Default)]
pub struct Simpanan(HashMap<PathBuf, String>);

/// Muat program sintetis REPL: titik koma boleh memisahkan entri, dan `utama`
/// boleh memuat ekspresi berdiri sendiri.
pub fn muat_repl(nama: &str, teks: &str, simpanan: &mut Simpanan) -> Result<Program, Gagal> {
    let mut m = Pemuat {
        simpanan: Some(simpanan),
        ..Pemuat::default()
    };
    m.muat_sumber(nama, teks)?;
    m.selesai(nama, OpsiMuat::default())
}

/// Muat program dari teks di memori. `impor` dicari relatif terhadap
/// direktori kerja.
pub fn muat_teks(nama: &str, teks: &str, opsi: OpsiMuat) -> Result<Program, Gagal> {
    let mut m = Pemuat::default();
    m.muat_sumber(nama, teks)?;
    m.selesai(nama, opsi)
}

fn baca(berkas: &str) -> Result<String, Gagal> {
    std::fs::read_to_string(berkas).map_err(|e| Gagal::Baca {
        berkas: berkas.to_string(),
        pesan: e.to_string(),
    })
}

#[derive(Default)]
struct Pemuat<'a> {
    /// Hanya untuk REPL.
    simpanan: Option<&'a mut Simpanan>,
    /// Berkas utama di indeks 0.
    modul: Vec<Modul>,
    /// Urutan selesai dimuat: modul yang diimpor lebih dulu.
    urut: Vec<usize>,
    /// Berkas yang sudah dimuat, sehingga impor melingkar berhenti.
    indeks: HashMap<PathBuf, usize>,
    sumber: PetaSumber,
    id_berikut: u32,
}

fn kunci_berkas(p: &Path) -> PathBuf {
    std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf())
}

impl Pemuat<'_> {
    fn gagal(&self, diag: Vec<Diagnostik>) -> Gagal {
        Gagal::Diagnostik {
            diag,
            sumber: self.sumber.clone(),
        }
    }

    fn muat_sumber(&mut self, berkas: &str, teks: &str) -> Result<(), Gagal> {
        let nomor = self.modul.len();
        self.sumber.tambah(berkas, teks);
        let h = lex::lentik(teks, berkas);
        let mut d = h.diag;
        let urai = match nomor {
            0 if self.simpanan.is_some() => urai::urai_mulai_repl,
            _ => urai::urai_mulai,
        };
        let u = urai(&h.token, berkas, self.id_berikut.max(1));
        self.id_berikut = u.id_berikut;
        d.extend(u.diag);
        if diag::ada_galat(&d) {
            return Err(self.gagal(d));
        }
        self.modul.push(Modul {
            berkas: berkas.to_string(),
            ..Modul::default()
        });
        let induk = Path::new(berkas).parent().unwrap_or(Path::new(""));
        let mut tujuan = Vec::with_capacity(u.prog.impor.len());
        for imp in &u.prog.impor {
            tujuan.push(self.muat_impor(berkas, induk, imp)?);
        }
        self.modul[nomor].prog = u.prog;
        self.modul[nomor].tujuan = tujuan;
        self.urut.push(nomor);
        Ok(())
    }

    /// Indeks modul yang dituju `imp`; dimuat bila belum.
    fn muat_impor(&mut self, berkas: &str, induk: &Path, imp: &ast::Impor) -> Result<usize, Gagal> {
        let mut jalur = induk.join(&imp.nama);
        if jalur.extension().is_none() {
            jalur.set_extension("ns");
        }
        if !jalur.is_file() {
            let pesan = format!(
                "modul `{}` tidak ditemukan (dicari di `{}`)",
                imp.nama,
                jalur.display()
            );
            let g = Diagnostik::galat(berkas, imp.span, pesan, "E0116")
                .saran("tulis nama berkas tanpa `.ns`, relatif terhadap berkas yang mengimpor");
            return Err(self.gagal(vec![g]));
        }
        let kunci = kunci_berkas(&jalur);
        if let Some(&t) = self.indeks.get(&kunci) {
            return Ok(t);
        }
        let nomor = self.modul.len();
        if nomor > MODUL_MAKS {
            let pesan = format!("terlalu banyak modul diimpor (batas {})", MODUL_MAKS);
            let g = Diagnostik::galat(berkas, imp.span, pesan, "E0117");
            return Err(self.gagal(vec![g]));
        }
        let nama = jalur.to_string_lossy();
        let teks = match self.simpanan.as_ref().and_then(|s| s.0.get(&kunci)) {
            Some(teks) => teks.clone(),
            None => {
                let teks = baca(&nama)?;
                if let Some(s) = &mut self.simpanan {
                    s.0.insert(kunci.clone(), teks.clone());
                }
                teks
            }
        };
        self.indeks.insert(kunci, nomor);
        self.muat_sumber(&nama, &teks)?;
        Ok(nomor)
    }

    fn selesai(self, berkas: &str, opsi: OpsiMuat) -> Result<Program, Gagal> {
        let (sumber, repl) = (self.sumber, self.simpanan.is_some());
        let satuan = ruang::satukan(self.modul, &self.urut);
        if diag::ada_galat(&satuan.diag) {
            let diag = satuan.diag;
            return Err(Gagal::Diagnostik { diag, sumber });
        }
        let mut prog = satuan.prog;
        let mut s = analisis::periksa(&mut prog, &satuan.ruang, berkas, opsi.boleh_takaman, repl);
        let mut semua = satuan.diag;
        semua.append(&mut s.diag);
        if opsi.boleh_modul {
            semua.retain(|d| d.kode != "E0212");
        }
        if diag::ada_galat(&semua) {
            return Err(Gagal::Diagnostik {
                diag: semua,
                sumber,
            });
        }
        Ok(Program {
            berkas: berkas.to_string(),
            ast: prog,
            sema: s,
            sumber,
            peringatan: semua,
        })
    }
}
