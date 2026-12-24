//! Dunia luar program: papan ketik (stdin), berkas, dan argumen baris
//! perintah.
//!
//! Aturan dan pesan galatnya sama dengan runtime biner (`nusa_baca_baris`,
//! `nusa_tulis_berkas`, ..): keluaran disiram hanya bila memang akan menunggu
//! masukan, dan satu kali baca dibatasi [`BACA_MAKS`] byte.

use super::sajian::Keluaran;
use super::teks::Teks;
use crate::pustaka::posisi_byte;
use std::ffi::{OsStr, OsString};
use std::fs::{File, OpenOptions};
use std::io::{BufRead, ErrorKind, Read, Write};
use std::path::PathBuf;

/// Batas satu kali baca, supaya berkas tanpa ujung (`/dev/zero`) berakhir
/// dengan galat, bukan dengan memori mesin yang habis.
const BACA_MAKS: usize = 1 << 30;
const JALUR_MAKS: usize = 4096;
const UKURAN_PENYANGGA: usize = 64 << 10;

pub(crate) enum GalatSistem {
    /// Kode pelanggaran runtime (8, 9, 10).
    Kode(u32),
    /// Sebab sebuah berkas tidak bisa dibaca atau ditulis.
    Berkas(String),
    MemoriHabis,
}

type Hasil<T> = Result<T, GalatSistem>;

enum Sumber {
    /// Milik program sendiri: dibaca per blok.
    Stdin,
    /// Dipakai bergantian dengan REPL: jangan ambil lebih dari satu baris.
    Bersama,
    /// Untuk pengujian: hanya isi penyangga, tanpa stdin dan tanpa berkas.
    Tetap,
}

/// Hasil yang direkam untuk pemutaran ulang riwayat REPL.
#[derive(Clone)]
enum Terekam {
    Teks(Teks),
    Log(bool),
    /// Sudah ditulis ke berkas.
    Tertulis,
}

pub(crate) struct Luar {
    sumber: Sumber,
    buf: Vec<u8>,
    awal: usize,
    habis: bool,
    /// Hasil semua urusan sesi REPL dengan dunia luar. Riwayat yang diputar
    /// ulang memakai hasil yang dulu: tidak meminta masukan lagi dan tidak
    /// menulis berkas dua kali.
    rekaman: Vec<Terekam>,
    /// Rekaman sebelum indeks ini sudah dipakai.
    putar: usize,
    argumen: Vec<Teks>,
}

impl Luar {
    fn dengan(sumber: Sumber, buf: Vec<u8>) -> Luar {
        Luar {
            sumber,
            buf,
            awal: 0,
            habis: false,
            rekaman: Vec::new(),
            putar: 0,
            argumen: Vec::new(),
        }
    }

    pub fn dengan_argumen(mut self, argumen: &[OsString]) -> Luar {
        self.argumen = argumen.iter().map(|a| Teks::dari(ke_byte(a))).collect();
        self
    }

    pub fn argumen(&self) -> impl Iterator<Item = Teks> + '_ {
        self.argumen.iter().cloned()
    }

    pub fn stdin() -> Luar {
        Luar::dengan(Sumber::Stdin, Vec::new())
    }

    pub fn sesi() -> Luar {
        Luar::dengan(Sumber::Bersama, Vec::new())
    }

    pub fn tetap(isi: &[u8]) -> Luar {
        Luar::dengan(Sumber::Tetap, isi.to_vec())
    }

    // ---- rekaman sesi ----------------------------------------------------

    /// Mulai satu masukan REPL; hasilnya penanda untuk [`Self::batalkan`].
    pub fn mulai(&mut self, putar_ulang: bool) -> usize {
        self.putar = if putar_ulang { 0 } else { self.rekaman.len() };
        self.rekaman.len()
    }

    /// Luar REPL itu gagal, jadi tidak masuk riwayat.
    pub fn batalkan(&mut self, penanda: usize) {
        self.rekaman.truncate(penanda);
    }

    pub fn lupakan_rekaman(&mut self) {
        self.rekaman.clear();
    }

    fn rekam(&mut self, baca: impl FnOnce(&mut Luar) -> Hasil<Terekam>) -> Hasil<Terekam> {
        if let Some(t) = self.rekaman.get(self.putar) {
            self.putar += 1;
            return Ok(t.clone());
        }
        let t = baca(self)?;
        if matches!(self.sumber, Sumber::Bersama) {
            self.rekaman.push(t.clone());
            self.putar = self.rekaman.len();
        }
        Ok(t)
    }

    fn teks(t: Terekam) -> Teks {
        match t {
            Terekam::Teks(t) => t,
            Terekam::Log(_) | Terekam::Tertulis => Teks::dari(Vec::new()),
        }
    }

    // ---- papan ketik -----------------------------------------------------

    /// Masih ada byte di penyangga; diisi ulang bila kosong.
    fn isi_ulang(&mut self, keluar: &mut Keluaran) -> Hasil<bool> {
        if self.awal < self.buf.len() {
            return Ok(true);
        }
        if self.habis {
            return Ok(false);
        }
        keluar.siram();
        self.awal = 0;
        let hasil = match self.sumber {
            Sumber::Tetap => {
                self.buf.clear();
                Ok(0)
            }
            Sumber::Bersama => {
                self.buf.clear();
                std::io::stdin()
                    .lock()
                    .take(BACA_MAKS as u64 + 1)
                    .read_until(b'\n', &mut self.buf)
            }
            Sumber::Stdin => {
                self.buf.resize(UKURAN_PENYANGGA, 0);
                loop {
                    match std::io::stdin().lock().read(&mut self.buf) {
                        Err(e) if e.kind() == ErrorKind::Interrupted => {}
                        hasil => break hasil,
                    }
                }
            }
        };
        let n = hasil.as_ref().copied().unwrap_or(0);
        self.buf.truncate(n);
        self.habis = n == 0;
        hasil.map(|n| n > 0).map_err(|_| GalatSistem::Kode(9))
    }

    pub fn ada_baris(&mut self, keluar: &mut Keluaran) -> Hasil<bool> {
        let t = self.rekam(|m| m.isi_ulang(keluar).map(Terekam::Log))?;
        Ok(matches!(t, Terekam::Log(true)))
    }

    /// Baris berikutnya tanpa `\n` atau `\r\n` penutupnya.
    pub fn baca_baris(&mut self, keluar: &mut Keluaran) -> Hasil<Teks> {
        self.rekam(|m| m.baris_baru(keluar).map(|b| Terekam::Teks(Teks::dari(b))))
            .map(Self::teks)
    }

    fn baris_baru(&mut self, keluar: &mut Keluaran) -> Hasil<Vec<u8>> {
        if !self.isi_ulang(keluar)? {
            return Err(GalatSistem::Kode(8));
        }
        let mut hasil = Vec::new();
        loop {
            let sisa = self.buf.get(self.awal..).unwrap_or(&[]);
            let ujung = posisi_byte(sisa, b'\n');
            let bagian = sisa.get(..ujung.unwrap_or(sisa.len())).unwrap_or(sisa);
            if bagian.len() > BACA_MAKS - hasil.len() {
                return Err(GalatSistem::Kode(10));
            }
            // Tumbuh dua kali lipat, kecuali barisnya sudah utuh.
            let siap = match ujung {
                Some(_) => hasil.try_reserve_exact(bagian.len()),
                None => hasil.try_reserve(bagian.len()),
            };
            siap.map_err(|_| GalatSistem::MemoriHabis)?;
            hasil.extend_from_slice(bagian);
            self.awal += bagian.len();
            if ujung.is_some() {
                self.awal += 1;
                if hasil.last() == Some(&b'\r') {
                    hasil.pop();
                }
                return Ok(hasil);
            }
            if !self.isi_ulang(keluar)? {
                return Ok(hasil);
            }
        }
    }

    // ---- berkas ----------------------------------------------------------

    pub fn bisa_baca(&mut self, jalur: &[u8]) -> Hasil<bool> {
        let t = self.rekam(|m| {
            let ada = !matches!(m.sumber, Sumber::Tetap)
                && ke_jalur(jalur).is_ok_and(|p| {
                    std::fs::metadata(&p).is_ok_and(|m| m.is_file()) && File::open(&p).is_ok()
                });
            Ok(Terekam::Log(ada))
        })?;
        Ok(matches!(t, Terekam::Log(true)))
    }

    pub fn bisa_tulis(&mut self, jalur: &[u8]) -> Hasil<bool> {
        let t = self.rekam(|m| {
            let bisa = !matches!(m.sumber, Sumber::Tetap) && boleh_ditulis(jalur);
            Ok(Terekam::Log(bisa))
        })?;
        Ok(matches!(t, Terekam::Log(true)))
    }

    /// Ganti isi berkas, atau sambung di ujungnya bila `tambah`.
    pub fn tulis_berkas(
        &mut self,
        jalur: &[u8],
        isi: &[u8],
        tambah: bool,
        keluar: &mut Keluaran,
    ) -> Hasil<()> {
        self.rekam(|m| match m.sumber {
            Sumber::Tetap => Err(GalatSistem::Berkas("akses ditolak".into())),
            _ => isi_ke_berkas(jalur, isi, tambah, keluar).map(|()| Terekam::Tertulis),
        })
        .map(|_| ())
    }

    pub fn baca_berkas(&mut self, jalur: &[u8]) -> Hasil<Teks> {
        self.rekam(|m| match m.sumber {
            Sumber::Tetap => Err(GalatSistem::Berkas("akses ditolak".into())),
            _ => isi_berkas(jalur).map(|b| Terekam::Teks(Teks::dari(b))),
        })
        .map(Self::teks)
    }
}

#[cfg(unix)]
fn ke_byte(a: &OsStr) -> Vec<u8> {
    use std::os::unix::ffi::OsStrExt;
    a.as_bytes().to_vec()
}

#[cfg(not(unix))]
fn ke_byte(a: &OsStr) -> Vec<u8> {
    a.to_string_lossy().into_owned().into_bytes()
}

const TIDAK_DITEMUKAN: &str = "tidak ditemukan";
const NAMA_PANJANG: &str = "nama terlalu panjang";

fn ke_jalur(p: &[u8]) -> Result<PathBuf, &'static str> {
    if p.len() > JALUR_MAKS {
        return Err(NAMA_PANJANG);
    }
    if p.is_empty() || p.contains(&0) {
        return Err(TIDAK_DITEMUKAN);
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        Ok(PathBuf::from(OsStr::from_bytes(p)))
    }
    #[cfg(not(unix))]
    {
        let p = std::str::from_utf8(p).map_err(|_| TIDAK_DITEMUKAN)?;
        Ok(PathBuf::from(p))
    }
}

/// Sebab yang sama dengan `nusa_gagal_berkas` di runtime C.
fn sebab(e: &std::io::Error) -> GalatSistem {
    // ENAMETOOLONG, EDQUOT; ENOSPC selalu 28
    const NAMA_TERLALU_PANJANG: i32 = if cfg!(target_os = "linux") { 36 } else { 63 };
    const KUOTA: i32 = if cfg!(target_os = "linux") { 122 } else { 69 };
    let pesan = match e.raw_os_error() {
        _ if e.kind() == ErrorKind::OutOfMemory => return GalatSistem::MemoriHabis,
        // ENOENT, ENOTDIR
        Some(2 | 20) => TIDAK_DITEMUKAN.into(),
        // EPERM, EACCES
        Some(1 | 13) => "akses ditolak".into(),
        // EISDIR
        Some(21) => "itu direktori".into(),
        Some(NAMA_TERLALU_PANJANG) => NAMA_PANJANG.into(),
        Some(28 | KUOTA) => "ruang penyimpanan habis".into(),
        // EROFS
        Some(30) => "penyimpanannya hanya bisa dibaca".into(),
        Some(n) => format!("galat sistem {}", n),
        None => e.to_string(),
    };
    GalatSistem::Berkas(pesan)
}

fn isi_berkas(jalur: &[u8]) -> Hasil<Vec<u8>> {
    let kebesaran = || GalatSistem::Berkas("lebih dari 1 GiB".into());
    let p = ke_jalur(jalur).map_err(|s| GalatSistem::Berkas(s.into()))?;
    let f = File::open(p).map_err(|e| sebab(&e))?;
    // Satu byte lebih, supaya ujungnya ketahuan tanpa memperbesar.
    let kira = match f.metadata() {
        Ok(m) if m.is_file() && m.len() > BACA_MAKS as u64 => return Err(kebesaran()),
        Ok(m) if m.is_file() => m.len() as usize + 1,
        _ => 0,
    };
    let mut isi = Vec::new();
    isi.try_reserve_exact(kira)
        .map_err(|_| GalatSistem::MemoriHabis)?;
    f.take(BACA_MAKS as u64 + 1)
        .read_to_end(&mut isi)
        .map_err(|e| sebab(&e))?;
    if isi.len() > BACA_MAKS {
        return Err(kebesaran());
    }
    Ok(isi)
}

/// Direktori tujuannya tidak ada, atau namanya tidak mungkin menjadi berkas.
fn sebab_tulis(e: &std::io::Error) -> GalatSistem {
    match e.raw_os_error() {
        Some(2 | 20) => GalatSistem::Berkas("direktorinya tidak ditemukan".into()),
        _ => sebab(e),
    }
}

fn isi_ke_berkas(jalur: &[u8], isi: &[u8], tambah: bool, keluar: &mut Keluaran) -> Hasil<()> {
    let p = ke_jalur(jalur).map_err(|s| {
        let s = if s == NAMA_PANJANG {
            s
        } else {
            "nama tidak sah"
        };
        GalatSistem::Berkas(s.into())
    })?;
    let mut cara = OpenOptions::new();
    if tambah {
        cara.append(true);
    } else {
        cara.write(true).truncate(true);
    }
    let mut f = cara.create(true).open(p).map_err(|e| sebab_tulis(&e))?;
    // `/dev/stderr` atau terminal: yang dicetak lebih dulu tampil lebih dulu.
    if !f.metadata().is_ok_and(|m| m.is_file()) {
        keluar.siram();
    }
    f.write_all(isi).map_err(|e| sebab_tulis(&e))
}

/// Tanpa mengubah apa pun: berkas yang ada dibuka tanpa dikosongkan, dan
/// direktori diuji dengan berkas percobaan yang langsung dihapus (izin saja
/// tidak cukup: penyimpanannya bisa hanya-baca).
fn boleh_ditulis(jalur: &[u8]) -> bool {
    let Ok(p) = ke_jalur(jalur) else {
        return false;
    };
    match std::fs::metadata(&p) {
        Ok(m) => return m.is_file() && OpenOptions::new().write(true).open(&p).is_ok(),
        Err(e) if e.kind() != ErrorKind::NotFound => return false,
        Err(_) => {}
    }
    let nama = jalur.iter().rev().take_while(|c| **c != b'/').count();
    if nama == 0 {
        return false;
    }
    let direktori = jalur.get(..jalur.len() - nama).unwrap_or(&[]);
    for ke in 0..16 {
        let mut coba = direktori.to_vec();
        coba.extend_from_slice(format!(".nusa-{}-{}", std::process::id(), ke).as_bytes());
        let Ok(p) = ke_jalur(&coba) else {
            return false;
        };
        match OpenOptions::new().write(true).create_new(true).open(&p) {
            Ok(_) => return std::fs::remove_file(&p).is_ok(),
            Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
            Err(_) => return false,
        }
    }
    false
}
