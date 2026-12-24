//! Masukan program: papan ketik (stdin) dan berkas.
//!
//! Aturan dan pesan galatnya sama dengan runtime biner (`nusa_baca_baris`,
//! `nusa_baca_berkas`): keluaran disiram hanya bila memang akan menunggu
//! masukan, dan satu kali baca dibatasi [`BACA_MAKS`] byte.

use super::sajian::Keluaran;
use super::teks::Teks;
use crate::pustaka::posisi_byte;
use std::io::{BufRead, ErrorKind, Read};
use std::path::PathBuf;

/// Batas satu kali baca, supaya berkas tanpa ujung (`/dev/zero`) berakhir
/// dengan galat, bukan dengan memori mesin yang habis.
const BACA_MAKS: usize = 1 << 30;
const JALUR_MAKS: usize = 4096;
const UKURAN_PENYANGGA: usize = 64 << 10;

pub(crate) enum GalatMasukan {
    /// Kode pelanggaran runtime (8, 9, 10).
    Kode(u32),
    /// Sebab sebuah berkas tidak bisa dibaca.
    Berkas(String),
    MemoriHabis,
}

type Hasil<T> = Result<T, GalatMasukan>;

enum Sumber {
    /// Milik program sendiri: dibaca per blok.
    Stdin,
    /// Dipakai bergantian dengan REPL: jangan ambil lebih dari satu baris.
    Bersama,
    /// Untuk pengujian: hanya isi penyangga, tanpa stdin dan tanpa berkas.
    Tetap,
}

/// Hasil baca yang direkam untuk pemutaran ulang riwayat REPL.
#[derive(Clone)]
enum Terbaca {
    Teks(Teks),
    Log(bool),
}

pub(crate) struct Masukan {
    sumber: Sumber,
    buf: Vec<u8>,
    awal: usize,
    habis: bool,
    /// Semua hasil baca sesi REPL. Riwayat yang diputar ulang memakai hasil
    /// yang dulu, bukan meminta masukan lagi.
    rekaman: Vec<Terbaca>,
    /// Rekaman sebelum indeks ini sudah dipakai.
    putar: usize,
}

impl Masukan {
    fn dengan(sumber: Sumber, buf: Vec<u8>) -> Masukan {
        Masukan {
            sumber,
            buf,
            awal: 0,
            habis: false,
            rekaman: Vec::new(),
            putar: 0,
        }
    }

    pub fn stdin() -> Masukan {
        Masukan::dengan(Sumber::Stdin, Vec::new())
    }

    pub fn sesi() -> Masukan {
        Masukan::dengan(Sumber::Bersama, Vec::new())
    }

    pub fn tetap(isi: &[u8]) -> Masukan {
        Masukan::dengan(Sumber::Tetap, isi.to_vec())
    }

    // ---- rekaman sesi ----------------------------------------------------

    /// Mulai satu masukan REPL; hasilnya penanda untuk [`Self::batalkan`].
    pub fn mulai(&mut self, putar_ulang: bool) -> usize {
        self.putar = if putar_ulang { 0 } else { self.rekaman.len() };
        self.rekaman.len()
    }

    /// Masukan REPL itu gagal, jadi tidak masuk riwayat.
    pub fn batalkan(&mut self, penanda: usize) {
        self.rekaman.truncate(penanda);
    }

    pub fn lupakan_rekaman(&mut self) {
        self.rekaman.clear();
    }

    fn rekam(&mut self, baca: impl FnOnce(&mut Masukan) -> Hasil<Terbaca>) -> Hasil<Terbaca> {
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

    fn teks(t: Terbaca) -> Teks {
        match t {
            Terbaca::Teks(t) => t,
            Terbaca::Log(_) => Teks::dari(Vec::new()),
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
        hasil.map(|n| n > 0).map_err(|_| GalatMasukan::Kode(9))
    }

    pub fn ada_baris(&mut self, keluar: &mut Keluaran) -> Hasil<bool> {
        let t = self.rekam(|m| m.isi_ulang(keluar).map(Terbaca::Log))?;
        Ok(matches!(t, Terbaca::Log(true)))
    }

    /// Baris berikutnya tanpa `\n` atau `\r\n` penutupnya.
    pub fn baca_baris(&mut self, keluar: &mut Keluaran) -> Hasil<Teks> {
        self.rekam(|m| m.baris_baru(keluar).map(|b| Terbaca::Teks(Teks::dari(b))))
            .map(Self::teks)
    }

    fn baris_baru(&mut self, keluar: &mut Keluaran) -> Hasil<Vec<u8>> {
        if !self.isi_ulang(keluar)? {
            return Err(GalatMasukan::Kode(8));
        }
        let mut hasil = Vec::new();
        loop {
            let sisa = self.buf.get(self.awal..).unwrap_or(&[]);
            let ujung = posisi_byte(sisa, b'\n');
            let bagian = sisa.get(..ujung.unwrap_or(sisa.len())).unwrap_or(sisa);
            if bagian.len() > BACA_MAKS - hasil.len() {
                return Err(GalatMasukan::Kode(10));
            }
            // Tumbuh dua kali lipat, kecuali barisnya sudah utuh.
            let siap = match ujung {
                Some(_) => hasil.try_reserve_exact(bagian.len()),
                None => hasil.try_reserve(bagian.len()),
            };
            siap.map_err(|_| GalatMasukan::MemoriHabis)?;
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
                    std::fs::metadata(&p).is_ok_and(|m| m.is_file())
                        && std::fs::File::open(&p).is_ok()
                });
            Ok(Terbaca::Log(ada))
        })?;
        Ok(matches!(t, Terbaca::Log(true)))
    }

    pub fn baca_berkas(&mut self, jalur: &[u8]) -> Hasil<Teks> {
        self.rekam(|m| match m.sumber {
            Sumber::Tetap => Err(GalatMasukan::Berkas("akses ditolak".into())),
            _ => isi_berkas(jalur).map(|b| Terbaca::Teks(Teks::dari(b))),
        })
        .map(Self::teks)
    }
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
        Ok(PathBuf::from(std::ffi::OsStr::from_bytes(p)))
    }
    #[cfg(not(unix))]
    {
        let p = std::str::from_utf8(p).map_err(|_| TIDAK_DITEMUKAN)?;
        Ok(PathBuf::from(p))
    }
}

/// Sebab yang sama dengan `nusa_gagal_berkas` di runtime C.
fn sebab(e: &std::io::Error) -> GalatMasukan {
    const NAMA_TERLALU_PANJANG: i32 = if cfg!(target_os = "linux") { 36 } else { 63 };
    let pesan = match e.raw_os_error() {
        _ if e.kind() == ErrorKind::OutOfMemory => return GalatMasukan::MemoriHabis,
        // ENOENT, ENOTDIR
        Some(2 | 20) => TIDAK_DITEMUKAN.into(),
        // EPERM, EACCES
        Some(1 | 13) => "akses ditolak".into(),
        // EISDIR
        Some(21) => "itu direktori".into(),
        Some(NAMA_TERLALU_PANJANG) => NAMA_PANJANG.into(),
        Some(n) => format!("galat sistem {}", n),
        None => e.to_string(),
    };
    GalatMasukan::Berkas(pesan)
}

fn isi_berkas(jalur: &[u8]) -> Hasil<Vec<u8>> {
    let kebesaran = || GalatMasukan::Berkas("lebih dari 1 GiB".into());
    let p = ke_jalur(jalur).map_err(|s| GalatMasukan::Berkas(s.into()))?;
    let f = std::fs::File::open(p).map_err(|e| sebab(&e))?;
    // Satu byte lebih, supaya ujungnya ketahuan tanpa memperbesar.
    let kira = match f.metadata() {
        Ok(m) if m.is_file() && m.len() > BACA_MAKS as u64 => return Err(kebesaran()),
        Ok(m) if m.is_file() => m.len() as usize + 1,
        _ => 0,
    };
    let mut isi = Vec::new();
    isi.try_reserve_exact(kira)
        .map_err(|_| GalatMasukan::MemoriHabis)?;
    f.take(BACA_MAKS as u64 + 1)
        .read_to_end(&mut isi)
        .map_err(|e| sebab(&e))?;
    if isi.len() > BACA_MAKS {
        return Err(kebesaran());
    }
    Ok(isi)
}
