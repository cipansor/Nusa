//! Keluaran program dan penyajian nilai.
//!
//! Keluaran ditampung di penyangga sendiri (bukan `print!` per argumen):
//! ditulis per baris bila stdout adalah terminal, dan per blok 32 KiB bila
//! diarahkan ke berkas/pipa. Kegagalan tulis (mis. pipa ditutup oleh
//! `head`) tidak membuat penafsir panik; keluaran berikutnya diabaikan.

use super::kode::Sajian;
use super::nilai::{fmt_pecah, Nilai};
use std::io::{IsTerminal, Write};

const BATAS_PENYANGGA: usize = 32 * 1024;
const BATAS_TAMPUNG: usize = 1 << 20;

pub(crate) struct Keluaran {
    buf: Vec<u8>,
    terminal: bool,
    /// Tujuan tidak dapat ditulis lagi (atau sengaja dibuang): keluaran
    /// berikutnya diabaikan.
    rusak: bool,
    /// Simpan keluaran di memori alih-alih menulis ke stdout.
    tampung: Option<Vec<u8>>,
}

impl Keluaran {
    pub fn baru() -> Keluaran {
        Keluaran {
            buf: Vec::with_capacity(4096),
            terminal: std::io::stdout().is_terminal(),
            rusak: false,
            tampung: None,
        }
    }

    /// Keluaran ditampung di memori (paling banyak 1 MiB) dan tidak
    /// pernah menyentuh stdout. Untuk pengujian.
    pub fn tertampung() -> Keluaran {
        Keluaran {
            buf: Vec::with_capacity(4096),
            terminal: false,
            rusak: false,
            tampung: Some(Vec::new()),
        }
    }

    pub fn ambil_tampungan(&mut self) -> Vec<u8> {
        self.siram();
        self.tampung.take().unwrap_or_default()
    }

    #[inline]
    pub fn tulis(&mut self, b: &[u8]) {
        self.buf.extend_from_slice(b);
    }

    /// Dipanggil setelah satu `cetak`/`tulis` selesai.
    #[inline]
    pub fn selesai_satu(&mut self) {
        let perlu = if self.terminal {
            self.buf.contains(&b'\n')
        } else {
            self.buf.len() >= BATAS_PENYANGGA
        };
        if perlu {
            self.siram();
        }
    }

    pub fn siram(&mut self) {
        if self.buf.is_empty() {
            return;
        }
        if let Some(t) = &mut self.tampung {
            let sisa = BATAS_TAMPUNG.saturating_sub(t.len());
            t.extend_from_slice(&self.buf[..self.buf.len().min(sisa)]);
        } else if !self.rusak {
            let mut out = std::io::stdout().lock();
            if out.write_all(&self.buf).and_then(|_| out.flush()).is_err() {
                self.rusak = true;
            }
        }
        self.buf.clear();
    }

    /// Penyangga untuk ditulisi langsung.
    pub fn buf(&mut self) -> &mut Vec<u8> {
        &mut self.buf
    }
}

impl Drop for Keluaran {
    fn drop(&mut self) {
        self.siram();
    }
}

/// Tulis satu nilai (sudah mengikuti rujukan) seperti runtime C. Dipakai
/// `cetak` dan `sebagai teks`, jadi keduanya selalu sama.
pub(crate) fn tulis_nilai(k: &mut Vec<u8>, v: &Nilai, s: Sajian, nama_varian: Option<&str>) {
    match v {
        Nilai::Teks(t) => k.extend_from_slice(&t.byte()),
        Nilai::Log(b) => k.extend_from_slice(if *b { b"benar" } else { b"salah" }),
        Nilai::Pecah(f) => k.extend_from_slice(fmt_pecah(*f).as_bytes()),
        Nilai::Bulat(n) => match s {
            Sajian::Nat => {
                let _ = write!(k, "{}", *n as u64);
            }
            // Satu byte mentah, sama dengan `putchar` di runtime C.
            Sajian::Huruf => k.push((*n as u64) as u8),
            Sajian::Biasa => {
                let _ = write!(k, "{}", n);
            }
        },
        Nilai::Varian { .. } => {
            if let Some(n) = nama_varian {
                k.extend_from_slice(n.as_bytes());
            }
        }
        _ => {}
    }
}
