//! Fungsi bawaan pembaca masukan (`baca_baris`, `baca_berkas`, ..).

use super::*;
use crate::tafsir::masukan::GalatMasukan;

/// Byte nama berkas yang ikut dicetak di pesan galat.
const NAMA_DICETAK: usize = 256;

impl Mesin<'_> {
    pub(super) fn baca_masukan(&mut self, cara: Baca, arg: Option<&E>, baris: u32) -> Hasil<Nilai> {
        let arg = match arg {
            Some(a) => {
                let v = self.eks(a)?;
                self.ke_teks(&v, Sajian::Biasa)?
            }
            None => Teks::dari(Vec::new()),
        };
        let hasil = match cara {
            Baca::Baris => {
                if !self.senyap {
                    self.keluar.tulis(&arg.byte());
                    self.keluar.selesai_satu();
                }
                let t = self.masukan.baca_baris(&mut self.keluar);
                t.map(Nilai::Teks)
            }
            Baca::AdaBaris => self.masukan.ada_baris(&mut self.keluar).map(Nilai::Log),
            Baca::Berkas => self.masukan.baca_berkas(&arg.byte()).map(Nilai::Teks),
            Baca::Bisa => self.masukan.bisa_baca(&arg.byte()).map(Nilai::Log),
        };
        let v = hasil.map_err(|g| match g {
            GalatMasukan::Kode(k) => self.pelanggaran(k, baris),
            GalatMasukan::MemoriHabis => self.mati("memori habis"),
            GalatMasukan::Berkas(sebab) => {
                let nama = arg.byte();
                let mut pesan = b"berkas `".to_vec();
                pesan.extend_from_slice(nama.get(..NAMA_DICETAK).unwrap_or(&nama));
                pesan.extend_from_slice(b"` tidak bisa dibaca (");
                pesan.extend_from_slice(sebab.as_bytes());
                let baris = self.baris_lokal(baris);
                pesan.extend_from_slice(format!(") pada baris {}", baris).as_bytes());
                self.mati(pesan)
            }
        })?;
        if let Nilai::Teks(t) = &v {
            self.pakai_langkah(t.len() as u64 / 64)?;
        }
        Ok(v)
    }
}
