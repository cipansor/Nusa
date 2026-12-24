//! Fungsi bawaan yang menyentuh dunia luar (`baca_baris`, `tulis_berkas`, ..).

use super::*;
use crate::tafsir::sistem::GalatSistem;

/// Byte nama berkas yang ikut dicetak di pesan galat.
const NAMA_DICETAK: usize = 256;

impl Mesin<'_> {
    pub(super) fn sistem(&mut self, apa: Sistem, args: &[E], baris: u32) -> Hasil<Nilai> {
        let mut teks = [Teks::dari(Vec::new()), Teks::dari(Vec::new())];
        for (t, a) in teks.iter_mut().zip(args) {
            let v = self.eks(a)?;
            *t = self.ke_teks(&v, Sajian::Biasa)?;
        }
        let [a, isi] = &teks;
        let jalur = &*a.byte();
        let hasil = match apa {
            Sistem::BacaBaris => {
                if !self.senyap {
                    self.keluar.tulis(jalur);
                    self.keluar.selesai_satu();
                }
                let t = self.luar.baca_baris(&mut self.keluar);
                t.map(Nilai::Teks)
            }
            Sistem::AdaBaris => self.luar.ada_baris(&mut self.keluar).map(Nilai::Log),
            Sistem::BacaBerkas => self.luar.baca_berkas(jalur).map(Nilai::Teks),
            Sistem::BisaBaca => self.luar.bisa_baca(jalur).map(Nilai::Log),
            Sistem::TulisBerkas | Sistem::TambahBerkas => {
                self.pakai_langkah(isi.len() as u64 / 64)?;
                let tambah = apa == Sistem::TambahBerkas;
                self.luar
                    .tulis_berkas(jalur, &isi.byte(), tambah, &mut self.keluar)
                    .map(|()| Nilai::Kosong)
            }
            Sistem::BisaTulis => self.luar.bisa_tulis(jalur).map(Nilai::Log),
            Sistem::Argumen => {
                let semua: Vec<Nilai> = self.luar.argumen().map(Nilai::Teks).collect();
                self.pakai_langkah(semua.len() as u64)?;
                Ok(Nilai::Daftar(wadah(semua)))
            }
        };
        let v = hasil.map_err(|g| match g {
            GalatSistem::Kode(k) => self.pelanggaran(k, baris),
            GalatSistem::MemoriHabis => self.mati("memori habis"),
            GalatSistem::Berkas(sebab) => {
                let kerja = match apa {
                    Sistem::TulisBerkas | Sistem::TambahBerkas => "ditulis",
                    _ => "dibaca",
                };
                let mut pesan = b"berkas `".to_vec();
                pesan.extend_from_slice(jalur.get(..NAMA_DICETAK).unwrap_or(jalur));
                let baris = self.baris_lokal(baris);
                pesan.extend_from_slice(
                    format!("` tidak bisa {} ({}) pada baris {}", kerja, sebab, baris).as_bytes(),
                );
                self.mati(pesan)
            }
        })?;
        if let Nilai::Teks(t) = &v {
            self.pakai_langkah(t.len() as u64 / 64)?;
        }
        Ok(v)
    }
}
