//! Fungsi bawaan yang menyentuh dunia luar: papan ketik, berkas, dan argumen
//! baris perintah.
//!
//! Tabel ini dipakai semua tahap, jadi pemeriksa, penafsir, dan biner selalu
//! sepakat soal nama, argumen, dan tipe hasilnya. Isinya ditulis dua kali: di
//! `tafsir/masukan.rs` untuk penafsir dan di `runtime/nusa_rt.c` untuk biner.

use crate::sintaks::ast::Ty;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sistem {
    /// Baris berikutnya dari stdin; berhenti bila sudah habis.
    BacaBaris,
    /// Masih ada baris di stdin.
    AdaBaris,
    /// Seluruh isi sebuah berkas.
    BacaBerkas,
    /// `jalur` berkas biasa yang boleh dibuka.
    BisaBaca,
    /// Buat berkas, atau ganti seluruh isinya.
    TulisBerkas,
    /// Buat berkas, atau tulis sesudah isi yang sudah ada.
    TambahBerkas,
    /// `jalur` berkas biasa yang boleh ditulis, atau boleh dibuat.
    BisaTulis,
    /// Argumen baris perintah, tanpa nama programnya.
    Argumen,
}

impl Sistem {
    pub const SEMUA: [Sistem; 8] = [
        Sistem::BacaBaris,
        Sistem::AdaBaris,
        Sistem::BacaBerkas,
        Sistem::BisaBaca,
        Sistem::TulisBerkas,
        Sistem::TambahBerkas,
        Sistem::BisaTulis,
        Sistem::Argumen,
    ];

    pub fn nama(self) -> &'static str {
        match self {
            Sistem::BacaBaris => "baca_baris",
            Sistem::AdaBaris => "ada_baris",
            Sistem::BacaBerkas => "baca_berkas",
            Sistem::BisaBaca => "bisa_baca",
            Sistem::TulisBerkas => "tulis_berkas",
            Sistem::TambahBerkas => "tambah_berkas",
            Sistem::BisaTulis => "bisa_tulis",
            Sistem::Argumen => "argumen",
        }
    }

    pub fn dari_nama(nama: &str) -> Option<Sistem> {
        Self::SEMUA.into_iter().find(|s| s.nama() == nama)
    }

    /// Banyaknya argumen, paling sedikit dan paling banyak. Semuanya `teks`
    /// (atau `huruf`).
    pub fn banyak_argumen(self) -> (usize, usize) {
        match self {
            Sistem::BacaBaris => (0, 1),
            Sistem::AdaBaris | Sistem::Argumen => (0, 0),
            Sistem::BacaBerkas | Sistem::BisaBaca | Sistem::BisaTulis => (1, 1),
            Sistem::TulisBerkas | Sistem::TambahBerkas => (2, 2),
        }
    }

    pub fn hasil(self) -> Ty {
        match self {
            Sistem::BacaBaris | Sistem::BacaBerkas => Ty::Teks,
            Sistem::AdaBaris | Sistem::BisaBaca | Sistem::BisaTulis => Ty::Log,
            Sistem::TulisBerkas | Sistem::TambahBerkas => Ty::Kosong,
            Sistem::Argumen => Ty::Daftar(Box::new(Ty::Teks)),
        }
    }

    /// Contoh pemakaian untuk pesan galat.
    pub fn contoh(self) -> &'static str {
        match self {
            Sistem::BacaBaris => "baca_baris(\"Nama: \")",
            Sistem::AdaBaris => "ada_baris()",
            Sistem::BacaBerkas => "baca_berkas(\"data.txt\")",
            Sistem::BisaBaca => "bisa_baca(\"data.txt\")",
            Sistem::TulisBerkas => "tulis_berkas(\"hasil.txt\", isi)",
            Sistem::TambahBerkas => "tambah_berkas(\"catatan.txt\", isi)",
            Sistem::BisaTulis => "bisa_tulis(\"hasil.txt\")",
            Sistem::Argumen => "argumen()",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn semua_terdaftar_sebagai_bawaan() {
        for l in Sistem::SEMUA {
            assert!(crate::analisis::BAWAAN.contains(&l.nama()), "{}", l.nama());
            assert_eq!(Sistem::dari_nama(l.nama()), Some(l));
            assert!(l.contoh().starts_with(&format!("{}(", l.nama())));
        }
    }
}
