//! Variabel di satu jalur, menurut nama yang terlihat di sana.
//!
//! Setiap deklarasi punya kuncinya sendiri. Variabel yang sedang dibayangi
//! tetap tersimpan, jadi parameter tetap diketahui di `jamin` dan tetap dapat
//! ditulis lewat pinjamannya. Pinjaman `tetap r = &ubah x.y` tidak menyimpan
//! nilai: `r` hanya nama lain untuk tempat asalnya, jadi yang ditulis lewat `r`
//! langsung ada di `x`, juga bila fungsinya selesai selagi `r` masih hidup.

use super::*;

/// Arti nama yang bukan variabel berkunci sama.
#[derive(Clone)]
enum Arti {
    Kunci(String),
    Pinjaman(Rc<Jejak>),
}

#[derive(Clone, Default)]
pub(super) struct Env {
    nilai: Peta<Nl>,
    arti: Peta<Arti>,
    /// Banyaknya kunci tambahan yang dipakai di sini.
    nomor: u32,
}

/// Arti nama-nama sebelum sebuah lingkup dimulai.
pub(super) struct Luar {
    arti: Peta<Arti>,
    nomor: u32,
}

impl Env {
    /// Kunci variabel `nama`; `None` bila `nama` sebuah pinjaman.
    pub(super) fn kunci<'n>(&'n self, nama: &'n str) -> Option<&'n str> {
        match self.arti.get(nama) {
            None => Some(nama),
            Some(Arti::Kunci(k)) => Some(k),
            Some(Arti::Pinjaman(_)) => None,
        }
    }

    /// Tempat asal `nama` bila ia sebuah pinjaman.
    pub(super) fn pinjaman(&self, nama: &str) -> Option<&Rc<Jejak>> {
        match self.arti.get(nama)? {
            Arti::Pinjaman(t) => Some(t),
            Arti::Kunci(_) => None,
        }
    }

    /// Nilai variabel `nama`.
    pub(super) fn get(&self, nama: &str) -> Option<&Nl> {
        self.isi(self.kunci(nama)?)
    }

    /// Ganti nilai variabel `nama`.
    pub(super) fn ubah(&mut self, nama: &str, n: Nl) {
        if let Some(k) = self.kunci(nama).map(String::from) {
            self.setel(k, n);
        }
    }

    pub(super) fn isi(&self, kunci: &str) -> Option<&Nl> {
        self.nilai.get(kunci)
    }

    pub(super) fn setel(&mut self, kunci: String, n: Nl) {
        self.nilai.insert(kunci, n);
    }

    pub(super) fn hapus(&mut self, kunci: &str) {
        self.nilai.remove(kunci);
    }

    /// Variabel baru `nama`, yang boleh membayangi nama yang sama. Hasilnya
    /// kuncinya.
    pub(super) fn ikat(&mut self, nama: &str, n: Nl) -> String {
        let kunci = match self.nilai.get(nama) {
            Some(_) => {
                self.nomor += 1;
                let kunci = format!("{nama}{BAYANGAN}{}", self.nomor);
                self.arti.insert(nama.into(), Arti::Kunci(kunci.clone()));
                kunci
            }
            None => {
                self.arti.remove(nama);
                nama.to_string()
            }
        };
        self.setel(kunci.clone(), n);
        kunci
    }

    /// Nama baru `nama` untuk tempat `asal`.
    pub(super) fn ikat_pinjaman(&mut self, nama: &str, asal: Jejak) {
        let arti = Arti::Pinjaman(Rc::new(asal));
        self.arti.insert(nama.into(), arti);
    }

    pub(super) fn luar(&self) -> Luar {
        Luar {
            arti: self.arti.clone(),
            nomor: self.nomor,
        }
    }

    /// Akhiri lingkup yang mendeklarasikan variabel `kunci`.
    pub(super) fn tutup(&mut self, luar: Luar, kunci: Vec<String>) {
        for k in kunci {
            self.nilai.remove(&k);
        }
        self.arti = luar.arti;
        self.nomor = luar.nomor;
    }

    /// Keadaan yang sama dilihat dari kontrak fungsinya: nama parameter berarti
    /// parameternya, walau di sini dibayangi.
    pub(super) fn dari_kontrak(&self) -> Env {
        Env {
            arti: Peta::new(),
            ..self.clone()
        }
    }

    /// Kunci variabel yang nilainya mungkin berbeda.
    pub(super) fn beda(a: &Env, b: &Env) -> Vec<String> {
        Peta::beda(&a.nilai, &b.nilai)
    }
}

/// Pemisah nama dan nomor di kunci variabel yang membayangi. Tidak mungkin ada
/// di nama.
const BAYANGAN: char = '#';

/// Nama variabel berkunci `kunci`, untuk contoh penyangkal.
pub(super) fn nama_kunci(kunci: &str) -> &str {
    kunci.split(BAYANGAN).next().unwrap_or(kunci)
}
