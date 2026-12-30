//! Struktur data persisten untuk eksekusi simbolik.
//!
//! Setiap percabangan menyalin keadaan jalur. Dengan `HashMap` biasa,
//! salinan itu O(n) per `jika` sehingga fungsi panjang menjadi kuadratik.
//! [`Peta`] adalah trie hash berbagi struktur: menyalin O(1), mengubah
//! O(log n), dan dua peta yang berasal dari leluhur yang sama dapat
//! dibandingkan hanya pada bagian yang berbeda ([`Peta::beda`]).
//!
//! [`Pc`] adalah kondisi jalur sebagai daftar berantai bersama: menambah
//! O(1), menyalin O(1), dan setiap simpul diberi literal penjaga SMT
//! sehingga satu tugas bukti cukup merujuk satu literal.

use std::cell::Cell;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

const LEBAR: usize = 16;
const BIT: u32 = 4;

fn hash(k: &str) -> u64 {
    // `DefaultHasher::new` memakai kunci tetap: urutan dan bentuk trie
    // deterministik antar-proses.
    let mut h = std::collections::hash_map::DefaultHasher::new();
    k.hash(&mut h);
    h.finish()
}

fn potong(h: u64, tingkat: u32) -> usize {
    ((h >> (tingkat * BIT)) as usize) & (LEBAR - 1)
}

enum Simpul<V> {
    Daun(u64, Vec<(String, V)>),
    Cabang([Option<Rc<Simpul<V>>>; LEBAR]),
}

pub(super) struct Peta<V> {
    akar: Option<Rc<Simpul<V>>>,
}

impl<V> Clone for Peta<V> {
    fn clone(&self) -> Self {
        Peta {
            akar: self.akar.clone(),
        }
    }
}

impl<V> Default for Peta<V> {
    fn default() -> Self {
        Peta { akar: None }
    }
}

impl<V: Clone> Peta<V> {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn kosong(&self) -> bool {
        self.akar.is_none()
    }

    pub(super) fn get(&self, k: &str) -> Option<&V> {
        let h = hash(k);
        let mut s = self.akar.as_deref()?;
        let mut tingkat = 0;
        loop {
            match s {
                Simpul::Daun(hd, isi) => {
                    if *hd != h {
                        return None;
                    }
                    return isi.iter().find(|(n, _)| n == k).map(|(_, v)| v);
                }
                Simpul::Cabang(anak) => {
                    s = anak[potong(h, tingkat)].as_deref()?;
                    tingkat += 1;
                }
            }
        }
    }

    pub(super) fn insert(&mut self, k: String, v: V) {
        let h = hash(&k);
        self.akar = Some(Self::sisip(self.akar.as_ref(), h, k, v, 0));
    }

    fn sisip(s: Option<&Rc<Simpul<V>>>, h: u64, k: String, v: V, tingkat: u32) -> Rc<Simpul<V>> {
        let Some(s) = s else {
            return Rc::new(Simpul::Daun(h, vec![(k, v)]));
        };
        match &**s {
            Simpul::Daun(hd, isi) if *hd == h => {
                let mut isi = isi.clone();
                match isi.iter_mut().find(|(n, _)| *n == k) {
                    Some(slot) => slot.1 = v,
                    None => isi.push((k, v)),
                }
                Rc::new(Simpul::Daun(h, isi))
            }
            Simpul::Daun(hd, _) => {
                // Pecah: daun lama turun satu tingkat, lalu sisipkan kunci baru.
                let mut anak: [Option<Rc<Simpul<V>>>; LEBAR] = Default::default();
                anak[potong(*hd, tingkat)] = Some(s.clone());
                let i = potong(h, tingkat);
                anak[i] = Some(Self::sisip(anak[i].as_ref(), h, k, v, tingkat + 1));
                Rc::new(Simpul::Cabang(anak))
            }
            Simpul::Cabang(anak) => {
                let mut anak = anak.clone();
                let i = potong(h, tingkat);
                anak[i] = Some(Self::sisip(anak[i].as_ref(), h, k, v, tingkat + 1));
                Rc::new(Simpul::Cabang(anak))
            }
        }
    }

    pub(super) fn remove(&mut self, k: &str) {
        if self.get(k).is_none() {
            return;
        }
        let h = hash(k);
        self.akar = Self::hapus(self.akar.as_ref(), h, k, 0);
    }

    fn hapus(s: Option<&Rc<Simpul<V>>>, h: u64, k: &str, tingkat: u32) -> Option<Rc<Simpul<V>>> {
        let s = s?;
        match &**s {
            Simpul::Daun(hd, isi) => {
                if *hd != h {
                    return Some(s.clone());
                }
                let isi: Vec<_> = isi.iter().filter(|(n, _)| n != k).cloned().collect();
                (!isi.is_empty()).then(|| Rc::new(Simpul::Daun(h, isi)))
            }
            Simpul::Cabang(anak) => {
                let mut anak = anak.clone();
                let i = potong(h, tingkat);
                anak[i] = Self::hapus(anak[i].as_ref(), h, k, tingkat + 1);
                anak.iter()
                    .any(|a| a.is_some())
                    .then(|| Rc::new(Simpul::Cabang(anak)))
            }
        }
    }

    /// Kunci yang nilainya mungkin berbeda di `a` dan `b` (termasuk kunci
    /// yang hanya ada di salah satunya). Bagian yang dipakai bersama
    /// dilewati, jadi biayanya sebanding dengan banyaknya perubahan.
    pub(super) fn beda(a: &Peta<V>, b: &Peta<V>) -> Vec<String> {
        let mut hasil = Vec::new();
        Self::beda_simpul(a.akar.as_ref(), b.akar.as_ref(), &mut hasil);
        hasil.sort_unstable();
        hasil.dedup();
        hasil
    }

    fn beda_simpul(a: Option<&Rc<Simpul<V>>>, b: Option<&Rc<Simpul<V>>>, out: &mut Vec<String>) {
        match (a, b) {
            (None, None) => {}
            (Some(x), Some(y)) if Rc::ptr_eq(x, y) => {}
            (Some(x), Some(y)) => match (&**x, &**y) {
                (Simpul::Cabang(ca), Simpul::Cabang(cb)) => {
                    for i in 0..LEBAR {
                        Self::beda_simpul(ca[i].as_ref(), cb[i].as_ref(), out);
                    }
                }
                _ => {
                    Self::kunci(x, out);
                    Self::kunci(y, out);
                }
            },
            (Some(x), None) | (None, Some(x)) => Self::kunci(x, out),
        }
    }

    fn kunci(s: &Simpul<V>, out: &mut Vec<String>) {
        match s {
            Simpul::Daun(_, isi) => out.extend(isi.iter().map(|(k, _)| k.clone())),
            Simpul::Cabang(anak) => {
                for a in anak.iter().flatten() {
                    Self::kunci(a, out);
                }
            }
        }
    }
}

struct SimpulPc {
    isi: String,
    induk: Option<Rc<SimpulPc>>,
    /// Nomor literal penjaga setelah dikirim ke pemecah (0 = belum).
    penjaga: Cell<u32>,
}

impl Drop for SimpulPc {
    // Lepas rantai panjang secara iteratif agar tumpukan tidak meluap.
    fn drop(&mut self) {
        let mut induk = self.induk.take();
        while let Some(rc) = induk {
            match Rc::try_unwrap(rc) {
                Ok(mut s) => induk = s.induk.take(),
                Err(_) => break,
            }
        }
    }
}

/// Kondisi jalur: konjungsi semua isi dari simpul ini ke akar.
#[derive(Clone, Default)]
pub(super) struct Pc(Option<Rc<SimpulPc>>);

impl Pc {
    pub(super) fn push(&mut self, isi: String) {
        if isi == "true" {
            return;
        }
        self.0 = Some(Rc::new(SimpulPc {
            isi,
            induk: self.0.take(),
            penjaga: Cell::new(0),
        }));
    }

    pub(super) fn sama(&self, lain: &Pc) -> bool {
        match (&self.0, &lain.0) {
            (None, None) => true,
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }

    /// Kirim simpul yang belum punya penjaga (dari akar ke ujung) lewat
    /// `kirim(nomor, penjaga_induk, isi)`, lalu kembalikan nama penjaga
    /// ujung (`true` untuk kondisi kosong). Tiap simpul dikirim sekali.
    pub(super) fn penjaga(
        &self,
        nomor_baru: &mut u32,
        mut kirim: impl FnMut(u32, Option<u32>, &str),
    ) -> String {
        let mut belum = Vec::new();
        let mut s = self.0.as_deref();
        while let Some(n) = s {
            if n.penjaga.get() != 0 {
                break;
            }
            belum.push(n);
            s = n.induk.as_deref();
        }
        for n in belum.into_iter().rev() {
            *nomor_baru += 1;
            let induk = n.induk.as_deref().map(|i| i.penjaga.get());
            kirim(*nomor_baru, induk, &n.isi);
            n.penjaga.set(*nomor_baru);
        }
        match self.0.as_deref() {
            Some(n) => format!("g{}", n.penjaga.get()),
            None => "true".into(),
        }
    }
}

#[cfg(test)]
mod uji {
    use super::*;

    #[test]
    fn peta_persisten_dan_beda() {
        let mut a: Peta<i32> = Peta::new();
        for i in 0..1000 {
            a.insert(format!("v{i}"), i);
        }
        let mut b = a.clone();
        b.insert("v7".into(), 70);
        b.insert("baru".into(), 1);
        b.remove("v9");
        assert_eq!(a.get("v7"), Some(&7));
        assert_eq!(b.get("v7"), Some(&70));
        assert_eq!(b.get("v9"), None);
        assert_eq!(a.get("v9"), Some(&9));
        let d = Peta::beda(&a, &b);
        for k in ["v7", "baru", "v9"] {
            assert!(d.iter().any(|x| x == k), "{k} tidak terdeteksi: {d:?}");
        }
        assert!(d.len() < 50, "beda terlalu lebar: {}", d.len());
        assert!(Peta::beda(&a, &a.clone()).is_empty());
    }

    #[test]
    fn pc_berbagi_awalan_dan_penjaga_sekali() {
        let mut a = Pc::default();
        a.push("p".into());
        let mut b = a.clone();
        a.push("q".into());
        b.push("r".into());
        let mut nomor = 0;
        let mut kiriman = Vec::new();
        let ga = a.penjaga(&mut nomor, |n, i, s| kiriman.push((n, i, s.to_string())));
        let gb = b.penjaga(&mut nomor, |n, i, s| kiriman.push((n, i, s.to_string())));
        assert_eq!(ga, "g2");
        assert_eq!(gb, "g3");
        assert_eq!(kiriman.len(), 3);
        assert_eq!(kiriman[2], (3, Some(1), "r".to_string()));
        // Rantai panjang tidak meluapkan tumpukan saat dilepas.
        let mut c = Pc::default();
        for i in 0..200_000 {
            c.push(format!("x{i}"));
        }
        drop(c);
    }
}
