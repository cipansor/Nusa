//! Tabel `Peta<K, V>` dan `Himpunan<T>` penafsir, setara `nusa_peta` di
//! runtime C.
//!
//! Isinya disimpan menurut urutan ditambahkan, dan `indeks` memetakan hash ke
//! letaknya. Yang dihapus meninggalkan lubang sampai tabelnya penuh. Deretan
//! lubang mencatat panjangnya di kedua ujungnya, jadi dilewati dalam satu
//! langkah: mengambil lalu menghapus isi pertama berulang kali tetap linear.
//!
//! Hash-nya SipHash dengan kunci acak per tabel, supaya masukan dari luar
//! tidak dapat dipilih agar semuanya bertabrakan.

use super::nilai::{wadah, Nilai, Wadah};
use std::cell::RefCell;
use std::hash::{BuildHasher, Hasher, RandomState};
use std::ops::Deref;
use std::rc::Rc;

/// Bit teratas `hash` isi yang hidup. Tanpa bit ini, isinya panjang deretan
/// lubang (hanya benar di kedua ujungnya).
const HIDUP: u64 = 1 << 63;

/// Slot `indeks`: 40 bit letak (ditambah satu), selebihnya potongan hash.
const BIT_LETAK: u64 = (1 << 40) - 1;

const KAP_AWAL: usize = 4;

#[derive(Clone)]
pub(crate) struct Peta(Rc<IsiPeta>);

pub(crate) struct IsiPeta {
    pub tabel: RefCell<Tabel>,
    /// Nilai tiap kunci, di letak yang sama (kosong untuk `Himpunan`).
    pub nilai: Wadah,
}

impl Peta {
    pub fn baru() -> Peta {
        Peta(Rc::new(IsiPeta {
            tabel: RefCell::new(Tabel::default()),
            nilai: wadah(Vec::new()),
        }))
    }

    /// Nilainya, bila tidak ada pemegang lain.
    pub fn sendiri(&mut self) -> Option<&mut Wadah> {
        Rc::get_mut(&mut self.0).map(|p| &mut p.nilai)
    }
}

impl Deref for Peta {
    type Target = IsiPeta;
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

#[derive(Default)]
pub(crate) struct Tabel {
    /// Lubang berisi `Nilai::Kosong`.
    kunci: Vec<Nilai>,
    hash: Vec<u64>,
    /// Pangkat dua, paling sedikit dua kali banyaknya `kunci`. Nol = kosong.
    indeks: Vec<u64>,
    hidup: usize,
    acak: RandomState,
}

impl Tabel {
    pub fn panjang(&self) -> usize {
        self.hidup
    }

    pub fn kunci(&self, i: usize) -> Option<&Nilai> {
        self.kunci.get(i)
    }

    /// Letak isi pertama mulai dari `i`, yang bukan di tengah deretan lubang.
    pub fn maju(&self, i: usize) -> Option<usize> {
        let h = *self.hash.get(i)?;
        let i = match h & HIDUP {
            0 => i + h as usize,
            _ => i,
        };
        (i < self.hash.len()).then_some(i)
    }

    /// Hash `k`. Nilai yang sama selalu mendapat hash yang sama.
    pub fn cincang(&self, k: &Nilai) -> u64 {
        let mut h = self.acak.build_hasher();
        if !satu(k, &mut h) {
            // Bertingkat: diantrekan, bukan direkursi.
            let mut antre = vec![k.clone()];
            while let Some(v) = antre.pop() {
                match &v {
                    Nilai::Larik(d) => {
                        if let Ok(d) = d.try_borrow() {
                            h.write_usize(d.len());
                            antre.extend(d.iter().filter(|x| !satu(x, &mut h)).cloned());
                        }
                    }
                    Nilai::Struk { medan, .. } => {
                        antre.extend(medan.iter().filter(|x| !satu(x, &mut h)).cloned());
                    }
                    Nilai::Varian { indeks, muatan, .. } => {
                        h.write_usize(*indeks);
                        let isi = muatan.iter().flat_map(|m| m.iter());
                        antre.extend(isi.filter(|x| !satu(x, &mut h)).cloned());
                    }
                    _ => {}
                }
            }
        }
        h.finish() | HIDUP
    }

    /// Letak kunci ber-hash `h` yang memenuhi `sama`.
    pub fn cari<G>(
        &self,
        h: u64,
        mut sama: impl FnMut(&Nilai) -> Result<bool, G>,
    ) -> Result<Option<usize>, G> {
        let topeng = self.indeks.len().wrapping_sub(1);
        let mut s = h as usize & topeng;
        while let Some(&isi) = self.indeks.get(s).filter(|x| **x != 0) {
            let i = (isi & BIT_LETAK) as usize - 1;
            if (isi ^ h.rotate_left(20)) & !BIT_LETAK == 0
                && self.hash.get(i) == Some(&h)
                && sama(&self.kunci[i])?
            {
                return Ok(Some(i));
            }
            s = (s + 1) & topeng;
        }
        Ok(None)
    }

    /// Tambahkan kunci yang belum ada. `nilai` (bila ada) nilainya di
    /// `semua`.
    pub fn masukkan(&mut self, h: u64, k: Nilai, nilai: Option<Nilai>, semua: &mut Vec<Nilai>) {
        if self.kunci.len() * 2 >= self.indeks.len() {
            self.sediakan(semua);
        }
        self.kunci.push(k);
        self.hash.push(h);
        semua.extend(nilai);
        self.hidup += 1;
        self.tautkan(self.kunci.len() - 1);
    }

    fn tautkan(&mut self, i: usize) {
        let (h, topeng) = (self.hash[i], self.indeks.len() - 1);
        let mut s = h as usize & topeng;
        while self.indeks[s] != 0 {
            s = (s + 1) & topeng;
        }
        self.indeks[s] = (h.rotate_left(20) & !BIT_LETAK) | (i as u64 + 1);
    }

    /// Beri tempat untuk satu isi lagi: buang lubangnya bila cukup banyak,
    /// atau perbesar indeksnya.
    fn sediakan(&mut self, semua: &mut Vec<Nilai>) {
        let kap = self.indeks.len() / 2;
        if self.hidup < self.kunci.len() {
            let hidup = |h: &[u64], i: &mut usize| {
                *i += 1;
                h[*i - 1] & HIDUP != 0
            };
            let mut i = 0;
            self.kunci.retain(|_| hidup(&self.hash, &mut i));
            i = 0;
            semua.retain(|_| hidup(&self.hash, &mut i));
            self.hash.retain(|h| h & HIDUP != 0);
        }
        let kap = match self.hidup >= kap / 4 * 3 {
            true => (kap * 2).max(KAP_AWAL),
            false => kap,
        };
        self.indeks.clear();
        self.indeks.resize(kap * 2, 0);
        for i in 0..self.kunci.len() {
            self.tautkan(i);
        }
    }

    /// Kosongkan letak `i`. Kuncinya dikembalikan untuk dilepas pemanggil.
    pub fn hapus(&mut self, i: usize) -> Nilai {
        let lubang = |h: Option<&u64>| h.filter(|h| *h & HIDUP == 0).map_or(0, |h| *h as usize);
        let kiri = i.checked_sub(1).map_or(0, |i| lubang(self.hash.get(i)));
        let kanan = lubang(self.hash.get(i + 1));
        let panjang = (kiri + kanan + 1) as u64;
        // `cari` tetap melewati letak ini: hash yang dicarinya selalu berbit
        // `HIDUP`.
        self.hash[i] = panjang;
        self.hash[i - kiri] = panjang;
        self.hash[i + kanan] = panjang;
        self.hidup -= 1;
        std::mem::replace(&mut self.kunci[i], Nilai::Kosong)
    }
}

/// Serap `v` bila bukan nilai bertingkat.
fn satu(v: &Nilai, h: &mut impl Hasher) -> bool {
    match v {
        Nilai::Bulat(n) => h.write_i64(*n),
        Nilai::Log(b) => h.write_u8(u8::from(*b)),
        Nilai::Teks(t) => {
            h.write_usize(t.len());
            h.write(&t.byte());
        }
        _ => return false,
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::convert::Infallible;

    fn letak(t: &Tabel, k: i64) -> Option<usize> {
        let sama = |v: &Nilai| Ok::<_, Infallible>(matches!(v, Nilai::Bulat(n) if *n == k));
        match t.cari(t.cincang(&Nilai::Bulat(k)), sama) {
            Ok(i) => i,
            Err(e) => match e {},
        }
    }

    fn isi(t: &Tabel) -> Vec<i64> {
        let mut hasil = Vec::new();
        let mut i = 0;
        while let Some(j) = t.maju(i) {
            if let Some(Nilai::Bulat(n)) = t.kunci(j) {
                hasil.push(*n);
            }
            i = j + 1;
        }
        hasil
    }

    /// Bandingkan dengan daftar polos di bawah tambah dan hapus acak.
    #[test]
    fn sama_dengan_daftar_polos() {
        for benih in 1..60u64 {
            let mut acak = benih;
            let mut kocok = |n: u64| {
                acak = acak
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                (acak >> 33) % n
            };
            let ruang = 1 + kocok(40);
            let (mut t, mut nilai) = (Tabel::default(), Vec::new());
            let mut polos: Vec<i64> = Vec::new();
            for _ in 0..400 {
                let k = kocok(ruang) as i64;
                match (letak(&t, k), kocok(5) < 2) {
                    (None, true) => {
                        let h = t.cincang(&Nilai::Bulat(k));
                        let v = Some(Nilai::Bulat(-k));
                        t.masukkan(h, Nilai::Bulat(k), v, &mut nilai);
                        polos.push(k);
                    }
                    (Some(i), false) => {
                        assert!(matches!(t.hapus(i), Nilai::Bulat(n) if n == k));
                        nilai[i] = Nilai::Kosong;
                        polos.retain(|x| *x != k);
                    }
                    (l, _) => assert_eq!(l.is_some(), polos.contains(&k)),
                }
                assert_eq!(isi(&t), polos);
                assert_eq!(t.panjang(), polos.len());
                assert!(polos.iter().all(|k| {
                    letak(&t, *k).is_some_and(|i| matches!(nilai[i], Nilai::Bulat(v) if v == -k))
                }));
            }
        }
    }
}
