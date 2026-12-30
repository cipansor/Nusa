//! Metode pustaka teks (`cari`, `pisah`, `ganti`, `gabung`, `bisa_*`).
//!
//! Biner memakai fungsi sepadan di `runtime/nusa_rt.c`.

use super::*;
use crate::pustaka::{self, Pola, Pustaka};

impl Mesin<'_> {
    pub(super) fn pustaka(&mut self, f: Pustaka, penerima: &E, args: &[E]) -> Hasil<Nilai> {
        let p = self.eks(penerima)?;
        let mut lain = Vec::with_capacity(args.len());
        for a in args {
            let v = self.eks(a)?;
            lain.push(self.ke_teks(&v, Sajian::Biasa)?);
        }
        if f == Pustaka::Gabung {
            let [sela] = lain.as_slice() else {
                return Err(self.kurang_argumen(f));
            };
            return self.gabung_teks(p, sela);
        }
        let s = self.ke_teks(&p, Sajian::Biasa)?;
        self.pakai_langkah(s.len() as u64 / 16)?;
        Ok(match (f, lain.as_slice()) {
            (Pustaka::Cari, [q]) => {
                Nilai::Bulat(pustaka::cari(&s.byte(), &q.byte()).map_or(-1, |posisi| posisi as i64))
            }
            (Pustaka::Pisah, [batas]) => Nilai::Daftar(wadah(pisah(&s, batas))),
            (Pustaka::Baris, []) => Nilai::Daftar(wadah(baris(&s))),
            (Pustaka::Ganti, [lama, baru]) => return self.ganti_teks(&s, lama, baru),
            (Pustaka::BisaBil, []) => {
                Nilai::Log(pustaka::baca_bulat(&s.byte()).is_some_and(|x| i64::try_from(x).is_ok()))
            }
            (Pustaka::BisaPecah, []) => Nilai::Log(pustaka::bisa_pecah(&s.byte())),
            _ => return Err(self.kurang_argumen(f)),
        })
    }

    fn kurang_argumen(&self, f: Pustaka) -> Mati {
        self.mati(format!("jumlah argumen `{}` salah", f.nama()))
    }

    /// Penyangga kosong berkapasitas `n`; anggaran langkah ikut membayarnya.
    fn penyangga(&mut self, n: Option<usize>) -> Hasil<Vec<u8>> {
        let mut isi = Vec::new();
        match n {
            Some(n) if isi.try_reserve_exact(n).is_ok() => {
                self.pakai_langkah(n as u64 / 64)?;
                Ok(isi)
            }
            _ => Err(self.mati("memori habis")),
        }
    }

    fn ganti_teks(&mut self, s: &Teks, lama: &Teks, baru: &Teks) -> Hasil<Nilai> {
        if lama.len() == 0 {
            return Ok(Nilai::Teks(s.clone()));
        }
        let (h, q, b) = (s.byte(), lama.byte(), baru.byte());
        let pola = Pola::baru(&q);
        let n = kemunculan(&pola, &h).count();
        if n == 0 {
            return Ok(Nilai::Teks(s.clone()));
        }
        // `n` potongan sepanjang `q` tidak bertindihan, jadi selisihnya sah.
        let total = b
            .len()
            .checked_mul(n)
            .and_then(|x| x.checked_add(h.len() - n * q.len()));
        let mut isi = self.penyangga(total)?;
        let mut awal = 0;
        for i in kemunculan(&pola, &h) {
            isi.extend_from_slice(&h[awal..i]);
            isi.extend_from_slice(&b);
            awal = i + q.len();
        }
        isi.extend_from_slice(&h[awal..]);
        Ok(Nilai::Teks(Teks::dari(isi)))
    }

    fn gabung_teks(&mut self, p: Nilai, sela: &Teks) -> Hasil<Nilai> {
        let (w, mulai, n) = match self.ikut_ref(p)? {
            Nilai::Daftar(d) | Nilai::Larik(d) => {
                let n = self.isi(&d)?.len();
                (d, 0, n)
            }
            Nilai::Irisan {
                data,
                mulai,
                panjang,
            } => (data, mulai, panjang),
            _ => return Err(self.mati("`gabung` memerlukan kumpulan teks")),
        };
        let semua = self.isi(&w)?;
        let semua = semua.get(mulai..mulai + n).unwrap_or(&[]);
        let teks = || {
            semua.iter().filter_map(|v| match v {
                Nilai::Teks(t) => Some(t),
                _ => None,
            })
        };
        if let [Nilai::Teks(t)] = semua {
            return Ok(Nilai::Teks(t.clone()));
        }
        self.pakai_langkah(n as u64 / 16)?;
        let total = teks().try_fold(0usize, |a, t| a.checked_add(t.len()));
        let total = total.and_then(|a| {
            sela.len()
                .checked_mul(n.saturating_sub(1))
                .and_then(|b| a.checked_add(b))
        });
        let mut isi = self.penyangga(total)?;
        for (i, t) in teks().enumerate() {
            if i > 0 {
                isi.extend_from_slice(&sela.byte());
            }
            isi.extend_from_slice(&t.byte());
        }
        Ok(Nilai::Teks(Teks::dari(isi)))
    }
}

/// Posisi semua kemunculan yang tidak bertindihan, dari kiri.
fn kemunculan<'a>(pola: &'a Pola, h: &'a [u8]) -> impl Iterator<Item = usize> + 'a {
    let mut dari = 0;
    std::iter::from_fn(move || {
        let i = pola.cari(h, dari)?;
        dari = i + pola.panjang();
        Some(i)
    })
}

/// Bagian `s` di antara `batas`, berbagi penyangga dengan `s`. Pembatas
/// kosong memisahkan setiap byte.
fn pisah(s: &Teks, batas: &Teks) -> Vec<Nilai> {
    let bagian = |a, b| Nilai::Teks(s.potong(a, b));
    if batas.len() == 0 {
        return (0..s.len()).map(|i| bagian(i, i + 1)).collect();
    }
    let (h, q) = (s.byte(), batas.byte());
    let pola = Pola::baru(&q);
    let mut awal = 0;
    let mut hasil = Vec::new();
    for i in kemunculan(&pola, &h) {
        hasil.push(bagian(awal, i));
        awal = i + q.len();
    }
    hasil.push(bagian(awal, s.len()));
    hasil
}

/// Potongan `s` per baris, tanpa `\n` atau `\r\n` penutupnya.
fn baris(s: &Teks) -> Vec<Nilai> {
    let h = s.byte();
    let mut hasil = Vec::new();
    let mut awal = 0;
    while awal < h.len() {
        let (akhir, lanjut) = match pustaka::posisi_byte(&h[awal..], b'\n') {
            Some(i) => (awal + i, awal + i + 1),
            None => (h.len(), h.len()),
        };
        let cr = lanjut > akhir && h[awal..akhir].last() == Some(&b'\r');
        hasil.push(Nilai::Teks(s.potong(awal, akhir - usize::from(cr))));
        awal = lanjut;
    }
    hasil
}
