//! Nilai fungsi: membuat closure, memanggilnya, dan mengurutkan dengannya.

use super::*;
use std::cmp::Ordering;

/// Urutan `0..n` menurut `mendahului`; yang setara tetap pada urutannya.
///
/// Perbandingannya sama persis dengan `nusa_urutkan` di runtime, sebab
/// pembandingnya boleh mencetak atau menghitung. Banyaknya selalu
/// `O(n log n)`, juga bila pembandingnya tidak konsisten.
fn urut_gabung(
    n: usize,
    mut mendahului: impl FnMut(usize, usize) -> Hasil<bool>,
) -> Hasil<Vec<usize>> {
    let mut a: Vec<usize> = (0..n).collect();
    let mut b = vec![0; n];
    let mut lebar = 1;
    while lebar < n {
        for awal in (0..n).step_by(2 * lebar) {
            let tengah = (awal + lebar).min(n);
            let akhir = (awal + 2 * lebar).min(n);
            if tengah == akhir || !mendahului(a[tengah], a[tengah - 1])? {
                b[awal..akhir].copy_from_slice(&a[awal..akhir]);
                continue;
            }
            let (mut p, mut q, mut k) = (awal, tengah, awal);
            while p < tengah && q < akhir {
                let dari = match mendahului(a[q], a[p])? {
                    true => &mut q,
                    false => &mut p,
                };
                b[k] = a[*dari];
                *dari += 1;
                k += 1;
            }
            let sisa = if p < tengah { p..tengah } else { q..akhir };
            b[k..akhir].copy_from_slice(&a[sisa]);
        }
        std::mem::swap(&mut a, &mut b);
        lebar *= 2;
    }
    Ok(a)
}

impl<'a> Mesin<'a> {
    #[inline(never)]
    pub(super) fn closure_baru(&mut self, b: &BuatClosure) -> Hasil<Nilai> {
        let mut isi = Vec::with_capacity(b.tangkapan.len());
        for a in b.tangkapan.iter() {
            isi.push(self.nilai_argumen(a)?);
        }
        Ok(Nilai::Fungsi(NilaiFungsi::baru(
            self.kode.clone(),
            b.fungsi,
            isi.into(),
        )))
    }

    fn sebagai_fungsi(&self, v: Nilai) -> Hasil<NilaiFungsi> {
        match self.ikut_ref(v)? {
            Nilai::Fungsi(f) => Ok(f),
            _ => Err(self.mati("nilai ini bukan fungsi")),
        }
    }

    #[inline(never)]
    pub(super) fn panggil_nilai(&mut self, p: &PanggilNilai) -> Hasil<Nilai> {
        let f = self.eks(&p.fungsi)?;
        let f = self.sebagai_fungsi(f)?;
        self.jalankan(&f, |m, tujuan, baru| {
            m.isi_param(tujuan, &p.args, baru, false)
        })
    }

    /// Panggil `f` dengan parameter yang diisi `isi`.
    fn jalankan(
        &mut self,
        f: &NilaiFungsi,
        isi: impl FnOnce(&mut Self, &Fungsi, usize) -> Hasil<()>,
    ) -> Hasil<Nilai> {
        let Some(tujuan) = f.kode.fungsi.get(f.fungsi as usize) else {
            return Err(self.mati("fungsi tidak ditemukan"));
        };
        let asing = (!Rc::ptr_eq(self.kode, &f.kode)).then_some(&f.kode);
        self.masuki(tujuan, asing, |m, baru| {
            isi(m, tujuan, baru)?;
            // Slot tangkapan sesudah semua parameter.
            let slot = m.bingkai[baru + tujuan.params.len()..].iter_mut();
            for (slot, v) in slot.zip(f.tangkapan.iter()) {
                *slot = v.clone();
            }
            Ok(())
        })
    }

    /// Jalankan badan fungsi dari kode lain: di REPL, closure yang disimpan
    /// masukan sebelumnya tetap memakai kodenya sendiri.
    #[inline(never)]
    pub(super) fn blok_asing(&mut self, kode: &Rc<Kode>, badan: &[S]) -> Hasil<Aliran> {
        let mut m = Mesin {
            kode,
            sema: self.sema,
            jaga: self.jaga,
            takaman: self.takaman,
            kedalaman: self.kedalaman,
            alas: self.alas,
            anggaran: self.anggaran,
            bahan_bakar: self.bahan_bakar,
            bingkai: std::mem::take(&mut self.bingkai),
            dasar: self.dasar,
            senyap: self.senyap,
            huruf: self.huruf.take(),
            keluar: std::mem::replace(&mut self.keluar, Keluaran::tertampung()),
            luar: std::mem::replace(&mut self.luar, Luar::tetap(&[])),
        };
        let hasil = m.blok(badan);
        self.bahan_bakar = m.bahan_bakar;
        self.bingkai = m.bingkai;
        self.huruf = m.huruf;
        self.keluar = m.keluar;
        self.luar = m.luar;
        hasil
    }

    #[inline(never)]
    pub(super) fn urutkan(&mut self, tempat: &P, cara: &CaraUrut) -> Hasil<()> {
        let c = self.sel_argumen(tempat)?;
        let (d, urutan) = match cara {
            CaraUrut::Fungsi {
                pembanding,
                rujukan,
            } => {
                let f = self.eks(pembanding)?;
                let f = self.sebagai_fungsi(f)?;
                let d = self.sel_daftar(&c, "urutkan")?;
                let salinan = self.isi(&d)?.clone();
                let args: Vec<Nilai> = match rujukan {
                    true => salinan.into_iter().map(|v| Nilai::Kotak(sel(v))).collect(),
                    false => salinan,
                };
                let urutan = urut_gabung(args.len(), |i, j| {
                    let v = self.jalankan(&f, |m, _, baru| {
                        m.bingkai[baru] = args[i].clone();
                        m.bingkai[baru + 1] = args[j].clone();
                        Ok(())
                    })?;
                    self.nilai_log(v)
                })?;
                (d, urutan)
            }
            CaraUrut::Biasa(jenis) => {
                let d = self.sel_daftar(&c, "urutkan")?;
                let n = self.isi(&d)?.len() as u64;
                self.pakai_langkah(n / 4 * (1 + n.max(1).ilog2() as u64))?;
                match self.urut_biasa(&d, *jenis)? {
                    Some(urutan) => (d, urutan),
                    None => return Ok(()),
                }
            }
        };
        let mut isi = self.isi_ubah(&d)?;
        let mut lama = std::mem::take(&mut *isi);
        *isi = urutan
            .into_iter()
            .map(|i| std::mem::replace(&mut lama[i], Nilai::Kosong))
            .collect();
        Ok(())
    }

    /// Urutkan `d` dari yang terkecil, atau hasilkan urutan barunya.
    fn urut_biasa(&self, d: &Wadah, jenis: JenisBanding) -> Hasil<Option<Vec<usize>>> {
        if jenis == JenisBanding::Pecah {
            let isi = self.isi(d)?;
            let angka = |i: usize| match isi[i] {
                Nilai::Pecah(x) => x,
                _ => 0.0,
            };
            return urut_gabung(isi.len(), |i, j| Ok(angka(i) < angka(j))).map(Some);
        }
        // Yang sama besar tidak dapat dibedakan, jadi urutan perbandingannya
        // bebas.
        let bertanda = matches!(jenis, JenisBanding::Bulat { bertanda: true });
        self.isi_ubah(d)?.sort_by(|a, b| match (a, b) {
            (Nilai::Bulat(a), Nilai::Bulat(b)) if bertanda => a.cmp(b),
            (Nilai::Bulat(a), Nilai::Bulat(b)) => (*a as u64).cmp(&(*b as u64)),
            (Nilai::Teks(a), Nilai::Teks(b)) => a.partial_cmp(b).unwrap_or(Ordering::Equal),
            _ => Ordering::Equal,
        });
        Ok(None)
    }
}
