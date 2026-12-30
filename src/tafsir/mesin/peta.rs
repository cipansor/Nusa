//! `Peta<K, V>` dan `Himpunan<T>`: mencari, menambah, menghapus, dan
//! mengulang isinya.

use super::*;

impl<'a> Mesin<'a> {
    pub(super) fn tabel<'s>(&self, p: &'s Peta) -> Hasil<Ref<'s, Tabel>> {
        p.tabel.try_borrow().map_err(|_| galat(PESAN_PINJAM))
    }

    fn tabel_ubah<'s>(&self, p: &'s Peta) -> Hasil<RefMut<'s, Tabel>> {
        p.tabel.try_borrow_mut().map_err(|_| galat(PESAN_PINJAM))
    }

    pub(super) fn sebagai_peta(&self, v: Nilai) -> Hasil<Peta> {
        match self.ikut_ref(v)? {
            Nilai::Peta(p) => Ok(p),
            _ => Err(self.mati("nilai ini bukan `Peta` atau `Himpunan`")),
        }
    }

    /// Hash `k` dan letaknya di `p`, bila ada.
    pub(super) fn cari_kunci(&self, p: &Peta, k: &Nilai) -> Hasil<(u64, Option<usize>)> {
        let t = self.tabel(p)?;
        let h = t.cincang(k);
        Ok((h, t.cari(h, |x| self.sama(x, k))?))
    }

    /// Peta di `peta` dan letak `kunci` di sana.
    pub(super) fn letak_kunci(&mut self, peta: &P, kunci: &E) -> Hasil<(Peta, Option<usize>)> {
        let p = self.nilai_p(peta)?;
        let k = self.eks(kunci)?;
        let p = self.sebagai_peta(p)?;
        let i = self.cari_kunci(&p, &k)?.1;
        Ok((p, i))
    }

    /// Tambahkan `k`, atau ganti nilainya bila sudah ada.
    pub(super) fn simpan_kunci(&mut self, p: &Peta, k: Nilai, v: Option<Nilai>) -> Hasil<()> {
        let (h, i) = self.cari_kunci(p, &k)?;
        let mut nilai = self.isi_ubah(&p.nilai)?;
        match (i, v) {
            (None, v) => self.tabel_ubah(p)?.masukkan(h, k, v, &mut nilai),
            (Some(i), Some(v)) => {
                let lama = nilai.get_mut(i).map(|x| std::mem::replace(x, v));
                drop(nilai);
                drop(lama);
            }
            (Some(_), None) => {}
        }
        Ok(())
    }

    #[inline(never)]
    pub(super) fn pakai_kunci(
        &mut self,
        apa: OpKunci,
        wadah: &P,
        kunci: &E,
        baris: u32,
    ) -> Hasil<Nilai> {
        if apa == OpKunci::Tambah {
            let p = self.nilai_p(wadah)?;
            let k = self.eks_milik(kunci)?;
            let p = self.sebagai_peta(p)?;
            self.simpan_kunci(&p, k, None)?;
            return Ok(Nilai::Kosong);
        }
        let (p, i) = self.letak_kunci(wadah, kunci)?;
        if apa == OpKunci::Punya {
            return Ok(Nilai::Log(i.is_some()));
        }
        let Some(i) = i else {
            return match apa {
                OpKunci::Keluarkan => Err(self.pelanggaran(11, baris)),
                _ => Ok(Nilai::Kosong),
            };
        };
        let _kunci = self.tabel_ubah(&p)?.hapus(i);
        let mut nilai = self.isi_ubah(&p.nilai)?;
        let v = nilai.get_mut(i);
        let v = v.map_or(Nilai::Kosong, |x| std::mem::replace(x, Nilai::Kosong));
        drop(nilai);
        Ok(match apa {
            OpKunci::Keluarkan => v,
            _ => Nilai::Kosong,
        })
    }

    #[inline(never)]
    pub(super) fn ambil_kunci(&mut self, peta: &P, kunci: &E, bawaan: &E) -> Hasil<Nilai> {
        let p = self.nilai_p(peta)?;
        let k = self.eks(kunci)?;
        let bawaan = self.eks_milik(bawaan)?;
        let p = self.sebagai_peta(p)?;
        let Some(i) = self.cari_kunci(&p, &k)?.1 else {
            return Ok(bawaan);
        };
        let nilai = isi(&p.nilai)?;
        Ok(nilai.get(i).cloned().unwrap_or(Nilai::Kosong))
    }

    /// `untuk k dalam p` atau `untuk k, v dalam p`. Petanya terkunci selama
    /// diulang.
    #[inline(never)]
    pub(super) fn ulang_peta(
        &mut self,
        p: &Peta,
        slot: u32,
        kedua: Option<u32>,
        badan: &[S],
    ) -> Hasil<Aliran> {
        let mut i = 0;
        loop {
            let k = {
                let t = self.tabel(p)?;
                let Some(j) = t.maju(i) else {
                    break;
                };
                i = j;
                t.kunci(i).cloned().unwrap_or(Nilai::Kosong)
            };
            self.langkah()?;
            self.ikat(slot, k);
            if let Some(kedua) = kedua {
                let v = isi(&p.nilai)?.get(i).cloned();
                self.ikat(kedua, v.unwrap_or(Nilai::Kosong));
            }
            i += 1;
            match self.blok(badan)? {
                Aliran::Henti => break,
                Aliran::Kembali(v) => return Ok(Aliran::Kembali(v)),
                _ => {}
            }
        }
        Ok(Aliran::Normal)
    }

    /// Isinya sama, dalam urutan apa pun. Pasangan nilainya masuk ke `antre`.
    pub(super) fn sama_peta(
        &self,
        x: &Peta,
        y: &Peta,
        antre: &mut Vec<(Nilai, Nilai)>,
    ) -> Hasil<bool> {
        let t = self.tabel(x)?;
        if t.panjang() != self.tabel(y)?.panjang() {
            return Ok(false);
        }
        let (vx, vy) = (isi(&x.nilai)?, isi(&y.nilai)?);
        let mut i = 0;
        while let Some(j) = t.maju(i) {
            let Some(l) = t.kunci(j) else { break };
            let Some(l) = self.cari_kunci(y, l)?.1 else {
                return Ok(false);
            };
            if let (Some(a), Some(b)) = (vx.get(j), vy.get(l)) {
                if !self.sama_satu(a, b, antre)? {
                    return Ok(false);
                }
            }
            i = j + 1;
        }
        Ok(true)
    }

    pub(super) fn sajian_peta(&self, p: &Peta, ty: &Ty, sarang: u32) -> Hasil<String> {
        let Some((tk, tv)) = ty.berkunci() else {
            return Ok(String::new());
        };
        let (t, nilai) = (self.tabel(p)?, isi(&p.nilai)?);
        let mut bagian = Vec::with_capacity(t.panjang());
        let mut i = 0;
        while let Some(j) = t.maju(i) {
            let Some(k) = t.kunci(j) else { break };
            let mut s = self.sajian_repl(k, tk, sarang)?;
            if let (Some(tv), Some(v)) = (tv, nilai.get(j)) {
                s.push_str(": ");
                s.push_str(&self.sajian_repl(v, tv, sarang)?);
            }
            bagian.push(s);
            i = j + 1;
        }
        Ok(format!("{{{}}}", bagian.join(", ")))
    }
}
