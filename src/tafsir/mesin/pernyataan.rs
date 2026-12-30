//! Eksekusi pernyataan dan blok.

use super::*;
use crate::analisis::pola::Tuju;
use std::cmp::Ordering;

impl<'a> Mesin<'a> {
    pub(super) fn blok(&mut self, b: &[S]) -> Hasil<Aliran> {
        for st in b {
            match self.stmt(st)? {
                Aliran::Normal => {}
                lain => return Ok(lain),
            }
        }
        Ok(Aliran::Normal)
    }

    pub(super) fn stmt(&mut self, st: &S) -> Hasil<Aliran> {
        match st {
            S::Ikat { slot, nilai } => {
                let v = self.eks_milik(nilai)?;
                self.ikat(*slot, v);
            }
            S::TugasVarBulat { slot, nilai } => {
                // Hanya simpul aritmetika yang pasti menghasilkan bilangan
                // yang lewat jalur cepat; selainnya memakai jalur umum.
                let n = match nilai {
                    E::Bulat(_)
                    | E::Arit { .. }
                    | E::Bagi { .. }
                    | E::Geser { .. }
                    | E::NegBulat { .. } => self.eks_i(nilai)?,
                    _ => {
                        let v = self.eks_milik(nilai)?;
                        self.tulis_var(*slot, v)?;
                        return Ok(Aliran::Normal);
                    }
                };
                match self.slot_ubah(*slot)? {
                    Nilai::Bulat(x) => *x = n,
                    Nilai::Kotak(c) => *pinjam_ubah(c)? = Nilai::Bulat(n),
                    t => *t = Nilai::Bulat(n),
                }
            }
            S::TugasVar { slot, nilai } => {
                let v = self.eks_milik(nilai)?;
                self.tulis_var(*slot, v)?;
            }
            S::TugasIsi { slot, nilai } => {
                let v = self.eks_milik(nilai)?;
                self.tulis_isi(*slot, v)?;
            }
            S::TugasIndeks {
                dasar,
                indeks,
                nilai,
                baris,
            } => {
                let v = self.eks_milik(nilai)?;
                let w = self.eks(dasar)?;
                let i = self.eks_i(indeks)?;
                self.tulis_unsur(&w, i, v, *baris)?;
            }
            S::TugasKunci { peta, kunci, nilai } => {
                let v = self.eks_milik(nilai)?;
                let p = self.eks(peta)?;
                let k = self.eks_milik(kunci)?;
                let p = self.sebagai_peta(p)?;
                self.simpan_kunci(&p, k, Some(v))?;
            }
            S::TugasMedan { slot, jalur, nilai } => {
                let v = self.eks_milik(nilai)?;
                self.tulis_medan(*slot, jalur, v)?;
            }
            S::TugasTempat {
                tempat,
                nilai,
                baris,
            } => {
                let v = self.eks_milik(nilai)?;
                let Some(t) = self.urai_tulis(tempat)? else {
                    return Err(self.mati("tempat ini tidak dapat ditulis"));
                };
                self.tulis_ref(&t, v, *baris)?;
            }
            S::Jika { kond, maka, lain } => {
                if self.eks_l(kond)? {
                    return self.blok(maka);
                } else if let Some(l) = lain {
                    return self.blok(l);
                }
            }
            S::Selama { kond, badan } => {
                while self.eks_l(kond)? {
                    self.langkah()?;
                    match self.blok(badan)? {
                        Aliran::Henti => break,
                        Aliran::Kembali(v) => return Ok(Aliran::Kembali(v)),
                        _ => {}
                    }
                }
            }
            S::UntukRentang {
                slot,
                dari,
                sampai,
                inklusif,
                badan,
            } => {
                let awal = self.eks_i(dari)?;
                let akhir = self.eks_i(sampai)?;
                let mut i = awal;
                loop {
                    let lanjut = if *inklusif { i <= akhir } else { i < akhir };
                    if !lanjut {
                        break;
                    }
                    self.langkah()?;
                    self.ikat(*slot, Nilai::Bulat(i));
                    match self.blok(badan)? {
                        Aliran::Henti => break,
                        Aliran::Kembali(v) => return Ok(Aliran::Kembali(v)),
                        _ => {}
                    }
                    match i.checked_add(1) {
                        Some(n) => i = n,
                        None => break,
                    }
                }
            }
            S::UntukIsi {
                slot,
                kedua,
                wadah: sumber,
                badan,
            } => {
                let elemen = kedua.unwrap_or(*slot);
                // `untuk x dalam &s.medan` menghasilkan pinjaman tempat;
                // ikuti sampai ke koleksinya.
                let w = self.eks(sumber)?;
                let w = self.ikut_ref(w)?;
                let (data, mulai, panjang) = match &w {
                    Nilai::Larik(d) | Nilai::Daftar(d) => (d.clone(), 0, self.isi(d)?.len()),
                    Nilai::Irisan {
                        data,
                        mulai,
                        panjang,
                    } => (data.clone(), *mulai, *panjang),
                    Nilai::Teks(t) => {
                        for i in 0..t.len() {
                            self.langkah()?;
                            if kedua.is_some() {
                                self.ikat(*slot, Nilai::Bulat(i as i64));
                            }
                            self.ikat(elemen, Nilai::Bulat(t.ke(i) as i64));
                            match self.blok(badan)? {
                                Aliran::Henti => break,
                                Aliran::Kembali(v) => return Ok(Aliran::Kembali(v)),
                                _ => {}
                            }
                        }
                        return Ok(Aliran::Normal);
                    }
                    Nilai::Peta(p) => return self.ulang_peta(p, *slot, *kedua, badan),
                    _ => return Err(self.mati("nilai ini tidak dapat diulang")),
                };
                for i in 0..panjang {
                    self.langkah()?;
                    let el = match self.isi(&data)?.get(mulai + i) {
                        Some(Nilai::Bulat(n)) => Nilai::Bulat(*n),
                        Some(v) => v.clone(),
                        None => Nilai::Kosong,
                    };
                    if kedua.is_some() {
                        self.ikat(*slot, Nilai::Bulat(i as i64));
                    }
                    self.ikat(elemen, el);
                    match self.blok(badan)? {
                        Aliran::Henti => break,
                        Aliran::Kembali(v) => return Ok(Aliran::Kembali(v)),
                        _ => {}
                    }
                }
            }
            S::Kembali(nilai) => {
                let v = match nilai {
                    Some(e) => self.eks(e)?,
                    None => Nilai::Kosong,
                };
                return Ok(Aliran::Kembali(v));
            }
            S::Tegas { kond, pesan, baris } => {
                if !self.eks_l(kond)? {
                    let mut uraian = format!("`tegas` gagal{}", self.pada(*baris)).into_bytes();
                    if let Some(p) = pesan {
                        let v = self.eks(p)?;
                        uraian.extend_from_slice(b": ");
                        uraian.extend_from_slice(&self.ke_teks(&v, Sajian::Biasa)?.byte());
                    }
                    return Err(self.mati(uraian));
                }
            }
            S::Ekspresi { e, .. } => {
                self.eks(e)?;
            }
            S::Henti => return Ok(Aliran::Henti),
            S::Lanjut => return Ok(Aliran::Lanjut),
            S::Blok(b) => return self.blok(b),
            S::Takaman(b) => {
                self.takaman += 1;
                let r = self.blok(b);
                self.takaman -= 1;
                return r;
            }
            S::Cocok { nilai, kasus } => {
                let b = self.pilih_kasus(nilai, kasus)?;
                return self.blok(b);
            }
        }
        Ok(Aliran::Normal)
    }

    /// Isi kasus yang cocok dengan `nilai`, sesudah muatannya diikat.
    pub(super) fn pilih_kasus<'k, B>(&mut self, nilai: &E, k: &'k Kasus<B>) -> Hasil<&'k B> {
        let asal = self.eks(nilai)?;
        let rujukan = match &asal {
            Nilai::Ref(_) | Nilai::RefTempat(_) => Some(asal.clone()),
            _ => None,
        };
        let isi = self.ikut_ref(asal)?;
        let mut tuju = k.mulai;
        while let Tuju::Simpul(i) = tuju {
            let Some(s) = k.simpul.get(i as usize) else {
                break;
            };
            tuju = match muatan_di(&isi, &s.jalur, |v| pilih_tuju(&s.uji, v)).flatten() {
                Some(t) => t,
                None => return Err(self.mati("`cocok` tidak mengenali nilai ini")),
            };
        }
        if let Tuju::Kasus(i) = tuju {
            if let Some((ikat, b)) = k.isi.get(i as usize) {
                if !ikat.is_empty() {
                    self.ikat_muatan(ikat, isi, rujukan, k.akar)?;
                }
                return Ok(b);
            }
        }
        match &k.lainnya {
            Some(b) => Ok(b),
            None => Err(self.mati("tidak ada `kasus` yang cocok")),
        }
    }

    #[inline(never)]
    fn ikat_muatan(
        &mut self,
        ikat: &[IkatMuatan],
        mut isi: Nilai,
        rujukan: Option<Nilai>,
        akar: Option<u32>,
    ) -> Hasil<()> {
        if let (Some(s), true) = (akar, ikat.iter().any(|i| i.cara == Ikatan::Pindah)) {
            // Variabelnya tidak dapat dipakai lagi sebelum diisi ulang.
            self.tulis_var(s, Nilai::Kosong)?;
        }
        for i in ikat {
            let v = match (i.cara, &rujukan) {
                (Ikatan::Rujuk { ubah: true }, Some(r)) => {
                    let mut t = match r {
                        Nilai::Ref(s) => TempatRef {
                            akar: s.clone(),
                            proyeksi: Vec::new(),
                        },
                        Nilai::RefTempat(t) => t.clone(),
                        _ => return Err(self.mati("`cocok` memerlukan rujukan")),
                    };
                    // Mulai dari kotak terakhir yang dilewati: rujukannya
                    // tidak memanjang mengikuti dalamnya struktur.
                    let kotak = (1..=i.jalur.len()).rev().find_map(|n| {
                        let isi = muatan_mentah(&isi, &i.jalur[..n], Nilai::clone);
                        match isi {
                            Some(Nilai::Kotak(c)) => Some((n, c)),
                            _ => None,
                        }
                    });
                    let mut sisa = &i.jalur[..];
                    if let Some((n, akar)) = kotak {
                        sisa = &sisa[n..];
                        t = TempatRef {
                            akar,
                            proyeksi: Vec::new(),
                        };
                    }
                    t.proyeksi.extend(sisa.iter().map(|m| Proyeksi::Muatan(*m)));
                    t.rujukan()
                }
                (Ikatan::Pindah, _) => ambil_muatan(&mut isi, &i.jalur),
                (Ikatan::Salin, _) => muatan_di(&isi, &i.jalur, salin).unwrap_or(Nilai::Kosong),
                // Isi sebuah kotak dipegang bersama, bukan disalin ke slot.
                _ => muatan_mentah(&isi, &i.jalur, Nilai::clone).unwrap_or(Nilai::Kosong),
            };
            self.ikat(i.slot, v);
        }
        Ok(())
    }

    // ---- penyajian REPL --------------------------------------------------
}

/// `f` atas nilai di `jalur` di dalam `v`.
#[inline]
fn muatan_di<R>(v: &Nilai, jalur: &[usize], f: impl FnOnce(&Nilai) -> R) -> Option<R> {
    muatan_mentah(v, jalur, |v| match v {
        Nilai::Kotak(c) => c.try_borrow().ok().map(|v| f(&v)),
        v => Some(f(v)),
    })?
}

/// Seperti [`muatan_di`], tetapi muatan yang dikotakkan diberikan sebagai
/// kotaknya.
fn muatan_mentah<R>(mut v: &Nilai, mut jalur: &[usize], f: impl FnOnce(&Nilai) -> R) -> Option<R> {
    while let Some((i, sisa)) = jalur.split_first() {
        match v {
            Nilai::Varian {
                muatan: Some(m), ..
            } => v = m.get(*i)?,
            // Sebanyak-banyaknya sedalam polanya.
            Nilai::Kotak(c) => return muatan_mentah(&*c.try_borrow().ok()?, jalur, f),
            _ => return None,
        }
        jalur = sisa;
    }
    Some(f(v))
}

/// Pindahkan nilai di `jalur` keluar dari `v`; disalin hanya bila masih ada
/// pemegang lain.
fn ambil_muatan(v: &mut Nilai, jalur: &[usize]) -> Nilai {
    let Some((i, sisa)) = jalur.split_first() else {
        return std::mem::replace(v, Nilai::Kosong);
    };
    let sendiri = match v {
        Nilai::Varian {
            muatan: Some(m), ..
        } => Rc::get_mut(m),
        _ => None,
    };
    match sendiri {
        Some(isi) => isi
            .get_mut(*i)
            .map_or(Nilai::Kosong, |v| ambil_muatan(v, sisa)),
        None => muatan_mentah(v, jalur, Nilai::clone).unwrap_or(Nilai::Kosong),
    }
}

/// Tujuan nilai `v` di sebuah simpul. `None` bila jenis nilainya lain.
#[inline]
fn pilih_tuju(uji: &TabelUji, v: &Nilai) -> Option<Tuju> {
    fn di<K>(p: &[(K, Tuju)], lain: Tuju, urut: impl FnMut(&(K, Tuju)) -> Ordering) -> Tuju {
        p.binary_search_by(urut).map_or(lain, |i| p[i].1)
    }
    Some(match (uji, v) {
        (TabelUji::Varian(t), Nilai::Varian { indeks, .. }) => *t.get(*indeks)?,
        (TabelUji::VarianJarang(p, lain), Nilai::Varian { indeks, .. }) => {
            di(p, *lain, |(k, _)| k.cmp(indeks))
        }
        (TabelUji::Bulat(p, lain), Nilai::Bulat(v)) => di(p, *lain, |(k, _)| k.cmp(v)),
        (TabelUji::Log(t), Nilai::Log(b)) => t[usize::from(*b)],
        (TabelUji::Teks(p, lain), Nilai::Teks(t)) => {
            let t = t.byte();
            di(p, *lain, |(k, _)| k.as_bytes().cmp(&t))
        }
        _ => return None,
    })
}
