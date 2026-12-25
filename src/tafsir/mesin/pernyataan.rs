//! Eksekusi pernyataan dan blok.

use super::*;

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
                let t = TempatRef {
                    akar: t.akar,
                    proyeksi: t.proyeksi,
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
                wadah: sumber,
                badan,
            } => {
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
                            self.ikat(*slot, Nilai::Bulat(t.ke(i) as i64));
                            match self.blok(badan)? {
                                Aliran::Henti => break,
                                Aliran::Kembali(v) => return Ok(Aliran::Kembali(v)),
                                _ => {}
                            }
                        }
                        return Ok(Aliran::Normal);
                    }
                    _ => return Err(self.mati("nilai ini tidak dapat diulang")),
                };
                for i in 0..panjang {
                    self.langkah()?;
                    let el = self
                        .isi(&data)?
                        .get(mulai + i)
                        .cloned()
                        .unwrap_or(Nilai::Kosong);
                    self.ikat(*slot, el);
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
                    let mut uraian =
                        format!("`tegas` gagal pada baris {}", self.baris_lokal(*baris))
                            .into_bytes();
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
        let Nilai::Varian { indeks, muatan, .. } = self.ikut_ref(asal)? else {
            return Err(self.mati("`cocok` memerlukan nilai enumerasi"));
        };
        let kasus = k.tabel.get(indeks).and_then(|i| *i);
        match kasus.and_then(|i| k.isi.get(i as usize)) {
            Some((ikat, isi)) => {
                if let (false, Some(m)) = (ikat.is_empty(), muatan) {
                    self.ikat_muatan(ikat, m, rujukan, k.akar)?;
                }
                Ok(isi)
            }
            None => match &k.lainnya {
                Some(b) => Ok(b),
                None => Err(self.mati("tidak ada `kasus` yang cocok")),
            },
        }
    }

    #[inline(never)]
    fn ikat_muatan(
        &mut self,
        ikat: &[IkatMuatan],
        mut muatan: Rc<Vec<Nilai>>,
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
                    t.proyeksi.push(Proyeksi::Muatan(i.indeks));
                    Nilai::RefTempat(t)
                }
                (cara, _) => match muatan.get(i.indeks) {
                    Some(m) if cara == Ikatan::Salin => salin(m),
                    Some(m) if cara != Ikatan::Pindah => m.clone(),
                    // Diambil bila tidak ada pemegang lain.
                    Some(_) => match Rc::get_mut(&mut muatan) {
                        Some(isi) => std::mem::replace(&mut isi[i.indeks], Nilai::Kosong),
                        None => muatan[i.indeks].clone(),
                    },
                    None => Nilai::Kosong,
                },
            };
            self.ikat(i.slot, v);
        }
        Ok(())
    }

    // ---- penyajian REPL --------------------------------------------------
}
