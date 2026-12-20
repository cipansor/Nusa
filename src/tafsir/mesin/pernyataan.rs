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
                let v = self.eks(nilai)?;
                self.ikat(*slot, salin(&v));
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
                        let v = self.eks(nilai)?;
                        self.tulis_var(*slot, salin(&v))?;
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
                let v = self.eks(nilai)?;
                self.tulis_var(*slot, salin(&v))?;
            }
            S::TugasIndeks {
                dasar,
                indeks,
                nilai,
                baris,
            } => {
                let v = self.eks(nilai)?;
                let v = salin(&v);
                let w = self.eks(dasar)?;
                let i = self.eks_i(indeks)?;
                self.tulis_unsur(&w, i, v, *baris)?;
            }
            S::TugasMedan { tujuan, nilai } => {
                let v = self.eks(nilai)?;
                let v = salin(&v);
                self.tulis_medan(tujuan, v, true)?;
            }
            S::TugasTempat {
                tempat,
                nilai,
                baris,
            } => {
                let v = self.eks(nilai)?;
                let v = salin(&v);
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
                        let bytes: Vec<Nilai> = t.bytes().map(|b| Nilai::Bulat(b as i64)).collect();
                        (wadah(bytes), 0, t.len())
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
                    let tambahan = match pesan {
                        Some(p) => format!(": {}", p),
                        None => String::new(),
                    };
                    return Err(self.mati(format!(
                        "`tegas` gagal pada baris {}{}",
                        self.baris_lokal(*baris),
                        tambahan
                    )));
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
            S::Cocok {
                nilai,
                kasus,
                lainnya,
            } => {
                let v = self.eks(nilai)?;
                let Nilai::Varian {
                    nama,
                    indeks,
                    muatan,
                } = v
                else {
                    return Err(self.mati("`cocok` memerlukan nilai enumerasi"));
                };
                let sema = self.sema;
                let varian = sema
                    .enumerasi
                    .get(&*nama)
                    .and_then(|e| e.varian.get(indeks))
                    .map(String::as_str);
                for k in kasus.iter() {
                    if Some(&*k.varian) == varian {
                        if let Some(slot) = k.ikat {
                            match &muatan {
                                Some(m) => self.ikat(slot, salin(m)),
                                None => {
                                    return Err(self
                                        .mati(format!("varian `{}` tidak punya muatan", k.varian)))
                                }
                            }
                        }
                        return self.blok(&k.badan);
                    }
                }
                return match lainnya {
                    Some(b) => self.blok(b),
                    None => Err(self.mati("tidak ada `kasus` yang cocok")),
                };
            }
        }
        Ok(Aliran::Normal)
    }

    // ---- penyajian REPL --------------------------------------------------
}
