//! Tempat: membaca dan menulis variabel, medan, dan elemen, termasuk
//! lewat pinjaman (`Ref`/`RefTempat`) dan proyeksi bertingkat.

use super::*;

impl<'a> Mesin<'a> {
    pub(super) fn medan_idx(&self, struk: &str, medan: &str) -> Option<usize> {
        self.sema
            .struk
            .get(struk)
            .and_then(|s| s.indeks.get(medan).copied())
    }

    pub(super) fn nilai_p(&mut self, p: &P) -> Hasil<Nilai> {
        match &p.jenis {
            JenisP::Var(s) => self.baca_var(*s),
            JenisP::Medan { dasar, idx, nama } => {
                // Jalur cepat: medan langsung dari variabel struk.
                if let (JenisP::Var(s), Some(i)) = (&dasar.jenis, idx) {
                    match self.slot(*s)? {
                        Nilai::Struk { medan, .. } => {
                            return Ok(medan.get(*i).cloned().unwrap_or(Nilai::Kosong))
                        }
                        Nilai::Kotak(c) => {
                            if let Nilai::Struk { medan, .. } = &*pinjam(c)? {
                                return Ok(medan.get(*i).cloned().unwrap_or(Nilai::Kosong));
                            }
                        }
                        _ => {}
                    }
                }
                let w = self.nilai_p(dasar)?;
                match self.ikut_ref(w)? {
                    Nilai::Struk { nama: sn, medan } => {
                        match idx.or_else(|| self.medan_idx(&sn, nama)) {
                            Some(i) => Ok(medan.get(i).cloned().unwrap_or(Nilai::Kosong)),
                            None => {
                                Err(self
                                    .mati(format!("struk `{}` tidak punya medan `{}`", sn, nama)))
                            }
                        }
                    }
                    _ => Err(self.mati(format!("nilai bukan struk, tidak punya medan `{}`", nama))),
                }
            }
            JenisP::Indeks {
                dasar,
                indeks,
                baris,
                ulang,
                ..
            } => self.baca_indeks(dasar, *ulang, indeks, *baris),
            JenisP::Alamat(dasar) => {
                if dasar.stabil {
                    if let Some(t) = self.urai_tempat(dasar)? {
                        return Ok(if t.proyeksi.is_empty() {
                            Nilai::Ref(t.akar)
                        } else {
                            Nilai::RefTempat(TempatRef {
                                akar: t.akar,
                                proyeksi: t.proyeksi,
                            })
                        });
                    }
                }
                let s = self.sel_argumen(dasar)?;
                Ok(Nilai::Ref(s))
            }
            JenisP::Lain(e) => self.eks(e),
        }
    }

    pub(super) fn baca_indeks(
        &mut self,
        dasar: &P,
        ulang: bool,
        indeks: &E,
        baris: u32,
    ) -> Hasil<Nilai> {
        if let (JenisP::Var(s), true) = (&dasar.jenis, ulang) {
            let i = self.eks_i(indeks)?;
            // Wadah dibaca setelah indeks: indeks boleh memutasinya.
            return match self.slot(*s)? {
                Nilai::Larik(d) | Nilai::Daftar(d) => {
                    let isi = isi(d)?;
                    let idx = self.batas(i, isi.len(), baris)?;
                    Ok(isi.get(idx).cloned().unwrap_or(Nilai::Kosong))
                }
                Nilai::Kotak(c) => {
                    let c = c.clone();
                    self.unsur_sel(&c, i, baris)
                }
                v => {
                    let v = self.ikut_ref(v.clone())?;
                    self.unsur(&v, i, baris)
                }
            };
        }
        let (w, tempat) = if dasar.stabil && ulang {
            match self.urai_tempat(dasar)? {
                Some(t) => (None, Some(t)),
                None => (Some(self.nilai_p(dasar)?), None),
            }
        } else {
            (Some(self.nilai_p(dasar)?), None)
        };
        let i = self.eks_i(indeks)?;
        // Baca ulang setelah indeks dievaluasi: indeks boleh memutasi wadah.
        let w = match (tempat, w) {
            (Some(t), _) => self.baca_terurai(&t, baris)?,
            (None, Some(Nilai::RefTempat(t))) => self.baca_ref(&t, baris)?,
            (None, Some(w)) => w,
            (None, None) => Nilai::Kosong,
        };
        self.unsur(&w, i, baris)
    }

    /// Elemen ke-`i` dari wadah yang disimpan di sel `s`.
    pub(super) fn unsur_sel(&self, s: &Sel, i: i64, baris: u32) -> Hasil<Nilai> {
        {
            let b = self.pinjam(s)?;
            match &*b {
                Nilai::Larik(d) | Nilai::Daftar(d) => {
                    let isi = self.isi(d)?;
                    let idx = self.batas(i, isi.len(), baris)?;
                    return Ok(isi.get(idx).cloned().unwrap_or(Nilai::Kosong));
                }
                Nilai::Ref(_) | Nilai::RefTempat(_) => {}
                lain => return self.unsur(lain, i, baris),
            }
        }
        let w = self.baca_sel(s)?;
        let w = self.ikut_ref(w)?;
        self.unsur(&w, i, baris)
    }

    pub(super) fn batas(&self, i: i64, n: usize, baris: u32) -> Hasil<usize> {
        let ok = i >= 0 && (i as u128) < (n as u128);
        self.jaga(ok, 2, baris)?;
        Ok(if ok { i as usize } else { 0 })
    }

    pub(super) fn unsur(&self, wadah: &Nilai, i: i64, baris: u32) -> Hasil<Nilai> {
        match wadah {
            Nilai::Larik(d) | Nilai::Daftar(d) => {
                let isi = self.isi(d)?;
                let idx = self.batas(i, isi.len(), baris)?;
                Ok(isi.get(idx).cloned().unwrap_or(Nilai::Kosong))
            }
            Nilai::Irisan {
                data,
                mulai,
                panjang,
            } => {
                let idx = self.batas(i, *panjang, baris)?;
                Ok(self
                    .isi(data)?
                    .get(mulai + idx)
                    .cloned()
                    .unwrap_or(Nilai::Kosong))
            }
            Nilai::Teks(t) => {
                let idx = self.batas(i, t.len(), baris)?;
                Ok(Nilai::Bulat(
                    t.as_bytes().get(idx).copied().unwrap_or(0) as i64
                ))
            }
            Nilai::Ref(s) => {
                let dalam = self.pinjam(s)?.clone();
                self.unsur(&dalam, i, baris)
            }
            Nilai::RefTempat(t) => {
                let dalam = self.baca_ref(t, baris)?;
                self.unsur(&dalam, i, baris)
            }
            _ => Err(self.mati("nilai ini tidak dapat diindeks")),
        }
    }

    pub(super) fn panjang(&self, wadah: &Nilai) -> Hasil<i64> {
        Ok(match wadah {
            Nilai::Larik(d) | Nilai::Daftar(d) => self.isi(d)?.len() as i64,
            Nilai::Irisan { panjang, .. } => *panjang as i64,
            Nilai::Teks(t) => t.len() as i64,
            Nilai::Ref(s) => {
                let dalam = self.pinjam(s)?.clone();
                self.panjang(&dalam)?
            }
            Nilai::RefTempat(t) => {
                let dalam = self.baca_ref(t, 0).unwrap_or(Nilai::Kosong);
                self.panjang(&dalam)?
            }
            _ => 0,
        })
    }

    /// Uraikan tempat stabil menjadi akar dan proyeksi yang sudah
    /// dievaluasi, sehingga pembacaan ulang tidak menjalankan indeks lagi.
    pub(super) fn urai_tempat(&mut self, p: &P) -> Hasil<Option<Terurai>> {
        self.urai(p, false)
    }

    /// Seperti `urai_tempat`, tetapi juga untuk tempat tak stabil (elemen
    /// `Daftar`): aman untuk penulisan seketika karena tidak ada rujukan
    /// yang disimpan melewati pernyataan.
    pub(super) fn urai_tulis(&mut self, p: &P) -> Hasil<Option<Terurai>> {
        self.urai(p, true)
    }

    pub(super) fn urai(&mut self, p: &P, tulis: bool) -> Hasil<Option<Terurai>> {
        if !p.stabil && !tulis {
            return Ok(None);
        }
        match &p.jenis {
            JenisP::Var(s) => Ok(Some(Terurai {
                akar: self.sel_var(*s)?,
                proyeksi: Vec::new(),
            })),
            JenisP::Medan { dasar, idx, .. } => {
                let Some(mut t) = self.urai(dasar, tulis)? else {
                    return Ok(None);
                };
                let Some(i) = idx else {
                    return Ok(None);
                };
                t.proyeksi.push(Proyeksi::Medan(*i));
                Ok(Some(t))
            }
            JenisP::Alamat(dasar) => self.urai(dasar, tulis),
            JenisP::Indeks {
                dasar,
                indeks,
                baris_indeks,
                ..
            } => {
                let Some(mut t) = self.urai(dasar, tulis)? else {
                    return Ok(None);
                };
                let i = self.eks_i(indeks)?;
                let wadah = self.baca_terurai(&t, *baris_indeks)?;
                let n = self.panjang(&wadah)?.max(0) as usize;
                self.batas(i, n, *baris_indeks)?;
                t.proyeksi.push(Proyeksi::Indeks(i));
                Ok(Some(t))
            }
            JenisP::Lain(_) => Ok(None),
        }
    }

    pub(super) fn baca_terurai(&self, t: &Terurai, baris: u32) -> Hasil<Nilai> {
        let v = self.baca_sel(&t.akar)?;
        let v = self.baca_proyeksi_dalam(v, &t.proyeksi, baris)?;
        self.ikut_ref(v)
    }

    pub(super) fn baca_ref(&self, t: &TempatRef, baris: u32) -> Hasil<Nilai> {
        let v = self.baca_sel(&t.akar)?;
        let v = self.baca_proyeksi_dalam(v, &t.proyeksi, baris)?;
        self.ikut_ref(v)
    }

    pub(super) fn baca_proyeksi_dalam(
        &self,
        mut v: Nilai,
        proyeksi: &[Proyeksi],
        baris: u32,
    ) -> Hasil<Nilai> {
        for p in proyeksi {
            v = match p {
                Proyeksi::Medan(i) => match self.ikut_ref(v)? {
                    Nilai::Struk { medan, .. } => medan.get(*i).cloned().unwrap_or(Nilai::Kosong),
                    _ => return Err(self.mati("nilai bukan struk saat membaca tempat")),
                },
                Proyeksi::Indeks(i) => self.unsur(&v, *i, baris)?,
            };
        }
        Ok(v)
    }

    /// Nilai untuk disimpan dari tempat bertipe rujukan.
    pub(super) fn simpan(&mut self, p: &P) -> Hasil<Nilai> {
        match &p.jenis {
            JenisP::Var(s) => {
                let isi = match self.slot(*s)? {
                    Nilai::Kotak(c) => pinjam(c)?.clone(),
                    v => v.clone(),
                };
                Ok(match isi {
                    Nilai::Ref(_) | Nilai::RefTempat(_) => isi,
                    // Parameter rujukan diikat langsung ke sel target.
                    _ => Nilai::Ref(self.sel_var(*s)?),
                })
            }
            JenisP::Medan { .. } | JenisP::Indeks { .. } if p.stabil => {
                match self.urai_tempat(p)? {
                    Some(t) => {
                        let akar = self.baca_sel(&t.akar)?;
                        let v = self.baca_proyeksi_dalam(akar, &t.proyeksi, 0)?;
                        Ok(match v {
                            Nilai::Ref(_) | Nilai::RefTempat(_) => v,
                            _ => Nilai::RefTempat(TempatRef {
                                akar: t.akar,
                                proyeksi: t.proyeksi,
                            }),
                        })
                    }
                    None => self.nilai_p(p),
                }
            }
            _ => self.nilai_p(p),
        }
    }

    /// Sel sebuah argumen rujukan: memakai sel asal sehingga penulisan di
    /// dalam fungsi terlihat oleh pemanggil.
    pub(super) fn sel_argumen(&mut self, p: &P) -> Hasil<Sel> {
        match &p.jenis {
            JenisP::Alamat(dasar) => {
                if dasar.stabil {
                    if let Some(t) = self.urai_tempat(dasar)? {
                        if !t.proyeksi.is_empty() {
                            return Ok(sel(Nilai::RefTempat(TempatRef {
                                akar: t.akar,
                                proyeksi: t.proyeksi,
                            })));
                        }
                        return Ok(t.akar);
                    }
                }
                match &dasar.jenis {
                    JenisP::Var(s) => self.sel_var(*s),
                    _ => Ok(sel(self.nilai_p(dasar)?)),
                }
            }
            JenisP::Var(s) => {
                let isi = match self.slot(*s)? {
                    Nilai::Kotak(c) => pinjam(c)?.clone(),
                    v => v.clone(),
                };
                match isi {
                    Nilai::Ref(d) => Ok(d),
                    Nilai::RefTempat(t) if t.proyeksi.is_empty() => Ok(t.akar),
                    _ => self.sel_var(*s),
                }
            }
            _ => Ok(match self.nilai_p(p)? {
                Nilai::Ref(s) => s,
                Nilai::RefTempat(t) => sel(Nilai::RefTempat(t)),
                lain => sel(lain),
            }),
        }
    }

    pub(super) fn akar_tulis(&self, s: &Sel) -> Hasil<Sel> {
        let mut s = s.clone();
        for _ in 0..64 {
            let v = self.pinjam(&s)?.clone();
            match v {
                Nilai::Ref(d) => s = d,
                Nilai::RefTempat(t) if t.proyeksi.is_empty() => s = t.akar,
                Nilai::RefTempat(_) => {
                    return Err(self.mati("tidak dapat menulis menembus rujukan bersarang"))
                }
                _ => return Ok(s),
            }
        }
        Err(self.mati("rantai rujukan terlalu panjang"))
    }

    pub(super) fn tulis_proyeksi(
        &self,
        wadah: Nilai,
        proyeksi: &[Proyeksi],
        v: Nilai,
        baris: u32,
    ) -> Hasil<Nilai> {
        let Some((p, sisa)) = proyeksi.split_first() else {
            return Ok(v);
        };
        match wadah {
            Nilai::Ref(s) => {
                let dalam = self.pinjam(&s)?.clone();
                let baru = self.tulis_proyeksi(dalam, proyeksi, v, baris)?;
                *self.pinjam_ubah(&s)? = baru.clone();
                Ok(baru)
            }
            Nilai::RefTempat(mut t) => {
                t.proyeksi.extend_from_slice(proyeksi);
                self.tulis_ref(&t, v, baris)?;
                self.baca_ref(&t, baris)
            }
            Nilai::Struk { nama, mut medan } => {
                let Proyeksi::Medan(i) = p else {
                    return Err(self.mati("indeks pada struk tidak didukung"));
                };
                if let Some(slot) = medan.get_mut(*i) {
                    let anak = std::mem::replace(slot, Nilai::Kosong);
                    *slot = self.tulis_proyeksi(anak, sisa, v, baris)?;
                }
                Ok(Nilai::Struk { nama, medan })
            }
            Nilai::Larik(d) => {
                let Proyeksi::Indeks(i) = p else {
                    return Err(self.mati("medan pada larik tidak didukung"));
                };
                self.tulis_proyeksi_wadah(&d, *i, sisa, v, baris)?;
                Ok(Nilai::Larik(d))
            }
            Nilai::Daftar(d) => {
                let Proyeksi::Indeks(i) = p else {
                    return Err(self.mati("medan pada daftar tidak didukung"));
                };
                self.tulis_proyeksi_wadah(&d, *i, sisa, v, baris)?;
                Ok(Nilai::Daftar(d))
            }
            Nilai::Irisan {
                data,
                mulai,
                panjang,
            } => {
                let Proyeksi::Indeks(i) = p else {
                    return Err(self.mati("medan pada irisan tidak didukung"));
                };
                let idx = self.batas(*i, panjang, baris)?;
                let anak = self
                    .isi(&data)?
                    .get(mulai + idx)
                    .cloned()
                    .unwrap_or(Nilai::Kosong);
                let baru = self.tulis_proyeksi(anak, sisa, v, baris)?;
                if let Some(slot) = self.isi_ubah(&data)?.get_mut(mulai + idx) {
                    *slot = baru;
                }
                Ok(Nilai::Irisan {
                    data,
                    mulai,
                    panjang,
                })
            }
            _ => Err(self.mati("tempat ini tidak dapat ditulis")),
        }
    }

    pub(super) fn tulis_proyeksi_wadah(
        &self,
        d: &Wadah,
        i: i64,
        sisa: &[Proyeksi],
        v: Nilai,
        baris: u32,
    ) -> Hasil<()> {
        let n = self.isi(d)?.len();
        let idx = self.batas(i, n, baris)?;
        let anak = self.isi(d)?.get(idx).cloned().unwrap_or(Nilai::Kosong);
        let baru = self.tulis_proyeksi(anak, sisa, v, baris)?;
        if let Some(slot) = self.isi_ubah(d)?.get_mut(idx) {
            *slot = baru;
        }
        Ok(())
    }

    pub(super) fn tulis_ref(&self, t: &TempatRef, v: Nilai, baris: u32) -> Hasil<()> {
        let akar = self.akar_tulis(&t.akar)?;
        let wadah = self.baca_sel(&akar)?;
        let baru = self.tulis_proyeksi(wadah, &t.proyeksi, v, baris)?;
        self.tulis_sel(&akar, baru)
    }

    pub(super) fn tulis_unsur(&self, wadah: &Nilai, i: i64, v: Nilai, baris: u32) -> Hasil<()> {
        match wadah {
            Nilai::Larik(d) | Nilai::Daftar(d) => {
                let n = self.isi(d)?.len();
                let idx = self.batas(i, n, baris)?;
                if let Some(slot) = self.isi_ubah(d)?.get_mut(idx) {
                    *slot = v;
                }
                Ok(())
            }
            Nilai::Irisan {
                data,
                mulai,
                panjang,
            } => {
                let idx = self.batas(i, *panjang, baris)?;
                if let Some(slot) = self.isi_ubah(data)?.get_mut(mulai + idx) {
                    *slot = v;
                }
                Ok(())
            }
            Nilai::Ref(s) => {
                let dalam = self.pinjam(s)?.clone();
                self.tulis_unsur(&dalam, i, v, baris)
            }
            Nilai::RefTempat(t) => {
                let mut t = t.clone();
                t.proyeksi.push(Proyeksi::Indeks(i));
                self.tulis_ref(&t, v, baris)
            }
            _ => Err(self.mati("nilai ini tidak dapat diindeks")),
        }
    }

    /// Penugasan medan `dasar.nama = v` beserta tulis-balik ke tempat dasar.
    pub(super) fn tulis_medan(&mut self, t: &TulisMedan, v: Nilai, pernyataan: bool) -> Hasil<()> {
        let mut w = self.eks(&t.dasar)?;
        let mut berubah = false;
        if let Nilai::Struk { nama: sn, medan } = &mut w {
            if let Some(idx) = t.idx.or_else(|| self.medan_idx(sn, &t.nama)) {
                if let Some(slot) = medan.get_mut(idx) {
                    *slot = v;
                    berubah = true;
                }
            }
        }
        // Pernyataan tingkat atas hanya menulis balik bila medan ditemukan;
        // tingkat bersarang selalu menulis balik (seperti penafsir lama).
        if pernyataan && !berubah {
            return Ok(());
        }
        match &t.balik {
            TulisP::Var(s) => self.tulis_var(*s, w),
            TulisP::Medan(dalam) => self.tulis_medan(dalam, w, false),
            TulisP::Abaikan => Ok(()),
        }
    }

    // ---- pemanggilan -----------------------------------------------------
}
