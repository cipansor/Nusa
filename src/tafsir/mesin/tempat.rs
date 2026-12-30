//! Tempat: membaca dan menulis variabel, medan, dan elemen, termasuk
//! lewat pinjaman (`Ref`/`RefTempat`) dan proyeksi bertingkat.

use super::*;

/// Jalur yang lebih panjang dari ini dimulai lagi dari `Daftar` yang
/// dilewatinya, supaya rujukan ke simpul yang dalam di sebuah pohon tidak
/// menyimpan jalur dari akarnya.
const JALUR_PANJANG: usize = 4;

/// Elemen ke-`i` dari `wadah`, yang berada di `t`.
fn lanjutkan(mut t: TempatRef, wadah: Nilai, i: i64) -> TempatRef {
    if t.proyeksi.len() >= JALUR_PANJANG && matches!(wadah, Nilai::Daftar(_) | Nilai::Peta(_)) {
        // Pegangan wadahnya cukup: isinya dipakai bersama.
        t = TempatRef {
            akar: sel(wadah),
            proyeksi: Vec::with_capacity(1),
        };
    }
    t.proyeksi.push(Proyeksi::Indeks(i));
    t
}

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
            JenisP::Medan {
                dasar, idx, nama, ..
            } => {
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
            JenisP::Kunci {
                peta, kunci, baris, ..
            } => {
                let (p, i) = self.letak_kunci(peta, kunci)?;
                let Some(i) = i else {
                    return Err(self.pelanggaran(11, *baris));
                };
                let nilai = isi(&p.nilai)?;
                Ok(nilai.get(i).cloned().unwrap_or(Nilai::Kosong))
            }
            JenisP::Alamat(dasar) => {
                // Elemen `Daftar` pun aman dirujuk: daftarnya terkunci
                // selama dipinjam, jadi elemennya tidak berpindah.
                if let Some(t) = self.urai_tulis(dasar)? {
                    return Ok(t.rujukan());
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
            (Some(t), _) => self.baca_ref(&t, baris)?,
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
                Nilai::Ref(_) | Nilai::RefTempat(_) | Nilai::Kotak(_) => {}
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
            // `i` letak yang ditemukan `urai`.
            Nilai::Peta(p) => {
                let isi = self.isi(&p.nilai)?;
                Ok(isi.get(i as usize).cloned().unwrap_or(Nilai::Kosong))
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
                Ok(Nilai::Bulat(t.ke(idx) as i64))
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
            Nilai::Peta(p) => self.tabel(p)?.panjang() as i64,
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
    pub(super) fn urai_tempat(&mut self, p: &P) -> Hasil<Option<TempatRef>> {
        self.urai(p, false)
    }

    /// Seperti `urai_tempat`, tetapi juga untuk tempat tak stabil (elemen
    /// `Daftar`): aman untuk penulisan seketika dan untuk peminjaman, karena
    /// daftarnya tidak dapat berubah panjang sementara itu.
    pub(super) fn urai_tulis(&mut self, p: &P) -> Hasil<Option<TempatRef>> {
        self.urai(p, true)
    }

    pub(super) fn urai(&mut self, p: &P, tulis: bool) -> Hasil<Option<TempatRef>> {
        if !p.stabil && !tulis {
            return Ok(None);
        }
        match &p.jenis {
            JenisP::Var(s) => Ok(Some(TempatRef {
                akar: self.sel_var(*s)?,
                proyeksi: Vec::new(),
            })),
            JenisP::Medan {
                dasar,
                idx,
                rujukan,
                ..
            } => {
                let Some(mut t) = self.urai(dasar, tulis)? else {
                    return Ok(None);
                };
                let Some(i) = idx else {
                    return Ok(None);
                };
                if *rujukan {
                    self.tembus(&mut t)?;
                }
                t.proyeksi.push(Proyeksi::Medan(*i));
                Ok(Some(t))
            }
            JenisP::Alamat(dasar) => self.urai(dasar, tulis),
            JenisP::Indeks {
                dasar,
                indeks,
                baris_indeks,
                rujukan,
                ..
            } => {
                let Some(mut t) = self.urai(dasar, tulis)? else {
                    return Ok(None);
                };
                let i = self.eks_i(indeks)?;
                if *rujukan {
                    self.tembus(&mut t)?;
                }
                let wadah = self.baca_ref(&t, *baris_indeks)?;
                let n = self.panjang(&wadah)?.max(0) as usize;
                self.batas(i, n, *baris_indeks)?;
                Ok(Some(lanjutkan(t, wadah, i)))
            }
            JenisP::Kunci {
                peta,
                kunci,
                baris,
                rujukan,
            } => {
                let Some(mut t) = self.urai(peta, tulis)? else {
                    return Ok(None);
                };
                let k = self.eks(kunci)?;
                if *rujukan {
                    self.tembus(&mut t)?;
                }
                let wadah = self.baca_ref(&t, *baris)?;
                let p = self.sebagai_peta(wadah)?;
                let Some(i) = self.cari_kunci(&p, &k)?.1 else {
                    return Err(self.pelanggaran(11, *baris));
                };
                Ok(Some(lanjutkan(t, Nilai::Peta(p), i as i64)))
            }
            JenisP::Lain(_) => Ok(None),
        }
    }

    /// Bila tempat `t` berisi rujukan, lanjutkan ke tujuannya. Tanpa ini
    /// rujukan menunjuk rujukan lain, dan fungsi rekursif yang meminjam bagian
    /// dari parameternya membentuk rantai sepanjang kedalamannya.
    fn tembus(&self, t: &mut TempatRef) -> Hasil<()> {
        let mut v = match t.proyeksi.is_empty() {
            true => self.pinjam(&t.akar)?.clone(),
            false => {
                let akar = self.baca_sel(&t.akar)?;
                self.baca_proyeksi_dalam(akar, &t.proyeksi, 0)?
            }
        };
        loop {
            v = match v {
                Nilai::Ref(d) => {
                    let isi = self.pinjam(&d)?.clone();
                    *t = TempatRef {
                        akar: d,
                        proyeksi: Vec::new(),
                    };
                    isi
                }
                Nilai::RefTempat(r) => {
                    *t = r;
                    return Ok(());
                }
                _ => return Ok(()),
            }
        }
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
                Proyeksi::Muatan(i) => match self.ikut_ref(v)? {
                    Nilai::Varian {
                        muatan: Some(m), ..
                    } => m.get(*i).cloned().unwrap_or(Nilai::Kosong),
                    _ => return Err(self.mati("varian ini tidak punya muatan")),
                },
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
                            _ => Nilai::RefTempat(t),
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
                if let Some(t) = self.urai_tulis(dasar)? {
                    return Ok(match t.proyeksi.is_empty() {
                        true => t.akar,
                        false => sel(Nilai::RefTempat(t)),
                    });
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

    /// Tulis `v` ke `t` menembus `proyeksi`, langsung di penyimpanannya:
    /// biayanya sebanding panjang jalur, bukan ukuran struk yang dilewati.
    fn tulis_di(&self, t: &mut Nilai, proyeksi: &[Proyeksi], v: Nilai, baris: u32) -> Hasil<()> {
        let Some((p, sisa)) = proyeksi.split_first() else {
            return match t {
                // Rujukan tidak pernah diganti: yang ditulis isinya.
                Nilai::Ref(s) | Nilai::Kotak(s) => {
                    let s = s.clone();
                    let mut dalam = self.pinjam_ubah(&s)?;
                    self.tulis_di(&mut dalam, proyeksi, v, baris)
                }
                Nilai::RefTempat(r) => self.tulis_ref(r, v, baris),
                _ => {
                    *t = v;
                    Ok(())
                }
            };
        };
        let (data, mulai, i, panjang) = match (&mut *t, p) {
            (Nilai::Ref(s) | Nilai::Kotak(s), _) => {
                let s = s.clone();
                let mut dalam = self.pinjam_ubah(&s)?;
                return self.tulis_di(&mut dalam, proyeksi, v, baris);
            }
            (Nilai::RefTempat(r), _) => {
                let mut r = r.clone();
                r.proyeksi.extend_from_slice(proyeksi);
                return self.tulis_ref(&r, v, baris);
            }
            (Nilai::Struk { medan: isi, .. }, Proyeksi::Medan(i))
            | (
                Nilai::Varian {
                    muatan: Some(isi), ..
                },
                Proyeksi::Muatan(i),
            ) => {
                return match Rc::make_mut(isi).get_mut(*i) {
                    Some(anak) => self.tulis_di(anak, sisa, v, baris),
                    None => Ok(()),
                };
            }
            (Nilai::Larik(d) | Nilai::Daftar(d), Proyeksi::Indeks(i)) => {
                let n = self.isi(d)?.len();
                (&*d, 0, *i, n)
            }
            (Nilai::Peta(p), Proyeksi::Indeks(i)) => {
                let n = self.isi(&p.nilai)?.len();
                (&p.nilai, 0, *i, n)
            }
            (
                Nilai::Irisan {
                    data,
                    mulai,
                    panjang,
                },
                Proyeksi::Indeks(i),
            ) => (&*data, *mulai, *i, *panjang),
            _ => return Err(self.mati("tempat ini tidak dapat ditulis")),
        };
        let idx = self.batas(i, panjang, baris)?;
        match self.isi_ubah(data)?.get_mut(mulai + idx) {
            Some(anak) => self.tulis_di(anak, sisa, v, baris),
            None => Ok(()),
        }
    }

    pub(super) fn tulis_ref(&self, t: &TempatRef, v: Nilai, baris: u32) -> Hasil<()> {
        let (mut akar, mut proyeksi) = (t.akar.clone(), t.proyeksi.clone());
        for _ in 0..64 {
            let lanjut = match &*self.pinjam(&akar)? {
                Nilai::Ref(d) => d.clone(),
                Nilai::RefTempat(r) => {
                    proyeksi.splice(0..0, r.proyeksi.iter().cloned());
                    r.akar.clone()
                }
                _ => break,
            };
            akar = lanjut;
        }
        let mut isi = self.pinjam_ubah(&akar)?;
        self.tulis_di(&mut isi, &proyeksi, v, baris)
    }

    /// `x = v` dengan `x` rujukan: isinya diganti di tempatnya.
    pub(super) fn tulis_isi(&mut self, slot: u32, v: Nilai) -> Hasil<()> {
        let c = match self.slot(slot)? {
            Nilai::Kotak(c) | Nilai::Ref(c) => {
                let mut isi = pinjam_ubah(c)?;
                if !matches!(*isi, Nilai::Ref(_) | Nilai::RefTempat(_)) {
                    *isi = v;
                    return Ok(());
                }
                c.clone()
            }
            Nilai::RefTempat(r) => return self.tulis_ref(r, v, 0),
            _ => return Err(self.mati("penugasan lewat rujukan memerlukan rujukan")),
        };
        let t = TempatRef {
            akar: c,
            proyeksi: Vec::new(),
        };
        self.tulis_ref(&t, v, 0)
    }

    /// `x.a.b = v` dengan akar variabel: ditulis langsung di slotnya, atau di
    /// tempat yang dipinjam bila `x` rujukan.
    #[inline(never)]
    pub(super) fn tulis_medan(&mut self, slot: u32, jalur: &[Proyeksi], v: Nilai) -> Hasil<()> {
        let akar = match self.slot(slot)? {
            Nilai::Kotak(c) | Nilai::Ref(c) => c.clone(),
            Nilai::RefTempat(r) => {
                let mut r = r.clone();
                r.proyeksi.extend_from_slice(jalur);
                return self.tulis_ref(&r, v, 0);
            }
            _ => {
                let mut isi = std::mem::replace(self.slot_ubah(slot)?, Nilai::Kosong);
                let hasil = self.tulis_di(&mut isi, jalur, v, 0);
                *self.slot_ubah(slot)? = isi;
                return hasil;
            }
        };
        let t = TempatRef {
            akar,
            proyeksi: jalur.to_vec(),
        };
        self.tulis_ref(&t, v, 0)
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
}
