//! Panggilan fungsi (bingkai, parameter, irisan) dan fungsi bawaan.

use super::*;

impl<'a> Mesin<'a> {
    pub(super) fn panggil(&mut self, fi: u32, args: &[Arg], kurang: bool) -> Hasil<Nilai> {
        let kode = self.kode;
        let Some(f) = kode.fungsi.get(fi as usize) else {
            return Err(self.mati("fungsi tidak ditemukan"));
        };
        self.masuki(f, None, |m, baru| m.isi_param(f, args, baru, kurang))
    }

    /// Jalankan `f` di bingkai baru yang parameternya diisi `isi`. `asing`:
    /// kode pemilik `f` bila bukan kode yang sedang berjalan.
    #[inline(always)]
    pub(super) fn masuki(
        &mut self,
        f: &Fungsi,
        asing: Option<&Rc<Kode>>,
        isi: impl FnOnce(&mut Self, usize) -> Hasil<()>,
    ) -> Hasil<Nilai> {
        self.langkah()?;
        if self.kedalaman + 1 >= KEDALAMAN_MAKS
            || self.alas.saturating_sub(alamat_tumpukan()) > self.anggaran
        {
            return Err(self.mati("rekursi terlalu dalam"));
        }
        self.kedalaman += 1;
        let baru = self.bingkai.len();
        self.bingkai
            .resize(baru + f.jumlah_slot as usize, Nilai::Kosong);
        let mut h = isi(self, baru);
        if h.is_ok() {
            let lama = self.dasar;
            self.dasar = baru;
            // `takaman` bersifat leksikal (sama dengan backend LLVM): badan
            // fungsi yang dipanggil dari dalam blok `takaman` tetap dijaga.
            let takaman = std::mem::take(&mut self.takaman);
            let hasil = match asing {
                None => self.blok(&f.badan),
                Some(kode) => self.blok_asing(kode, &f.badan),
            };
            self.takaman = takaman;
            h = match hasil {
                Ok(Aliran::Kembali(v)) => {
                    self.dasar = lama;
                    self.bingkai.truncate(baru);
                    self.kedalaman -= 1;
                    return Ok(v);
                }
                Ok(_) => Ok(()),
                Err(e) => Err(e),
            };
            self.dasar = lama;
        }
        self.bingkai.truncate(baru);
        self.kedalaman -= 1;
        h.map(|_| Nilai::Kosong)
    }

    pub(super) fn isi_param(
        &mut self,
        f: &Fungsi,
        args: &[Arg],
        baru: usize,
        kurang: bool,
    ) -> Hasil<()> {
        let mut ada_closure = false;
        for (i, arg) in args.iter().enumerate() {
            if let Arg::Closure(_) = arg {
                ada_closure = true;
                continue;
            }
            let s = self.nilai_argumen(arg)?;
            if let Some(slot) = self.bingkai.get_mut(baru + i) {
                *slot = s;
            }
        }
        if ada_closure {
            for (i, arg) in args.iter().enumerate() {
                if let Arg::Closure(b) = arg {
                    self.bingkai[baru + i] = self.closure_baru(b)?;
                }
            }
        }
        if kurang {
            return Err(self.mati(format!(
                "`{}` memerlukan {} argumen",
                f.nama,
                f.params.len()
            )));
        }
        Ok(())
    }

    #[inline]
    pub(super) fn nilai_argumen(&mut self, arg: &Arg) -> Hasil<Nilai> {
        let (e, irisan) = match arg {
            Arg::Sel(p) => return Ok(Nilai::Kotak(self.sel_argumen(p)?)),
            Arg::Closure(b) => return self.closure_baru(b),
            Arg::Nilai { e, irisan } => (e, *irisan),
        };
        let mut v = self.eks(e)?;
        if !irisan {
            miliki(&mut v);
            return Ok(v);
        }
        // Larik yang diteruskan sebagai nilai disalin, sama seperti kode
        // terkompilasi; `&d` / `&a` berbagi wadah pemiliknya tanpa salinan.
        let v = match v {
            Nilai::Larik(_) => {
                miliki(&mut v);
                v
            }
            lain => self.ikut_ref(lain)?,
        };
        Ok(match v {
            Nilai::Larik(d) | Nilai::Daftar(d) => {
                let panjang = self.isi(&d)?.len();
                Nilai::Irisan {
                    data: d,
                    mulai: 0,
                    panjang,
                }
            }
            lain => lain,
        })
    }

    pub(super) fn sel_daftar(&self, c: &Sel, nama: &str) -> Hasil<Wadah> {
        let v = self.baca_sel(c)?;
        match self.ikut_ref(v)? {
            Nilai::Daftar(d) => Ok(d),
            _ => Err(self.mati(format!("`{}` memerlukan `Daftar<T>`", nama))),
        }
    }

    pub(super) fn bawaan(&mut self, b: &Bawaan) -> Hasil<Nilai> {
        match b {
            Bawaan::Cetak { baris_baru, args } => {
                for (e, s) in args.iter() {
                    let v = self.eks(e)?;
                    if !self.senyap {
                        let v = self.baca(&v)?;
                        let nama = match &v {
                            Nilai::Varian { nama, indeks, .. } => {
                                Some(self.nama_varian(nama, *indeks))
                            }
                            _ => None,
                        };
                        sajian::tulis_nilai(self.keluar.buf(), &v, *s, nama.as_deref());
                    }
                }
                if !self.senyap {
                    if *baris_baru {
                        self.keluar.tulis(b"\n");
                    }
                    self.keluar.selesai_satu();
                }
                Ok(Nilai::Kosong)
            }
            Bawaan::Panjang(e) => {
                let w = self.eks(e)?;
                Ok(Nilai::Bulat(self.panjang(&w)?))
            }
            Bawaan::Ambil {
                wadah,
                ulang,
                indeks,
                baris,
            } => self.baca_indeks(wadah, *ulang, indeks, *baris),
            Bawaan::Daftar => Ok(Nilai::Daftar(wadah(Vec::new()))),
            Bawaan::Peta => Ok(Nilai::Peta(Peta::baru())),
            Bawaan::Kunci {
                apa,
                wadah,
                kunci,
                baris,
            } => self.pakai_kunci(*apa, wadah, kunci, *baris),
            Bawaan::AmbilKunci {
                peta,
                kunci,
                bawaan,
            } => self.ambil_kunci(peta, kunci, bawaan),
            Bawaan::Tambah { sel, nilai } => {
                let c = self.sel_argumen(sel)?;
                let v = self.eks_milik(nilai)?;
                let d = self.sel_daftar(&c, "tambah")?;
                self.isi_ubah(&d)?.push(v);
                Ok(Nilai::Kosong)
            }
            Bawaan::Sisip {
                sel,
                indeks,
                nilai,
                baris,
            } => {
                let c = self.sel_argumen(sel)?;
                let i = self.eks_i(indeks)?;
                let v = self.eks_milik(nilai)?;
                let d = self.sel_daftar(&c, "sisip")?;
                let mut isi = self.isi_ubah(&d)?;
                if i < 0 || i as u64 > isi.len() as u64 {
                    return Err(self.pelanggaran(2, *baris));
                }
                isi.insert(i as usize, v);
                Ok(Nilai::Kosong)
            }
            Bawaan::Hapus { sel, indeks, baris } => {
                let c = self.sel_argumen(sel)?;
                let i = self.eks_i(indeks)?;
                let d = self.sel_daftar(&c, "hapus")?;
                let mut isi = self.isi_ubah(&d)?;
                if i < 0 || i as u64 >= isi.len() as u64 {
                    return Err(self.pelanggaran(2, *baris));
                }
                isi.remove(i as usize);
                Ok(Nilai::Kosong)
            }
            Bawaan::Keluarkan { sel, indeks, baris } => {
                let c = self.sel_argumen(sel)?;
                let i = match indeks {
                    Some(i) => Some(self.eks_i(i)?),
                    None => None,
                };
                let d = self.sel_daftar(&c, "keluarkan")?;
                let mut isi = self.isi_ubah(&d)?;
                let i = i.unwrap_or(isi.len() as i64 - 1);
                if i < 0 || i as u64 >= isi.len() as u64 {
                    return Err(self.pelanggaran(2, *baris));
                }
                Ok(isi.remove(i as usize))
            }
            Bawaan::Tukar { sel, i, j, baris } => {
                let c = self.sel_argumen(sel)?;
                let (i, j) = (self.eks_i(i)?, self.eks_i(j)?);
                let d = self.sel_daftar(&c, "tukar")?;
                let mut isi = self.isi_ubah(&d)?;
                let sah = |i: i64| i >= 0 && (i as u64) < isi.len() as u64;
                if !sah(i) || !sah(j) {
                    return Err(self.pelanggaran(2, *baris));
                }
                isi.swap(i as usize, j as usize);
                Ok(Nilai::Kosong)
            }
            Bawaan::Urutkan { sel, cara } => {
                self.urutkan(sel, cara)?;
                Ok(Nilai::Kosong)
            }
            Bawaan::Pustaka {
                fungsi,
                penerima,
                args,
            } => self.pustaka(*fungsi, penerima, args),
            Bawaan::Sistem { apa, args, baris } => self.sistem(*apa, args, *baris),
            Bawaan::Gagal(e) => {
                let v = self.eks(e)?;
                let t = self.ke_teks(&v, Sajian::Biasa)?;
                let pesan = t.byte().to_vec();
                Err(galat(pesan))
            }
        }
    }

    // ---- pernyataan ------------------------------------------------------
}
