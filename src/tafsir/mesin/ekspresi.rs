//! Evaluasi ekspresi: jalur cepat bilangan/logika, aritmetika dengan
//! penjaga luber, perbandingan, kesetaraan struktural, dan konversi.

use super::*;
use crate::pustaka;

impl<'a> Mesin<'a> {
    #[inline]
    pub(super) fn arit(&self, op: OpArit, x: i64, y: i64, num: Num, baris: u32) -> Hasil<i64> {
        if num.i64_penuh {
            let r = match op {
                OpArit::Tambah => x.checked_add(y),
                OpArit::Kurang => x.checked_sub(y),
                OpArit::Kali => x.checked_mul(y),
            };
            return match r {
                Some(v) => Ok(v),
                None => {
                    self.jaga(false, 1, baris)?;
                    Ok(match op {
                        OpArit::Tambah => x.wrapping_add(y),
                        OpArit::Kurang => x.wrapping_sub(y),
                        OpArit::Kali => x.wrapping_mul(y),
                    })
                }
            };
        }
        let (a, b) = (num.ke_i128(x), num.ke_i128(y));
        let r = match op {
            OpArit::Tambah => a + b,
            OpArit::Kurang => a - b,
            OpArit::Kali => a * b,
        };
        self.jaga(num.muat(r), 1, baris)?;
        Ok(num.dari_i128(r))
    }

    #[inline]
    pub(super) fn bagi(&self, sisa: bool, x: i64, y: i64, num: Num, baris: u32) -> Hasil<i64> {
        // Bagi nol selalu dihentikan, juga di dalam `takaman`: penafsir
        // tidak pernah membiarkan perilaku tak terdefinisi.
        if y == 0 {
            return Err(self.pelanggaran(3, baris));
        }
        if num.i64_penuh {
            if x == i64::MIN && y == -1 {
                return Err(self.pelanggaran(1, baris));
            }
            return Ok(if sisa { x % y } else { x / y });
        }
        let (a, b) = (num.ke_i128(x), num.ke_i128(y));
        if num.bertanda && a == num.lo && b == -1 {
            return Err(self.pelanggaran(1, baris));
        }
        let r = if sisa { a % b } else { a / b };
        Ok(num.dari_i128(r))
    }

    pub(super) fn geser(&self, kiri: bool, p: i64, q: i64, num: Num, baris: u32) -> Hasil<i64> {
        self.jaga(q >= 0 && q < num.lebar_geser, 4, baris)?;
        if !(0..64).contains(&q) {
            return Ok(0);
        }
        let r: i128 = if kiri {
            if num.bertanda {
                (p as i128) << q
            } else {
                ((p as u64) << q) as i128
            }
        } else if num.bertanda {
            (p >> q) as i128
        } else {
            ((p as u64) >> q) as i128
        };
        Ok(num.dari_i128(r))
    }

    pub(super) fn konversi(&mut self, v: Nilai, k: Konversi, baris: u32) -> Hasil<Nilai> {
        match k {
            Konversi::Sama => Ok(v),
            Konversi::KeTeks(s) => Ok(Nilai::Teks(self.ke_teks(&v, s)?)),
            // Selalu diperiksa, juga di `takaman`: tidak ada nilai yang masuk
            // akal untuk teks yang bukan bilangan.
            Konversi::TeksKePecah => {
                let t = self.ke_teks(&v, Sajian::Biasa)?;
                self.pakai_langkah(t.len() as u64 / 16)?;
                let f = pustaka::baca_pecah(&t.byte());
                match f {
                    Some(f) => Ok(Nilai::Pecah(f)),
                    None => Err(self.pelanggaran(7, baris)),
                }
            }
            Konversi::TeksKeBulat { ke } => {
                let t = self.ke_teks(&v, Sajian::Biasa)?;
                self.pakai_langkah(t.len() as u64 / 16)?;
                let x = pustaka::baca_bulat(&t.byte());
                match x {
                    Some(x) if ke.muat(x) => Ok(Nilai::Bulat(ke.dari_i128(x))),
                    Some(_) => Err(self.pelanggaran(1, baris)),
                    None => Err(self.pelanggaran(7, baris)),
                }
            }
            Konversi::KePecah { dari } => Ok(Nilai::Pecah(match self.baca(&v)? {
                Nilai::Pecah(f) => f,
                Nilai::Bulat(n) => dari.ke_i128(n) as f64,
                _ => 0.0,
            })),
            Konversi::DariPecah { ke } => {
                let f = self.ke_pecah(&v)?;
                if f.is_nan() {
                    self.jaga(false, 1, baris)?;
                }
                let x = f.trunc() as i128;
                self.jaga(ke.muat(x), 1, baris)?;
                Ok(Nilai::Bulat(ke.dari_i128(x)))
            }
            Konversi::Bulat { dari, ke } => {
                let n = self.nilai_bulat(v)?;
                let x = dari.ke_i128(n);
                self.jaga(ke.muat(x), 1, baris)?;
                Ok(Nilai::Bulat(ke.dari_i128(x)))
            }
        }
    }

    // ---- ekspresi --------------------------------------------------------

    /// Operan bilangan bulat: daun (konstanta, variabel) dibaca di tempat
    /// tanpa memanggil `eks_i` secara rekursif.
    #[inline(always)]
    pub(super) fn opr(&mut self, e: &E) -> Hasil<i64> {
        match e {
            E::Bulat(n) => Ok(*n),
            E::Var(s) => self.var_bulat(*s),
            _ => self.eks_i(e),
        }
    }

    /// Jalur cepat ekspresi bilangan bulat.
    pub(super) fn eks_i(&mut self, e: &E) -> Hasil<i64> {
        match e {
            E::Bulat(n) => Ok(*n),
            E::Var(s) => self.var_bulat(*s),
            E::Arit {
                op,
                num,
                a,
                b,
                baris,
            } => {
                let x = self.opr(a)?;
                let y = self.opr(b)?;
                self.arit(*op, x, y, *num, *baris)
            }
            E::Bagi {
                sisa,
                num,
                a,
                b,
                baris,
            } => {
                let x = self.opr(a)?;
                let y = self.opr(b)?;
                self.bagi(*sisa, x, y, *num, *baris)
            }
            E::Geser {
                kiri,
                num,
                a,
                b,
                baris,
            } => {
                let x = self.opr(a)?;
                let y = self.opr(b)?;
                self.geser(*kiri, x, y, *num, *baris)
            }
            E::NegBulat { num, a, baris } => {
                let n = self.opr(a)?;
                let x = num.ke_i128(n);
                self.jaga(num.muat(-x), 1, *baris)?;
                Ok(num.dari_i128(-x))
            }
            _ => {
                let v = self.eks(e)?;
                self.nilai_bulat(v)
            }
        }
    }

    /// Jalur cepat ekspresi logika.
    pub(super) fn eks_l(&mut self, e: &E) -> Hasil<bool> {
        match e {
            E::Log(b) => Ok(*b),
            E::Banding {
                op,
                jenis: JenisBanding::Bulat { bertanda },
                a,
                b,
            } => {
                let x = self.opr(a)?;
                let y = self.opr(b)?;
                Ok(if *bertanda {
                    op.uji(x, y)
                } else {
                    op.uji(x as u64, y as u64)
                })
            }
            E::Banding { op, jenis, a, b } => self.banding(*op, *jenis, a, b),
            E::Dan(a, b) => Ok(self.eks_l(a)? && self.eks_l(b)?),
            E::Atau(a, b) => Ok(self.eks_l(a)? || self.eks_l(b)?),
            E::Bukan(a) => Ok(!self.eks_l(a)?),
            _ => {
                let v = self.eks(e)?;
                self.nilai_log(v)
            }
        }
    }

    pub(crate) fn eks(&mut self, e: &E) -> Hasil<Nilai> {
        Ok(match e {
            E::Bulat(n) => Nilai::Bulat(*n),
            E::Pecah(f) => Nilai::Pecah(*f),
            E::Log(b) => Nilai::Log(*b),
            E::Teks(t) => Nilai::Teks(t.clone()),
            E::Sambung(a, b) => return self.sambung(a, b),
            E::Potong(p) => return self.potong(p),
            E::Var(s) => return self.baca_var(*s),
            E::Tempat(p) => return self.nilai_p(p),
            E::Simpan(p) => return self.simpan(p),
            E::Isi(p) => {
                let v = self.nilai_p(p)?;
                return self.ikut_ref(v);
            }
            E::Arit { .. } | E::Bagi { .. } | E::Geser { .. } | E::NegBulat { .. } => {
                Nilai::Bulat(self.eks_i(e)?)
            }
            E::Banding { .. } | E::Dan(..) | E::Atau(..) | E::Bukan(_) => {
                Nilai::Log(self.eks_l(e)?)
            }
            E::OpPecah { op, a, b } => {
                let x = self.eks(a)?;
                let y = self.eks(b)?;
                let (p, q) = (self.ke_pecah(&x)?, self.ke_pecah(&y)?);
                Nilai::Pecah(match op {
                    OpPecah::Tambah => p + q,
                    OpPecah::Kurang => p - q,
                    OpPecah::Kali => p * q,
                    OpPecah::Bagi => p / q,
                    OpPecah::Sisa => p % q,
                    OpPecah::Lain => p,
                })
            }
            E::NegPecah(a) => {
                let v = self.eks(a)?;
                Nilai::Pecah(-self.ke_pecah(&v)?)
            }
            E::Sebagai { a, konversi, baris } => {
                let v = self.eks(a)?;
                return self.konversi(v, *konversi, *baris);
            }
            E::StrukLit { nama, medan } => self.struk_baru(nama, medan)?,
            E::Varian {
                nama,
                indeks,
                muatan,
            } => Nilai::Varian {
                nama: nama.clone(),
                indeks: *indeks,
                muatan: self.muatan_baru(muatan)?,
            },
            E::Kotak(isi) => Nilai::Kotak(sel(self.eks_milik(isi)?)),
            E::Larik(isi) => self.larik_baru(isi)?,
            E::Ulang(nilai, n) => self.larik_ulang(nilai, *n)?,
            E::Panggil {
                fungsi,
                args,
                kurang,
            } => return self.panggil(*fungsi, args, *kurang),
            E::Closure(b) => return self.closure_baru(b),
            E::PanggilNilai(p) => return self.panggil_nilai(p),
            E::Bawaan(b) => return self.bawaan(b),
            E::Jika(p) => return self.pilih_jika(p),
            E::Cocok(p) => return self.pilih_cocok(p),
            E::Galat(p) => return Err(self.mati(p.to_string())),
        })
    }

    pub(super) fn banding(
        &mut self,
        op: OpBanding,
        jenis: JenisBanding,
        a: &E,
        b: &E,
    ) -> Hasil<bool> {
        let x = self.eks(a)?;
        let y = self.eks(b)?;
        Ok(match jenis {
            JenisBanding::Teks => {
                let (p, q) = (
                    self.ke_teks(&x, Sajian::Biasa)?,
                    self.ke_teks(&y, Sajian::Biasa)?,
                );
                op.uji(p, q)
            }
            JenisBanding::Pecah => op.uji(self.ke_pecah(&x)?, self.ke_pecah(&y)?),
            JenisBanding::Log => {
                let (p, q) = (matches!(x, Nilai::Log(true)), matches!(y, Nilai::Log(true)));
                match op {
                    OpBanding::Sama => p == q,
                    OpBanding::TidakSama => p != q,
                    _ => false,
                }
            }
            JenisBanding::Struktur => match op {
                OpBanding::Sama => self.sama(&x, &y)?,
                OpBanding::TidakSama => !self.sama(&x, &y)?,
                _ => false,
            },
            JenisBanding::Bulat { bertanda } => {
                let p = self.nilai_bulat(x)?;
                let q = self.nilai_bulat(y)?;
                if bertanda {
                    op.uji(p, q)
                } else {
                    op.uji(p as u64, q as u64)
                }
            }
        })
    }

    /// Kesetaraan struktural. Pasangan nilai bertingkat diantrekan, bukan
    /// dibandingkan dengan rekursi: struktur sedalam apa pun aman.
    pub(super) fn sama(&self, a: &Nilai, b: &Nilai) -> Hasil<bool> {
        let mut antre = Vec::new();
        if !self.sama_satu(a, b, &mut antre)? {
            return Ok(false);
        }
        while let Some((a, b)) = antre.pop() {
            let sama = match (&a, &b) {
                (Nilai::Struk { medan: x, .. }, Nilai::Struk { medan: y, .. })
                | (
                    Nilai::Varian {
                        muatan: Some(x), ..
                    },
                    Nilai::Varian {
                        muatan: Some(y), ..
                    },
                ) => self.sama_urutan(x, y, &mut antre)?,
                (Nilai::Larik(x), Nilai::Larik(y)) | (Nilai::Daftar(x), Nilai::Daftar(y)) => {
                    self.sama_urutan(&self.isi(x)?, &self.isi(y)?, &mut antre)?
                }
                (Nilai::Peta(x), Nilai::Peta(y)) => self.sama_peta(x, y, &mut antre)?,
                (
                    Nilai::Irisan {
                        data: d1,
                        mulai: m1,
                        panjang: p1,
                    },
                    Nilai::Irisan {
                        data: d2,
                        mulai: m2,
                        panjang: p2,
                    },
                ) => {
                    let (x, y) = (self.isi(d1)?, self.isi(d2)?);
                    let x = x.get(*m1..m1 + p1).unwrap_or(&[]);
                    let y = y.get(*m2..m2 + p2).unwrap_or(&[]);
                    self.sama_urutan(x, y, &mut antre)?
                }
                _ => false,
            };
            if !sama {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn sama_urutan(
        &self,
        x: &[Nilai],
        y: &[Nilai],
        antre: &mut Vec<(Nilai, Nilai)>,
    ) -> Hasil<bool> {
        if x.len() != y.len() {
            return Ok(false);
        }
        for (p, q) in x.iter().zip(y) {
            if !self.sama_satu(p, q, antre)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Bandingkan bagian terluar `a` dan `b`. Isi yang masih harus
    /// dibandingkan masuk ke `antre`.
    pub(super) fn sama_satu(
        &self,
        a: &Nilai,
        b: &Nilai,
        antre: &mut Vec<(Nilai, Nilai)>,
    ) -> Hasil<bool> {
        Ok(match (a, b) {
            (Nilai::Bulat(x), Nilai::Bulat(y)) => x == y,
            (Nilai::Pecah(x), Nilai::Pecah(y)) => x == y,
            (Nilai::Log(x), Nilai::Log(y)) => x == y,
            (Nilai::Teks(x), Nilai::Teks(y)) => x == y,
            (Nilai::Kosong, Nilai::Kosong) => true,
            (Nilai::Ref(_) | Nilai::RefTempat(_) | Nilai::Kotak(_), _)
            | (_, Nilai::Ref(_) | Nilai::RefTempat(_) | Nilai::Kotak(_)) => {
                let (a, b) = (self.ikut_ref(a.clone())?, self.ikut_ref(b.clone())?);
                return match (&a, &b) {
                    (Nilai::Ref(_) | Nilai::RefTempat(_) | Nilai::Kotak(_), _)
                    | (_, Nilai::Ref(_) | Nilai::RefTempat(_) | Nilai::Kotak(_)) => Ok(false),
                    _ => self.sama_satu(&a, &b, antre),
                };
            }
            (
                Nilai::Varian {
                    nama: n1,
                    indeks: i1,
                    muatan: m1,
                },
                Nilai::Varian {
                    nama: n2,
                    indeks: i2,
                    muatan: m2,
                },
            ) => {
                let sama = n1 == n2 && i1 == i2 && m1.is_some() == m2.is_some();
                if sama && m1.is_some() {
                    antre.push((a.clone(), b.clone()));
                }
                sama
            }
            (Nilai::Struk { nama: n1, .. }, Nilai::Struk { nama: n2, .. }) => {
                antre.push((a.clone(), b.clone()));
                n1 == n2
            }
            (Nilai::Larik(_), Nilai::Larik(_))
            | (Nilai::Daftar(_), Nilai::Daftar(_))
            | (Nilai::Peta(_), Nilai::Peta(_))
            | (Nilai::Irisan { .. }, Nilai::Irisan { .. }) => {
                antre.push((a.clone(), b.clone()));
                true
            }
            _ => false,
        })
    }

    // ---- tempat ----------------------------------------------------------

    // Literal agregat dipisah dari `eks` supaya bingkai `eks`, yang menentukan
    // kedalaman rekursi program pengguna, tetap kecil.

    #[inline(never)]
    fn pilih_jika(&mut self, p: &PilihJika) -> Hasil<Nilai> {
        let c = if self.eks_l(&p.kond)? {
            &p.maka
        } else {
            &p.lain
        };
        self.cabang(c)
    }

    #[inline(never)]
    fn pilih_cocok(&mut self, p: &PilihCocok) -> Hasil<Nilai> {
        let c = self.pilih_kasus(&p.nilai, &p.kasus)?;
        self.cabang(c)
    }

    fn cabang(&mut self, c: &Cabang) -> Hasil<Nilai> {
        self.blok(&c.isi)?;
        match &c.nilai {
            Some(n) => self.eks_milik(n),
            None => Err(self.mati("cabang ini tidak menghasilkan nilai")),
        }
    }

    #[inline(never)]
    fn muatan_baru(&mut self, muatan: &Isi) -> Hasil<Option<Rc<Vec<Nilai>>>> {
        if muatan.nilai.is_empty() {
            return Ok(None);
        }
        Ok(Some(Rc::new(self.isi_baru(muatan)?)))
    }

    fn isi_baru(&mut self, isi: &Isi) -> Hasil<Vec<Nilai>> {
        let mut hasil = Vec::with_capacity(isi.nilai.len());
        for x in &isi.nilai[..] {
            hasil.push(self.eks_milik(x)?);
        }
        let Some(letak) = &isi.letak else {
            return Ok(hasil);
        };
        let mut urut = vec![Nilai::Kosong; hasil.len()];
        for (v, i) in hasil.into_iter().zip(&letak[..]) {
            urut[*i] = v;
        }
        Ok(urut)
    }

    #[inline(never)]
    fn struk_baru(&mut self, nama: &Rc<str>, medan: &Isi) -> Hasil<Nilai> {
        let medan = Rc::new(self.isi_baru(medan)?);
        Ok(Nilai::Struk {
            nama: nama.clone(),
            medan,
        })
    }

    #[inline(never)]
    fn sambung(&mut self, a: &E, b: &E) -> Hasil<Nilai> {
        let (Nilai::Teks(x), Nilai::Teks(y)) = (self.eks(a)?, self.eks(b)?) else {
            return Err(self.mati("`+` memerlukan dua teks"));
        };
        let Some((t, salin)) = x.sambung(&y) else {
            return Err(self.mati("memori habis"));
        };
        self.pakai_langkah(salin as u64 / 64)?;
        Ok(Nilai::Teks(t))
    }

    /// Batasnya selalu diperiksa, juga di `takaman`: potongan yang tidak sah
    /// tidak punya arti apa pun.
    #[inline(never)]
    fn potong(&mut self, p: &Potong) -> Hasil<Nilai> {
        let Nilai::Teks(t) = self.eks(&p.dasar)? else {
            return Err(self.mati("hanya teks yang dapat dipotong"));
        };
        let n = t.len() as i64;
        let a = match &p.dari {
            Some(e) => self.eks_i(e)?,
            None => 0,
        };
        let b = match &p.sampai {
            Some(e) => self.eks_i(e)?.wrapping_add(p.inklusif as i64),
            None => n,
        };
        if !(0 <= a && a <= b && b <= n) {
            return Err(self.pelanggaran(6, p.baris));
        }
        Ok(Nilai::Teks(t.potong(a as usize, b as usize)))
    }

    #[inline(never)]
    fn larik_baru(&mut self, isi: &[E]) -> Hasil<Nilai> {
        let mut v = Vec::with_capacity(isi.len());
        for x in isi {
            v.push(self.eks_milik(x)?);
        }
        Ok(Nilai::Larik(wadah(v)))
    }

    #[inline(never)]
    fn larik_ulang(&mut self, nilai: &E, n: usize) -> Hasil<Nilai> {
        let v = self.eks(nilai)?;
        self.pakai_langkah(n as u64 / 16)?;
        Ok(Nilai::Larik(wadah((0..n).map(|_| salin(&v)).collect())))
    }

    /// Nilai `e` untuk disimpan: tidak berbagi larik dengan nilai lain.
    #[inline]
    pub(super) fn eks_milik(&mut self, e: &E) -> Hasil<Nilai> {
        let mut v = self.eks(e)?;
        miliki(&mut v);
        Ok(v)
    }
}
