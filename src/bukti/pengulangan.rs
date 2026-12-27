//! Loop: penguraian (unroll) loop pendek dan havok variabel yang diubah
//! loop panjang, sehingga kondisi verifikasi tetap sehat.

use super::*;

impl<'a> Vc<'a> {
    /// Perkiraan biaya iterasi badan, dipakai agar loop bersarang tidak
    /// mengalikan pekerjaan tanpa batas.
    pub(super) fn beban_badan(&self, b: &Block, j: &Jalur) -> usize {
        let mut total = 0usize;
        let mut cabang = 0usize;
        let mut di_ekspresi = |e: &Expr| {
            e.telusuri_dangkal(&mut |_| {}, &mut |b| {
                cabang = cabang.saturating_add(self.beban_badan(b, j).saturating_add(1))
            })
        };
        if let Some(n) = &b.nilai {
            di_ekspresi(n);
        }
        for st in &b.stmts {
            st.ekspresi_langsung(&mut di_ekspresi);
        }
        total = total.saturating_add(cabang);
        for st in &b.stmts {
            let biaya = match st {
                Stmt::UntukRentang {
                    dari,
                    sampai,
                    inklusif,
                    badan,
                    ..
                } => {
                    let n = match (self.nilai_konstan(dari, j), self.nilai_konstan(sampai, j)) {
                        (Some(a), Some(b)) => match Self::ukuran_rentang(a, b, *inklusif) {
                            Some(n) if n > 0 => {
                                usize::try_from(n).unwrap_or(BIAYA_MAKS).min(BIAYA_MAKS)
                            }
                            Some(_) => 0,
                            None => BIAYA_MAKS,
                        },
                        _ => 1,
                    };
                    let anak = self.beban_badan(badan, j);
                    if n > MAKS_UNROLL as usize {
                        1usize.saturating_add(anak)
                    } else {
                        1usize.saturating_add(n.saturating_mul(anak))
                    }
                }
                Stmt::UntukIsi { wadah, badan, .. } => {
                    let n = match self.sema.tipe.get(&wadah.id) {
                        Some(Ty::Array(_, n)) => (*n).min(BIAYA_MAKS),
                        _ => 1,
                    };
                    let anak = self.beban_badan(badan, j);
                    if n > MAKS_UNROLL as usize {
                        1usize.saturating_add(anak)
                    } else {
                        1usize.saturating_add(n.saturating_mul(anak))
                    }
                }
                Stmt::Jika { maka, lain, .. } => self
                    .beban_badan(maka, j)
                    .saturating_add(lain.as_ref().map_or(0, |b| self.beban_badan(b, j))),
                Stmt::Blok(b) | Stmt::Takaman(b) => self.beban_badan(b, j),
                Stmt::Cocok { kasus, lainnya, .. } => {
                    let semua = kasus.iter().map(|k| &k.badan).chain(lainnya);
                    semua.fold(1, |n: usize, b| n.saturating_add(self.beban_badan(b, j)))
                }
                _ => 1,
            };
            total = total.saturating_add(biaya);
            if total > ANGGARAN_UNROLL {
                break;
            }
        }
        total
    }

    /// Beri nama baru untuk nilai variabel yang diubah sebuah putaran, supaya
    /// contoh penyangkal menyebut putarannya.
    pub(super) fn segarkan_diubah(&mut self, j: &mut Jalur, d: &Diubah, suffix: i128) {
        for n in d.nama() {
            let Some(mut v) = j.env.get(n).cloned() else {
                continue;
            };
            if v.isi.is_some() || matches!(v.ty, Ty::Ref { .. }) {
                continue;
            }
            let sym = self.segar(&format!("{}__iter{}", n, suffix), &v.ty);
            j.pc.push(format!("(= {} {})", sym, v.term));
            v.term = sym;
            j.env.insert(n.clone(), v);
        }
    }

    /// Buka loop rentang dengan batas konstan yang kecil. Ini mempertahankan
    /// nilai awal penghitung sehingga bukti luber tidak kehilangan presisi,
    /// sementara loop simbolik tetap memakai havoc.
    pub(super) fn coba_unroll_rentang(
        &mut self,
        j: &mut Jalur,
        nama: &str,
        dari: &Expr,
        sampai: &Expr,
        inklusif: bool,
        badan: &'a Block,
    ) -> bool {
        let (Some(a), Some(b)) = (self.nilai_konstan(dari, j), self.nilai_konstan(sampai, j))
        else {
            return false;
        };
        let (lo, hi) = batas128(&Ty::Bil);
        if !(lo..=hi).contains(&a) || !(lo..=hi).contains(&b) {
            return false;
        }
        let Some(n) = Self::ukuran_rentang(a, b, inklusif) else {
            return false;
        };
        if n <= 0 {
            return true;
        }
        if !(0..=MAKS_UNROLL).contains(&n) || ada_lompat(badan) {
            return false;
        }
        let n_usize = n as usize;
        let kerja = n_usize.saturating_mul(self.beban_badan(badan, j).max(1));
        if n_usize > self.unroll_budget || kerja > self.unroll_budget {
            return false;
        }
        self.unroll_budget -= n_usize;
        let diubah = Diubah::oleh_blok(self.sema, badan);
        for k in 0..n {
            let i = Nl::baru(num(a + k), Ty::Bil).berentang(titik(a + k));
            self.blok_dengan(nama, i, badan, j);
            if !j.hidup {
                break;
            }
            self.segarkan_diubah(j, &diubah, k);
        }
        true
    }

    /// Loop koleksi dengan panjang larik tetap dapat dibuka per elemen.
    pub(super) fn coba_unroll_isi(
        &mut self,
        j: &mut Jalur,
        (nama, kedua): (&str, Option<&str>),
        wadah: &Nl,
        badan: &'a Block,
    ) -> bool {
        let Ty::Array(_, n) = &wadah.ty else {
            return false;
        };
        let kerja = n.saturating_mul(self.beban_badan(badan, j).max(1));
        if *n > MAKS_UNROLL as usize
            || *n > self.unroll_budget
            || kerja > self.unroll_budget
            || ada_lompat(badan)
        {
            return false;
        }
        self.unroll_budget -= *n;
        let diubah = Diubah::oleh_blok(self.sema, badan);
        for k in 0..*n {
            let el = self.elemen_larik(wadah, &k.to_string());
            let mut lokal = vec![(kedua.unwrap_or(nama).to_string(), el)];
            if kedua.is_some() {
                let i = Nl::baru(k.to_string(), Ty::Bil).berentang(titik(k as i128));
                lokal.insert(0, (nama.to_string(), i));
            }
            self.di_lingkup(lokal, j, |vc, j| vc.blok(badan, j));
            if !j.hidup {
                break;
            }
            self.segarkan_diubah(j, &diubah, k as i128);
        }
        true
    }
}

pub(super) fn ada_lompat(b: &Block) -> bool {
    ada_pernyataan(&b.stmts, &|s| matches!(s, Stmt::Henti(_) | Stmt::Lanjut(_)))
}
