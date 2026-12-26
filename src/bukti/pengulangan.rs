//! Loop: penguraian (unroll) loop pendek dan havok variabel yang diubah
//! loop panjang, sehingga kondisi verifikasi tetap sehat.

use super::*;

impl Vc<'_> {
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
                _ => 1,
            };
            total = total.saturating_add(biaya);
            if total > ANGGARAN_UNROLL {
                break;
            }
        }
        total
    }

    /// Ganti nilai variabel yang berubah dengan simbol segar dan simpan
    /// definisinya sebagai persamaan. Ini mencegah ekspresi loop tumbuh
    /// eksponensial saat variabel dipakai berulang.
    pub(super) fn segarkan_diubah(&mut self, j: &mut Jalur, d: &Diubah, suffix: i128) {
        let mut nama: Vec<String> = d.seluruh.iter().cloned().collect();
        for n in &d.elemen {
            if !d.seluruh.contains(n) {
                nama.push(n.clone());
            }
        }
        for n in nama {
            let Some(mut v) = j.env.get(&n).cloned() else {
                continue;
            };
            let sym = self.segar(&format!("{}__iter{}", n, suffix), &v.ty);
            j.pc.push(format!("(= {} {})", sym, v.term));
            v.term = sym;
            j.env.insert(n, v);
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
        badan: &Block,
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
        let diubah = ditugaskan(badan);
        let mut jj = j.clone();
        let luar = jj.env.get(nama).cloned();
        self.binder_mulai(nama, &jj);
        for k in 0..n {
            jj.env.insert(
                nama.to_string(),
                Nl {
                    term: num(a + k),
                    ty: Ty::Bil,
                    panjang: None,
                    rentang: titik(a + k),
                },
            );
            self.binder_blok(nama, badan, &mut jj);
            if !jj.hidup {
                break;
            }
            self.segarkan_diubah(&mut jj, &diubah, k);
        }
        match luar {
            Some(v) => {
                jj.env.insert(nama.to_string(), v);
            }
            None => {
                jj.env.remove(nama);
            }
        }
        *j = jj;
        true
    }

    /// Loop koleksi dengan panjang larik tetap dapat dibuka per elemen.
    pub(super) fn coba_unroll_isi(
        &mut self,
        j: &mut Jalur,
        nama: &str,
        wadah: &Nl,
        badan: &Block,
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
        let diubah = ditugaskan(badan);
        let mut jj = j.clone();
        let luar = jj.env.get(nama).cloned();
        self.binder_mulai(nama, &jj);
        for k in 0..*n {
            let ty = elemen(&wadah.ty);
            let el = Nl {
                term: format!("(select {} {})", wadah.term, k),
                panjang: self.panjang_segar(nama, &ty),
                ty,
                rentang: None,
            };
            jj.env.insert(nama.to_string(), el);
            self.binder_blok(nama, badan, &mut jj);
            if !jj.hidup {
                break;
            }
            self.segarkan_diubah(&mut jj, &diubah, k as i128);
        }
        match luar {
            Some(v) => {
                jj.env.insert(nama.to_string(), v);
            }
            None => {
                jj.env.remove(nama);
            }
        }
        *j = jj;
        true
    }

    /// Ganti nilai lokal dengan simbol segar. Ini overapproximation yang
    /// sound: nilai setelah loop boleh apa saja, bukan salinan keadaan badan
    /// iterasi terakhir.
    pub(super) fn havok(&mut self, j: &mut Jalur, nama: &str) {
        let Some(lama) = j.env.get(nama).cloned() else {
            return;
        };
        let baru = self.segar(nama, &lama.ty);
        if let Some(d) = domain(&lama.ty, &baru) {
            j.pc.push(d);
        }
        let panjang = match &lama.ty {
            Ty::Array(_, n) => Some(n.to_string()),
            Ty::Irisan(_) => {
                let l = self.segar(&format!("{}__len", nama), &Ty::Bil);
                j.pc.push(format!("(and (>= {} 0) (<= {} 9223372036854775807))", l, l));
                Some(l)
            }
            lain => self.panjang_segar(nama, lain),
        };
        j.env.insert(
            nama.to_string(),
            Nl {
                term: baru,
                ty: lama.ty,
                panjang,
                rentang: None,
            },
        );
    }

    /// Elemen yang berubah tidak boleh mengubah panjang wadah.
    pub(super) fn havok_elemen(&mut self, j: &mut Jalur, nama: &str) {
        let Some(lama) = j.env.get(nama).cloned() else {
            return;
        };
        let baru = self.segar(nama, &lama.ty);
        if let Some(d) = domain(&lama.ty, &baru) {
            j.pc.push(d);
        }
        let panjang = match &lama.ty {
            Ty::Array(_, n) => Some(n.to_string()),
            Ty::Teks => self.panjang_segar(nama, &Ty::Teks),
            _ => lama.panjang.clone(),
        };
        let elemen_domain = match &lama.ty {
            Ty::Array(t, n) => Some((t.as_ref(), n.to_string())),
            Ty::Irisan(t) => Some((t.as_ref(), panjang.clone().unwrap_or_else(|| "0".into()))),
            _ => None,
        };
        if let Some((t, len)) = elemen_domain {
            if matches!(t, Ty::Nat | Ty::Nat8 | Ty::Huruf) {
                let sel = format!("(select {} i)", baru);
                if let Some(d) = domain(t, &sel) {
                    j.pc.push(format!(
                        "(forall ((i Int)) (=> (and (>= i 0) (< i {})) {}))",
                        len, d
                    ));
                }
            }
        }
        j.env.insert(
            nama.to_string(),
            Nl {
                term: baru,
                ty: lama.ty,
                panjang,
                rentang: None,
            },
        );
    }

    pub(super) fn havok_diubah(&mut self, j: &mut Jalur, d: &Diubah, kecuali: Option<&str>) {
        for n in &d.seluruh {
            if Some(n.as_str()) != kecuali {
                self.havok(j, n);
            }
        }
        for n in &d.elemen {
            if Some(n.as_str()) != kecuali && !d.seluruh.contains(n) {
                self.havok_elemen(j, n);
            }
        }
    }
}

pub(super) fn ditugaskan(b: &Block) -> Diubah {
    let mut s = Diubah::default();
    let mut bayang = HashSet::new();
    kumpul_tugas(b, &mut s, &mut bayang);
    s
}

pub(super) fn akar_tugas(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Var(n) => Some(n),
        ExprKind::Indeks { dasar, .. } | ExprKind::Medan { dasar, .. } => akar_tugas(dasar),
        _ => None,
    }
}

/// Variabel yang dapat berubah saat `e` dievaluasi: dipinjam `&ubah`,
/// penerima metode (`d.tambah(x)`), atau ditugasi di dalam cabang
/// `jika`/`cocok`.
pub(super) fn kumpul_pinjam(e: &Expr, s: &mut Diubah, bayang: &HashSet<String>) {
    let mut cabang = Vec::new();
    let mut dipinjam = |x: &Expr| {
        let tempat = match &x.kind {
            ExprKind::Alamat { ubah: true, dasar } => dasar,
            ExprKind::Panggil { nama, args, .. } if nama.starts_with("__metode__") => {
                match args.first() {
                    Some(a) => a,
                    None => return,
                }
            }
            _ => return,
        };
        if let Some(n) = akar_tugas(tempat) {
            if !bayang.contains(n) {
                s.elemen.insert(n.to_string());
            }
        }
    };
    e.telusuri_dangkal(&mut dipinjam, &mut |b| cabang.push(b));
    for b in cabang {
        kumpul_tugas(b, s, &mut bayang.clone());
    }
}

pub(super) fn kumpul_tugas(b: &Block, s: &mut Diubah, bayang: &mut HashSet<String>) {
    let anak = |b: &Block, s: &mut Diubah, bayang: &HashSet<String>| {
        kumpul_tugas(b, s, &mut bayang.clone());
    };
    for st in &b.stmts {
        match st {
            Stmt::Ikat { nama, nilai, .. } => {
                kumpul_pinjam(nilai, s, bayang);
                bayang.insert(nama.clone());
            }
            Stmt::Tugas { target, nilai, .. } => {
                kumpul_pinjam(nilai, s, bayang);
                kumpul_pinjam(target, s, bayang);
                if let Some(n) = akar_tugas(target) {
                    if !bayang.contains(n) {
                        if matches!(target.kind, ExprKind::Var(_)) {
                            s.seluruh.insert(n.to_string());
                        } else {
                            s.elemen.insert(n.to_string());
                        }
                    }
                }
            }
            Stmt::Jika {
                kond, maka, lain, ..
            } => {
                kumpul_pinjam(kond, s, bayang);
                anak(maka, s, bayang);
                if let Some(l) = lain {
                    anak(l, s, bayang);
                }
            }
            Stmt::Selama { kond, badan, .. } => {
                kumpul_pinjam(kond, s, bayang);
                anak(badan, s, bayang);
            }
            Stmt::UntukRentang {
                dari,
                sampai,
                badan,
                ..
            } => {
                kumpul_pinjam(dari, s, bayang);
                kumpul_pinjam(sampai, s, bayang);
                anak(badan, s, bayang);
            }
            Stmt::UntukIsi { wadah, badan, .. } => {
                kumpul_pinjam(wadah, s, bayang);
                anak(badan, s, bayang);
            }
            Stmt::Blok(b) | Stmt::Takaman(b) => anak(b, s, bayang),
            Stmt::Ekspresi(e) | Stmt::Kembali(Some(e), _) | Stmt::Tegas { kond: e, .. } => {
                kumpul_pinjam(e, s, bayang)
            }
            // Fungsi yang memuat `cocok` dilewati verifier.
            Stmt::Cocok { .. } | Stmt::Kembali(None, _) | Stmt::Henti(_) | Stmt::Lanjut(_) => {}
        }
    }
    if let Some(n) = &b.nilai {
        kumpul_pinjam(n, s, bayang);
    }
}

pub(super) fn ada_lompat(b: &Block) -> bool {
    ada_pernyataan(&b.stmts, &|s| matches!(s, Stmt::Henti(_) | Stmt::Lanjut(_)))
}
