//! Penerjemahan ekspresi ke suku SMT-LIB2 beserta kewajiban buktinya
//! (batas indeks, luber, bagi nol, prasyarat panggilan).

use super::*;

impl Vc<'_> {
    pub(super) fn panjang_nl(&self, n: &Nl) -> String {
        match &n.ty {
            Ty::Array(_, k) => k.to_string(),
            _ => self.panj(n.clone()),
        }
    }

    pub(super) fn sama_koleksi(&self, x: &Nl, y: &Nl) -> Option<String> {
        let elemen_x = elemen(&x.ty);
        let elemen_y = elemen(&y.ty);
        let skalar = |t: &Ty| {
            matches!(
                t,
                Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Nat | Ty::Nat8 | Ty::Huruf | Ty::Log
            )
        };
        if !skalar(&elemen_x) || !skalar(&elemen_y) {
            return None;
        }
        if matches!(x.ty, Ty::Irisan(_)) && x.panjang.is_none() {
            return None;
        }
        if matches!(y.ty, Ty::Irisan(_)) && y.panjang.is_none() {
            return None;
        }
        let lx = self.panjang_nl(x);
        let ly = self.panjang_nl(y);
        let len = if lx == ly {
            "true".to_string()
        } else {
            format!("(= {} {})", lx, ly)
        };
        let elems = match (lx.parse::<i128>().ok(), ly.parse::<i128>().ok()) {
            (Some(n), Some(m)) if n == m && (0..=256).contains(&n) => {
                let bagian: Vec<String> = (0..n)
                    .map(|i| {
                        format!(
                            "(= (select {} {}) (select {} {}))",
                            x.term, i, y.term, i
                        )
                    })
                    .collect();
                if bagian.is_empty() {
                    "true".into()
                } else {
                    format!("(and {})", bagian.join(" "))
                }
            }
            _ => format!(
                "(forall ((__i Int)) (=> (and (<= 0 __i) (< __i {})) (= (select {} __i) (select {} __i))))",
                lx, x.term, y.term
            ),
        };
        Some(if len == "true" {
            elems
        } else {
            format!("(and {} {})", len, elems)
        })
    }

    /// Suku ekspresi. Suku yang panjang diikat ke konstanta segar agar
    /// ekspresi bertingkat (`1 + 1 + ... + 1`) tidak membuat setiap kewajiban
    /// bukti di dalamnya memuat salinan suku yang terus membesar.
    pub(super) fn eks(&mut self, e: &Expr, j: &mut Jalur) -> Nl {
        let mut n = self.eks_dalam(e, j);
        if n.term.len() > BATAS_SUKU {
            n.term = self.definisi("e", &n.ty.clone(), std::mem::take(&mut n.term));
        }
        n
    }

    fn eks_dalam(&mut self, e: &Expr, j: &mut Jalur) -> Nl {
        let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
        match &e.kind {
            ExprKind::Bil(v) => Nl {
                term: num(*v as i128),
                ty: t,
                panjang: None,
                konstan: Some(*v as i128),
            },
            ExprKind::Huruf(v) => Nl {
                term: v.to_string(),
                ty: Ty::Huruf,
                panjang: None,
                konstan: Some(*v as i128),
            },
            ExprKind::Log(b) => Nl {
                term: b.to_string(),
                ty: Ty::Log,
                panjang: None,
                konstan: Some(*b as i128),
            },
            ExprKind::Pecah(_) => Nl {
                term: "0".into(),
                ty: Ty::Pecah,
                panjang: None,
                konstan: None,
            },
            ExprKind::Teks(t) => {
                let n = t.len();
                Nl {
                    term: "0".into(),
                    ty: Ty::Teks,
                    panjang: Some(n.to_string()),
                    konstan: None,
                }
            }
            ExprKind::Var(n) => match j.env.get(n) {
                Some(x) => x.clone(),
                None => Nl {
                    term: "0".into(),
                    ty: t,
                    panjang: None,
                    konstan: None,
                },
            },
            ExprKind::Biner(op, a, b) => {
                let x = self.eks(a, j);
                let y = self.eks(b, j);
                if matches!(op, BinOp::Sama | BinOp::TidakSama)
                    && matches!(x.ty, Ty::Array(_, _) | Ty::Irisan(_))
                    && matches!(y.ty, Ty::Array(_, _) | Ty::Irisan(_))
                {
                    let Some(eq) = self.sama_koleksi(&x, &y) else {
                        self.lewat = Some(
                            "kesamaan koleksi bersarang atau elemen pecah belum dimodelkan".into(),
                        );
                        return Nl {
                            term: "false".into(),
                            ty: Ty::Log,
                            panjang: None,
                            konstan: None,
                        };
                    };
                    return Nl {
                        term: if *op == BinOp::TidakSama {
                            format!("(not {})", eq)
                        } else {
                            eq
                        },
                        ty: Ty::Log,
                        panjang: None,
                        konstan: None,
                    };
                }
                if bool_ty(&t) {
                    let ins = match op {
                        BinOp::Dan => "and",
                        BinOp::Atau => "or",
                        BinOp::Sama => "=",
                        BinOp::TidakSama => "distinct",
                        BinOp::Kecil => "<",
                        BinOp::KecilSama => "<=",
                        BinOp::Besar => ">",
                        BinOp::BesarSama => ">=",
                        _ => "=",
                    };
                    return Nl {
                        term: format!("({} {} {})", ins, x.term, y.term),
                        ty: Ty::Log,
                        panjang: None,
                        konstan: None,
                    };
                }
                let pc = j.pc.clone();
                match op {
                    BinOp::Tambah | BinOp::Kurang | BinOp::Kali => {
                        let ins = match op {
                            BinOp::Tambah => "+",
                            BinOp::Kurang => "-",
                            _ => "*",
                        };
                        let res = format!("({} {} {})", ins, x.term, y.term);
                        let konstan = match (x.konstan, y.konstan, op) {
                            (Some(a), Some(b), BinOp::Tambah) => a.checked_add(b),
                            (Some(a), Some(b), BinOp::Kurang) => a.checked_sub(b),
                            (Some(a), Some(b), BinOp::Kali) => a.checked_mul(b),
                            _ => None,
                        };
                        let (lo, hi) = batas128(&x.ty);
                        if self.spek {
                            return Nl {
                                term: res,
                                ty: x.ty,
                                panjang: None,
                                konstan,
                            };
                        }
                        self.tugas(
                            format!("tidak luber pada `{}`", op.simbol()),
                            e.span.baris,
                            format!("(and (<= {} {}) (<= {} {}))", num(lo), res, res, num(hi)),
                            &pc,
                        );
                        Nl {
                            term: res,
                            ty: x.ty,
                            panjang: None,
                            konstan,
                        }
                    }
                    BinOp::Bagi | BinOp::Sisa => {
                        if !self.spek {
                            self.tugas(
                                "pembagi tidak nol".into(),
                                e.span.baris,
                                format!("(not (= {} 0))", y.term),
                                &pc,
                            );
                        }
                        let q = bagi_t(&x.term, &y.term);
                        let res = if *op == BinOp::Bagi {
                            q
                        } else {
                            format!("(- {} (* {} {}))", x.term, y.term, q)
                        };
                        Nl {
                            term: res,
                            ty: x.ty,
                            panjang: None,
                            konstan: match (x.konstan, y.konstan, op) {
                                (Some(a), Some(b), BinOp::Bagi) => a.checked_div(b),
                                (Some(a), Some(b), BinOp::Sisa) => a.checked_rem(b),
                                _ => None,
                            },
                        }
                    }
                    BinOp::GeserKiri | BinOp::GeserKanan => {
                        self.lewat = Some("operator geser belum dimodelkan oleh verifier".into());
                        Nl {
                            term: x.term,
                            ty: x.ty,
                            panjang: None,
                            konstan: None,
                        }
                    }
                    _ => Nl {
                        term: "0".into(),
                        ty: t,
                        panjang: None,
                        konstan: None,
                    },
                }
            }
            ExprKind::Uner(op, a) => {
                let x = self.eks(a, j);
                match op {
                    UnOp::Bukan => Nl {
                        term: format!("(not {})", x.term),
                        ty: Ty::Log,
                        panjang: None,
                        konstan: None,
                    },
                    UnOp::Neg => {
                        let res = format!("(- 0 {})", x.term);
                        let (lo, hi) = batas128(&x.ty);
                        if self.spek {
                            return Nl {
                                term: res,
                                ty: x.ty,
                                panjang: None,
                                konstan: x.konstan.and_then(|v| v.checked_neg()),
                            };
                        }
                        let pc = j.pc.clone();
                        self.tugas(
                            "tidak luber pada `-`".into(),
                            e.span.baris,
                            format!("(and (<= {} {}) (<= {} {}))", num(lo), res, res, num(hi)),
                            &pc,
                        );
                        Nl {
                            term: res,
                            ty: x.ty,
                            panjang: None,
                            konstan: x.konstan.and_then(|v| v.checked_neg()),
                        }
                    }
                }
            }
            ExprKind::Indeks { dasar, indeks } => {
                let d = self.eks(dasar, j);
                if !matches!(d.ty, Ty::Array(_, _) | Ty::Irisan(_)) {
                    return Nl {
                        term: "0".into(),
                        ty: t,
                        panjang: None,
                        konstan: None,
                    };
                }
                let i = self.eks(indeks, j);
                let len = self.panj(d.clone());
                if self.spek {
                    return Nl {
                        term: format!("(select {} {})", d.term, i.term),
                        ty: elemen(&d.ty),
                        panjang: None,
                        konstan: None,
                    };
                }
                let pc = j.pc.clone();
                self.tugas(
                    format!("indeks dalam batas (0 <= i < {})", len),
                    e.span.baris,
                    format!("(and (<= 0 {}) (< {} {}))", i.term, i.term, len),
                    &pc,
                );
                Nl {
                    term: format!("(select {} {})", d.term, i.term),
                    ty: elemen(&d.ty),
                    panjang: None,
                    konstan: None,
                }
            }
            ExprKind::Sebagai { nilai, ty } => {
                let x = self.eks(nilai, j);
                if self.spek {
                    return Nl {
                        term: x.term,
                        ty: ty.clone(),
                        panjang: None,
                        konstan: None,
                    };
                }
                let (lo, hi) = batas128(ty);
                let pc = j.pc.clone();
                self.tugas(
                    format!("nilai muat saat `sebagai {}`", ty.sebutan()),
                    e.span.baris,
                    format!(
                        "(and (<= {} {}) (<= {} {}))",
                        num(lo),
                        x.term,
                        x.term,
                        num(hi)
                    ),
                    &pc,
                );
                Nl {
                    term: x.term,
                    ty: ty.clone(),
                    panjang: None,
                    konstan: None,
                }
            }
            ExprKind::ArrayLit(isi) => {
                let ty = t.clone();
                let nama = self.segar("larik", &ty);
                let panjang = match &ty {
                    Ty::Array(_, n) => n.to_string(),
                    _ => "0".into(),
                };
                for (i, x) in isi.iter().enumerate() {
                    let v = self.eks(x, j);
                    j.pc.push(format!("(= (select {} {}) {})", nama, i, v.term));
                }
                Nl {
                    term: nama,
                    ty,
                    panjang: Some(panjang),
                    konstan: None,
                }
            }
            ExprKind::StrukLit { medan, .. } => {
                for (_, v) in medan {
                    self.eks(v, j);
                }
                self.lewat
                    .get_or_insert_with(|| "literal struk belum dimodelkan oleh verifier".into());
                Nl {
                    term: "0".into(),
                    ty: t,
                    panjang: None,
                    konstan: None,
                }
            }
            ExprKind::Varian {
                enumerasi,
                varian,
                muatan,
            } => {
                if let Some(m) = muatan {
                    self.eks(m, j);
                    self.lewat.get_or_insert_with(|| {
                        "konstruksi enumerasi bermuatan belum dimodelkan oleh verifier".into()
                    });
                }
                let term = self
                    .sema
                    .enumerasi
                    .get(enumerasi)
                    .and_then(|e| e.varian.iter().position(|v| v == varian))
                    .map(|i| i.to_string())
                    .unwrap_or_else(|| "0".into());
                Nl {
                    term,
                    ty: t,
                    panjang: None,
                    konstan: None,
                }
            }
            ExprKind::Medan { dasar, .. } => {
                self.eks(dasar, j);
                let panjang = match &t {
                    Ty::Array(_, n) => Some(n.to_string()),
                    _ => None,
                };
                Nl {
                    term: "0".into(),
                    ty: t,
                    panjang,
                    konstan: None,
                }
            }
            ExprKind::Alamat { dasar, .. } => {
                let mut d = self.eks(dasar, j);
                self.lengkapi_panjang(&mut d, j);
                Nl {
                    term: "0".into(),
                    ty: t,
                    panjang: d.panjang,
                    konstan: None,
                }
            }
            ExprKind::Panggil { nama, args } => self.panggil_eks(e, nama, args, j),
        }
    }

    pub(super) fn panggil_eks(&mut self, e: &Expr, nama: &str, args: &[Expr], j: &mut Jalur) -> Nl {
        let hasil_ty = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Kosong);
        let jenis = self.sema.panggil.get(&e.id).cloned();
        let kanonik = crate::analisis::bawaan_kanonik(nama);
        if kanonik == "gagal" {
            self.eks(&args[0], j);
            j.hidup = false;
            return Nl {
                term: "0".into(),
                ty: Ty::Kosong,
                panjang: None,
                konstan: None,
            };
        }
        if let Some(Panggilan::Bawaan(_)) = jenis {
            match kanonik {
                "panjang" => {
                    let a = self.eks(&args[0], j);
                    let Some(l) = a.panjang.clone() else {
                        self.lewat = Some("panjang nilai tanpa metadata belum dimodelkan".into());
                        return Nl {
                            term: "0".into(),
                            ty: Ty::Bil,
                            panjang: None,
                            konstan: None,
                        };
                    };
                    let konstan = l.parse::<i128>().ok();
                    return Nl {
                        term: l,
                        ty: Ty::Bil,
                        panjang: None,
                        konstan,
                    };
                }
                "ambil" => {
                    let a = self.eks(&args[0], j);
                    let i = self.eks(&args[1], j);
                    let len = self.panj(a.clone());
                    let pc = j.pc.clone();
                    self.tugas(
                        "indeks `ambil` di dalam batas".into(),
                        e.span.baris,
                        format!("(and (<= 0 {}) (< {} {}))", i.term, i.term, len),
                        &pc,
                    );
                    return Nl {
                        term: format!("(select {} {})", a.term, i.term),
                        ty: elemen(&a.ty),
                        panjang: None,
                        konstan: None,
                    };
                }
                _ => {
                    for a in args {
                        self.eks(a, j);
                    }
                    return Nl {
                        term: "0".into(),
                        ty: hasil_ty,
                        panjang: None,
                        konstan: None,
                    };
                }
            }
        }
        let sig = self.sema.sig.get(nama).cloned();
        let mut argv_nl = Vec::new();
        for a in args {
            argv_nl.push(self.eks(a, j));
        }
        let argv: Vec<String> = argv_nl.iter().map(|x| x.term.clone()).collect();
        let _ = &argv;
        let prog = self.prog;
        let cari_fungsi = |n: &str| self.indeks_fungsi.get(n).map(|&i| &prog.fungsi[i]);
        let (params, hasil, bisa) = match (&sig, cari_fungsi(nama)) {
            (Some(s), Some(f)) => (
                s.params.clone(),
                s.hasil.clone(),
                boleh_verifikasi(&s.hasil)
                    && s.params.iter().all(boleh_verifikasi)
                    && f.params.iter().all(|p| boleh_verifikasi(&p.ty))
                    && !ada_lompat(&f.badan),
            ),
            (Some(s), None) => (s.params.clone(), s.hasil.clone(), false),
            (None, _) => (vec![], hasil_ty.clone(), false),
        };
        let fnama = format!("f_{}_{}", nama, params.len());
        if self.fungsi_smt.insert(fnama.clone()) {
            let sargs: Vec<&str> = params
                .iter()
                .map(|p| if bool_ty(p) { "Bool" } else { "Int" })
                .collect();
            let shasil = if bool_ty(&hasil) { "Bool" } else { "Int" };
            self.skrip.push_str(&format!(
                "(declare-fun {} ({}) {})\n",
                fnama,
                sargs.join(" "),
                shasil
            ));
        }
        let res = self.segar(&format!("{}_hasil", nama), &hasil);
        let panjang_hasil = match &hasil {
            Ty::Array(_, n) => Some(n.to_string()),
            Ty::Irisan(_) => {
                let l = self.segar(&format!("{}_len", res), &Ty::Bil);
                j.pc.push(rentang_panjang(&l));
                Some(l)
            }
            _ => None,
        };
        if bisa {
            let mut jj = j.clone();
            if let Some(f) = self.indeks_fungsi.get(nama).map(|&i| &self.prog.fungsi[i]) {
                for (p, v) in f.params.iter().zip(argv_nl.iter()) {
                    jj.env.insert(
                        p.nama.clone(),
                        Nl {
                            term: v.term.clone(),
                            ty: p.ty.clone(),
                            panjang: v.panjang.clone(),
                            konstan: None,
                        },
                    );
                }
                if !f.params.iter().any(|p| p.nama == "hasil") {
                    jj.env.insert(
                        "hasil".into(),
                        Nl {
                            term: res.clone(),
                            ty: hasil.clone(),
                            panjang: panjang_hasil.clone(),
                            konstan: None,
                        },
                    );
                }
                let perlu = f.perlu.clone();
                let jamin = f.jamin.clone();
                if self.kontrak_aktif.iter().any(|x| x == nama) {
                    self.lewat = Some(format!("kontrak `{}` rekursif belum dimodelkan", nama));
                } else {
                    self.kontrak_aktif.push(nama.to_string());
                    let lama_spek = self.spek_mulai();
                    for e in &perlu {
                        let t = self.eks(e, &mut jj);
                        let pc = jj.pc.clone();
                        self.tugas(
                            format!("prasyarat `{}` saat dipanggil", nama),
                            e.span.baris,
                            t.term,
                            &pc,
                        );
                    }
                    // Kontrak hasil koleksi belum dapat dipakai sebagai asumsi
                    // pemanggil; return verifier tetap memeriksanya.
                    let koleksi = matches!(hasil, Ty::Array(_, _) | Ty::Irisan(_));
                    if !koleksi {
                        for e in &jamin {
                            let t = self.eks(e, &mut jj);
                            j.pc.push(t.term);
                        }
                    }
                    self.spek_selesai(lama_spek);
                    self.kontrak_aktif.pop();
                }
            }
        }
        Nl {
            term: res,
            ty: hasil,
            panjang: panjang_hasil,
            konstan: None,
        }
    }
}
