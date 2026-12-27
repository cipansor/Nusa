//! Penerjemahan ekspresi ke suku SMT-LIB2 beserta kewajiban buktinya
//! (batas indeks, luber, bagi nol, prasyarat panggilan).

use super::pengulangan::akar_tugas;
use super::*;

impl Vc<'_> {
    /// Nilai yang tidak dimodelkan: simbol segar tanpa batasan (selain
    /// rentang tipenya untuk analisis interval). Selalu sehat: verifier
    /// tidak dapat membuktikan apa pun yang bergantung pada isinya.
    pub(super) fn buram(&mut self, dasar: &str, ty: &Ty) -> Nl {
        let term = match ty {
            Ty::Kosong => "0".to_string(),
            _ => self.segar_nilai(dasar, ty),
        };
        let panjang = self.panjang_segar(&term, ty);
        Nl {
            term,
            ty: ty.clone(),
            panjang,
            rentang: None,
        }
    }

    /// Nilai fungsi dan panggilan lewat nilai: badan dan kontraknya tidak
    /// diketahui di sini, jadi fungsi yang memuatnya tidak diverifikasi.
    fn lewati_fungsi(&mut self, t: &Ty) -> Nl {
        self.lewat.get_or_insert_with(|| {
            "fungsi sebagai nilai belum dimodelkan oleh verifier".to_string()
        });
        self.buram("fungsi", t)
    }

    /// Tipe yang nilainya dimodelkan sebagai bilangan bulat SMT: bulat,
    /// logika, dan enumerasi tanpa muatan (nomor varian).
    fn termodel(&self, t: &Ty) -> bool {
        match t {
            Ty::Nama(n) => self.sema.enumerasi.get(n).is_some_and(|e| !e.bermuatan),
            lain => yg_bulat(lain) || bool_ty(lain),
        }
    }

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
        if self.sema.baca_lewat.contains(&e.id) {
            // Isi yang dibaca lewat pinjaman tidak dilacak: peminjam lain dan
            // penugasan lewat `&ubah` tidak pernah sampai ke sini.
            let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
            n = self.buram("isi", &t);
        }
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
                rentang: titik(*v as i128),
            },
            ExprKind::Huruf(v) => Nl {
                term: v.to_string(),
                ty: Ty::Huruf,
                panjang: None,
                rentang: titik(*v as i128),
            },
            ExprKind::Log(b) => Nl {
                term: b.to_string(),
                ty: Ty::Log,
                panjang: None,
                rentang: titik(*b as i128),
            },
            // `pecah` tidak dimodelkan: nilainya simbol bebas, bukan 0, agar
            // perbandingan dan konversinya tidak "terbukti" palsu.
            ExprKind::Pecah(_) => self.buram("pecah", &Ty::Pecah),
            ExprKind::Teks(t) => self.literal_teks(t),
            ExprKind::Var(_) if self.sema.fungsi_nilai.contains_key(&e.id) => {
                self.lewati_fungsi(&t)
            }
            ExprKind::Var(n) => match j.env.get(n) {
                Some(x) => x.clone(),
                None => self.buram(n, &t),
            },
            ExprKind::Biner(op, a, b) => {
                let x = self.eks(a, j);
                // Sisi kanan yang pasti tidak dihitung. Definisi rekursif
                // berargumen angka berhenti di sini.
                let penentu = match op {
                    BinOp::Dan => Some(0),
                    BinOp::Atau => Some(1),
                    _ => None,
                };
                if self.spek && penentu.is_some() && x.konstan() == penentu {
                    return x;
                }
                let y = match op {
                    BinOp::Dan | BinOp::Atau if !polos(b) => {
                        self.sisi_kanan(*op == BinOp::Dan, a, &x, b, j)
                    }
                    _ => self.eks(b, j),
                };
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
                            rentang: None,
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
                        rentang: None,
                    };
                }
                if t == Ty::Teks {
                    return self.sambungan(&x, &y, j);
                }
                if bool_ty(&t)
                    && !matches!(op, BinOp::Dan | BinOp::Atau)
                    && (!self.termodel(&x.ty) || !self.termodel(&y.ty))
                {
                    // Perbandingan `pecah`, `teks`, struk: hasilnya tidak
                    // diketahui verifier.
                    return self.buram("banding", &Ty::Log);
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
                    let rentang = match (op, x.batas(), y.batas()) {
                        (BinOp::Dan, Some(a), Some(b)) => match (a, b) {
                            ((0, 0), _) | (_, (0, 0)) => titik(0),
                            ((1, 1), (1, 1)) => titik(1),
                            _ => None,
                        },
                        (BinOp::Atau, Some(a), Some(b)) => match (a, b) {
                            ((1, 1), _) | (_, (1, 1)) => titik(1),
                            ((0, 0), (0, 0)) => titik(0),
                            _ => None,
                        },
                        (_, Some(a), Some(b)) => bandingkan_rentang(*op, a, b),
                        _ => None,
                    };
                    return Nl {
                        term: format!("({} {} {})", ins, x.term, y.term),
                        ty: Ty::Log,
                        panjang: None,
                        rentang,
                    };
                }
                if x.ty == Ty::Pecah || y.ty == Ty::Pecah {
                    // Aritmetika `pecah` tidak pernah menjebak (hasilnya
                    // inf/nan), dan nilainya tidak dimodelkan.
                    return self.buram("pecah", &Ty::Pecah);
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
                        let hitung = match (x.batas(), y.batas()) {
                            (Some(a), Some(b)) => rentang_aritmetika(*op, a, b),
                            _ => None,
                        };
                        let rentang = rentang_hasil(hitung, &x.ty, self.spek);
                        let (lo, hi) = batas128(&x.ty);
                        if self.spek {
                            return Nl {
                                term: res,
                                ty: x.ty,
                                panjang: None,
                                rentang,
                            };
                        }
                        let desk = format!("tidak luber pada `{}`", op.simbol());
                        if di_dalam(hitung, (lo, hi)) {
                            self.tugas_pasti(desk, e.span.baris);
                        } else {
                            self.tugas(
                                desk,
                                e.span.baris,
                                format!("(and (<= {} {}) (<= {} {}))", num(lo), res, res, num(hi)),
                                &pc,
                            );
                        }
                        Nl {
                            term: res,
                            ty: x.ty,
                            panjang: None,
                            rentang,
                        }
                    }
                    BinOp::Bagi | BinOp::Sisa => {
                        if !self.spek {
                            let bukan_nol = matches!(y.batas(), Some((a, b)) if a > 0 || b < 0);
                            if bukan_nol {
                                self.tugas_pasti("pembagi tidak nol".into(), e.span.baris);
                            } else {
                                self.tugas(
                                    "pembagi tidak nol".into(),
                                    e.span.baris,
                                    format!("(not (= {} 0))", y.term),
                                    &pc,
                                );
                            }
                            // Bilangan bertanda: MIN / -1 (dan MIN % -1) luber
                            // di kedua mesin eksekusi.
                            let (lo, _) = batas128(&x.ty);
                            if yg_bulat(&x.ty) && lo < 0 {
                                let desk = format!("tidak luber pada `{}`", op.simbol());
                                let aman = matches!(x.batas(), Some((a, _)) if a > lo)
                                    || matches!(y.batas(), Some((a, b)) if a > -1 || b < -1);
                                if aman {
                                    self.tugas_pasti(desk, e.span.baris);
                                } else {
                                    self.tugas(
                                        desk,
                                        e.span.baris,
                                        format!(
                                            "(not (and (= {} {}) (= {} (- 1))))",
                                            x.term,
                                            num(lo),
                                            y.term
                                        ),
                                        &pc,
                                    );
                                }
                            }
                        }
                        let q = bagi_t(&x.term, &y.term);
                        let res = if *op == BinOp::Bagi {
                            q
                        } else {
                            format!("(- {} (* {} {}))", x.term, y.term, q)
                        };
                        // Di spesifikasi MIN / -1 tidak diperiksa, jadi hasilnya
                        // bisa di luar rentang tipe.
                        let rentang = match (x.konstan(), y.konstan(), op) {
                            (Some(a), Some(b), BinOp::Bagi) => a.checked_div(b).and_then(titik),
                            (Some(a), Some(b), BinOp::Sisa) => a.checked_rem(b).and_then(titik),
                            _ => None,
                        };
                        let rentang = rentang.or(self.spek.then_some(TAK_BERBATAS));
                        Nl {
                            term: res,
                            ty: x.ty,
                            panjang: None,
                            rentang,
                        }
                    }
                    BinOp::GeserKiri | BinOp::GeserKanan => {
                        self.lewat = Some("operator geser belum dimodelkan oleh verifier".into());
                        Nl {
                            term: x.term,
                            ty: x.ty,
                            panjang: None,
                            rentang: None,
                        }
                    }
                    _ => self.buram("biner", &t),
                }
            }
            ExprKind::Uner(op, a) => {
                let x = self.eks(a, j);
                match op {
                    UnOp::Bukan => Nl {
                        term: format!("(not {})", x.term),
                        ty: Ty::Log,
                        panjang: None,
                        rentang: match x.batas() {
                            Some((0, 0)) => titik(1),
                            Some((1, 1)) => titik(0),
                            _ => None,
                        },
                    },
                    UnOp::Neg if x.ty == Ty::Pecah => self.buram("pecah", &Ty::Pecah),
                    UnOp::Neg => {
                        let res = format!("(- 0 {})", x.term);
                        let (lo, hi) = batas128(&x.ty);
                        let hitung = x
                            .batas()
                            .and_then(|(a, b)| Some((b.checked_neg()?, a.checked_neg()?)));
                        let rentang = rentang_hasil(hitung, &x.ty, self.spek);
                        if self.spek {
                            return Nl {
                                term: res,
                                ty: x.ty,
                                panjang: None,
                                rentang,
                            };
                        }
                        if di_dalam(hitung, (lo, hi)) {
                            self.tugas_pasti("tidak luber pada `-`".into(), e.span.baris);
                        } else {
                            let pc = j.pc.clone();
                            self.tugas(
                                "tidak luber pada `-`".into(),
                                e.span.baris,
                                format!("(and (<= {} {}) (<= {} {}))", num(lo), res, res, num(hi)),
                                &pc,
                            );
                        }
                        Nl {
                            term: res,
                            ty: x.ty,
                            panjang: None,
                            rentang,
                        }
                    }
                }
            }
            ExprKind::Indeks { dasar, indeks } => {
                let mut d = self.eks(dasar, j);
                if d.ty == Ty::Teks {
                    // Isi teks tidak dimodelkan, panjangnya (bila diketahui)
                    // cukup untuk kewajiban batas indeks.
                    let i = self.eks(indeks, j);
                    match d.panjang.clone() {
                        Some(len) if !self.spek => {
                            let pc = j.pc.clone();
                            let desk = format!("indeks dalam batas (0 <= i < {})", len);
                            if indeks_pasti(&i, &len) {
                                self.tugas_pasti(desk, e.span.baris);
                            } else {
                                self.tugas(
                                    desk,
                                    e.span.baris,
                                    format!("(and (<= 0 {}) (< {} {}))", i.term, i.term, len),
                                    &pc,
                                );
                            }
                        }
                        Some(_) => {}
                        None => {
                            self.lewat.get_or_insert_with(|| {
                                "indeks teks tanpa panjang yang diketahui belum dimodelkan".into()
                            });
                        }
                    }
                    return self.buram("huruf", &t);
                }
                if !matches!(d.ty, Ty::Array(_, _) | Ty::Irisan(_)) {
                    self.eks(indeks, j);
                    self.lewat.get_or_insert_with(|| {
                        format!(
                            "indeks pada `{}` belum dimodelkan oleh verifier",
                            d.ty.sebutan()
                        )
                    });
                    return self.buram("elemen", &t);
                }
                let i = self.eks(indeks, j);
                self.baca_ulang(&mut d, dasar, indeks, j);
                let len = self.panj(d.clone());
                let elemen = elemen(&d.ty);
                let panjang = self.panjang_segar("elemen", &elemen);
                if self.spek {
                    return Nl {
                        term: format!("(select {} {})", d.term, i.term),
                        ty: elemen,
                        panjang,
                        rentang: None,
                    };
                }
                let pc = j.pc.clone();
                let desk = format!("indeks dalam batas (0 <= i < {})", len);
                if indeks_pasti(&i, &len) {
                    self.tugas_pasti(desk, e.span.baris);
                } else {
                    self.tugas(
                        desk,
                        e.span.baris,
                        format!("(and (<= 0 {}) (< {} {}))", i.term, i.term, len),
                        &pc,
                    );
                }
                Nl {
                    term: format!("(select {} {})", d.term, i.term),
                    ty: elemen,
                    panjang,
                    rentang: None,
                }
            }
            ExprKind::Potong {
                dasar,
                dari,
                sampai,
                inklusif,
            } => {
                let mut d = self.eks(dasar, j);
                self.lengkapi_panjang(&mut d, j);
                let len = self.panj(d);
                let a = match dari {
                    Some(x) => self.eks(x, j).term,
                    None => "0".into(),
                };
                let b = match sampai {
                    Some(x) => {
                        let n = self.eks(x, j).term;
                        match n.parse::<i128>() {
                            Ok(k) => (k + *inklusif as i128).to_string(),
                            _ if *inklusif => format!("(+ {} 1)", n),
                            _ => n,
                        }
                    }
                    None => len.clone(),
                };
                let angka = |s: &str| s.parse::<i128>().ok();
                let pasti = match (angka(&a), angka(&b), angka(&len)) {
                    (Some(a), Some(b), Some(n)) => 0 <= a && a <= b && b <= n,
                    _ => a == "0" && b == len,
                };
                let syarat = format!("(and (<= 0 {a}) (<= {a} {b}) (<= {b} {len}))");
                let selisih = match (angka(&a), angka(&b)) {
                    (Some(a), Some(b)) => num(b - a),
                    (Some(0), _) => b.clone(),
                    _ => format!("(- {} {})", b, a),
                };
                let panjang = if pasti {
                    selisih
                } else if self.spek {
                    // Klausa kontrak tidak dijalankan, jadi batasnya tidak
                    // pernah diperiksa: potongan yang tidak sah dianggap
                    // kosong supaya panjangnya tetap tidak negatif.
                    let ite = format!("(ite {} {} 0)", syarat, selisih);
                    self.definisi("potong_panjang", &Ty::Bil, ite)
                } else {
                    self.definisi("potong_panjang", &Ty::Bil, selisih)
                };
                if !self.spek {
                    let desk = format!("potongan di dalam teks (0 <= a <= b <= {})", len);
                    if pasti {
                        self.tugas_pasti(desk, e.span.baris);
                    } else {
                        let pc = j.pc.clone();
                        self.tugas(desk, e.span.baris, syarat.clone(), &pc);
                        // Batas potongan selalu diperiksa saat jalan, jadi
                        // sesudahnya pasti benar.
                        j.pc.push(syarat);
                    }
                }
                self.teks_nl(panjang)
            }
            ExprKind::Sebagai { nilai, ty } if *ty == Ty::Teks => {
                // Tidak pernah menjebak.
                let x = self.eks(nilai, j);
                match x.ty {
                    Ty::Teks => x,
                    Ty::Huruf => self.teks_nl("1".into()),
                    Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Nat | Ty::Nat8 => self.teks_dari_angka(&x),
                    _ => self.buram("teks", &Ty::Teks),
                }
            }
            ExprKind::Sebagai { nilai, ty } if *ty == Ty::Pecah => {
                let x = self.eks(nilai, j);
                if x.ty == Ty::Teks {
                    return self.teks_ke_angka(&x, ty, e.span.baris, j);
                }
                // Konversi dari bilangan tidak pernah menjebak.
                self.buram("pecah", &Ty::Pecah)
            }
            ExprKind::Sebagai { nilai, ty } => {
                let x = self.eks(nilai, j);
                if x.ty == Ty::Teks {
                    return self.teks_ke_angka(&x, ty, e.span.baris, j);
                }
                if self.spek {
                    let rentang = Some(x.batas().unwrap_or(TAK_BERBATAS));
                    return Nl {
                        term: x.term,
                        ty: ty.clone(),
                        panjang: None,
                        rentang,
                    };
                }
                let (lo, hi) = batas128(ty);
                let desk = format!("nilai muat saat `sebagai {}`", ty.sebutan());
                if di_dalam(x.batas(), (lo, hi)) {
                    self.tugas_pasti(desk, e.span.baris);
                } else {
                    let pc = j.pc.clone();
                    self.tugas(
                        desk,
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
                }
                let rentang = if yg_bulat(ty) {
                    rentang_hasil(x.batas(), ty, false)
                } else {
                    None
                };
                Nl {
                    term: x.term,
                    ty: ty.clone(),
                    panjang: None,
                    rentang,
                }
            }
            ExprKind::Ulang { nilai, n } => {
                let v = self.eks(nilai, j);
                let nama = self.segar("larik", &t);
                // Isi di luar panjang larik ikut bernilai `v`; itu tidak
                // teramati karena indeks dan kesamaan larik dibatasi
                // panjangnya.
                if self.muat_elemen(&v) && (self.termodel(&v.ty) || larik_skalar(&v.ty)) {
                    j.pc.push(format!("(= {} ((as const {}) {}))", nama, sort(&t), v.term));
                }
                Nl {
                    term: nama,
                    ty: t,
                    panjang: Some(n.to_string()),
                    rentang: None,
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
                    if self.muat_elemen(&v) {
                        j.pc.push(format!("(= (select {} {}) {})", nama, i, v.term));
                    }
                }
                Nl {
                    term: nama,
                    ty,
                    panjang: Some(panjang),
                    rentang: None,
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
                    rentang: None,
                }
            }
            ExprKind::Varian {
                enumerasi,
                varian,
                muatan,
            } => {
                let enumerasi = nama_lengkap(&t, enumerasi);
                for m in muatan {
                    self.eks(m, j);
                    self.lewat.get_or_insert_with(|| {
                        "konstruksi enumerasi bermuatan belum dimodelkan oleh verifier".into()
                    });
                }
                let term = self
                    .sema
                    .enumerasi
                    .get(enumerasi)
                    .and_then(|e| e.posisi(varian))
                    .map(|i| i.to_string())
                    .unwrap_or_else(|| "0".into());
                Nl {
                    term,
                    ty: t,
                    panjang: None,
                    rentang: None,
                }
            }
            // Isi struk tidak dimodelkan: medan adalah simbol bebas bertipe
            // medannya (dulu 0, yang membuat indeks `a[s.x]` "terbukti").
            ExprKind::Medan { dasar, nama } => {
                self.eks(dasar, j);
                self.buram(nama, &t)
            }
            ExprKind::Alamat { ubah, dasar } => {
                let mut d = self.eks(dasar, j);
                self.lengkapi_panjang(&mut d, j);
                if *ubah {
                    self.pinjam_ubah(dasar, j);
                }
                Nl {
                    term: "0".into(),
                    ty: t,
                    panjang: d.panjang,
                    rentang: None,
                }
            }
            ExprKind::Jika(p) if self.spek => self.jika_kontrak(p, &t, j),
            ExprKind::Jika(p) => self.jika_nilai(p, &t, j),
            ExprKind::Cocok(_) => {
                self.lewati_cocok(j);
                self.buram("cocok", &t)
            }
            ExprKind::Closure(_) | ExprKind::PanggilNilai { .. } => self.lewati_fungsi(&t),
            ExprKind::Panggil { nama, args, .. } => {
                self.dipinjam_ubah.push(Vec::new());
                let hasil = self.panggil_eks(e, nama, args, j);
                for n in self.dipinjam_ubah.pop().unwrap_or_default() {
                    self.havok_elemen(j, &n);
                }
                hasil
            }
        }
    }

    /// `x + y` pada teks: isinya tidak dimodelkan, panjangnya jumlah
    /// keduanya. Jumlah itu tidak dapat melewati `bil`: memorinya sudah habis
    /// jauh sebelumnya.
    fn sambungan(&mut self, x: &Nl, y: &Nl, j: &mut Jalur) -> Nl {
        let panjang = [x, y].map(|n| self.panjang_bagian(n, j));
        let l = match (panjang[0].parse::<i128>(), panjang[1].parse::<i128>()) {
            (Ok(a), Ok(b)) => (a + b).to_string(),
            _ => {
                let jumlah = format!("(+ {} {})", panjang[0], panjang[1]);
                let l = self.definisi("sambung_panjang", &Ty::Bil, jumlah);
                j.pc.push(rentang_panjang(&l));
                l
            }
        };
        self.teks_nl(l)
    }

    /// `&ubah dasar`: peminjamnya boleh menulis apa saja ke sana.
    ///
    /// Sebagai argumen, nilai lamanya masih boleh dibaca argumen berikutnya,
    /// jadi isinya baru dilupakan setelah panggilan selesai. Pinjaman yang
    /// disimpan (`tetap r = &ubah a`) dilupakan sekarang juga: `a` tidak dapat
    /// dibaca selama `r` hidup, jadi simbol barunya mewakili isi `a` setelah
    /// `r` berakhir.
    fn pinjam_ubah(&mut self, dasar: &Expr, j: &mut Jalur) {
        let Some(n) = akar_tugas(dasar) else {
            return;
        };
        match self.dipinjam_ubah.last_mut() {
            Some(d) => d.push(n.to_string()),
            None => self.havok_elemen(j, n),
        }
    }

    /// Sisi kanan `x dan b` / `x atau b` hanya dievaluasi bila `x` benar
    /// (salah). Fakta dan perubahan darinya tidak berlaku di jalur yang
    /// melewatinya.
    fn sisi_kanan(&mut self, dan: bool, a: &Expr, x: &Nl, b: &Expr, j: &mut Jalur) -> Nl {
        let bukan_x = format!("(not {})", x.term);
        let mut masuk = j.clone();
        masuk
            .pc
            .push(if dan { x.term.clone() } else { bukan_x.clone() });
        persempit(&mut masuk, a, dan);
        let sebelum = masuk.clone();
        let y = self.eks(b, &mut masuk);
        if masuk.pc.sama(&sebelum.pc) && Peta::beda(&masuk.env, &sebelum.env).is_empty() {
            return y;
        }
        let mut lewati = j.clone();
        lewati.pc.push(if dan { bukan_x } else { x.term.clone() });
        let (benar, salah) = if dan {
            (masuk, lewati)
        } else {
            (lewati, masuk)
        };
        *j = self.gabung(&x.term, &j.pc, benar, salah);
        y
    }

    /// Wadah `dasar[indeks]` dibaca setelah indeksnya dievaluasi: panggilan
    /// di indeks boleh mengubahnya.
    fn baca_ulang(&mut self, d: &mut Nl, dasar: &Expr, indeks: &Expr, j: &Jalur) {
        if indeks.tanpa_panggilan() {
            return;
        }
        match &dasar.kind {
            ExprKind::Var(n) => {
                if let Some(baru) = j.env.get(n) {
                    *d = baru.clone();
                }
            }
            ExprKind::ArrayLit(_) | ExprKind::Ulang { .. } | ExprKind::Panggil { .. } => {}
            _ => {
                self.lewat.get_or_insert_with(|| {
                    "indeks berisi panggilan pada wadah bertingkat belum dimodelkan".into()
                });
            }
        }
    }

    /// Elemen larik selalu muat di tipenya. Di kontrak hitungannya tidak
    /// terbatas, jadi elemen yang mungkin tidak muat dianggap tidak diketahui.
    fn muat_elemen(&self, v: &Nl) -> bool {
        !self.spek || !yg_bulat(&v.ty) || di_dalam(v.batas(), batas128(&v.ty))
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
                rentang: None,
            };
        }
        if let Some(Panggilan::Pustaka(f)) = jenis {
            return self.pustaka(f, args, j);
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
                            rentang: None,
                        };
                    };
                    let rentang = match l.parse::<i128>() {
                        Ok(k) => titik(k),
                        Err(_) => Some((0, i64::MAX as i128)),
                    };
                    return Nl {
                        term: l,
                        ty: Ty::Bil,
                        panjang: None,
                        rentang,
                    };
                }
                "ambil" => {
                    let mut a = self.eks(&args[0], j);
                    let i = self.eks(&args[1], j);
                    self.baca_ulang(&mut a, &args[0], &args[1], j);
                    let len = self.panj(a.clone());
                    let pc = j.pc.clone();
                    if indeks_pasti(&i, &len) {
                        self.tugas_pasti("indeks `ambil` di dalam batas".into(), e.span.baris);
                    } else {
                        self.tugas(
                            "indeks `ambil` di dalam batas".into(),
                            e.span.baris,
                            format!("(and (<= 0 {}) (< {} {}))", i.term, i.term, len),
                            &pc,
                        );
                    }
                    let ty = elemen(&a.ty);
                    return Nl {
                        term: format!("(select {} {})", a.term, i.term),
                        panjang: self.panjang_segar("elemen", &ty),
                        ty,
                        rentang: None,
                    };
                }
                _ => {
                    for a in args {
                        self.eks(a, j);
                    }
                    if matches!(kanonik, "sisip" | "hapus" | "keluarkan" | "tukar") {
                        self.lewat.get_or_insert_with(|| {
                            format!("`{}` pada `Daftar` belum dimodelkan oleh verifier", kanonik)
                        });
                    }
                    return self.buram(&format!("{}_hasil", kanonik), &hasil_ty);
                }
            }
        }
        if let Some(Panggilan::Nilai) = jenis {
            return self.lewati_fungsi(&hasil_ty);
        }
        if let Some(Panggilan::Lemma(nama)) = &jenis {
            self.pakai_lemma(nama, args, e.span.baris, j);
            return self.buram("lemma", &Ty::Kosong);
        }
        // Fungsi generik diwakili salinan yang dipanggil di sini.
        let nama = match &jenis {
            Some(Panggilan::Fungsi(n)) => n.as_str(),
            _ => nama,
        };
        let prog = self.prog;
        let indeks = self.indeks_fungsi.get(nama).copied();
        let f = indeks.map(|i| &prog.fungsi[i]);
        let mut argv = Vec::new();
        for (k, a) in args.iter().enumerate() {
            let p = f.and_then(|f| f.params.get(k)).map(|p| &p.ty);
            let mut n = self.argumen(a, p, j);
            if n.ty == Ty::Teks {
                self.lengkapi_panjang(&mut n, j);
            }
            argv.push(n);
        }
        let baris = e.span.baris;
        if let (true, Some(i)) = (self.spek, indeks) {
            return self.sebut(i, &argv, baris, j);
        }
        if let Some(i) = indeks {
            self.turun_saat_jalan(i, &argv, baris, j);
        }
        let hasil = f.map_or(hasil_ty, |f| f.hasil.clone());
        let kontrak = f.filter(|f| {
            boleh_verifikasi(&f.hasil)
                && f.params.iter().all(|p| boleh_verifikasi(&p.ty))
                && !ada_lompat(&f.badan)
        });
        let res = self.segar_nilai(&format!("{}_hasil", nama), &hasil);
        let panjang_hasil = match &hasil {
            Ty::Array(_, n) => Some(n.to_string()),
            Ty::Irisan(_) => {
                let l = self.segar(&format!("{}_len", res), &Ty::Bil);
                j.pc.push(rentang_panjang(&l));
                Some(l)
            }
            lain => self.panjang_segar(&res, lain),
        };
        if let Some(f) = kontrak {
            let mut jj = j.clone();
            for (p, v) in f.params.iter().zip(&argv) {
                jj.env.insert(
                    p.nama.clone(),
                    Nl {
                        term: v.term.clone(),
                        ty: p.ty.clone(),
                        panjang: v.panjang.clone(),
                        rentang: if p.ty == v.ty { v.rentang } else { None },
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
                        rentang: None,
                    },
                );
            }
            let lama_spek = self.spek_mulai();
            for e in &f.perlu {
                let t = self.eks(e, &mut jj);
                let pc = jj.pc.clone();
                let desk = format!("prasyarat `{}` saat dipanggil", nama);
                if t.konstan() == Some(1) {
                    self.tugas_pasti(desk, e.span.baris);
                } else {
                    self.tugas(desk, e.span.baris, t.term, &pc);
                }
            }
            // Fungsi itu sudah selesai dan mengembalikan `res`, jadi
            // kontraknya berlaku dan `res` nilai matematisnya.
            if let Some(i) = indeks.filter(|&i| self.logika[i].dipakai && self.logika[i].murni) {
                let nilai = self.sebut(i, &argv, baris, j);
                j.pc.push(format!("(= {} {})", res, nilai.term));
            }
            // Kontrak hasil koleksi belum dapat dipakai sebagai asumsi
            // pemanggil; return verifier tetap memeriksanya.
            if !matches!(hasil, Ty::Array(_, _) | Ty::Irisan(_)) {
                for e in &f.jamin {
                    let t = self.eks(e, &mut jj);
                    j.pc.push(t.term);
                }
            }
            self.spek_selesai(lama_spek);
        }
        Nl {
            term: res,
            ty: hasil,
            panjang: panjang_hasil,
            rentang: None,
        }
    }
}

/// Indeks `i` pasti di `[0, len)` bila panjangnya konstan.
pub(super) fn indeks_pasti(i: &Nl, len: &str) -> bool {
    match len.parse::<i128>() {
        Ok(n) if n > 0 => di_dalam(i.batas(), (0, n - 1)),
        _ => false,
    }
}
