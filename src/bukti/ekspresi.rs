//! Penerjemahan ekspresi ke suku SMT-LIB2 beserta kewajiban buktinya
//! (batas indeks, luber, bagi nol, prasyarat panggilan).

use super::*;

impl<'a> Vc<'a> {
    /// Nilai yang tidak dimodelkan: simbol segar tanpa batasan (selain
    /// rentang tipenya untuk analisis interval). Selalu sehat: verifier
    /// tidak dapat membuktikan apa pun yang bergantung pada isinya.
    pub(super) fn buram(&mut self, dasar: &str, ty: &Ty) -> Nl {
        let term = match ty {
            Ty::Kosong => "0".to_string(),
            _ => self.segar_nilai(dasar, ty),
        };
        let panjang = self.panjang_segar(&term, ty);
        Nl::baru(term, lihat(ty).clone()).berpanjang(panjang)
    }

    /// Nilai fungsi dan panggilan lewat nilai: badan dan kontraknya tidak
    /// diketahui di sini, jadi fungsi yang memuatnya tidak diverifikasi.
    fn lewati_fungsi(&mut self, t: &Ty) -> Nl {
        self.lewat.get_or_insert_with(|| {
            "fungsi sebagai nilai belum dimodelkan oleh verifier".to_string()
        });
        self.buram("fungsi", t)
    }

    /// Suku ekspresi. Suku yang panjang diikat ke konstanta segar agar
    /// ekspresi bertingkat (`1 + 1 + ... + 1`) tidak membuat setiap kewajiban
    /// bukti di dalamnya memuat salinan suku yang terus membesar.
    pub(super) fn eks(&mut self, e: &'a Expr, j: &mut Jalur) -> Nl {
        let mut n = self.eks_dalam(e, j);
        if self.sema.baca_lewat.contains(&e.id) && matches!(n.ty, Ty::Ref { .. }) {
            // Isi yang dibaca lewat `&ubah` tidak dilacak: penugasan lewat
            // peminjam lain tidak pernah sampai ke sini.
            let t = self.tipe(e);
            n = self.buram("isi", &t);
        }
        if n.term.len() > BATAS_SUKU {
            n.term = self.definisi("e", &n.ty.clone(), std::mem::take(&mut n.term));
        }
        n
    }

    fn eks_dalam(&mut self, e: &'a Expr, j: &mut Jalur) -> Nl {
        let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
        match &e.kind {
            ExprKind::Bil(v) => Nl::baru(num(*v as i128), t).berentang(titik(*v as i128)),
            ExprKind::Huruf(v) => Nl::baru(v.to_string(), Ty::Huruf).berentang(titik(*v as i128)),
            ExprKind::Log(b) => Nl::baru(b.to_string(), Ty::Log).berentang(titik(*b as i128)),
            // `pecah` tidak dimodelkan: nilainya simbol bebas, bukan 0, agar
            // perbandingan dan konversinya tidak "terbukti" palsu.
            ExprKind::Pecah(_) => self.buram("pecah", &Ty::Pecah),
            ExprKind::Teks(t) => self.literal_teks(t),
            ExprKind::Var(_) if self.sema.fungsi_nilai.contains_key(&e.id) => {
                self.lewati_fungsi(&t)
            }
            ExprKind::Var(n) => match j.env.get(n).cloned() {
                // Ikatan `kasus` ke tempat yang boleh diubah dilacak isinya.
                // Sebagai nilai, yang diserahkan pinjamannya.
                Some(_) if matches!(t, Ty::Ref { ubah: true, .. }) => self.pinjaman(e, t, j),
                Some(x) => x,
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
                    && !(self.skalar_smt(&x.ty) && self.skalar_smt(&y.ty))
                {
                    let sama = self.sama(&x, &y);
                    return Nl::baru(
                        match (op, sama.as_str()) {
                            (BinOp::Sama, _) => sama,
                            (_, "true") => "false".into(),
                            (_, "false") => "true".into(),
                            _ => format!("(not {sama})"),
                        },
                        Ty::Log,
                    );
                }
                if t == Ty::Teks {
                    return self.sambungan(&x, &y, j);
                }
                if bool_ty(&t)
                    && !matches!(op, BinOp::Dan | BinOp::Atau)
                    && !(self.skalar_smt(&x.ty) && self.skalar_smt(&y.ty))
                {
                    // Urutan `pecah` dan `teks` tidak diketahui verifier.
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
                    return Nl::baru(format!("({} {} {})", ins, x.term, y.term), Ty::Log)
                        .berentang(rentang);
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
                            return Nl::baru(res, x.ty).berentang(rentang);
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
                        Nl::baru(res, x.ty).berentang(rentang)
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
                        Nl::baru(res, x.ty).berentang(rentang)
                    }
                    BinOp::GeserKiri | BinOp::GeserKanan => {
                        self.lewat = Some("operator geser belum dimodelkan oleh verifier".into());
                        Nl::baru(x.term, x.ty)
                    }
                    _ => self.buram("biner", &t),
                }
            }
            ExprKind::Uner(op, a) => {
                let x = self.eks(a, j);
                match op {
                    UnOp::Bukan => {
                        Nl::baru(format!("(not {})", x.term), Ty::Log).berentang(match x.batas() {
                            Some((0, 0)) => titik(1),
                            Some((1, 1)) => titik(0),
                            _ => None,
                        })
                    }
                    UnOp::Neg if x.ty == Ty::Pecah => self.buram("pecah", &Ty::Pecah),
                    UnOp::Neg => {
                        let res = format!("(- 0 {})", x.term);
                        let (lo, hi) = batas128(&x.ty);
                        let hitung = x
                            .batas()
                            .and_then(|(a, b)| Some((b.checked_neg()?, a.checked_neg()?)));
                        let rentang = rentang_hasil(hitung, &x.ty, self.spek);
                        if self.spek {
                            return Nl::baru(res, x.ty).berentang(rentang);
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
                        Nl::baru(res, x.ty).berentang(rentang)
                    }
                }
            }
            ExprKind::Indeks { dasar, indeks } => {
                let (d, i) = self.dasar_dan_indeks(dasar, indeks, j);
                let desk = match &d.panjang {
                    Some(len) => format!("indeks dalam batas (0 <= i < {len})"),
                    None => String::new(),
                };
                self.elemen_ke(&d, &i, desk, e, j)
            }
            ExprKind::Potong {
                dasar,
                dari,
                sampai,
                inklusif,
            } => {
                let mut d = self.eks_dasar(dasar, j);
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
                    return Nl::baru(x.term, ty.clone()).berentang(rentang);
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
                Nl::baru(x.term, ty.clone()).berentang(rentang)
            }
            ExprKind::Ulang { nilai, n } => {
                let v = self.eks(nilai, j);
                let nama = self.segar("larik", &t);
                // Isi di luar panjang larik ikut bernilai `v`; itu tidak
                // teramati karena indeks dan kesamaan larik dibatasi
                // panjangnya.
                let (srt, isi) = (self.sort(&t), self.isi_larik(&v));
                self.catat_elemen(&v, &isi, format!("(= {nama} ((as const {srt}) {isi}))"), j);
                let n = Nl::baru(nama, t).berpanjang(Some(n.to_string()));
                self.catat_larik(&n, j);
                n
            }
            ExprKind::ArrayLit(isi) => {
                let nama = self.segar("larik", &t);
                for (i, x) in isi.iter().enumerate() {
                    let v = self.eks(x, j);
                    let isi = self.isi_larik(&v);
                    self.catat_elemen(&v, &isi, format!("(= (select {nama} {i}) {isi})"), j);
                }
                let panjang = panjang_tipe(&t).or(Some("0".into()));
                let n = Nl::baru(nama, t).berpanjang(panjang);
                self.catat_larik(&n, j);
                n
            }
            ExprKind::StrukLit { medan, .. } => {
                let isi = medan
                    .iter()
                    .map(|(nama, v)| (nama.as_str(), self.eks(v, j)));
                let isi = isi.collect();
                self.literal_struk(t, isi)
            }
            ExprKind::Varian {
                enumerasi,
                varian,
                muatan,
            } => {
                let isi: Vec<Nl> = muatan.iter().map(|m| self.eks(m, j)).collect();
                let info = self.sema.enumerasi.get(nama_lengkap(&t, enumerasi));
                let posisi = info.and_then(|e| e.posisi(varian)).unwrap_or(0);
                if !self.bertingkat(&t) {
                    let n = Nl::baru(posisi.to_string(), t);
                    return n.berentang(titik(posisi as i128));
                }
                let n = self.literal_varian(t, posisi, isi);
                self.catat_sah(&n, j);
                n
            }
            ExprKind::Medan { dasar, nama } => {
                let d = self.eks_dasar(dasar, j);
                self.medan_atau_buram(&d, nama, e)
            }
            // `&x` dimodelkan sebagai isi `x`: selama dipinjam tidak berubah.
            ExprKind::Alamat { ubah: false, dasar } => {
                let mut d = self.eks_dasar(dasar, j);
                if !matches!(d.ty, Ty::Ref { .. }) {
                    self.lengkapi_panjang(&mut d, j);
                    return d;
                }
                let t = self.tipe(dasar);
                let panjang = d.panjang;
                self.buram("isi", lihat(&t)).berpanjang(panjang)
            }
            ExprKind::Alamat { ubah: true, dasar } => self.pinjaman(dasar, t, j),
            ExprKind::Jika(p) if self.spek => self.jika_kontrak(p, &t, j),
            ExprKind::Jika(p) => self.jika_nilai(p, &t, j),
            ExprKind::Cocok(p) => self.cocok_nilai(p, &t, j),
            ExprKind::Closure(_) | ExprKind::PanggilNilai { .. } => self.lewati_fungsi(&t),
            ExprKind::Panggil { nama, args, .. } => {
                self.dipinjam_ubah.push(Vec::new());
                let hasil = self.panggil_eks(e, nama, args, j);
                for n in self.dipinjam_ubah.pop().unwrap_or_default() {
                    self.lupakan(&n, j);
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

    /// Pinjaman `&ubah` ke tempat `dasar` sebagai nilai bertipe `t`. Dari
    /// isinya hanya panjang larik dan irisan yang tetap; teksnya dapat diganti
    /// teks lain yang lebih pendek.
    fn pinjaman(&mut self, dasar: &'a Expr, t: Ty, j: &mut Jalur) -> Nl {
        let mut d = self.pinjam_ubah(dasar, j);
        self.lengkapi_panjang(&mut d, j);
        let panjang = d.panjang.filter(|_| d.ty != Ty::Teks);
        Nl::baru("0", t).berpanjang(panjang)
    }

    /// `&ubah dasar`: peminjamnya boleh menulis apa saja ke sana.
    ///
    /// Sebagai argumen, nilai lamanya masih boleh dibaca argumen berikutnya,
    /// jadi isinya baru dilupakan setelah panggilan selesai. Pinjaman yang
    /// disimpan (`tetap r = &ubah a`) dilupakan sekarang juga: `a` tidak dapat
    /// dibaca selama `r` hidup, jadi simbol barunya mewakili isi `a` setelah
    /// `r` berakhir.
    pub(super) fn pinjam_ubah(&mut self, dasar: &'a Expr, j: &mut Jalur) -> Nl {
        let (nilai, jejak) = self.telusuri(dasar, j);
        if let Some(t) = jejak {
            match self.dipinjam_ubah.last_mut() {
                Some(d) => d.push(t),
                None => self.lupakan(&t, j),
            }
        }
        nilai
    }

    /// Nilai yang hanya dilihat isinya: dasar `d.x`, `d[i]`, atau
    /// `d.panjang()`.
    pub(super) fn eks_dasar(&mut self, e: &'a Expr, j: &mut Jalur) -> Nl {
        match &e.kind {
            ExprKind::Var(n) if !self.sema.fungsi_nilai.contains_key(&e.id) => match j.env.get(n) {
                Some(x) => x.clone(),
                None => self.eks(e, j),
            },
            _ => self.eks(e, j),
        }
    }

    /// Sisi kanan `x dan b` / `x atau b` hanya dievaluasi bila `x` benar
    /// (salah). Fakta dan perubahan darinya tidak berlaku di jalur yang
    /// melewatinya.
    fn sisi_kanan(&mut self, dan: bool, a: &Expr, x: &Nl, b: &'a Expr, j: &mut Jalur) -> Nl {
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

    /// Wadah dan indeks `dasar[indeks]`. Wadahnya dibaca setelah indeksnya
    /// dihitung: panggilan di indeks boleh mengubahnya.
    fn dasar_dan_indeks(&mut self, dasar: &'a Expr, indeks: &'a Expr, j: &mut Jalur) -> (Nl, Nl) {
        let d = self.eks_dasar(dasar, j);
        if indeks.tanpa_panggilan() {
            return (d, self.eks(indeks, j));
        }
        let akar = tempat::akar(dasar);
        let kini = |j: &Jalur| {
            j.env
                .get(akar?)
                .map(|n| (n.term.clone(), n.panjang.clone()))
        };
        let sebelum = kini(j);
        let i = self.eks(indeks, j);
        if kini(j) == sebelum {
            return (d, i);
        }
        match &dasar.kind {
            ExprKind::Var(_) => (self.eks_dasar(dasar, j), i),
            _ => {
                self.lewat.get_or_insert_with(|| {
                    "indeks yang mengubah wadahnya sendiri belum dimodelkan".into()
                });
                (d, i)
            }
        }
    }

    fn isi_larik(&mut self, v: &Nl) -> String {
        self.tautkan_panjang(v);
        self.utuh(v)
    }

    /// `fakta`: larik baru berisi `isi`, yaitu nilai `v`.
    ///
    /// Elemen larik selalu dianggap muat di tipenya. Di kontrak hitungannya
    /// tidak terbatas, jadi elemen yang tidak muat menjadi tidak diketahui.
    fn catat_elemen(&mut self, v: &Nl, isi: &str, fakta: String, j: &mut Jalur) {
        let tentu = !self.spek || v.literal() && self.muat(v);
        let syarat = match tentu {
            true => None,
            false => self.syarat_tipe(&v.ty, isi),
        };
        j.pc.push(match syarat {
            Some(s) => format!("(=> {s} {fakta})"),
            None => fakta,
        });
    }

    pub(super) fn panggil_eks(
        &mut self,
        e: &'a Expr,
        nama: &str,
        args: &'a [Expr],
        j: &mut Jalur,
    ) -> Nl {
        let hasil_ty = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Kosong);
        let jenis = self.sema.panggil.get(&e.id).cloned();
        let kanonik = match &jenis {
            Some(Panggilan::Bawaan(n)) => n.as_str(),
            _ => crate::analisis::bawaan_kanonik(nama),
        };
        if kanonik == "gagal" {
            self.eks(&args[0], j);
            j.hidup = false;
            return Nl::baru("0", Ty::Kosong);
        }
        if let Some(Panggilan::Pustaka(f)) = jenis {
            return self.pustaka(f, args, j);
        }
        if let Some(Panggilan::Bawaan(_)) = &jenis {
            match kanonik {
                "panjang" => {
                    let a = self.eks_dasar(&args[0], j);
                    let Some(l) = a.panjang.clone() else {
                        self.lewat = Some("panjang nilai tanpa metadata belum dimodelkan".into());
                        return Nl::baru("0", Ty::Bil);
                    };
                    let rentang = match l.parse::<i128>() {
                        Ok(k) => titik(k),
                        Err(_) => Some((0, i64::MAX as i128)),
                    };
                    return Nl::baru(l, Ty::Bil).berentang(rentang);
                }
                "ambil" if args.len() == 2 => {
                    let (a, i) = self.dasar_dan_indeks(&args[0], &args[1], j);
                    let desk = "indeks `ambil` di dalam batas".into();
                    return self.elemen_ke(&a, &i, desk, e, j);
                }
                _ => {
                    for a in args {
                        self.eks(a, j);
                    }
                    // Menghapus kunci yang tidak ada dari peta tidak menjebak.
                    let wadah = args.first().map(|a| self.tipe(a));
                    let wadah = wadah.as_ref().map(lihat);
                    let menjebak = match wadah.and_then(Ty::berkunci) {
                        Some(_) => kanonik == "keluarkan",
                        None => matches!(kanonik, "sisip" | "hapus" | "keluarkan" | "tukar"),
                    };
                    if let (true, Some(t)) = (menjebak, wadah) {
                        self.lewat.get_or_insert_with(|| {
                            let t = t.sebutan();
                            format!("`{kanonik}` pada `{t}` belum dimodelkan oleh verifier")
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
        let hasil = lihat(&hasil).clone();
        let mut res = Nl::baru(self.segar_nilai(&format!("{nama}_hasil"), &hasil), hasil);
        self.lengkapi_panjang(&mut res, j);
        if let Some(f) = kontrak {
            let mut jj = j.clone();
            for (p, v) in f.params.iter().zip(&argv) {
                let mut v = v.clone();
                if yg_bulat(&v.ty) && v.ty != *lihat(&p.ty) {
                    v.rentang = None;
                }
                jj.env.insert(p.nama.clone(), v.bertipe(&p.ty));
            }
            if !f.params.iter().any(|p| p.nama == "hasil") {
                jj.env.insert("hasil".into(), res.clone());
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
                j.pc.push(format!("(= {} {})", res.term, nilai.term));
            }
            for e in &f.jamin {
                let t = self.eks(e, &mut jj);
                j.pc.push(t.term);
            }
            self.spek_selesai(lama_spek);
        }
        res
    }
}

/// Indeks `i` pasti di `[0, len)` bila panjangnya konstan.
pub(super) fn indeks_pasti(i: &Nl, len: &str) -> bool {
    match len.parse::<i128>() {
        Ok(n) if n > 0 => di_dalam(i.batas(), (0, n - 1)),
        _ => false,
    }
}
