//! Pernyataan dan blok, termasuk penugasan majemuk yang mengevaluasi
//! indeks tujuannya sekali.

use super::*;

impl Pengurai<'_> {
    pub(super) fn blok(&mut self) -> Block {
        let sp = self.intip_span();
        if self.kedalaman >= KEDALAMAN_MAKS {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                sp,
                format!("blok terlalu dalam (batas {} tingkat)", KEDALAMAN_MAKS),
                "E0115",
            ));
            while self.intip() != &Tok::Selesai {
                self.maju();
            }
            return Block {
                stmts: Vec::new(),
                span: sp,
            };
        }
        if self.harap(Tok::LBrace, "awal blok").is_none() {
            return Block {
                stmts: Vec::new(),
                span: sp,
            };
        }
        self.kedalaman += 1;
        let mut stmts = Vec::new();
        loop {
            if self.makan(&Tok::RBrace) {
                break;
            }
            // Hanya program sintetis REPL memakai titik koma pemisah entri,
            // dan hanya di tingkat teratas `utama`. Pernyataan kosong di dalam
            // blok bersarang tetap ditolak seperti berkas `.ns`.
            if self.abaikan_titik_koma && self.kedalaman == 1 && self.makan(&Tok::TitikKoma) {
                continue;
            }
            if self.intip() == &Tok::Selesai {
                self.diag.push(Diagnostik::galat(
                    self.berkas,
                    sp,
                    "blok tidak ditutup dengan `}`".into(),
                    "E0107",
                ));
                break;
            }
            let sebelum = self.pos;
            if let Some(s) = self.stmt() {
                stmts.push(s);
            }
            if self.pos == sebelum {
                self.maju();
            }
        }
        self.kedalaman -= 1;
        Block { stmts, span: sp }
    }

    pub(super) fn stmt(&mut self) -> Option<Stmt> {
        let sp = self.intip_span();
        match self.intip().clone() {
            Tok::Tetap | Tok::Ubah => {
                let tetap = self.intip() == &Tok::Tetap;
                self.maju();
                let (nama, nsp) = self.harap_ident("nama variabel")?;
                let ty = if self.makan(&Tok::TitikDua) {
                    Some(self.tipe())
                } else {
                    None
                };
                let nilai = if self.makan(&Tok::Sama) {
                    self.ekspresi()
                } else {
                    self.diag.push(Diagnostik::galat(
                        self.berkas,
                        nsp,
                        format!("variabel `{}` harus langsung diberi nilai awal", nama),
                        "E0108",
                    ));
                    self.eks_bil(0, nsp)
                };
                self.makan(&Tok::TitikKoma);
                Some(Stmt::Ikat {
                    tetap,
                    nama,
                    ty,
                    nilai,
                    span: sp,
                })
            }
            Tok::Jika => {
                self.maju();
                let kond = self.kondisi();
                let maka = self.blok();
                let lain = if self.makan(&Tok::Selain) {
                    if self.intip() == &Tok::Jika && self.rantai_jika >= RANTAI_JIKA_MAKS {
                        let sp2 = self.intip_span();
                        self.diag.push(
                            Diagnostik::galat(
                                self.berkas,
                                sp2,
                                format!(
                                    "rantai `selain jika` terlalu panjang (batas {})",
                                    RANTAI_JIKA_MAKS
                                ),
                                "E0115",
                            )
                            .saran(
                                "gunakan `cocok`, tabel larik, atau pecah menjadi beberapa fungsi",
                            ),
                        );
                        self.lewati_rantai_jika();
                        None
                    } else if self.intip() == &Tok::Jika {
                        let sp2 = self.intip_span();
                        self.rantai_jika += 1;
                        let dalam = self.stmt();
                        self.rantai_jika -= 1;
                        Some(Block {
                            stmts: vec![dalam?],
                            span: sp2,
                        })
                    } else {
                        Some(self.blok())
                    }
                } else {
                    None
                };
                Some(Stmt::Jika {
                    kond,
                    maka,
                    lain,
                    span: sp,
                })
            }
            Tok::Selama => {
                self.maju();
                let kond = self.kondisi();
                let mut invarian = Vec::new();
                while self.makan(&Tok::Invarian) {
                    invarian.push(self.kondisi());
                }
                let badan = self.blok();
                Some(Stmt::Selama {
                    kond,
                    invarian,
                    badan,
                    span: sp,
                })
            }
            Tok::Untuk => {
                self.maju();
                let (nama, _) = self.harap_ident("variabel `untuk`")?;
                let gaya_dari = if self.makan(&Tok::Dari) {
                    true
                } else {
                    self.harap(Tok::Dalam, "`untuk`")?;
                    false
                };
                self.larang_struk_lit += 1;
                let awal = self.ekspresi();
                let rentang = if gaya_dari {
                    if self
                        .harap(Tok::Sampai, "batas `untuk ... sampai ...`")
                        .is_some()
                    {
                        Some((self.ekspresi(), true))
                    } else {
                        None
                    }
                } else if self.makan(&Tok::Titik2) || self.makan(&Tok::Titik2Sama) {
                    let inklusif = matches!(&self.tok[self.pos - 1].0, Tok::Titik2Sama);
                    Some((self.ekspresi(), inklusif))
                } else {
                    None
                };
                self.larang_struk_lit -= 1;
                let badan = self.blok();
                match rentang {
                    Some((akhir, inklusif)) => Some(Stmt::UntukRentang {
                        nama,
                        dari: awal,
                        sampai: akhir,
                        inklusif,
                        badan,
                        span: sp,
                    }),
                    None => Some(Stmt::UntukIsi {
                        nama,
                        wadah: awal,
                        badan,
                        span: sp,
                    }),
                }
            }
            Tok::Kembali => {
                self.maju();
                let nilai = if matches!(self.intip(), Tok::TitikKoma | Tok::RBrace) {
                    None
                } else {
                    Some(self.ekspresi())
                };
                self.makan(&Tok::TitikKoma);
                Some(Stmt::Kembali(nilai, sp))
            }
            Tok::Tegas => {
                self.maju();
                let kond = self.ekspresi();
                let pesan = if self.makan(&Tok::Koma) {
                    if let Tok::Teks(t) = self.intip().clone() {
                        self.maju();
                        Some(t)
                    } else {
                        None
                    }
                } else {
                    None
                };
                self.makan(&Tok::TitikKoma);
                Some(Stmt::Tegas {
                    kond,
                    pesan,
                    span: sp,
                })
            }
            Tok::Henti => {
                self.maju();
                self.makan(&Tok::TitikKoma);
                Some(Stmt::Henti(sp))
            }
            Tok::Lanjut => {
                self.maju();
                self.makan(&Tok::TitikKoma);
                Some(Stmt::Lanjut(sp))
            }
            Tok::Ulang => {
                self.maju();
                let badan = self.blok();
                let kond = Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::Log(true),
                };
                Some(Stmt::Selama {
                    kond,
                    invarian: Vec::new(),
                    badan,
                    span: sp,
                })
            }
            Tok::Cocok => {
                self.maju();
                self.larang_struk_lit += 1;
                let nilai = self.ekspresi();
                self.larang_struk_lit -= 1;
                self.harap(Tok::LBrace, "badan `cocok`")?;
                let mut kasus = Vec::new();
                let mut lainnya = None;
                while !self.makan(&Tok::RBrace) && self.intip() != &Tok::Selesai {
                    if self.makan(&Tok::Kasus) {
                        let ksp = self.intip_span();
                        let (nama, _) = match self.harap_ident("nama varian") {
                            Some(x) => x,
                            None => break,
                        };
                        let mut ikat = None;
                        if self.makan(&Tok::LPar) && !self.makan(&Tok::RPar) {
                            let Some((n, _)) = self.harap_ident("nama ikatan muatan") else {
                                break;
                            };
                            if n != "_" {
                                ikat = Some(n);
                            }
                            if self.harap(Tok::RPar, "akhir ikatan muatan").is_none() {
                                break;
                            }
                        }
                        self.makan(&Tok::TitikDua);
                        self.makan(&Tok::Panah);
                        let b = self.blok();
                        kasus.push(Kasus {
                            varian: nama,
                            ikat,
                            badan: b,
                            span: ksp,
                        });
                    } else if self.makan(&Tok::Lainnya) {
                        self.makan(&Tok::TitikDua);
                        self.makan(&Tok::Panah);
                        lainnya = Some(self.blok());
                    } else {
                        let s2 = self.intip_span();
                        self.diag.push(Diagnostik::galat(
                            self.berkas,
                            s2,
                            "di dalam `cocok` hanya boleh `kasus` atau `lainnya`".into(),
                            "E0117",
                        ));
                        self.lompat_ke_batas();
                        break;
                    }
                }
                Some(Stmt::Cocok {
                    nilai,
                    kasus,
                    lainnya,
                    span: sp,
                })
            }
            Tok::LBrace => Some(Stmt::Blok(self.blok())),
            Tok::Takaman => {
                self.maju();
                Some(Stmt::Takaman(self.blok()))
            }
            Tok::Fungsi => {
                let fsp = self.intip_span();
                self.diag.push(Diagnostik::galat(
                    self.berkas,
                    fsp,
                    "fungsi bersarang tidak didukung; pindahkan ke tingkat teratas".into(),
                    "E0109",
                ));
                self.lompat_ke_batas();
                None
            }
            _ => {
                self.larang_compound += 1;
                let e = self.ekspresi();
                self.larang_compound -= 1;
                // `<<=` dilex sebagai `<` `<=` (dua token); bentuk lama
                // `<` `<` `=` tetap diterima.
                let geser_dua = self.geser_tugas();
                let op_tugas = if self.dua_token(&Tok::Kecil, &Tok::Kecil)
                    && self.intip_n(2) == &Tok::Sama
                    || self.dua_token(&Tok::Kecil, &Tok::KecilSama)
                {
                    Some(BinOp::GeserKiri)
                } else if self.dua_token(&Tok::Besar, &Tok::Besar) && self.intip_n(2) == &Tok::Sama
                    || self.dua_token(&Tok::Besar, &Tok::BesarSama)
                {
                    Some(BinOp::GeserKanan)
                } else if self.dua_token(&Tok::Plus, &Tok::Sama) {
                    Some(BinOp::Tambah)
                } else if self.dua_token(&Tok::Minus, &Tok::Sama) {
                    Some(BinOp::Kurang)
                } else if self.dua_token(&Tok::Bintang, &Tok::Sama) {
                    Some(BinOp::Kali)
                } else if self.dua_token(&Tok::GarisMiring, &Tok::Sama) {
                    Some(BinOp::Bagi)
                } else if self.dua_token(&Tok::Persen, &Tok::Sama) {
                    Some(BinOp::Sisa)
                } else {
                    None
                };
                if let Some(op) = op_tugas {
                    self.maju();
                    self.maju();
                    if matches!(op, BinOp::GeserKiri | BinOp::GeserKanan) && !geser_dua {
                        self.maju();
                    }
                    let nilai = self.ekspresi();
                    self.makan(&Tok::TitikKoma);
                    Some(self.tugas_majemuk(op, e, nilai, sp))
                } else if self.makan(&Tok::Sama) {
                    let nilai = self.ekspresi();
                    self.makan(&Tok::TitikKoma);
                    Some(Stmt::Tugas {
                        target: e,
                        nilai,
                        span: sp,
                    })
                } else {
                    self.makan(&Tok::TitikKoma);
                    Some(Stmt::Ekspresi(e))
                }
            }
        }
    }

    /// `t op= v` menjadi `t = t op v`. Target dipakai dua kali, jadi indeks
    /// yang memanggil fungsi diangkat dulu ke variabel tersembunyi agar
    /// dievaluasi tepat sekali (`a[f()] += 1` memanggil `f` sekali):
    /// `{ tetap #indeksN = f(); a[#indeksN] = a[#indeksN] + 1 }`.
    pub(super) fn tugas_majemuk(&mut self, op: BinOp, target: Expr, nilai: Expr, sp: Span) -> Stmt {
        let span_bin = target.span.gabung(&nilai.span).gabung(&sp);
        let mut awal = Vec::new();
        let target = self.angkat_panggilan(target, &mut awal);
        let bin = Expr {
            id: self.id_baru(),
            span: span_bin,
            kind: ExprKind::Biner(op, Box::new(target.clone()), Box::new(nilai)),
        };
        let tugas = Stmt::Tugas {
            target,
            nilai: bin,
            span: sp,
        };
        if awal.is_empty() {
            return tugas;
        }
        awal.push(tugas);
        Stmt::Blok(Block {
            stmts: awal,
            span: sp,
        })
    }

    pub(super) fn angkat_panggilan(&mut self, e: Expr, awal: &mut Vec<Stmt>) -> Expr {
        match e.kind {
            ExprKind::Indeks { dasar, indeks } => {
                let dasar = self.angkat_panggilan(*dasar, awal);
                let indeks = if mengandung_panggilan(&indeks) {
                    self.nomor_angkat += 1;
                    // `#` tidak sah dalam pengenal, jadi tidak bisa bentrok.
                    let nama = format!("#indeks{}", self.nomor_angkat);
                    let span = indeks.span;
                    awal.push(Stmt::Ikat {
                        tetap: true,
                        nama: nama.clone(),
                        ty: None,
                        nilai: *indeks,
                        span,
                    });
                    Expr {
                        id: self.id_baru(),
                        span,
                        kind: ExprKind::Var(nama),
                    }
                } else {
                    *indeks
                };
                Expr {
                    id: e.id,
                    span: e.span,
                    kind: ExprKind::Indeks {
                        dasar: Box::new(dasar),
                        indeks: Box::new(indeks),
                    },
                }
            }
            ExprKind::Medan { dasar, nama } => {
                let dasar = self.angkat_panggilan(*dasar, awal);
                Expr {
                    id: e.id,
                    span: e.span,
                    kind: ExprKind::Medan {
                        dasar: Box::new(dasar),
                        nama,
                    },
                }
            }
            kind => Expr { kind, ..e },
        }
    }
}

/// Apakah evaluasi `e` bisa berefek samping (memanggil fungsi). Kedalaman
/// ekspresi sudah dibatasi pengurai, jadi rekursi aman.
pub(super) fn mengandung_panggilan(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Panggil { .. } => true,
        ExprKind::Biner(_, a, b) => mengandung_panggilan(a) || mengandung_panggilan(b),
        ExprKind::Uner(_, x)
        | ExprKind::Alamat { dasar: x, .. }
        | ExprKind::Medan { dasar: x, .. }
        | ExprKind::Sebagai { nilai: x, .. } => mengandung_panggilan(x),
        ExprKind::Indeks { dasar, indeks } => {
            mengandung_panggilan(dasar) || mengandung_panggilan(indeks)
        }
        ExprKind::StrukLit { medan, .. } => medan.iter().any(|(_, x)| mengandung_panggilan(x)),
        ExprKind::Varian { muatan, .. } => muatan.as_deref().is_some_and(mengandung_panggilan),
        ExprKind::ArrayLit(isi) => isi.iter().any(mengandung_panggilan),
        ExprKind::Bil(_)
        | ExprKind::Huruf(_)
        | ExprKind::Pecah(_)
        | ExprKind::Teks(_)
        | ExprKind::Log(_)
        | ExprKind::Var(_) => false,
    }
}
