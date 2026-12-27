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
                span: sp,
                ..Default::default()
            };
        }
        if self.harap(Tok::LBrace, "awal blok").is_none() {
            return Block {
                span: sp,
                ..Default::default()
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
        Block {
            stmts,
            span: sp,
            ..Default::default()
        }
    }

    /// Isi satu kasus: blok `{ … }`, atau satu pernyataan atau nilai tanpa
    /// kurung sesudah `->` (`kasus Merah -> "merah",`). Koma penutupnya boleh
    /// ada, boleh tidak.
    fn isi_kasus(&mut self) -> Block {
        let titik_dua = self.makan(&Tok::TitikDua);
        let mut panah = self.makan(&Tok::Panah) || titik_dua;
        if *self.intip() == Tok::Sama && *self.intip_n(1) == Tok::Besar {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                self.intip_span(),
                "isi kasus ditulis sesudah `->`, bukan `=>`".into(),
                "E0101",
            ));
            self.maju();
            self.maju();
            panah = true;
        }
        let sp = self.intip_span();
        let berkurung = matches!(
            self.intip(),
            Tok::LBrace | Tok::RBrace | Tok::Kasus | Tok::Lainnya | Tok::Selesai
        );
        // Tanpa kurung pun satu tingkat dihitung: `-> cocok a { … -> cocok …`.
        let b = if !panah || berkurung || self.kedalaman >= KEDALAMAN_MAKS {
            self.blok()
        } else {
            self.kedalaman += 1;
            let stmts = self.stmt().into_iter().collect();
            self.kedalaman -= 1;
            Block {
                stmts,
                span: sp,
                ..Default::default()
            }
        };
        self.makan(&Tok::Koma);
        b
    }

    /// `jika …` atau `cocok …` di tempat yang memerlukan nilai. Diurai persis
    /// seperti pernyataannya, lalu ekspresi terakhir tiap cabangnya menjadi
    /// nilai cabang itu.
    pub(super) fn percabangan_nilai(&mut self) -> Expr {
        let sp = self.intip_span();
        let larang_struk = std::mem::take(&mut self.larang_struk_lit);
        let larang_compound = std::mem::take(&mut self.larang_compound);
        let st = self.stmt();
        self.larang_struk_lit = larang_struk;
        self.larang_compound = larang_compound;
        let Some(st) = st else {
            return self.eks_bil(0, sp);
        };
        match self.jadikan_nilai(st, false) {
            Ok(e) => {
                self.terlalu_tinggi(&e);
                e
            }
            Err(_) => {
                self.diag.push(
                    Diagnostik::galat(
                        self.berkas,
                        sp,
                        "tidak ada cabang yang menghasilkan nilai, padahal di sini diperlukan nilai"
                            .into(),
                        "E0125",
                    )
                    .saran(
                        "akhiri cabangnya dengan sebuah ekspresi, mis. `jika a > b { a } lain { b }`",
                    ),
                );
                self.eks_bil(0, sp)
            }
        }
    }

    /// Ubah pernyataan `jika`/`cocok` menjadi ekspresi. Dikembalikan apa
    /// adanya bila tidak satu pun cabangnya berakhir dengan ekspresi. Setiap
    /// pernyataan dikunjungi paling banyak sekali, jadi biayanya linear.
    ///
    /// `longgar`: di ujung badan closure, yang boleh tidak menghasilkan nilai.
    /// `jika` tanpa `lain` di sana tetap pernyataan.
    fn jadikan_nilai(&mut self, st: Stmt, longgar: bool) -> Result<Expr, Box<Stmt>> {
        let (kind, span) = match st {
            Stmt::Jika { lain: None, .. } if longgar => return Err(Box::new(st)),
            Stmt::Jika {
                kond,
                maka,
                lain,
                span,
            } => {
                let maka = self.blok_bernilai(maka, longgar);
                let lain = lain.map(|l| self.blok_bernilai(l, longgar));
                let ada = |b: &Block| b.nilai.is_some();
                if !ada(&maka) && !lain.as_ref().is_some_and(ada) {
                    return Err(Box::new(Stmt::Jika {
                        kond,
                        maka,
                        lain,
                        span,
                    }));
                }
                if lain.is_none() {
                    self.diag.push(
                        Diagnostik::galat(
                            self.berkas,
                            span,
                            "`jika` yang dipakai sebagai nilai harus punya `lain`: tanpa itu tidak ada nilainya bila kondisinya salah".into(),
                            "E0124",
                        )
                        .saran("tambahkan `lain { … }` dengan nilai penggantinya"),
                    );
                }
                let lain = lain.unwrap_or_default();
                (
                    ExprKind::Jika(Box::new(JikaNilai::baru(kond, maka, lain))),
                    span,
                )
            }
            Stmt::Cocok {
                nilai,
                kasus,
                lainnya,
                span,
            } => {
                let kasus: Vec<Kasus> = kasus
                    .into_iter()
                    .map(|k| Kasus {
                        badan: self.blok_bernilai(k.badan, longgar),
                        ..k
                    })
                    .collect();
                let lainnya = lainnya.map(|b| self.blok_bernilai(b, longgar));
                let c = CocokNilai {
                    nilai,
                    kasus,
                    lainnya,
                    span,
                };
                if c.blok().all(|b| b.nilai.is_none()) {
                    return Err(Box::new(Stmt::Cocok {
                        nilai: c.nilai,
                        kasus: c.kasus,
                        lainnya: c.lainnya,
                        span,
                    }));
                }
                (ExprKind::Cocok(Box::new(c)), span)
            }
            lain => return Err(Box::new(lain)),
        };
        Ok(Expr {
            id: self.id_baru(),
            span,
            kind,
        })
    }

    /// Pisahkan nilai blok dari pernyataannya. `gagal(…)` di ujung tetap
    /// pernyataan: ia menghentikan program, jadi tidak menghasilkan nilai.
    pub(super) fn blok_bernilai(&mut self, mut b: Block, longgar: bool) -> Block {
        let nilai = match b.stmts.pop() {
            Some(Stmt::Ekspresi(e)) if !e.panggil_gagal() => Ok(e),
            Some(s @ (Stmt::Jika { .. } | Stmt::Cocok { .. })) => self.jadikan_nilai(s, longgar),
            Some(s) => Err(Box::new(s)),
            None => return b,
        };
        match nilai {
            Ok(e) => {
                b.literal = e.tipe_bebas();
                b.nilai = Some(Box::new(e));
            }
            Err(s) => b.stmts.push(*s),
        }
        b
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
                            ..Default::default()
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
                let invarian = self.invarian();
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
                let kedua = match self.makan(&Tok::Koma) {
                    true => Some(self.harap_ident("variabel kedua `untuk`")?),
                    false => None,
                };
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
                let invarian = self.invarian();
                let badan = self.blok();
                if let (Some((n, s)), true) = (&kedua, rentang.is_some()) {
                    let pesan =
                        format!("rentang hanya punya satu variabel, jadi `{n}` tidak punya isi");
                    let mut d = Diagnostik::galat(self.berkas, *s, pesan, "E0131");
                    let saran = format!("tulis `untuk {nama} dalam …`; dua variabel hanya untuk isi wadah, mis. `untuk k, v dalam peta`");
                    d.saran = Some(saran);
                    self.diag.push(d);
                }
                match rentang {
                    Some((akhir, inklusif)) => Some(Stmt::UntukRentang {
                        nama,
                        dari: awal,
                        sampai: akhir,
                        inklusif,
                        invarian,
                        badan,
                        span: sp,
                    }),
                    None => Some(Stmt::UntukIsi {
                        nama,
                        kedua: kedua.map(|(n, _)| n),
                        wadah: awal,
                        invarian,
                        badan,
                        span: sp,
                    }),
                }
            }
            Tok::Kembali => {
                self.maju();
                let nilai = if matches!(
                    self.intip(),
                    Tok::TitikKoma | Tok::RBrace | Tok::Koma | Tok::Kasus | Tok::Lainnya
                ) {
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
                let pesan = self.makan(&Tok::Koma).then(|| self.ekspresi());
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
                        let pola = self.pola_kasus();
                        if pola.is_none() && !matches!(self.intip(), Tok::Panah | Tok::LBrace) {
                            continue;
                        }
                        let badan = self.isi_kasus();
                        kasus.extend(pola.map(|pola| Kasus {
                            id: self.id_baru(),
                            span: pola.span,
                            pola,
                            badan,
                        }));
                    } else if self.makan(&Tok::Lainnya) {
                        lainnya = Some(self.isi_kasus());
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
                let s = self.ekspresi_atau_tugas();
                self.makan(&Tok::TitikKoma);
                Some(s)
            }
        }
    }

    /// Ekspresi, `t = v`, atau `t op= v`, tanpa titik koma penutupnya.
    pub(super) fn ekspresi_atau_tugas(&mut self) -> Stmt {
        let sp = self.intip_span();
        self.larang_compound += 1;
        let e = self.ekspresi();
        self.larang_compound -= 1;
        // `<<=` dilex sebagai `<` `<=` (dua token); bentuk lama
        // `<` `<` `=` tetap diterima.
        let geser_dua = self.geser_tugas();
        let op_tugas = if self.dua_token(&Tok::Kecil, &Tok::Kecil) && self.intip_n(2) == &Tok::Sama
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
            self.tugas_majemuk(op, e, nilai, sp)
        } else if self.makan(&Tok::Sama) {
            let nilai = self.ekspresi();
            Stmt::Tugas {
                target: e,
                nilai,
                span: sp,
            }
        } else {
            Stmt::Ekspresi(e)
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
            kind: ExprKind::Biner(op, Box::new(target.salin()), Box::new(nilai)),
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
            ..Default::default()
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

/// Apakah evaluasi `e` bisa berefek samping (memanggil fungsi).
pub(super) fn mengandung_panggilan(e: &Expr) -> bool {
    !e.tanpa_panggilan()
}
