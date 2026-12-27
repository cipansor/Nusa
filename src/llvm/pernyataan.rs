//! Penurunan pernyataan ke IR: blok, penugasan, kendali alur, dan loop.

use super::*;

impl<'a> Codegen<'a> {
    pub(super) fn blok(&mut self, b: &Block) {
        self.masuk();
        for s in &b.stmts {
            self.stmt(s);
        }
        self.keluar();
    }

    pub(super) fn stmt(&mut self, st: &Stmt) {
        let mulai = self.ctx.slot_pakai.len();
        let sisa = self.ctx.sisa.len();
        let bahaya = self.pernyataan_berbahaya(st);
        let bahaya = std::mem::replace(&mut self.ctx.bahaya, bahaya);
        self.ctx.cabang_disimpan = st.percabangan_disimpan().is_some();
        self.stmt_isi(st, sisa);
        self.kuras(sisa);
        self.ctx.bahaya = bahaya;
        self.lepas_sementara(mulai);
    }

    /// `x = nilai`: isinya di `p`, dan `slot` slot variabel `x` sendiri
    /// (berbeda bila `x` pinjaman).
    pub(super) fn tugas_variabel(&mut self, slot: &str, p: &str, ty: &Ty, nilai: &Expr) {
        // `x = x` tidak menyalin apa pun: bentuk itu muncul dari
        // `x = jika a { x[i] = v; x } lain { x }`.
        if let ExprKind::Var(n) = &nilai.kind {
            if self.cari(n).is_some_and(|l| l.ptr == slot) {
                return;
            }
        }
        let v = self.ekspresi_lihat(nilai);
        let v = self.ubah_tipe(v, ty);
        self.miliki(&v);
        self.ganti_isi(p, ty, &v);
    }

    /// Timpa isi `p` dengan `v`, yang sudah menjadi milik tempat itu.
    fn ganti_isi(&mut self, p: &str, ty: &Ty, v: &Val) {
        if self.perlu_rawat(ty) {
            let lama = self.lihat(p, ty);
            self.lepas_nilai(&lama, ty);
        }
        self.simpan(p, ty, &v.reg);
    }

    /// Ikat `nama` ke elemen di alamat `ep`. Wadahnya terkunci selama loop dan
    /// variabel loop tidak dapat diubah, jadi elemen besar dibaca langsung di
    /// tempatnya.
    pub(super) fn ikat_elemen(&mut self, nama: &str, ep: String, elemen: &Ty) {
        let elemen = elemen.clone();
        let (ptr, ty) = if self.perlu_bebas(&elemen) {
            // Elemennya tetap milik wadah: `nama` merujuknya.
            let ty = Ty::Ref {
                ubah: false,
                dalam: Box::new(elemen),
            };
            let rt = self.llty(&ty);
            let lp = self.alloca(&rt);
            self.simpan(&lp, &ty, &ep);
            (lp, ty)
        } else if self.besar(&elemen) {
            (ep, elemen)
        } else {
            let el = self.muat(&ep, &elemen);
            let et = self.llty(&elemen);
            let lp = self.alloca(&et);
            self.simpan(&lp, &elemen, &el);
            (lp, elemen)
        };
        self.ikat(
            nama,
            Lokal {
                ptr,
                ty,
                pemilik: false,
                daur: false,
            },
        );
    }

    /// `sisa`: titipan pernyataan ini dimulai di sini. Pernyataan yang
    /// bercabang melepas titipan kondisinya sebelum bercabang.
    fn stmt_isi(&mut self, st: &Stmt, sisa: usize) {
        match st {
            Stmt::Ikat {
                nama,
                ty,
                nilai,
                span,
                ..
            } => {
                let mut v = self.ekspresi_lihat(nilai);
                if let Some(t) = ty {
                    v = self.ubah_tipe(v, t);
                }
                let _ = span;
                let l = self.slot_lokal(&v);
                self.ikat(nama, l);
            }
            Stmt::Tugas { target, nilai, .. } => {
                let t_target = self.sema.tipe.get(&target.id).cloned().unwrap_or(Ty::Bil);
                if let ExprKind::Var(n) = &target.kind {
                    let slot = self.cari(n).map(|l| l.ptr).unwrap_or_default();
                    let p = self.tempat_ptr(target);
                    return match nilai.kind {
                        ExprKind::Jika(_) | ExprKind::Cocok(_) => {
                            self.percabangan_tugas(nilai, slot, p, t_target)
                        }
                        _ => {
                            self.ctx.lingkup_irisan = self.lingkup_akar(target);
                            self.tugas_variabel(&slot, &p, &t_target, nilai);
                            self.ctx.lingkup_irisan = None;
                        }
                    };
                }
                if let ExprKind::Indeks { dasar, .. } = &target.kind {
                    if let Some(isi) = self.isi_peta_di(dasar) {
                        return self.tugas_kunci(target, &isi, nilai);
                    }
                }
                self.ctx.lingkup_irisan = self.lingkup_akar(target);
                let mut v = if target.tanpa_panggilan() {
                    self.ekspresi_lihat(nilai)
                } else {
                    self.ekspresi(nilai)
                };
                v = self.ubah_tipe(v, &t_target);
                self.ctx.lingkup_irisan = None;
                // Ditahan sebelum isi lama dilepas: `s = s[1..]`.
                self.miliki(&v);
                let p = self.tempat_ptr(target);
                self.ganti_isi(&p, &t_target, &v);
            }
            Stmt::Jika {
                kond, maka, lain, ..
            } => {
                self.jika(kond, maka, lain.as_ref(), None);
            }
            Stmt::Selama { kond, badan, .. } => {
                let lc = self.lbl("selama.cek");
                let lb = self.lbl("selama.badan");
                let le = self.lbl("selama.tamat");
                self.emit(&format!("br label %{}", lc));
                self.ctx.badan.push_str(&format!("{}:\n", lc));
                self.ctx.buntu = false;
                let k = self.ekspresi(kond);
                self.kuras(sisa);
                self.emit(&format!("br i1 {}, label %{}, label %{}", k.reg, lb, le));
                self.ctx.badan.push_str(&format!("{}:\n", lb));
                self.ctx.buntu = false;
                self.mulai_loop(&lc, &le);
                self.blok(badan);
                self.selesai_loop();
                self.ctx.badan.push_str(&format!("{}:\n", le));
                self.ctx.buntu = false;
            }
            Stmt::UntukRentang {
                nama,
                dari,
                sampai,
                inklusif,
                badan,
                ..
            } => {
                let a = self.ekspresi(dari);
                let b = self.ekspresi(sampai);
                self.kuras(sisa);
                let p = self.alloca("i64");
                self.simpan(&p, &Ty::Bil, &a.reg);
                let lc = self.lbl("untuk.cek");
                let lb = self.lbl("untuk.badan");
                let ls = self.lbl("untuk.langkah");
                let le = self.lbl("untuk.tamat");
                self.emit(&format!("br label %{}", lc));
                self.ctx.badan.push_str(&format!("{}:\n", lc));
                self.ctx.buntu = false;
                let i = self.muat(&p, &Ty::Bil);
                let c = self.tmp();
                let op = if *inklusif { "sle" } else { "slt" };
                self.emit(&format!("{} = icmp {} i64 {}, {}", c, op, i, b.reg));
                self.emit(&format!("br i1 {}, label %{}, label %{}", c, lb, le));
                self.ctx.badan.push_str(&format!("{}:\n", lb));
                self.ctx.buntu = false;
                self.masuk();
                self.ikat(
                    nama,
                    Lokal {
                        ptr: p.clone(),
                        ty: Ty::Bil,
                        pemilik: false,
                        daur: false,
                    },
                );
                self.mulai_loop(&ls, &le);
                for s in &badan.stmts {
                    self.stmt(s);
                }
                self.keluar();
                self.selesai_loop();
                self.ctx.badan.push_str(&format!("{}:\n", ls));
                self.ctx.buntu = false;
                let i2 = self.muat(&p, &Ty::Bil);
                if *inklusif {
                    // Berhenti sebelum menambah: `..=` sampai nilai terbesar
                    // akan luber dan mengulang selamanya.
                    let akhir = self.tmp();
                    let lt = self.lbl("untuk.tambah");
                    self.emit(&format!("{} = icmp sge i64 {}, {}", akhir, i2, b.reg));
                    self.emit(&format!("br i1 {}, label %{}, label %{}", akhir, le, lt));
                    self.label_mulai(&lt);
                }
                let i3 = self.tmp();
                self.emit(&format!("{} = add nsw i64 {}, 1", i3, i2));
                self.simpan(&p, &Ty::Bil, &i3);
                self.emit(&format!("br label %{}", lc));
                self.ctx.badan.push_str(&format!("{}:\n", le));
                self.ctx.buntu = false;
            }
            Stmt::UntukIsi {
                nama,
                kedua,
                wadah,
                badan,
                ..
            } => {
                let kedua = kedua.as_deref();
                if let Some(isi) = self.isi_peta_di(wadah) {
                    self.ulang_peta([Some(nama), kedua], wadah, &isi, badan, sisa);
                    return;
                }
                let elemen = self
                    .sema
                    .elemen_untuk
                    .get(&wadah.id)
                    .cloned()
                    .unwrap_or(Ty::Bil);
                // Wadah sementara (`untuk x dalam buat()`) hidup selama loop.
                self.masuk();
                let (ptr, len) = self.ptr_dan_panjang(wadah);
                self.simpan_titipan(sisa);
                let p = self.alloca("i64");
                self.simpan(&p, &Ty::Bil, "0");
                let lc = self.lbl("isi.cek");
                let lb = self.lbl("isi.badan");
                let ls = self.lbl("isi.langkah");
                let le = self.lbl("isi.tamat");
                self.emit(&format!("br label %{}", lc));
                self.ctx.badan.push_str(&format!("{}:\n", lc));
                self.ctx.buntu = false;
                let i = self.muat(&p, &Ty::Bil);
                let c = self.tmp();
                self.emit(&format!("{} = icmp ult i64 {}, {}", c, i, len));
                self.emit(&format!("br i1 {}, label %{}, label %{}", c, lb, le));
                self.ctx.badan.push_str(&format!("{}:\n", lb));
                self.ctx.buntu = false;
                let et = self.llty(&elemen);
                let ep = self.tmp();
                let i4 = self.muat(&p, &Ty::Bil);
                self.emit(&format!(
                    "{} = getelementptr inbounds {}, {}* {}, i64 {}",
                    ep, et, et, ptr, i4
                ));
                self.masuk();
                if kedua.is_some() {
                    self.ikat(
                        nama,
                        Lokal {
                            ptr: p.clone(),
                            ty: Ty::Bil,
                            pemilik: false,
                            daur: false,
                        },
                    );
                }
                self.ikat_elemen(kedua.unwrap_or(nama), ep, &elemen);
                self.mulai_loop(&ls, &le);
                for s in &badan.stmts {
                    self.stmt(s);
                }
                self.keluar();
                self.selesai_loop();
                self.ctx.badan.push_str(&format!("{}:\n", ls));
                self.ctx.buntu = false;
                let i5 = self.muat(&p, &Ty::Bil);
                let i6 = self.tmp();
                self.emit(&format!("{} = add nuw nsw i64 {}, 1", i6, i5));
                self.simpan(&p, &Ty::Bil, &i6);
                self.emit(&format!("br label %{}", lc));
                self.ctx.badan.push_str(&format!("{}:\n", le));
                self.ctx.buntu = false;
                self.keluar();
            }
            Stmt::Kembali(nilai, _) => {
                let v = nilai.as_ref().map(|e| self.ekspresi_lihat(e));
                if let Some(v) = &v {
                    self.miliki(v);
                }
                self.kuras(sisa);
                self.kembali(v);
            }
            Stmt::Tegas { kond, pesan, span } => {
                let k = self.ekspresi(kond);
                self.kuras(sisa);
                let lo = self.lbl("tegas.ok");
                let lg = self.lbl("tegas.gagal");
                self.emit(&format!("br i1 {}, label %{}, label %{}", k.reg, lo, lg));
                self.ctx.badan.push_str(&format!("{}:\n", lg));
                self.ctx.buntu = false;
                // Setelah pesannya disusun program berhenti: tidak ada yang
                // perlu dilepas.
                let titipan = self.ctx.sisa.len();
                let (p, l) = match pesan {
                    Some(e) => {
                        let v = self.ekspresi(e);
                        let [p, l, _] = self.urai_teks(&v.reg);
                        (p, l)
                    }
                    None => ("null".into(), "0".into()),
                };
                self.ctx.sisa.truncate(titipan);
                self.emit(&format!(
                    "call void @nusa_tegas(i8* {}, i64 {}, i32 {})",
                    p,
                    l,
                    self.letak(*span)
                ));
                self.emit("unreachable");
                self.ctx.badan.push_str(&format!("{}:\n", lo));
                self.ctx.buntu = false;
            }
            // Panggilan lemma hanya untuk verifier.
            s if self.sema.hanya_bukti(s) => {}
            Stmt::Ekspresi(e) => {
                self.ekspresi(e);
            }
            Stmt::Henti(_) => self.lompat_loop(false),
            Stmt::Lanjut(_) => self.lompat_loop(true),
            Stmt::Cocok {
                nilai,
                kasus,
                lainnya,
                ..
            } => {
                self.cocok(nilai, kasus, lainnya.as_ref(), None);
            }
            Stmt::Blok(b) => self.blok(b),
            Stmt::Takaman(b) => {
                self.takaman += 1;
                self.blok(b);
                self.takaman -= 1;
            }
        }
    }
}
