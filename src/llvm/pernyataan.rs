//! Penurunan pernyataan ke IR: blok, penugasan, kendali alur, dan loop.

use super::*;

impl<'a> Codegen<'a> {
    pub(super) fn blok(&mut self, b: &Block) {
        self.blok_ikat(b, None);
    }

    pub(super) fn blok_ikat(&mut self, b: &Block, ikat: Option<(&str, Ty, String)>) {
        self.masuk();
        if let Some((nama, ty, reg)) = ikat {
            let l = self.slot_lokal(&Val { reg, ty });
            self.ikat(nama, l);
        }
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
        self.stmt_isi(st, sisa);
        self.kuras(sisa);
        self.ctx.bahaya = bahaya;
        self.lepas_sementara(mulai);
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
                if self.perlu_rawat(&t_target) {
                    let lama = self.lihat(&p, &t_target);
                    self.lepas_nilai(&lama, &t_target);
                }
                self.simpan(&p, &t_target, &v.reg);
            }
            Stmt::Jika {
                kond, maka, lain, ..
            } => {
                let k = self.ekspresi(kond);
                self.kuras(sisa);
                let lt = self.lbl("jika.maka");
                let le = self.lbl("jika.lain");
                let lm = self.lbl("jika.tamat");
                if lain.is_some() {
                    self.emit(&format!("br i1 {}, label %{}, label %{}", k.reg, lt, le));
                } else {
                    self.emit(&format!("br i1 {}, label %{}, label %{}", k.reg, lt, lm));
                }
                let sebelum = self.ctx.buntu;
                self.ctx.buntu = false;
                self.ctx.badan.push_str(&format!("{}:\n", lt));
                self.blok(maka);
                let buntu_maka = self.ctx.buntu;
                if !buntu_maka {
                    self.emit(&format!("br label %{}", lm));
                }
                if let Some(l) = lain {
                    self.ctx.buntu = false;
                    self.ctx.badan.push_str(&format!("{}:\n", le));
                    self.blok(l);
                    if !self.ctx.buntu {
                        self.emit(&format!("br label %{}", lm));
                    }
                }
                self.ctx.badan.push_str(&format!("{}:\n", lm));
                self.ctx.buntu = sebelum && buntu_maka;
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
                nama, wadah, badan, ..
            } => {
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
                // Wadahnya terkunci selama loop dan variabel loop tidak dapat
                // diubah, jadi elemen besar dibaca langsung di tempatnya.
                let lp = if self.besar(&elemen) {
                    ep
                } else {
                    let el = self.muat(&ep, &elemen);
                    let lp = self.alloca(&et);
                    self.simpan(&lp, &elemen, &el);
                    lp
                };
                self.masuk();
                self.ikat(
                    nama,
                    Lokal {
                        ptr: lp,
                        ty: elemen,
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
                    p, l, span.baris
                ));
                self.emit("unreachable");
                self.ctx.badan.push_str(&format!("{}:\n", lo));
                self.ctx.buntu = false;
            }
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
                // Nilai sementara (`cocok f()`) hidup sampai semua kasus selesai.
                self.masuk();
                let v = self.ekspresi(nilai);
                self.simpan_titipan(sisa);
                let enum_nama = match self.sema.tipe.get(&nilai.id).cloned() {
                    Some(Ty::Nama(n)) => n,
                    _ => String::new(),
                };
                let info = self.sema.enumerasi.get(&enum_nama).cloned();
                let tag = self.tag_varian(&v, &enum_nama);
                let enum_ty = format!("%enum.{}", enum_nama);
                let akhir = self.lbl("cocok.tamat");
                let bawaan = self.lbl("cocok.lain");
                let label_kasus: Vec<String> =
                    kasus.iter().map(|_| self.lbl("cocok.kasus")).collect();
                // Satu `switch`: rantai perbandingan membuat `llc` lambat dan
                // programnya mencoba setiap varian berurutan.
                let mut cabang = String::new();
                let mut ada = HashSet::new();
                for (k, l) in kasus.iter().zip(&label_kasus) {
                    let idx = info.as_ref().and_then(|e| e.posisi(&k.varian)).unwrap_or(0);
                    if ada.insert(idx) {
                        cabang.push_str(&format!(" i32 {}, label %{}", idx, l));
                    }
                }
                let lain = if lainnya.is_some() { &bawaan } else { &akhir };
                self.emit(&format!(
                    "switch i32 {}, label %{} [{} ]",
                    tag, lain, cabang
                ));
                for (i, k) in kasus.iter().enumerate() {
                    self.ctx.badan.push_str(&format!("{}:\n", label_kasus[i]));
                    self.ctx.buntu = false;
                    let muatan = info.as_ref().and_then(|e| e.muatan.get(&k.varian)).cloned();
                    let ikat = match (&k.ikat, muatan) {
                        (Some(nama), Some(ty)) => {
                            let reg = self.bongkar_muatan(&v.reg, &enum_ty, &ty);
                            Some((nama.as_str(), ty, reg))
                        }
                        _ => None,
                    };
                    self.blok_ikat(&k.badan, ikat);
                    if !self.ctx.buntu {
                        self.emit(&format!("br label %{}", akhir));
                    }
                }
                if let Some(b) = lainnya {
                    self.ctx.badan.push_str(&format!("{}:\n", bawaan));
                    self.ctx.buntu = false;
                    self.blok(b);
                    if !self.ctx.buntu {
                        self.emit(&format!("br label %{}", akhir));
                    }
                }
                self.ctx.badan.push_str(&format!("{}:\n", akhir));
                self.ctx.buntu = false;
                self.keluar();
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
