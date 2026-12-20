//! Penurunan pernyataan ke IR: blok, penugasan, kendali alur, dan loop.

use super::*;

impl<'a> Codegen<'a> {
    pub(super) fn blok(&mut self, b: &Block) {
        self.blok_ikat(b, None);
    }

    pub(super) fn blok_ikat(&mut self, b: &Block, ikat: Option<(&str, Ty, String)>) {
        self.masuk();
        if let Some((nama, ty, reg)) = ikat {
            let llt = self.llty(&ty);
            let p = self.alloca(&llt);
            self.simpan(&p, &ty, &reg);
            let daftar = self.perlu_bebas(&ty);
            self.ikat(nama, Lokal { ptr: p, ty, daftar });
        }
        for s in &b.stmts {
            self.stmt(s);
        }
        self.keluar();
    }

    pub(super) fn stmt(&mut self, st: &Stmt) {
        match st {
            Stmt::Ikat {
                nama,
                ty,
                nilai,
                span,
                ..
            } => {
                let mut v = self.ekspresi(nilai);
                if let Some(t) = ty {
                    v = self.ubah_tipe(v, t);
                }
                let llt = self.llty(&v.ty);
                let p = self.alloca(&llt);
                self.simpan(&p, &v.ty, &v.reg);
                let _ = span;
                let daftar = self.perlu_bebas(&v.ty);
                self.ikat(
                    nama,
                    Lokal {
                        ptr: p,
                        ty: v.ty.clone(),
                        daftar,
                    },
                );
            }
            Stmt::Tugas { target, nilai, .. } => {
                let t_target = self.sema.tipe.get(&target.id).cloned().unwrap_or(Ty::Bil);
                let mut v = self.ekspresi(nilai);
                v = self.ubah_tipe(v, &t_target);
                let p = self.tempat_ptr(target);
                if self.perlu_bebas(&t_target) {
                    let lama = self.muat(&p, &t_target);
                    self.bebas_nilai(&lama, &t_target);
                }
                self.simpan(&p, &t_target, &v.reg);
            }
            Stmt::Jika {
                kond, maka, lain, ..
            } => {
                let k = self.ekspresi(kond);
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
                self.emit(&format!("br i1 {}, label %{}, label %{}", k.reg, lb, le));
                self.ctx.badan.push_str(&format!("{}:\n", lb));
                self.ctx.buntu = false;
                let kedalaman = self.ctx.scope.len();
                self.ctx
                    .loop_stack
                    .push((lc.clone(), le.clone(), kedalaman));
                self.blok(badan);
                self.ctx.loop_stack.pop();
                if !self.ctx.buntu {
                    self.emit(&format!("br label %{}", lc));
                }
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
                let kedalaman = self.ctx.scope.len();
                self.masuk();
                self.ikat(
                    nama,
                    Lokal {
                        ptr: p.clone(),
                        ty: Ty::Bil,
                        daftar: false,
                    },
                );
                self.ctx
                    .loop_stack
                    .push((ls.clone(), le.clone(), kedalaman));
                for s in &badan.stmts {
                    self.stmt(s);
                }
                self.ctx.loop_stack.pop();
                self.keluar();
                if !self.ctx.buntu {
                    self.emit(&format!("br label %{}", ls));
                }
                self.ctx.badan.push_str(&format!("{}:\n", ls));
                self.ctx.buntu = false;
                let i2 = self.muat(&p, &Ty::Bil);
                let i3 = self.tmp();
                self.emit(&format!("{} = add nuw nsw i64 {}, 1", i3, i2));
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
                let (ptr, len) = self.ptr_dan_panjang(wadah);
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
                let el = self.muat(&ep, &elemen);
                let lp = self.alloca(&et);
                self.simpan(&lp, &elemen, &el);
                let kedalaman = self.ctx.scope.len();
                self.masuk();
                self.ikat(
                    nama,
                    Lokal {
                        ptr: lp,
                        ty: elemen,
                        daftar: false,
                    },
                );
                self.ctx
                    .loop_stack
                    .push((ls.clone(), le.clone(), kedalaman));
                for s in &badan.stmts {
                    self.stmt(s);
                }
                self.ctx.loop_stack.pop();
                self.keluar();
                if !self.ctx.buntu {
                    self.emit(&format!("br label %{}", ls));
                }
                self.ctx.badan.push_str(&format!("{}:\n", ls));
                self.ctx.buntu = false;
                let i5 = self.muat(&p, &Ty::Bil);
                let i6 = self.tmp();
                self.emit(&format!("{} = add nuw nsw i64 {}, 1", i6, i5));
                self.simpan(&p, &Ty::Bil, &i6);
                self.emit(&format!("br label %{}", lc));
                self.ctx.badan.push_str(&format!("{}:\n", le));
                self.ctx.buntu = false;
            }
            Stmt::Kembali(nilai, _) => {
                match nilai {
                    Some(e) => {
                        let v = self.ekspresi_pindah(e);
                        let t = self.llty(&v.ty);
                        self.bebas_lingkup_dari(0);
                        self.emit(&format!("ret {} {}", t, v.reg));
                    }
                    None => {
                        self.bebas_lingkup_dari(0);
                        self.emit("ret void");
                    }
                }
                self.ctx.buntu = true;
            }
            Stmt::Tegas { kond, pesan, span } => {
                let k = self.ekspresi(kond);
                let lo = self.lbl("tegas.ok");
                let lg = self.lbl("tegas.gagal");
                self.emit(&format!("br i1 {}, label %{}, label %{}", k.reg, lo, lg));
                self.ctx.badan.push_str(&format!("{}:\n", lg));
                self.ctx.buntu = false;
                let pesan_teks = pesan.clone().unwrap_or_else(|| "tegas gagal".to_string());
                let p = self.teks_konst(&pesan_teks);
                let l = pesan_teks.len();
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
            Stmt::Henti(_) => {
                if let Some((_, le, kedalaman)) = self.ctx.loop_stack.last().cloned() {
                    self.bebas_lingkup_dari(kedalaman);
                    self.emit(&format!("br label %{}", le));
                    self.ctx.buntu = true;
                }
            }
            Stmt::Lanjut(_) => {
                if let Some((lc, _, kedalaman)) = self.ctx.loop_stack.last().cloned() {
                    self.bebas_lingkup_dari(kedalaman);
                    self.emit(&format!("br label %{}", lc));
                    self.ctx.buntu = true;
                }
            }
            Stmt::Cocok {
                nilai,
                kasus,
                lainnya,
                ..
            } => {
                let v = self.ekspresi(nilai);
                let enum_nama = match self.sema.tipe.get(&nilai.id).cloned() {
                    Some(Ty::Nama(n)) => n,
                    _ => String::new(),
                };
                let info = self.sema.enumerasi.get(&enum_nama).cloned();
                let tag = self.tag_varian(&v, &enum_nama);
                let enum_ty = format!("%enum.{}", enum_nama);
                let akhir = self.lbl("cocok.tamat");
                let bawaan = self.lbl("cocok.lain");
                let mut dispatch = vec![self.lbl("cocok.cek")];
                let mut label_kasus = Vec::new();
                for _ in kasus {
                    dispatch.push(self.lbl("cocok.cek"));
                    label_kasus.push(self.lbl("cocok.kasus"));
                }
                self.emit(&format!("br label %{}", dispatch[0]));
                for (i, k) in kasus.iter().enumerate() {
                    self.ctx.badan.push_str(&format!("{}:\n", dispatch[i]));
                    let idx = info
                        .as_ref()
                        .and_then(|e| e.varian.iter().position(|x| x == &k.varian))
                        .unwrap_or(0);
                    let c = self.tmp();
                    self.emit(&format!("{} = icmp eq i32 {}, {}", c, tag, idx));
                    self.emit(&format!(
                        "br i1 {}, label %{}, label %{}",
                        c,
                        label_kasus[i],
                        dispatch[i + 1]
                    ));
                }
                self.ctx
                    .badan
                    .push_str(&format!("{}:\n", dispatch[kasus.len()]));
                if lainnya.is_some() {
                    self.emit(&format!("br label %{}", bawaan));
                } else {
                    self.emit(&format!("br label %{}", akhir));
                }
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
