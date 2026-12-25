//! Penurunan `jika` dan `cocok` ke IR, sebagai pernyataan maupun sebagai
//! nilai.
//!
//! Sebagai nilai, setiap cabang menulis hasilnya ke satu slot yang dibaca
//! sesudah cabang-cabangnya bertemu. Slot itu memiliki isinya, seperti hasil
//! fungsi. Percabangan yang menjadi nilai cabang lain (`selain jika`) menulis
//! langsung ke slot yang sama, jadi rantai panjang tidak menyalin berulang.
//! Pada `x = jika …` setiap cabang langsung menulis `x`.

use super::enumerasi::Dicocokkan;
use super::*;

/// Tempat cabang menulis nilainya.
pub(super) struct Tujuan {
    ptr: String,
    ty: Ty,
    /// Hasilnya langsung disimpan atau dikembalikan. Tidak ada nilai lain yang
    /// menunggu di luar, jadi `bahaya` dihitung sendiri per bagian.
    disimpan: bool,
    /// Slot variabel yang ditugasi, bila ada. `ptr` tempat isinya, dan isi
    /// lamanya dilepas dulu.
    variabel: Option<String>,
}

impl<'a> Codegen<'a> {
    pub(super) fn percabangan_nilai(&mut self, e: &Expr, ty: Ty) -> Val {
        let llt = self.llty(&ty);
        let besar = self.besar(&ty);
        let t = Tujuan {
            ptr: if besar {
                self.sementara(&ty)
            } else {
                self.alloca(&llt)
            },
            ty,
            disimpan: std::mem::take(&mut self.ctx.cabang_disimpan),
            variabel: None,
        };
        self.isi_mandiri(e, &t);
        let reg = if besar {
            t.ptr
        } else {
            self.muat(&t.ptr, &t.ty)
        };
        let v = Val { reg, ty: t.ty };
        self.hasil_baru(&v);
        v
    }

    /// `x = jika …` dan `x = cocok …`; `slot` dan `ptr` seperti di
    /// [`Self::tugas_variabel`].
    pub(super) fn percabangan_tugas(&mut self, e: &Expr, slot: String, ptr: String, ty: Ty) {
        self.ctx.cabang_disimpan = false;
        let t = Tujuan {
            ptr,
            ty,
            disimpan: true,
            variabel: Some(slot),
        };
        self.isi_mandiri(e, &t);
    }

    /// Isi cabang berdiri sendiri: nilainya diserahkan utuh, walau pemakainya
    /// hanya melihat.
    fn isi_mandiri(&mut self, e: &Expr, t: &Tujuan) {
        let jangan = std::mem::take(&mut self.ctx.jangan_pindah);
        let irisan = self.ctx.lingkup_irisan.take();
        let bahaya = self.ctx.bahaya;
        self.isi_cabang(e, t);
        self.ctx.bahaya = bahaya;
        self.ctx.lingkup_irisan = irisan;
        self.ctx.jangan_pindah = jangan;
    }

    /// Hitung `e` dan simpan ke `t`.
    fn isi_cabang(&mut self, e: &Expr, t: &Tujuan) {
        match &e.kind {
            ExprKind::Jika(p) => self.jika(&p.kond, &p.maka, Some(&p.lain), Some(t)),
            ExprKind::Cocok(p) => self.cocok(&p.nilai, &p.kasus, p.lainnya.as_ref(), Some(t)),
            _ => {
                let sisa = self.ctx.sisa.len();
                self.hitung_bahaya(e, Some(t));
                if let Some(slot) = &t.variabel {
                    self.tugas_variabel(slot, &t.ptr, &t.ty, e);
                } else {
                    let v = self.ekspresi_lihat(e);
                    let v = self.ubah_tipe(v, &t.ty);
                    self.miliki(&v);
                    self.simpan(&t.ptr, &t.ty, &v.reg);
                }
                self.kuras(sisa);
            }
        }
    }

    fn hitung_bahaya(&mut self, e: &Expr, t: Option<&Tujuan>) {
        if t.is_some_and(|t| t.disimpan) {
            self.ctx.bahaya = self.berbahaya(e);
        }
    }

    /// Satu cabang, sampai lompatan ke `tamat`.
    fn cabang(
        &mut self,
        b: &Block,
        dicocokkan: Option<Dicocokkan>,
        tujuan: Option<&Tujuan>,
        tamat: &str,
    ) {
        let mulai = self.ctx.slot_pakai.len();
        self.masuk();
        if let Some(c) = dicocokkan {
            self.ikat_muatan(&c);
        }
        for s in &b.stmts {
            self.stmt(s);
        }
        if let (Some(n), Some(t)) = (&b.nilai, tujuan) {
            self.isi_cabang(n, t);
        }
        self.keluar();
        self.lepas_sementara(mulai);
        if !self.ctx.buntu {
            self.emit(&format!("br label %{}", tamat));
        }
    }

    pub(super) fn jika(
        &mut self,
        kond: &Expr,
        maka: &Block,
        lain: Option<&Block>,
        tujuan: Option<&Tujuan>,
    ) {
        let sisa = self.ctx.sisa.len();
        self.hitung_bahaya(kond, tujuan);
        let k = self.ekspresi(kond);
        // Titipan kondisinya dilepas sebelum bercabang.
        self.kuras(sisa);
        let lt = self.lbl("jika.maka");
        let lm = self.lbl("jika.tamat");
        let le = match lain {
            Some(_) => self.lbl("jika.lain"),
            None => lm.clone(),
        };
        self.emit(&format!("br i1 {}, label %{}, label %{}", k.reg, lt, le));
        self.label_mulai(&lt);
        self.cabang(maka, None, tujuan, &lm);
        if let Some(l) = lain {
            self.label_mulai(&le);
            self.cabang(l, None, tujuan, &lm);
        }
        self.label_mulai(&lm);
    }

    pub(super) fn cocok(
        &mut self,
        nilai: &Expr,
        kasus: &[Kasus],
        lainnya: Option<&Block>,
        tujuan: Option<&Tujuan>,
    ) {
        // Lingkup ini memegang nilai sementara (`cocok f()`) sampai semua
        // kasus selesai.
        self.masuk();
        let sisa = self.ctx.sisa.len();
        self.hitung_bahaya(nilai, tujuan);
        let ty = self.sema.tipe.get(&nilai.id).cloned().unwrap_or(Ty::Bil);
        let enum_nama = match &ty {
            Ty::Nama(n) => n.clone(),
            Ty::Ref { dalam, .. } => match &**dalam {
                Ty::Nama(n) => n.clone(),
                _ => String::new(),
            },
            _ => String::new(),
        };
        let info = self.sema.enumerasi.get(&enum_nama).cloned();
        let bermuatan = info.as_ref().is_some_and(|e| e.bermuatan);
        let (ptr, tag) = if bermuatan {
            let p = self.alamat_cocok(nilai, &ty);
            let tag = self.muat_tag(&p, &enum_nama);
            (p, tag)
        } else {
            let v = self.ekspresi(nilai);
            (String::new(), self.nilai_ref(v).reg)
        };
        self.kuras(sisa);
        let tamat = self.lbl("cocok.tamat");
        let bawaan = self.lbl("cocok.lain");
        let label_kasus: Vec<String> = kasus.iter().map(|_| self.lbl("cocok.kasus")).collect();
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
        let lain = if lainnya.is_some() { &bawaan } else { &tamat };
        self.emit(&format!(
            "switch i32 {}, label %{} [{} ]",
            tag, lain, cabang
        ));
        for (k, l) in kasus.iter().zip(&label_kasus) {
            self.label_mulai(l);
            let dicocokkan = bermuatan.then_some(Dicocokkan {
                kasus: k,
                ptr: &ptr,
                enumerasi: &enum_nama,
                ty: &ty,
            });
            self.cabang(&k.badan, dicocokkan, tujuan, &tamat);
        }
        if let Some(b) = lainnya {
            self.label_mulai(&bawaan);
            self.cabang(b, None, tujuan, &tamat);
        }
        self.label_mulai(&tamat);
        self.keluar();
    }
}
