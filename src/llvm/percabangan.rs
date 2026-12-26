//! Penurunan `jika` dan cabang-cabang `cocok` ke IR, sebagai pernyataan
//! maupun sebagai nilai.
//!
//! Sebagai nilai, setiap cabang menulis hasilnya ke satu slot yang dibaca
//! sesudah cabang-cabangnya bertemu. Slot itu memiliki isinya, seperti hasil
//! fungsi. Percabangan yang menjadi nilai cabang lain (`selain jika`) menulis
//! langsung ke slot yang sama, jadi rantai panjang tidak menyalin berulang.
//! Pada `x = jika …` setiap cabang langsung menulis `x`.

use super::pola::KasusTerpilih;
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

    /// `e` sebagai pernyataan yang tidak menghasilkan apa pun: akhir badan
    /// closure `|x| cetak(x)`, juga bila berupa `jika` atau `cocok`.
    pub(super) fn buang_nilai(&mut self, e: &Expr) {
        let mulai = self.ctx.slot_pakai.len();
        let sisa = self.ctx.sisa.len();
        let dasar = match &e.kind {
            ExprKind::Jika(p) => &p.kond,
            ExprKind::Cocok(p) => &p.nilai,
            _ => e,
        };
        let bahaya = self.berbahaya(dasar);
        let bahaya = std::mem::replace(&mut self.ctx.bahaya, bahaya);
        self.ctx.cabang_disimpan = false;
        match &e.kind {
            ExprKind::Jika(p) => self.jika(&p.kond, &p.maka, Some(&p.lain), None),
            ExprKind::Cocok(p) => self.cocok(&p.nilai, &p.kasus, p.lainnya.as_ref(), None),
            _ => {
                self.ekspresi(e);
            }
        }
        self.kuras(sisa);
        self.ctx.bahaya = bahaya;
        self.lepas_sementara(mulai);
    }

    pub(super) fn hitung_bahaya(&mut self, e: &Expr, t: Option<&Tujuan>) {
        if t.is_some_and(|t| t.disimpan) {
            self.ctx.bahaya = self.berbahaya(e);
        }
    }

    /// Satu cabang, sampai lompatan ke `tamat`.
    pub(super) fn cabang(
        &mut self,
        b: &Block,
        kasus: Option<KasusTerpilih>,
        tujuan: Option<&Tujuan>,
        tamat: &str,
    ) {
        let mulai = self.ctx.slot_pakai.len();
        self.masuk();
        if let Some(k) = kasus {
            self.ikat_pola(&k);
        }
        for s in &b.stmts {
            self.stmt(s);
        }
        match (&b.nilai, tujuan) {
            (Some(n), Some(t)) => self.isi_cabang(n, t),
            (Some(n), None) => self.buang_nilai(n),
            (None, _) => {}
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
}
