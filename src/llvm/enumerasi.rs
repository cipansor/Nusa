//! Enumerasi bermuatan: tag, pengemasan dan pembongkaran muatan, konstruksi varian.

use super::*;

impl<'a> Codegen<'a> {
    pub(super) fn enum_bermuatan(&self, nama: &str) -> bool {
        self.sema
            .enumerasi
            .get(nama)
            .map(|e| !e.muatan.is_empty())
            .unwrap_or(false)
    }

    pub(super) fn tag_varian(&mut self, v: &Val, nama: &str) -> String {
        if self.enum_bermuatan(nama) {
            let st = format!("%enum.{}", nama);
            let r = self.tmp();
            self.emit(&format!("{} = extractvalue {} {}, 0", r, st, v.reg));
            r
        } else {
            v.reg.clone()
        }
    }

    /// Kemas muatan menjadi dua kata `i64`. Pemilik muatan `teks` disimpan
    /// terpisah oleh `buat_varian`.
    pub(super) fn kemas_muatan(&mut self, v: &Val, ty: &Ty) -> (String, String) {
        match ty {
            Ty::Bil | Ty::Nat => (v.reg.clone(), "0".into()),
            Ty::Bil32 => {
                let r = self.tmp();
                self.emit(&format!("{} = sext i32 {} to i64", r, v.reg));
                (r, "0".into())
            }
            Ty::Bil8 => {
                let r = self.tmp();
                self.emit(&format!("{} = sext i8 {} to i64", r, v.reg));
                (r, "0".into())
            }
            Ty::Nat8 | Ty::Huruf => {
                let r = self.tmp();
                self.emit(&format!("{} = zext i8 {} to i64", r, v.reg));
                (r, "0".into())
            }
            Ty::Log => {
                let r = self.tmp();
                self.emit(&format!("{} = zext i1 {} to i64", r, v.reg));
                (r, "0".into())
            }
            Ty::Pecah => {
                let r = self.tmp();
                self.emit(&format!("{} = bitcast double {} to i64", r, v.reg));
                (r, "0".into())
            }
            Ty::Teks => {
                let [p, l, _] = self.urai_teks(&v.reg);
                let pi = self.tmp();
                self.emit(&format!("{} = ptrtoint i8* {} to i64", pi, p));
                (pi, l)
            }
            Ty::Ref { dalam, .. } => {
                let pt = self.llty(dalam);
                let r = self.tmp();
                self.emit(&format!("{} = ptrtoint {}* {} to i64", r, pt, v.reg));
                (r, "0".into())
            }
            _ => ("0".into(), "0".into()),
        }
    }

    /// Ambil kembali muatan dari agregat `%enum.<nama>`.
    pub(super) fn bongkar_muatan(&mut self, reg: &str, enum_ty: &str, ty: &Ty) -> String {
        let a = self.tmp();
        self.emit(&format!("{} = extractvalue {} {}, 1", a, enum_ty, reg));
        let b = self.tmp();
        self.emit(&format!("{} = extractvalue {} {}, 2", b, enum_ty, reg));
        match ty {
            Ty::Bil | Ty::Nat => a,
            Ty::Bil32 => {
                let r = self.tmp();
                self.emit(&format!("{} = trunc i64 {} to i32", r, a));
                r
            }
            Ty::Bil8 => {
                let r = self.tmp();
                self.emit(&format!("{} = trunc i64 {} to i8", r, a));
                r
            }
            Ty::Nat8 | Ty::Huruf => {
                let r = self.tmp();
                self.emit(&format!("{} = trunc i64 {} to i8", r, a));
                r
            }
            Ty::Log => {
                let r = self.tmp();
                self.emit(&format!("{} = trunc i64 {} to i1", r, a));
                r
            }
            Ty::Pecah => {
                let r = self.tmp();
                self.emit(&format!("{} = bitcast i64 {} to double", r, a));
                r
            }
            Ty::Teks => {
                let p = self.tmp();
                let o = self.tmp();
                self.emit(&format!("{} = inttoptr i64 {} to i8*", p, a));
                self.emit(&format!("{} = extractvalue {} {}, 3", o, enum_ty, reg));
                self.buat_teks(&p, &b, &o).reg
            }
            Ty::Ref { dalam, .. } => {
                let pt = self.llty(dalam);
                let r = self.tmp();
                self.emit(&format!("{} = inttoptr i64 {} to {}*", r, a, pt));
                r
            }
            _ => "0".into(),
        }
    }

    pub(super) fn buat_varian(
        &mut self,
        enumerasi: &str,
        varian: &str,
        muatan: Option<Val>,
    ) -> Val {
        let info = self.sema.enumerasi.get(enumerasi).cloned();
        let idx = info.as_ref().and_then(|e| e.posisi(varian)).unwrap_or(0);
        let pt = info.as_ref().and_then(|e| e.muatan.get(varian)).cloned();
        let bermuatan = info.as_ref().map(|e| !e.muatan.is_empty()).unwrap_or(false);
        if !bermuatan {
            return Val {
                reg: idx.to_string(),
                ty: Ty::Nama(enumerasi.to_string()),
            };
        }
        let mut pemilik = "null".to_string();
        let (a, b) = match (pt, muatan) {
            (Some(pt), Some(v)) => {
                let v = self.ubah_tipe(v, &pt);
                if pt == Ty::Teks {
                    pemilik = self.tmp();
                    self.emit(&format!("{} = extractvalue %teks {}, 2", pemilik, v.reg));
                }
                self.kemas_muatan(&v, &pt)
            }
            _ => ("0".into(), "0".into()),
        };
        let st = format!("%enum.{}", enumerasi);
        let mut reg = "undef".to_string();
        let r0 = self.tmp();
        self.emit(&format!(
            "{} = insertvalue {} {}, i32 {}, 0",
            r0, st, reg, idx
        ));
        reg = r0;
        let r1 = self.tmp();
        self.emit(&format!(
            "{} = insertvalue {} {}, i64 {}, 1",
            r1, st, reg, a
        ));
        reg = r1;
        let r2 = self.tmp();
        self.emit(&format!(
            "{} = insertvalue {} {}, i64 {}, 2",
            r2, st, reg, b
        ));
        reg = r2;
        let ty = Ty::Nama(enumerasi.to_string());
        if self.berteks(&ty) {
            let r3 = self.tmp();
            self.emit(&format!(
                "{} = insertvalue {} {}, i8* {}, 3",
                r3, st, reg, pemilik
            ));
            reg = r3;
        }
        Val { reg, ty }
    }
}
