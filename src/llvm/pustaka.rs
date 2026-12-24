//! Metode pustaka teks: panggilan ke runtime (`nusa_teks_*`).

use super::*;
use crate::pustaka::Pustaka;

impl<'a> Codegen<'a> {
    pub(super) fn pustaka(&mut self, f: Pustaka, args: &[Expr]) -> Val {
        let Some((penerima, lain)) = args.split_first() else {
            return Val {
                reg: "0".into(),
                ty: f.hasil(),
            };
        };
        // `gabung` hanya melihat wadahnya; sema menguncinya selama argumennya
        // dievaluasi, jadi alamatnya tetap berlaku.
        let mut argv = if f == Pustaka::Gabung {
            let (p, n, _) = self.ptr_wadah(penerima, None);
            format!("%teks* {}, i64 {}", p, n)
        } else {
            let v = self.nilai_tanpa_pindah(penerima);
            let v = self.nilai_ref(v);
            let [p, n, o] = self.urai_teks(&v.reg);
            match f {
                Pustaka::Pisah | Pustaka::Baris | Pustaka::Ganti => {
                    format!("i8* {}, i64 {}, i8* {}", p, n, o)
                }
                _ => format!("i8* {}, i64 {}", p, n),
            }
        };
        for a in lain {
            let v = self.ekspresi(a);
            let v = self.ke_teks(v);
            let [p, n, _] = self.urai_teks(&v.reg);
            argv.push_str(&format!(", i8* {}, i64 {}", p, n));
        }
        match f {
            Pustaka::Cari => {
                let r = self.tmp();
                self.emit(&format!("{} = call i64 @nusa_teks_cari({})", r, argv));
                Val {
                    reg: r,
                    ty: Ty::Bil,
                }
            }
            Pustaka::BisaBil | Pustaka::BisaPecah => {
                let (r, c) = (self.tmp(), self.tmp());
                let n = f.nama();
                self.emit(&format!("{} = call i32 @nusa_teks_{}({})", r, n, argv));
                self.emit(&format!("{} = icmp ne i32 {}, 0", c, r));
                Val {
                    reg: c,
                    ty: Ty::Log,
                }
            }
            Pustaka::Pisah | Pustaka::Baris => {
                let ty = f.hasil();
                let t = self.llty(&ty);
                let slot = self.alloca(&t);
                let p = self.tmp();
                self.emit(&format!("{} = bitcast {}* {} to i8*", p, t, slot));
                let n = f.nama();
                self.emit(&format!("call void @nusa_teks_{}(i8* {}, {})", n, p, argv));
                let reg = self.muat(&slot, &ty);
                let v = Val { reg, ty };
                self.hasil_baru(&v);
                v
            }
            Pustaka::Ganti => self.teks_baru("nusa_teks_ganti", &argv),
            Pustaka::Gabung => self.teks_baru("nusa_teks_gabung", &argv),
        }
    }

    /// Fungsi bawaan pembaca masukan: `baca_baris`, `ada_baris`,
    /// `baca_berkas`, `bisa_baca`.
    pub(super) fn masukan(&mut self, nama: &str, arg: Option<&Expr>, baris: u32) -> Val {
        let [p, n] = match arg {
            Some(a) => {
                let v = self.ekspresi(a);
                let v = self.ke_teks(v);
                let [p, n, _] = self.urai_teks(&v.reg);
                [p, n]
            }
            None => ["null".into(), "0".into()],
        };
        let argv = match nama {
            "ada_baris" => format!("i32 {}", baris),
            "bisa_baca" => format!("i8* {}, i64 {}", p, n),
            _ => {
                let argv = format!("i8* {}, i64 {}, i32 {}", p, n, baris);
                return self.teks_baru(&format!("nusa_{}", nama), &argv);
            }
        };
        let (r, c) = (self.tmp(), self.tmp());
        self.emit(&format!("{} = call i32 @nusa_{}({})", r, nama, argv));
        self.emit(&format!("{} = icmp ne i32 {}, 0", c, r));
        Val {
            reg: c,
            ty: Ty::Log,
        }
    }

    /// `teks sebagai <bilangan>`. Selalu diperiksa, juga di `takaman`: tidak
    /// ada nilai yang masuk akal untuk teks yang bukan bilangan.
    pub(super) fn dari_teks(&mut self, v: &Val, ty: &Ty, baris: u32) -> Val {
        let [p, n, _] = self.urai_teks(&v.reg);
        let r = self.tmp();
        if *ty == Ty::Pecah {
            self.emit(&format!(
                "{} = call double @nusa_teks_ke_pecah(i8* {}, i64 {}, i32 {})",
                r, p, n, baris
            ));
            return Val {
                reg: r,
                ty: Ty::Pecah,
            };
        }
        let lebar = self.lebar(ty);
        // Batas atas `nat` ditulis sebagai pola bitnya: -1.
        let (lo, hi) = match (self.bertanda(ty), lebar) {
            (true, w) => (i64::MIN >> (64 - w), i64::MAX >> (64 - w)),
            (false, w) => (0, (u64::MAX >> (64 - w)) as i64),
        };
        self.emit(&format!(
            "{} = call i64 @nusa_teks_ke_bulat(i8* {}, i64 {}, i64 {}, i64 {}, i32 {})",
            r, p, n, lo, hi, baris
        ));
        let reg = if lebar == 64 {
            r
        } else {
            let k = self.tmp();
            self.emit(&format!("{} = trunc i64 {} to i{}", k, r, lebar));
            k
        };
        Val {
            reg,
            ty: ty.clone(),
        }
    }
}
