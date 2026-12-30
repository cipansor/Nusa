//! Metode pustaka teks dan fungsi sistem: panggilan ke runtime.

use super::*;
use crate::pustaka::Pustaka;
use crate::sistem::Sistem;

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
                let fungsi = format!("nusa_teks_{}", f.nama());
                self.daftar_baru(&fungsi, f.hasil(), &format!(", {}", argv))
            }
            Pustaka::Ganti => self.teks_baru("nusa_teks_ganti", &argv),
            Pustaka::Gabung => self.teks_baru("nusa_teks_gabung", &argv),
        }
    }

    /// Papan ketik, berkas, dan argumen baris perintah.
    pub(super) fn sistem(&mut self, apa: Sistem, args: &[Expr], baris: u32) -> Val {
        let mut argv = Vec::new();
        for a in args {
            let v = self.ekspresi(a);
            let v = self.ke_teks(v);
            let [p, n, _] = self.urai_teks(&v.reg);
            argv.push(format!("i8* {}, i64 {}", p, n));
        }
        if apa == Sistem::BacaBaris && args.is_empty() {
            argv.push("i8* null, i64 0".into());
        }
        match apa {
            Sistem::TulisBerkas | Sistem::TambahBerkas => {
                argv.push(format!("i32 {}", (apa == Sistem::TambahBerkas) as i32));
            }
            Sistem::Argumen => return self.daftar_baru("nusa_argumen", apa.hasil(), ""),
            _ => {}
        }
        if !matches!(apa, Sistem::BisaBaca | Sistem::BisaTulis) {
            argv.push(format!("i32 {}", baris));
        }
        let argv = argv.join(", ");
        match apa.hasil() {
            Ty::Teks => self.teks_baru(&format!("nusa_{}", apa.nama()), &argv),
            Ty::Log => {
                let (r, c) = (self.tmp(), self.tmp());
                self.emit(&format!("{} = call i32 @nusa_{}({})", r, apa.nama(), argv));
                self.emit(&format!("{} = icmp ne i32 {}, 0", c, r));
                Val {
                    reg: c,
                    ty: Ty::Log,
                }
            }
            _ => {
                self.emit(&format!("call void @nusa_tulis_berkas({})", argv));
                Val {
                    reg: "0".into(),
                    ty: Ty::Kosong,
                }
            }
        }
    }

    /// `Daftar<T>` baru dari fungsi runtime; `args` argumen sesudah tempat
    /// hasilnya.
    fn daftar_baru(&mut self, fungsi: &str, ty: Ty, args: &str) -> Val {
        let t = self.llty(&ty);
        let slot = self.alloca(&t);
        let p = self.tmp();
        self.emit(&format!("{} = bitcast {}* {} to i8*", p, t, slot));
        self.emit(&format!("call void @{}(i8* {}{})", fungsi, p, args));
        let reg = self.muat(&slot, &ty);
        let v = Val { reg, ty };
        self.hasil_baru(&v);
        v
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
