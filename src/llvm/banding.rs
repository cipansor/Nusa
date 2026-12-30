//! Perbandingan: kesetaraan struktural (struk, larik, irisan, wadah, teks)
//! dan urutan bilangan/teks.

use super::*;

impl<'a> Codegen<'a> {
    /// `x == y` untuk dua nilai bertipe `ty`: per medan dan per elemen,
    /// persis seperti penafsir (teks dibandingkan isinya, bukan alamatnya;
    /// byte padding tidak ikut). Hasilnya register `i1`.
    pub(super) fn sama_nilai(&mut self, x: &str, y: &str, ty: &Ty) -> String {
        match ty {
            Ty::Kosong => "true".into(),
            Ty::Teks => {
                let vx = Val {
                    reg: x.into(),
                    ty: Ty::Teks,
                };
                let vy = Val {
                    reg: y.into(),
                    ty: Ty::Teks,
                };
                self.banding_teks(BinOp::Sama, &vx, &vy).reg
            }
            Ty::Pecah => {
                let r = self.tmp();
                self.emit(&format!("{} = fcmp oeq double {}, {}", r, x, y));
                r
            }
            Ty::Ref { dalam, .. } => {
                let px = self.lihat(x, dalam);
                let py = self.lihat(y, dalam);
                self.sama_nilai(&px, &py, dalam)
            }
            Ty::Nama(n) if self.sema.enumerasi.get(n).is_some_and(|e| !e.bermuatan) => {
                let r = self.tmp();
                self.emit(&format!("{} = icmp eq i32 {}, {}", r, x, y));
                r
            }
            Ty::Nama(n) => {
                let st = self.llty_nilai(ty);
                let f = if self.enum_bermuatan(n) {
                    self.fungsi_sama_enum(n)
                } else {
                    self.fungsi_sama_struk(n)
                };
                let r = self.tmp();
                self.emit(&format!(
                    "{} = call i1 {}({} {}, {} {})",
                    r, f, st, x, st, y
                ));
                r
            }
            Ty::Array(d, n) => {
                let at = self.llty(ty);
                let mut ptr = Vec::with_capacity(2);
                for v in [x, y] {
                    let a = if self.besar(ty) {
                        v.to_string()
                    } else {
                        let a = self.alloca(&at);
                        self.simpan(&a, ty, v);
                        a
                    };
                    let p = self.tmp();
                    self.emit(&format!(
                        "{} = getelementptr inbounds {}, {}* {}, i64 0, i64 0",
                        p, at, at, a
                    ));
                    ptr.push(p);
                }
                let n = n.to_string();
                self.sama_urutan(&ptr[0], &n, &ptr[1], &n, d)
            }
            Ty::Irisan(d) | Ty::Daftar(d) => {
                let wt = self.llty(ty);
                let (px, lx, py, ly) = (self.tmp(), self.tmp(), self.tmp(), self.tmp());
                self.emit(&format!("{} = extractvalue {} {}, 0", px, wt, x));
                self.emit(&format!("{} = extractvalue {} {}, 1", lx, wt, x));
                self.emit(&format!("{} = extractvalue {} {}, 0", py, wt, y));
                self.emit(&format!("{} = extractvalue {} {}, 1", ly, wt, y));
                match self.perlu_bebas(d) {
                    true => self.sama_isi(&px, &lx, &py, &ly, d),
                    false => self.sama_urutan(&px, &lx, &py, &ly, d),
                }
            }
            Ty::Peta(..) | Ty::Himpunan(_) => match peta::isi_peta(ty) {
                Some(isi) => self.sama_peta(x, y, &isi),
                None => "true".into(),
            },
            _ => {
                let t = if *ty == Ty::Log {
                    "i1".to_string()
                } else {
                    self.llty(ty)
                };
                let r = self.tmp();
                self.emit(&format!("{} = icmp eq {} {}, {}", r, t, x, y));
                r
            }
        }
    }

    /// Bandingkan isi dua wadah di heap yang elemennya dapat memuat wadah
    /// lain. Runtime mengantrekannya, jadi kedalamannya tidak memakai tumpukan.
    /// Di dalam perbandingan lain hasilnya baru diketahui kemudian; `true`
    /// berarti belum ada yang berbeda.
    pub(super) fn sama_isi(&mut self, px: &str, lx: &str, py: &str, ly: &str, el: &Ty) -> String {
        let nama = self.fungsi_sama_isi(el);
        let et = self.llty(el);
        let n = self.ukuran_konst(el);
        let [x, y] = [px, py].map(|p| {
            let a = self.tmp();
            self.emit(&format!("{} = bitcast {}* {} to i8*", a, et, p));
            a
        });
        let (r, c) = (self.tmp(), self.tmp());
        self.emit(&format!(
            "{} = call i32 @nusa_sama_isi(i8* {}, i64 {}, i8* {}, i64 {}, i64 {}, i32 (i8*, i8*)* {})",
            r, x, lx, y, ly, n, nama
        ));
        self.emit(&format!("{} = icmp ne i32 {}, 0", c, r));
        c
    }

    /// `i32 f(i8* x, i8* y)`: nilai bertipe `el` di kedua alamat itu sama.
    pub(super) fn fungsi_sama_isi(&mut self, el: &Ty) -> String {
        let nama = format!("@nusa.sama_isi.{}", Self::mangle(el));
        let et = self.llty(el);
        self.fungsi_bantu(&nama, &format!("i32 {}(i8* %x, i8* %y)", nama), |g| {
            let [x, y] = ["%x", "%y"].map(|p| {
                let a = g.tmp();
                g.emit(&format!("{} = bitcast i8* {} to {}*", a, p, et));
                g.lihat(&a, el)
            });
            let sama = g.sama_nilai(&x, &y, el);
            let r = g.tmp();
            g.emit(&format!("{} = zext i1 {} to i32", r, sama));
            g.emit(&format!("ret i32 {}", r));
        });
        nama
    }

    /// `@nusa.sama.<Struk>`: kesetaraan per medan, satu fungsi per struk.
    fn fungsi_sama_struk(&mut self, n: &str) -> String {
        let nama = format!("@nusa.sama.{}", nama_aman(n));
        let ty = Ty::Nama(n.to_string());
        let st = self.llty_nilai(&ty);
        let tanda = format!("i1 {}({} %x, {} %y)", nama, st, st);
        self.fungsi_bantu(&nama, &tanda, |g| {
            let medan: Vec<Ty> = g
                .sema
                .struk
                .get(n)
                .map(|s| s.medan.iter().map(|(_, t)| t.clone()).collect())
                .unwrap_or_default();
            let mut hasil = "true".to_string();
            for (i, mt) in medan.iter().enumerate() {
                let ex = g.komponen("%x", &ty, i, mt);
                let ey = g.komponen("%y", &ty, i, mt);
                let r = g.sama_nilai(&ex, &ey, mt);
                let gabung = g.tmp();
                g.emit(&format!("{} = and i1 {}, {}", gabung, hasil, r));
                hasil = gabung;
            }
            g.emit(&format!("ret i1 {}", hasil));
        });
        nama
    }

    /// Bandingkan dua deret elemen bertipe `el` (`px[0..lx]` dan
    /// `py[0..ly]`) dengan sebuah loop.
    pub(super) fn sama_urutan(
        &mut self,
        px: &str,
        lx: &str,
        py: &str,
        ly: &str,
        el: &Ty,
    ) -> String {
        let et = self.llty(el);
        let hasil = self.alloca("i1");
        let idx = self.alloca("i64");
        let c0 = self.tmp();
        self.emit(&format!("{} = icmp eq i64 {}, {}", c0, lx, ly));
        self.emit(&format!("store i1 {}, i1* {}", c0, hasil));
        self.emit(&format!("store i64 0, i64* {}", idx));
        let (lc, lb, le) = (
            self.lbl("sama.cek"),
            self.lbl("sama.badan"),
            self.lbl("sama.tamat"),
        );
        self.emit(&format!("br i1 {}, label %{}, label %{}", c0, lc, le));
        self.label_mulai(&lc);
        let i = self.tmp();
        let c = self.tmp();
        self.emit(&format!("{} = load i64, i64* {}", i, idx));
        self.emit(&format!("{} = icmp ult i64 {}, {}", c, i, lx));
        self.emit(&format!("br i1 {}, label %{}, label %{}", c, lb, le));
        self.label_mulai(&lb);
        let i2 = self.tmp();
        self.emit(&format!("{} = load i64, i64* {}", i2, idx));
        let (ex, ey) = (self.tmp(), self.tmp());
        self.emit(&format!(
            "{} = getelementptr inbounds {}, {}* {}, i64 {}",
            ex, et, et, px, i2
        ));
        self.emit(&format!(
            "{} = getelementptr inbounds {}, {}* {}, i64 {}",
            ey, et, et, py, i2
        ));
        let vx = self.lihat(&ex, el);
        let vy = self.lihat(&ey, el);
        let r = self.sama_nilai(&vx, &vy, el);
        self.emit(&format!("store i1 {}, i1* {}", r, hasil));
        let i3 = self.tmp();
        self.emit(&format!("{} = add nuw i64 {}, 1", i3, i2));
        self.emit(&format!("store i64 {}, i64* {}", i3, idx));
        self.emit(&format!("br i1 {}, label %{}, label %{}", r, lc, le));
        self.label_mulai(&le);
        let akhir = self.tmp();
        self.emit(&format!("{} = load i1, i1* {}", akhir, hasil));
        akhir
    }

    pub(super) fn bandingkan(&mut self, op: BinOp, a: &Expr, b: &Expr, _baris: u32) -> Val {
        // Membandingkan tidak memindahkan kepemilikan operan.
        self.ctx.jangan_pindah += 1;
        let x = if b.tanpa_panggilan() {
            self.ekspresi_lihat(a)
        } else {
            self.ekspresi(a)
        };
        let y = self.ekspresi_lihat(b);
        self.ctx.jangan_pindah -= 1;
        let ty = x.ty.clone();
        let struktural = ty.wadah()
            || matches!(ty, Ty::Ref { .. } | Ty::Array(..) | Ty::Irisan(_))
            || matches!(&ty, Ty::Nama(n) if self.sema.enumerasi.get(n).is_none_or(|e| e.bermuatan));
        if struktural && matches!(op, BinOp::Sama | BinOp::TidakSama) {
            let mut r = self.sama_nilai(&x.reg, &y.reg, &ty);
            if op == BinOp::TidakSama {
                let n = self.tmp();
                self.emit(&format!("{} = xor i1 {}, true", n, r));
                r = n;
            }
            return Val {
                reg: r,
                ty: Ty::Log,
            };
        }
        if ty == Ty::Teks {
            return self.banding_teks(op, &x, &y);
        }
        if ty == Ty::Pecah {
            let ins = match op {
                BinOp::Sama => "oeq",
                BinOp::TidakSama => "une",
                BinOp::Kecil => "olt",
                BinOp::KecilSama => "ole",
                BinOp::Besar => "ogt",
                BinOp::BesarSama => "oge",
                _ => "oeq",
            };
            let r = self.tmp();
            self.emit(&format!("{} = fcmp {} double {}, {}", r, ins, x.reg, y.reg));
            return Val {
                reg: r,
                ty: Ty::Log,
            };
        }
        let tanda = if self.bertanda(&ty) || matches!(ty, Ty::Nama(_)) {
            "s"
        } else {
            "u"
        };
        let t = if ty == Ty::Log {
            "i1".to_string()
        } else {
            self.llty(&ty)
        };
        let ins = match op {
            BinOp::Sama => "eq",
            BinOp::TidakSama => "ne",
            BinOp::Kecil => {
                if tanda == "s" {
                    "slt"
                } else {
                    "ult"
                }
            }
            BinOp::KecilSama => {
                if tanda == "s" {
                    "sle"
                } else {
                    "ule"
                }
            }
            BinOp::Besar => {
                if tanda == "s" {
                    "sgt"
                } else {
                    "ugt"
                }
            }
            BinOp::BesarSama => {
                if tanda == "s" {
                    "sge"
                } else {
                    "uge"
                }
            }
            _ => "eq",
        };
        let r = self.tmp();
        self.emit(&format!("{} = icmp {} {} {}, {}", r, ins, t, x.reg, y.reg));
        Val {
            reg: r,
            ty: Ty::Log,
        }
    }

    pub(super) fn banding_teks(&mut self, op: BinOp, x: &Val, y: &Val) -> Val {
        let px = self.tmp();
        let lx = self.tmp();
        let py = self.tmp();
        let ly = self.tmp();
        self.emit(&format!("{} = extractvalue %teks {}, 0", px, x.reg));
        self.emit(&format!("{} = extractvalue %teks {}, 1", lx, x.reg));
        self.emit(&format!("{} = extractvalue %teks {}, 0", py, y.reg));
        self.emit(&format!("{} = extractvalue %teks {}, 1", ly, y.reg));
        if op == BinOp::Sama || op == BinOp::TidakSama {
            let r = self.tmp();
            self.emit(&format!(
                "{} = call i1 @nusa_teks_sama(i8* {}, i64 {}, i8* {}, i64 {})",
                r, px, lx, py, ly
            ));
            if op == BinOp::TidakSama {
                let n = self.tmp();
                self.emit(&format!("{} = xor i1 {}, true", n, r));
                return Val {
                    reg: n,
                    ty: Ty::Log,
                };
            }
            return Val {
                reg: r,
                ty: Ty::Log,
            };
        }
        let r = self.tmp();
        self.emit(&format!(
            "{} = call i32 @nusa_teks_banding(i8* {}, i64 {}, i8* {}, i64 {})",
            r, px, lx, py, ly
        ));
        let c = self.tmp();
        let ins = match op {
            BinOp::Kecil => "slt",
            BinOp::KecilSama => "sle",
            BinOp::Besar => "sgt",
            BinOp::BesarSama => "sge",
            _ => "eq",
        };
        self.emit(&format!("{} = icmp {} i32 {}, 0", c, ins, r));
        Val {
            reg: c,
            ty: Ty::Log,
        }
    }
}
