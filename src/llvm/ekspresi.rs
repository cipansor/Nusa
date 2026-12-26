//! Penurunan ekspresi ke IR: literal, operator aritmetika dengan penjaga,
//! logika hubung-singkat, dan konversi `sebagai`.

use super::*;

impl<'a> Codegen<'a> {
    pub(super) fn ekspresi(&mut self, e: &Expr) -> Val {
        let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
        match &e.kind {
            ExprKind::Bil(v) => Val {
                reg: v.to_string(),
                ty: t,
            },
            ExprKind::Huruf(v) => Val {
                reg: v.to_string(),
                ty: Ty::Huruf,
            },
            ExprKind::Pecah(v) => Val {
                reg: pecah_llvm(*v),
                ty: Ty::Pecah,
            },
            ExprKind::Teks(s) => {
                let nama = self.teks_konst(s);
                let len = s.len();
                self.buat_teks(&nama, &len.to_string(), "null")
            }
            ExprKind::Log(b) => Val {
                reg: b.to_string(),
                ty: Ty::Log,
            },
            // Isi pinjaman. Bila berpindah, tempatnya dikosongkan dan diisi
            // lagi sebelum pinjamannya berakhir (dijamin analisis).
            ExprKind::Var(_) if self.sema.baca_lewat.contains(&e.id) => {
                let p = self.tempat_ptr(e);
                self.ambil_dari(e, &p, t)
            }
            ExprKind::Var(_) if self.sema.fungsi_nilai.contains_key(&e.id) => match &t {
                Ty::Fungsi(tipe) => self.nilai_fungsi(&self.sema.fungsi_nilai[&e.id], tipe),
                _ => Val {
                    reg: "zeroinitializer".into(),
                    ty: t,
                },
            },
            ExprKind::Var(n) => match self.cari(n) {
                Some(l) => {
                    let reg = self.muat(&l.ptr, &l.ty);
                    let v = Val { reg, ty: l.ty };
                    if l.pemilik && self.ctx.jangan_pindah == 0 && self.perlu_bebas(&v.ty) {
                        self.simpan(&l.ptr, &v.ty, "zeroinitializer");
                    }
                    self.lindungi(&v);
                    v
                }
                None => Val {
                    reg: "0".into(),
                    ty: t,
                },
            },
            ExprKind::Jika(_) | ExprKind::Cocok(_) => self.percabangan_nilai(e, t),
            ExprKind::Biner(op, a, b) => match op {
                BinOp::Dan | BinOp::Atau => self.dan_atau(*op, a, b),
                BinOp::Sama
                | BinOp::TidakSama
                | BinOp::Kecil
                | BinOp::KecilSama
                | BinOp::Besar
                | BinOp::BesarSama => self.bandingkan(*op, a, b, self.letak(e.span)),
                BinOp::Tambah if t == Ty::Teks => self.sambung(a, b),
                _ => {
                    let x = self.ekspresi(a);
                    let y = self.ekspresi(b);
                    self.arits(*op, &x, &y, self.letak(e.span))
                }
            },
            ExprKind::Uner(op, a) => {
                let v = self.ekspresi(a);
                match op {
                    UnOp::Bukan => {
                        let r = self.tmp();
                        self.emit(&format!("{} = xor i1 {}, true", r, v.reg));
                        Val {
                            reg: r,
                            ty: Ty::Log,
                        }
                    }
                    UnOp::Neg if v.ty == Ty::Pecah => {
                        // `fneg` (bukan `0 - x`): tanda nol ikut terbalik,
                        // sama dengan penafsir.
                        let r = self.tmp();
                        self.emit(&format!("{} = fneg double {}", r, v.reg));
                        Val {
                            reg: r,
                            ty: Ty::Pecah,
                        }
                    }
                    UnOp::Neg => self.arits(
                        BinOp::Kurang,
                        &Val {
                            reg: "0".into(),
                            ty: v.ty.clone(),
                        },
                        &v,
                        self.letak(e.span),
                    ),
                }
            }
            ExprKind::Alamat { dasar, .. } => {
                let p = self.tempat_ptr(dasar);
                Val { reg: p, ty: t }
            }
            ExprKind::Indeks { dasar, indeks } => {
                let (p, mut elemen) = self.elemen_ptr(dasar, indeks, self.letak(e.span));
                let mut reg = self.muat(&p, &elemen);
                if self.sema.baca_lewat.contains(&e.id) {
                    reg = self.muat(&reg, &t);
                    elemen = t;
                }
                let v = Val { reg, ty: elemen };
                self.lindungi(&v);
                v
            }
            ExprKind::Potong {
                dasar,
                dari,
                sampai,
                inklusif,
            } => self.potong(
                dasar,
                dari.as_deref(),
                sampai.as_deref(),
                *inklusif,
                self.letak(e.span),
            ),
            ExprKind::Medan { dasar, .. } => {
                let dt = self.sema.tipe.get(&dasar.id).cloned().unwrap_or(Ty::Bil);
                if !matches!(dt, Ty::Ref { .. } | Ty::Nama(_)) {
                    return Val {
                        reg: "0".into(),
                        ty: t,
                    };
                }
                let p = self.tempat_ptr(e);
                self.ambil_dari(e, &p, t)
            }
            ExprKind::Sebagai { nilai, ty } => {
                let v = self.ekspresi(nilai);
                if *ty == Ty::Teks {
                    return self.ke_teks(v);
                }
                self.konversi(v, ty, self.letak(e.span))
            }
            ExprKind::StrukLit { medan, .. } => {
                // Nama lengkapnya bila generik (`Kotak<bil>`) hanya ada di
                // hasil analisis.
                let Ty::Nama(nama) = &t else {
                    return Val {
                        reg: "0".into(),
                        ty: t,
                    };
                };
                let ty = t.clone();
                if self.besar(&ty) {
                    return self.struk_besar(e, nama, medan, ty);
                }
                let info = self.sema.struk.get(nama).cloned();
                let st = format!("%struk.{}", nama_aman(nama));
                let mut reg = "undef".to_string();
                let pindah = self.ctx.jangan_pindah == 0 && self.perlu_bebas(&ty);
                if let Some(info) = info {
                    for m in urutan_nilai(medan.iter().map(|(_, v)| v)) {
                        let (nm, v) = &medan[m];
                        let Some(&i) = info.indeks.get(nm) else {
                            continue;
                        };
                        let mty = &info.medan[i].1;
                        let mut vv = self.ekspresi(v);
                        vv = self.ubah_tipe(vv, mty);
                        if pindah {
                            self.miliki(&vv);
                        }
                        let mt = self.llty(mty);
                        let r = self.tmp();
                        self.emit(&format!(
                            "{} = insertvalue {} {}, {} {}, {}",
                            r, st, reg, mt, vv.reg, i
                        ));
                        reg = r;
                    }
                }
                Val {
                    reg,
                    ty: Ty::Nama(nama.clone()),
                }
            }
            ExprKind::Varian {
                enumerasi,
                varian,
                muatan,
            } => match &t {
                Ty::Nama(nama) => self.varian_baru(nama, varian, muatan),
                _ => self.varian_baru(enumerasi, varian, muatan),
            },
            ExprKind::Ulang { nilai, n } => self.larik_ulang(nilai, *n, t),
            ExprKind::ArrayLit(isi) => {
                if let Some(v) = self.literal_global(e, &t) {
                    return v;
                }
                let at = self.llty(&t);
                let el = match &t {
                    Ty::Array(d, _) => (**d).clone(),
                    _ => Ty::Bil,
                };
                let besar = self.besar(&t);
                let p = if besar {
                    self.sementara(&t)
                } else {
                    self.alloca(&at)
                };
                for (i, x) in isi.iter().enumerate() {
                    let (mulai, sisa) = (self.ctx.slot_pakai.len(), self.ctx.sisa.len());
                    let v = self.ekspresi_lihat(x);
                    let ep = self.tmp();
                    self.emit(&format!(
                        "{} = getelementptr inbounds {}, {}* {}, i64 0, i64 {}",
                        ep, at, at, p, i
                    ));
                    self.simpan(&ep, &el, &v.reg);
                    // Slot sementaranya dipakai lagi oleh elemen berikutnya,
                    // kecuali masih ditunjuk titipan.
                    if self.ctx.sisa.len() == sisa {
                        self.lepas_sementara(mulai);
                    }
                }
                let r = self.lihat(&p, &t);
                Val { reg: r, ty: t }
            }
            ExprKind::Panggil { nama, args, .. } => self.panggilan(e, nama, args),
            ExprKind::PanggilNilai { args, .. } => self.panggilan(e, "", args),
            ExprKind::Closure(c) => self.closure(e, c),
        }
    }

    /// Nilai tempat `e` yang isinya di `p`. Tempat asal nilai yang berpindah
    /// dikosongkan, supaya hanya pemilik barunya yang melepas isinya.
    fn ambil_dari(&mut self, e: &Expr, p: &str, ty: Ty) -> Val {
        let reg = self.muat(p, &ty);
        if self.ctx.jangan_pindah == 0 && self.sema.pindah.contains(&e.id) && self.perlu_bebas(&ty)
        {
            self.simpan(p, &ty, "zeroinitializer");
        }
        let v = Val { reg, ty };
        self.lindungi(&v);
        v
    }

    /// Literal struk berukuran besar: medan ditulis langsung ke slotnya.
    fn struk_besar(&mut self, e: &Expr, nama: &str, medan: &[(String, Expr)], ty: Ty) -> Val {
        if let Some(v) = self.literal_global(e, &ty) {
            return v;
        }
        let st = self.llty(&ty);
        let p = self.sementara(&ty);
        let pindah = self.ctx.jangan_pindah == 0 && self.perlu_bebas(&ty);
        if let Some(info) = self.sema.struk.get(nama).cloned() {
            for m in urutan_nilai(medan.iter().map(|(_, v)| v)) {
                let (nm, m) = &medan[m];
                let Some(&i) = info.indeks.get(nm) else {
                    continue;
                };
                let mt = &info.medan[i].1;
                let v = self.ekspresi_lihat(m);
                let v = self.ubah_tipe(v, mt);
                if pindah {
                    self.miliki(&v);
                }
                let mp = self.tmp();
                self.emit(&format!(
                    "{} = getelementptr inbounds {}, {}* {}, i32 0, i32 {}",
                    mp, st, st, p, i
                ));
                self.simpan(&mp, mt, &v.reg);
            }
        }
        Val { reg: p, ty }
    }

    pub(super) fn dan_atau(&mut self, op: BinOp, a: &Expr, b: &Expr) -> Val {
        let l = self.ekspresi(a);
        let p = self.alloca("i1");
        let awal = if op == BinOp::Dan { "false" } else { "true" };
        self.simpan(&p, &Ty::Log, awal);
        let lk = self.lbl("logika.kanan");
        let lt = self.lbl("logika.tamat");
        if op == BinOp::Dan {
            self.emit(&format!("br i1 {}, label %{}, label %{}", l.reg, lk, lt));
        } else {
            self.emit(&format!("br i1 {}, label %{}, label %{}", l.reg, lt, lk));
        }
        self.ctx.badan.push_str(&format!("{}:\n", lk));
        self.ctx.buntu = false;
        // Sisi kanan belum tentu dijalankan, jadi titipannya dilepas di sini.
        let mulai = self.ctx.sisa.len();
        let r = self.ekspresi(b);
        self.kuras(mulai);
        self.simpan(&p, &Ty::Log, &r.reg);
        self.emit(&format!("br label %{}", lt));
        self.ctx.badan.push_str(&format!("{}:\n", lt));
        self.ctx.buntu = false;
        let v = self.muat(&p, &Ty::Log);
        Val {
            reg: v,
            ty: Ty::Log,
        }
    }

    pub(super) fn lebar(&self, t: &Ty) -> u32 {
        match t {
            Ty::Bil | Ty::Nat => 64,
            Ty::Bil32 => 32,
            Ty::Bil8 | Ty::Nat8 | Ty::Huruf => 8,
            Ty::Log => 1,
            _ => 64,
        }
    }

    pub(super) fn bertanda(&self, t: &Ty) -> bool {
        matches!(t, Ty::Bil | Ty::Bil32 | Ty::Bil8)
    }

    pub(super) fn arits(&mut self, op: BinOp, a: &Val, b: &Val, baris: u32) -> Val {
        let ty = a.ty.clone();
        if ty == Ty::Pecah {
            let ins = match op {
                BinOp::Tambah => "fadd",
                BinOp::Kurang => "fsub",
                BinOp::Kali => "fmul",
                BinOp::Bagi => "fdiv",
                BinOp::Sisa => "frem",
                _ => "fadd",
            };
            let r = self.tmp();
            self.emit(&format!("{} = {} double {}, {}", r, ins, a.reg, b.reg));
            return Val { reg: r, ty };
        }
        let w = self.lebar(&ty);
        let t = self.llty(&ty);
        let tanda = if self.bertanda(&ty) { "s" } else { "u" };
        match op {
            BinOp::Tambah | BinOp::Kurang | BinOp::Kali => {
                let nm = match op {
                    BinOp::Tambah => "add",
                    BinOp::Kurang => "sub",
                    _ => "mul",
                };
                if self.jaga_aktif() {
                    let intr = format!("@llvm.{}{}.with.overflow.i{}", tanda, nm, w);
                    let pr = self.tmp();
                    self.emit(&format!(
                        "{} = call {{ {}, i1 }} {}({} {}, {} {})",
                        pr, t, intr, t, a.reg, t, b.reg
                    ));
                    let v = self.tmp();
                    let ov = self.tmp();
                    self.emit(&format!("{} = extractvalue {{ {}, i1 }} {}, 0", v, t, pr));
                    self.emit(&format!("{} = extractvalue {{ {}, i1 }} {}, 1", ov, t, pr));
                    let aman = self.tmp();
                    self.emit(&format!("{} = xor i1 {}, true", aman, ov));
                    self.jaga(&aman, 1, baris);
                    Val { reg: v, ty }
                } else {
                    // `--bebas-jaga`: luber sudah dibuktikan mustahil, jadi
                    // `nsw`/`nuw` sah dan membantu optimasi. Di `takaman`
                    // luber tidak terbukti: bungkus (seperti penafsir),
                    // jangan jadikan poison.
                    let flag = if self.takaman > 0 {
                        String::new()
                    } else {
                        format!(" n{}w", tanda)
                    };
                    let r = self.tmp();
                    self.emit(&format!(
                        "{} = {}{} {} {}, {}",
                        r, nm, flag, t, a.reg, b.reg
                    ));
                    Val { reg: r, ty }
                }
            }
            BinOp::Bagi | BinOp::Sisa => {
                // Pembagi atau terbagi konstan: penjaga yang pasti lolos
                // tidak perlu ditulis.
                let (ka, kb) = (a.reg.parse::<i64>().ok(), b.reg.parse::<i64>().ok());
                if !kb.is_some_and(|k| k != 0) {
                    let nol = self.tmp();
                    self.emit(&format!("{} = icmp ne {} {}, 0", nol, t, b.reg));
                    self.jaga_selalu(&nol, 3, baris);
                }
                let min = batas(&ty).0;
                let pasti = kb.is_some_and(|k| k != -1) || ka.is_some_and(|k| k != min);
                if self.bertanda(&ty) && !pasti {
                    let mn = format!(
                        "{}",
                        if w == 64 {
                            i64::MIN
                        } else if w == 32 {
                            i32::MIN as i64
                        } else {
                            i8::MIN as i64
                        }
                    );
                    let c1 = self.tmp();
                    let c2 = self.tmp();
                    let c3 = self.tmp();
                    self.emit(&format!("{} = icmp eq {} {}, {}", c1, t, a.reg, mn));
                    self.emit(&format!("{} = icmp eq {} {}, -1", c2, t, b.reg));
                    self.emit(&format!("{} = and i1 {}, {}", c3, c1, c2));
                    let aman = self.tmp();
                    self.emit(&format!("{} = xor i1 {}, true", aman, c3));
                    self.jaga_selalu(&aman, 1, baris);
                }
                let ins = if op == BinOp::Bagi {
                    if self.bertanda(&ty) {
                        "sdiv"
                    } else {
                        "udiv"
                    }
                } else if self.bertanda(&ty) {
                    "srem"
                } else {
                    "urem"
                };
                let r = self.tmp();
                self.emit(&format!("{} = {} {} {}, {}", r, ins, t, a.reg, b.reg));
                Val { reg: r, ty }
            }
            BinOp::GeserKiri | BinOp::GeserKanan => {
                let ins = match op {
                    BinOp::GeserKiri => "shl",
                    _ if self.bertanda(&ty) => "ashr",
                    _ => "lshr",
                };
                if self.jaga_aktif() {
                    let c = self.tmp();
                    self.emit(&format!("{} = icmp ult {} {}, {}", c, t, b.reg, w));
                    self.jaga(&c, 4, baris);
                    let r = self.tmp();
                    self.emit(&format!("{} = {} {} {}, {}", r, ins, t, a.reg, b.reg));
                    return Val { reg: r, ty };
                }
                // Tanpa penjaga, geser >= lebar adalah poison di LLVM. Hitung
                // di domain i64 seperti penafsir: jumlah geser di luar 0..64
                // menghasilkan 0, sisanya dipotong ke lebar tipe.
                let perluas = if self.bertanda(&ty) { "sext" } else { "zext" };
                let (a64, b64) = if w == 64 {
                    (a.reg.clone(), b.reg.clone())
                } else {
                    let x = self.tmp();
                    let y = self.tmp();
                    self.emit(&format!("{} = {} {} {} to i64", x, perluas, t, a.reg));
                    self.emit(&format!("{} = {} {} {} to i64", y, perluas, t, b.reg));
                    (x, y)
                };
                let sah = self.tmp();
                let q = self.tmp();
                let r64 = self.tmp();
                let hasil64 = self.tmp();
                self.emit(&format!("{} = icmp ult i64 {}, 64", sah, b64));
                self.emit(&format!("{} = select i1 {}, i64 {}, i64 0", q, sah, b64));
                self.emit(&format!("{} = {} i64 {}, {}", r64, ins, a64, q));
                self.emit(&format!(
                    "{} = select i1 {}, i64 {}, i64 0",
                    hasil64, sah, r64
                ));
                if w == 64 {
                    return Val { reg: hasil64, ty };
                }
                let r = self.tmp();
                self.emit(&format!("{} = trunc i64 {} to {}", r, hasil64, t));
                Val { reg: r, ty }
            }
            _ => Val {
                reg: "0".into(),
                ty,
            },
        }
    }

    pub(super) fn konversi(&mut self, v: Val, ty: &Ty, baris: u32) -> Val {
        let asal = v.ty.clone();
        if asal == *ty {
            return v;
        }
        if asal == Ty::Teks {
            return self.dari_teks(&v, ty, baris);
        }
        if asal == Ty::Pecah || *ty == Ty::Pecah {
            let r = self.tmp();
            if asal == Ty::Pecah {
                let t = self.llty(ty);
                let tanda = if self.bertanda(ty) {
                    "fptosi"
                } else {
                    "fptoui"
                };
                if self.jaga_aktif() {
                    let (lo, atas) = match ty {
                        Ty::Bil => (i64::MIN as f64, 9223372036854775808.0),
                        Ty::Bil32 => (i32::MIN as f64, 2147483648.0),
                        Ty::Bil8 => (-128.0, 128.0),
                        Ty::Nat => (0.0, 18446744073709551616.0),
                        Ty::Nat8 | Ty::Huruf => (0.0, 256.0),
                        Ty::Log => (0.0, 2.0),
                        _ => (i64::MIN as f64, 9223372036854775808.0),
                    };
                    let ord = self.tmp();
                    let bawah = self.tmp();
                    let atasr = self.tmp();
                    let a = self.tmp();
                    let b = self.tmp();
                    self.emit(&format!("{} = fcmp ord double {}, {}", ord, v.reg, v.reg));
                    self.emit(&format!("{} = fcmp oge double {}, {:.1}", bawah, v.reg, lo));
                    self.emit(&format!(
                        "{} = fcmp olt double {}, {:.1}",
                        atasr, v.reg, atas
                    ));
                    self.emit(&format!("{} = and i1 {}, {}", a, ord, bawah));
                    self.emit(&format!("{} = and i1 {}, {}", b, a, atasr));
                    self.jaga(&b, 1, baris);
                    self.emit(&format!("{} = {} double {} to {}", r, tanda, v.reg, t));
                } else if self.takaman > 0 {
                    // `fptosi` di luar jangkauan adalah poison. Seperti
                    // penafsir: jenuh ke i128 (NaN -> 0), lalu potong.
                    let x = self.tmp();
                    self.emit(&format!(
                        "{} = call i128 @llvm.fptosi.sat.i128.f64(double {})",
                        x, v.reg
                    ));
                    self.emit(&format!("{} = trunc i128 {} to {}", r, x, t));
                } else {
                    self.emit(&format!("{} = {} double {} to {}", r, tanda, v.reg, t));
                }
            } else {
                let t = self.llty(&asal);
                let tanda = if self.bertanda(&asal) {
                    "sitofp"
                } else {
                    "uitofp"
                };
                self.emit(&format!("{} = {} {} {} to double", r, tanda, t, v.reg));
            }
            return Val {
                reg: r,
                ty: ty.clone(),
            };
        }
        let wa = self.lebar(&asal);
        let wt = self.lebar(ty);
        let ta = self.llty(&asal);
        let tt = self.llty(ty);
        // Bertanda <-> tak bertanda pada lebar sama, atau pelebaran dari
        // bertanda ke tak bertanda: nilai sah hanya bila bit tandanya nol.
        let beda_tanda = self.bertanda(&asal) != self.bertanda(ty);
        if self.jaga_aktif() && beda_tanda && (wt == wa || (wt > wa && self.bertanda(&asal))) {
            let c = self.tmp();
            self.emit(&format!("{} = icmp sge {} {}, 0", c, ta, v.reg));
            self.jaga(&c, 1, baris);
        }
        let r = self.tmp();
        match wt.cmp(&wa) {
            std::cmp::Ordering::Greater => {
                let op = if self.bertanda(&asal) { "sext" } else { "zext" };
                self.emit(&format!("{} = {} {} {} to {}", r, op, ta, v.reg, tt));
            }
            std::cmp::Ordering::Less => {
                if self.jaga_aktif() {
                    let extended = if wa >= 64 {
                        v.reg.clone()
                    } else {
                        let t = self.tmp();
                        let op = if self.bertanda(&asal) { "sext" } else { "zext" };
                        self.emit(&format!("{} = {} {} {} to i64", t, op, ta, v.reg));
                        t
                    };
                    let (lo, hi) = batas(ty);
                    let c3 = self.tmp();
                    if wa >= 64 && !self.bertanda(&asal) {
                        self.emit(&format!("{} = icmp ule i64 {}, {}", c3, extended, hi));
                    } else {
                        let c1 = self.tmp();
                        let c2 = self.tmp();
                        self.emit(&format!("{} = icmp sge i64 {}, {}", c1, extended, lo));
                        self.emit(&format!("{} = icmp sle i64 {}, {}", c2, extended, hi));
                        self.emit(&format!("{} = and i1 {}, {}", c3, c1, c2));
                    }
                    self.jaga(&c3, 1, baris);
                }
                self.emit(&format!("{} = trunc {} {} to {}", r, ta, v.reg, tt));
            }
            std::cmp::Ordering::Equal => {
                self.emit(&format!("{} = bitcast {} {} to {}", r, ta, v.reg, tt));
            }
        }
        Val {
            reg: r,
            ty: ty.clone(),
        }
    }
}

/// Literal `double` LLVM.
pub(super) fn pecah_llvm(v: f64) -> String {
    let mut s = format!("{:e}", v);
    if !s.contains('.') {
        if let Some(i) = s.find('e') {
            s.insert_str(i, ".0");
        } else {
            s.push_str(".0e0");
        }
    }
    s
}

pub(super) fn batas(t: &Ty) -> (i64, i64) {
    match t {
        Ty::Bil => (i64::MIN, i64::MAX),
        Ty::Bil32 => (i32::MIN as i64, i32::MAX as i64),
        Ty::Bil8 => (i8::MIN as i64, i8::MAX as i64),
        Ty::Nat => (0, i64::MAX),
        Ty::Nat8 => (0, u8::MAX as i64),
        Ty::Huruf => (0, u8::MAX as i64),
        Ty::Log => (0, 1),
        _ => (i64::MIN, i64::MAX),
    }
}
