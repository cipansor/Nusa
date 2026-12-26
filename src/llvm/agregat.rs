//! Agregat besar (larik, struk) lewat alamat.
//!
//! LLVM memecah nilai SSA `[N x T]` menjadi N nilai skalar di pemilih
//! instruksi, sehingga `load`/`store`/argumen larik besar membuat waktu
//! `llc` tumbuh super-linear (larik literal 20.000 elemen dulu 15 detik).
//! Tipe berbobot lebih dari [`BATAS_SKALAR`] skalar karena itu diwakili
//! *alamat* cuplikannya: `Val::reg` bertipe `T*` dan isinya tidak pernah
//! ditulis lagi setelah nilainya jadi. Salinan memakai `llvm.memcpy`,
//! argumen dikirim sebagai pointer, dan hasil fungsi ditulis langsung ke
//! slot pemanggil (`%hasil`).

use super::*;

/// Agregat sampai sekian skalar tetap menjadi nilai SSA (muat di register).
const BATAS_SKALAR: u64 = 8;

impl<'a> Codegen<'a> {
    /// Banyak skalar di dalam `ty` (jenuh, minimal 1).
    fn bobot(&self, ty: &Ty) -> u64 {
        match ty {
            Ty::Irisan(_) | Ty::Fungsi(_) => 2,
            Ty::Teks | Ty::Daftar(_) => 3,
            Ty::Array(d, n) => self.bobot(d).saturating_mul(*n as u64).max(1),
            Ty::Nama(n) => {
                if self.enum_bermuatan(n) {
                    return self.sema.kata_muatan(n).saturating_add(1);
                }
                let Some(s) = self.sema.struk.get(n) else {
                    return 1;
                };
                if let Some(&b) = self.bobot_memo.borrow().get(n) {
                    return b;
                }
                let b = s
                    .medan
                    .iter()
                    .fold(0u64, |a, (_, t)| a.saturating_add(self.bobot(t)))
                    .max(1);
                self.bobot_memo.borrow_mut().insert(n.clone(), b);
                b
            }
            _ => 1,
        }
    }

    /// Tipe berukuran nol: nilainya tidak pernah dibaca atau ditulis, sebab
    /// alamatnya boleh tepat di ujung bloknya.
    pub(super) fn hampa(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Array(d, n) => *n == 0 || self.hampa(d),
            Ty::Nama(n) => {
                if let Some(&h) = self.hampa_memo.borrow().get(n) {
                    return h;
                }
                let s = self.sema.struk.get(n);
                let h = s.is_some_and(|s| s.medan.iter().all(|(_, t)| self.hampa(t)));
                self.hampa_memo.borrow_mut().insert(n.clone(), h);
                h
            }
            _ => false,
        }
    }

    /// Nilai bertipe `ty` diwakili alamat, bukan nilai SSA.
    pub(super) fn besar(&self, ty: &Ty) -> bool {
        matches!(ty, Ty::Array(..) | Ty::Nama(_)) && self.bobot(ty) > BATAS_SKALAR
    }

    /// Tipe LLVM untuk *nilai* bertipe `ty` (parameter, argumen).
    pub(super) fn llty_nilai(&mut self, ty: &Ty) -> String {
        let t = self.llty(ty);
        if self.besar(ty) {
            format!("{}*", t)
        } else {
            t
        }
    }

    /// Slot sementara untuk cuplikan agregat besar. Dikembalikan ke kolam
    /// di akhir pernyataan (`lepas_sementara`), sehingga bingkai tumpukan
    /// tidak tumbuh menurut banyaknya pernyataan.
    pub(super) fn sementara(&mut self, ty: &Ty) -> String {
        let t = self.llty(ty);
        let a = match self.ctx.slot_bebas.get_mut(&t).and_then(Vec::pop) {
            Some(a) => a,
            None => self.alloca(&t),
        };
        self.ctx.slot_pakai.push((t, a.clone()));
        a
    }

    pub(super) fn lepas_sementara(&mut self, mulai: usize) {
        for (t, a) in self.ctx.slot_pakai.split_off(mulai) {
            self.ctx.slot_bebas.entry(t).or_default().push(a);
        }
    }

    /// Kembalikan satu slot sementara yang isinya sudah dibaca.
    pub(super) fn kembalikan_sementara(&mut self, a: &str) {
        if let Some(i) = self.ctx.slot_pakai.iter().rposition(|(_, x)| x == a) {
            let (t, a) = self.ctx.slot_pakai.remove(i);
            self.ctx.slot_bebas.entry(t).or_default().push(a);
        }
    }

    /// Slot lokal berisi nilai `v`. Cuplikan sementara diambil alih tanpa
    /// disalin. Pemilik heap atau teks selalu mendapat slot sendiri: epilog
    /// bersama melepaskannya di setiap jalur, jadi slotnya tidak boleh memuat
    /// sisa nilai lain.
    pub(super) fn slot_lokal(&mut self, v: &Val) -> Lokal {
        let pemilik = self.perlu_rawat(&v.ty);
        if self.besar(&v.ty) && !pemilik {
            let i = self.ctx.slot_pakai.iter().rposition(|(_, a)| *a == v.reg);
            let ptr = match i {
                Some(i) => self.ctx.slot_pakai.remove(i).1,
                None => {
                    let p = self.sementara(&v.ty);
                    self.ctx.slot_pakai.pop();
                    self.salin_memori(&p, &v.ty, &v.reg);
                    p
                }
            };
            return Lokal {
                ptr,
                ty: v.ty.clone(),
                pemilik,
                daur: true,
            };
        }
        self.miliki(v);
        let llt = self.llty(&v.ty);
        let ptr = self.alloca(&llt);
        self.simpan(&ptr, &v.ty, &v.reg);
        Lokal {
            ptr,
            ty: v.ty.clone(),
            pemilik,
            daur: false,
        }
    }

    /// Ukuran `t` dalam byte sebagai ekspresi konstan.
    pub(super) fn ukuran_konst(&mut self, t: &Ty) -> String {
        let lt = self.llty(t);
        format!(
            "ptrtoint ({}* getelementptr ({}, {}* null, i32 1) to i64)",
            lt, lt, lt
        )
    }

    pub(super) fn salin_memori(&mut self, ke: &str, ty: &Ty, dari: &str) {
        let t = self.llty(ty);
        let n = self.ukuran_konst(ty);
        let (a, b) = (self.tmp(), self.tmp());
        self.emit(&format!("{} = bitcast {}* {} to i8*", a, t, ke));
        self.emit(&format!("{} = bitcast {}* {} to i8*", b, t, dari));
        self.emit(&format!(
            "call void @llvm.memcpy.p0i8.p0i8.i64(i8* {}, i8* {}, i64 {}, i1 false)",
            a, b, n
        ));
    }

    pub(super) fn nolkan_memori(&mut self, ptr: &str, ty: &Ty) {
        let t = self.llty(ty);
        let n = self.ukuran_konst(ty);
        let a = self.tmp();
        self.emit(&format!("{} = bitcast {}* {} to i8*", a, t, ptr));
        self.emit(&format!(
            "call void @llvm.memset.p0i8.i64(i8* {}, i8 0, i64 {}, i1 false)",
            a, n
        ));
    }

    /// Nilai di `ptr` tanpa cuplikan: agregat besar dipakai langsung dari
    /// alamatnya. Hanya bila memorinya tidak berubah selama nilai dipakai.
    pub(super) fn lihat(&mut self, ptr: &str, ty: &Ty) -> String {
        if self.besar(ty) {
            ptr.to_string()
        } else {
            self.muat(ptr, ty)
        }
    }

    /// Medan/elemen ke-`i` (bertipe `ti`) dari nilai agregat `v: ty`.
    pub(super) fn komponen(&mut self, v: &str, ty: &Ty, i: usize, ti: &Ty) -> String {
        let t = self.llty(ty);
        let p = self.tmp();
        if self.besar(ty) {
            self.emit(&format!(
                "{} = getelementptr inbounds {}, {}* {}, i32 0, i32 {}",
                p, t, t, v, i
            ));
            self.lihat(&p, ti)
        } else {
            self.emit(&format!("{} = extractvalue {} {}, {}", p, t, v, i));
            p
        }
    }

    fn berakar_var(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Var(_) => true,
            ExprKind::Medan { dasar, .. }
            | ExprKind::Indeks { dasar, .. }
            | ExprKind::Alamat { dasar, .. } => Self::berakar_var(dasar),
            _ => false,
        }
    }

    /// Alamat asli tempat `e` untuk dibaca segera, sebelum ada panggilan
    /// lain. Berbeda dari `alamat_tempat`, elemen `Daftar` ikut diterima:
    /// penyimpanannya hanya berpindah oleh panggilan.
    pub(super) fn alamat_baca(&mut self, e: &Expr) -> Option<String> {
        if let Some(p) = self.alamat_tempat(e) {
            return Some(p);
        }
        if !(Self::berakar_var(e) && e.tanpa_panggilan()) {
            return None;
        }
        let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
        Some(if matches!(t, Ty::Ref { .. }) {
            self.nilai_tanpa_pindah(e).reg
        } else {
            self.tempat_ptr(e)
        })
    }

    /// `ekspresi` untuk nilai yang langsung disalin ke tujuannya: tempat
    /// bertipe agregat besar dibaca di tempat, tanpa cuplikan antara.
    pub(super) fn ekspresi_lihat(&mut self, e: &Expr) -> Val {
        let tempat = matches!(
            e.kind,
            ExprKind::Var(_) | ExprKind::Medan { .. } | ExprKind::Indeks { .. }
        );
        if tempat {
            let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
            let berubah = self.ctx.bahaya && self.berteks(&t);
            if self.besar(&t) && !self.perlu_bebas(&t) && !berubah {
                if let Some(p) = self.alamat_baca(e) {
                    return Val { reg: p, ty: t };
                }
            }
        }
        self.ekspresi(e)
    }

    /// Literal yang seluruh bitnya nol di memori.
    fn literal_nol(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Bil(v) => *v == 0,
            ExprKind::Huruf(v) => *v == 0,
            ExprKind::Log(b) => !b,
            ExprKind::Pecah(v) => v.to_bits() == 0,
            ExprKind::Ulang { nilai, .. } => Self::literal_nol(nilai),
            ExprKind::ArrayLit(isi) => isi.iter().all(Self::literal_nol),
            ExprKind::StrukLit { medan, .. } => medan.iter().all(|(_, m)| Self::literal_nol(m)),
            _ => false,
        }
    }

    /// `[nilai; n]`: IR-nya berukuran tetap berapa pun `n`.
    pub(super) fn larik_ulang(&mut self, nilai: &Expr, n: usize, ty: Ty) -> Val {
        let Ty::Array(d, _) = &ty else {
            return self.ekspresi(nilai);
        };
        let d = (**d).clone();
        let at = self.llty(&ty);
        let besar = self.besar(&ty);
        let p = if besar {
            self.sementara(&ty)
        } else {
            self.alloca(&at)
        };
        if besar && Self::literal_nol(nilai) {
            self.nolkan_memori(&p, &ty);
            return Val { reg: p, ty };
        }
        // Nilai elemen besar tetap di slotnya selama penyalinan: slot itu
        // baru dikembalikan ke kolam di akhir pernyataan.
        let v = self.ekspresi_lihat(nilai);
        let v = self.ubah_tipe(v, &d);
        let tulis = |g: &mut Self, i: &str| {
            let ep = g.tmp();
            g.emit(&format!(
                "{} = getelementptr inbounds {}, {}* {}, i64 0, i64 {}",
                ep, at, at, p, i
            ));
            g.simpan(&ep, &d, &v.reg);
        };
        if !besar {
            for i in 0..n {
                tulis(self, &i.to_string());
            }
            let reg = self.muat(&p, &ty);
            return Val { reg, ty };
        }
        let hitung = self.alloca("i64");
        let (isi, tamat) = (self.lbl("ulang.isi"), self.lbl("ulang.tamat"));
        self.emit(&format!("store i64 0, i64* {}", hitung));
        self.emit(&format!("br label %{}", isi));
        self.label_mulai(&isi);
        let i = self.muat(&hitung, &Ty::Bil);
        tulis(self, &i);
        let (lanjut, habis) = (self.tmp(), self.tmp());
        self.emit(&format!("{} = add nuw nsw i64 {}, 1", lanjut, i));
        self.emit(&format!("store i64 {}, i64* {}", lanjut, hitung));
        self.emit(&format!("{} = icmp eq i64 {}, {}", habis, lanjut, n));
        self.emit(&format!(
            "br i1 {}, label %{}, label %{}",
            habis, tamat, isi
        ));
        self.label_mulai(&tamat);
        Val { reg: p, ty }
    }

    /// Teks konstanta LLVM untuk literal `e`, bila seluruhnya konstan.
    fn konstanta(&mut self, e: &Expr, ty: &Ty) -> Option<String> {
        let bulat = |t: &Ty| {
            matches!(
                t,
                Ty::Bil | Ty::Nat | Ty::Bil32 | Ty::Bil8 | Ty::Nat8 | Ty::Huruf
            )
        };
        match &e.kind {
            ExprKind::Bil(v) if bulat(ty) => Some(v.to_string()),
            ExprKind::Uner(UnOp::Neg, a) => match &a.kind {
                ExprKind::Bil(v) if self.bertanda(ty) && *v <= ekspresi::batas(ty).1 => {
                    v.checked_neg().map(|v| v.to_string())
                }
                _ => None,
            },
            ExprKind::Huruf(v) if *ty == Ty::Huruf => Some(v.to_string()),
            ExprKind::Log(b) => Some(b.to_string()),
            ExprKind::Pecah(v) if *ty == Ty::Pecah => Some(ekspresi::pecah_llvm(*v)),
            ExprKind::Teks(s) => {
                let n = self.teks_konst(s);
                Some(format!("{{ i8* {}, i64 {}, i8* null }}", n, s.len()))
            }
            ExprKind::ArrayLit(isi) => {
                let Ty::Array(d, n) = ty else { return None };
                if isi.len() != *n {
                    return None;
                }
                let t = self.llty(d);
                let mut s = String::from("[");
                for (i, x) in isi.iter().enumerate() {
                    let k = self.konstanta(x, d)?;
                    s.push_str(if i > 0 { ", " } else { "" });
                    s.push_str(&t);
                    s.push(' ');
                    s.push_str(&k);
                }
                s.push(']');
                Some(s)
            }
            ExprKind::StrukLit { medan, .. } => {
                let Ty::Nama(nama) = ty else { return None };
                let info = self.sema.struk.get(nama).cloned()?;
                let nilai: HashMap<&str, &Expr> =
                    medan.iter().map(|(n, v)| (n.as_str(), v)).collect();
                let mut s = String::from("{ ");
                for (i, (mn, mt)) in info.medan.iter().enumerate() {
                    let k = self.konstanta(nilai.get(mn.as_str()).copied()?, mt)?;
                    s.push_str(if i > 0 { ", " } else { "" });
                    s.push_str(&self.llty(mt));
                    s.push(' ');
                    s.push_str(&k);
                }
                s.push_str(" }");
                Some(s)
            }
            _ => None,
        }
    }

    /// Literal agregat besar yang seluruhnya konstan menjadi satu global
    /// hanya-baca, bukan N instruksi `store`.
    pub(super) fn literal_global(&mut self, e: &Expr, ty: &Ty) -> Option<Val> {
        if !self.besar(ty) || !Self::literal_konstan(e) {
            return None;
        }
        let isi = self.konstanta(e, ty)?;
        let t = self.llty(ty);
        let nama = format!("@.lit{}", self.konst.len());
        self.konst.push(format!(
            "{} = private unnamed_addr constant {} {}\n",
            nama, t, isi
        ));
        Some(Val {
            reg: nama,
            ty: ty.clone(),
        })
    }

    /// Saringan murah sebelum `konstanta` membangun teks: tanpa ini literal
    /// bersarang yang gagal di elemen terakhir dibangun ulang tiap tingkat.
    fn literal_konstan(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Bil(_)
            | ExprKind::Huruf(_)
            | ExprKind::Pecah(_)
            | ExprKind::Teks(_)
            | ExprKind::Log(_) => true,
            ExprKind::Uner(UnOp::Neg, a) => matches!(a.kind, ExprKind::Bil(_)),
            ExprKind::ArrayLit(isi) => isi.iter().all(Self::literal_konstan),
            ExprKind::StrukLit { medan, .. } => medan.iter().all(|(_, m)| Self::literal_konstan(m)),
            _ => false,
        }
    }
}
