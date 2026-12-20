//! Tempat dan penjaga: alamat variabel/medan/elemen, penjaga batas dan
//! luber, serta konversi larik/daftar/pinjaman menjadi irisan.

use super::*;

impl<'a> Codegen<'a> {
    pub(super) fn jaga_aktif(&self) -> bool {
        self.opsi.jaga && self.takaman == 0
    }

    pub(super) fn jaga(&mut self, kondisi: &str, kode: i32, baris: u32) {
        if self.jaga_aktif() {
            self.jaga_selalu(kondisi, kode, baris);
        }
    }

    /// Penjaga yang tetap dipasang di `takaman`/`--bebas-jaga`: untuk operasi
    /// yang tanpa penjaga menjadi perilaku tak terdefinisi di LLVM (bagi nol,
    /// `MIN / -1`), sama dengan penafsir.
    pub(super) fn jaga_selalu(&mut self, kondisi: &str, kode: i32, baris: u32) {
        let lo = self.lbl("jaga.ok");
        let lg = self.lbl("jaga.gagal");
        self.emit(&format!("br i1 {}, label %{}, label %{}", kondisi, lo, lg));
        self.ctx.badan.push_str(&format!("{}:\n", lg));
        self.ctx.buntu = false;
        self.emit(&format!(
            "call void @nusa_gagal(i32 {}, i32 {})",
            kode, baris
        ));
        self.emit("unreachable");
        self.ctx.badan.push_str(&format!("{}:\n", lo));
        self.ctx.buntu = false;
    }

    pub(super) fn jaga_batas(&mut self, indeks: &str, panjang: &str, baris: u32) {
        let c = self.tmp();
        self.emit(&format!("{} = icmp ult i64 {}, {}", c, indeks, panjang));
        self.jaga(&c, 2, baris);
    }

    pub(super) fn nilai_tanpa_pindah(&mut self, e: &Expr) -> Val {
        self.ctx.jangan_pindah += 1;
        let v = self.ekspresi(e);
        self.ctx.jangan_pindah -= 1;
        v
    }

    pub(super) fn nilai_ref(&mut self, v: Val) -> Val {
        match v.ty {
            Ty::Ref { dalam, .. } => {
                let r = self.muat(&v.reg, &dalam);
                Val { reg: r, ty: *dalam }
            }
            _ => v,
        }
    }

    pub(super) fn ptr_dan_panjang(&mut self, e: &Expr) -> (String, String) {
        let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
        let t = match t {
            Ty::Ref { dalam, .. } => *dalam,
            lain => lain,
        };
        match &t {
            Ty::Array(d, n) => {
                let v = self.nilai_tanpa_pindah(e);
                let v = self.nilai_ref(v);
                let et = self.llty(d);
                let at = self.llty(&t);
                let p = self.alloca(&at);
                self.simpan(&p, &t, &v.reg);
                let ep = self.tmp();
                self.emit(&format!(
                    "{} = getelementptr inbounds {}, {}* {}, i64 0, i64 0",
                    ep, at, at, p,
                ));
                let _ = et;
                (ep, n.to_string())
            }
            Ty::Irisan(_) => {
                let v = self.nilai_tanpa_pindah(e);
                let v = self.nilai_ref(v);
                let it = self.llty(&t);
                let p = self.tmp();
                let l = self.tmp();
                self.emit(&format!("{} = extractvalue {} {}, 0", p, it, v.reg));
                self.emit(&format!("{} = extractvalue {} {}, 1", l, it, v.reg));
                (p, l)
            }
            Ty::Teks => {
                let v = self.nilai_tanpa_pindah(e);
                let v = self.nilai_ref(v);
                let p = self.tmp();
                let l = self.tmp();
                self.emit(&format!("{} = extractvalue %teks {}, 0", p, v.reg));
                self.emit(&format!("{} = extractvalue %teks {}, 1", l, v.reg));
                (p, l)
            }
            Ty::Daftar(d) => {
                let v = self.nilai_tanpa_pindah(e);
                let v = self.nilai_ref(v);
                let dt = self.llty(&Ty::Daftar(d.clone()));
                let p = self.tmp();
                let l = self.tmp();
                self.emit(&format!("{} = extractvalue {} {}, 0", p, dt, v.reg));
                self.emit(&format!("{} = extractvalue {} {}, 1", l, dt, v.reg));
                (p, l)
            }
            _ => {
                let v = self.nilai_tanpa_pindah(e);
                let et = self.llty(&t);
                let p = self.alloca(&et);
                self.simpan(&p, &t, &v.reg);
                (p, "1".to_string())
            }
        }
    }

    pub(super) fn tempat_ptr(&mut self, e: &Expr) -> String {
        match &e.kind {
            ExprKind::Var(n) => match self.cari(n) {
                Some(l) => l.ptr,
                None => "%rusak".into(),
            },
            ExprKind::Medan { dasar, nama } => {
                let t = self.sema.tipe.get(&dasar.id).cloned().unwrap_or(Ty::Bil);
                let (bp, nama_struk) = match &t {
                    Ty::Ref { dalam, .. } => {
                        let v = self.ekspresi(dasar);
                        let n = match &**dalam {
                            Ty::Nama(n) => n.clone(),
                            _ => String::new(),
                        };
                        (v.reg, n)
                    }
                    Ty::Nama(n) => (self.tempat_ptr(dasar), n.clone()),
                    _ => (self.tempat_ptr(dasar), String::new()),
                };
                let idx = self
                    .sema
                    .struk
                    .get(&nama_struk)
                    .and_then(|s| s.indeks.get(nama).copied())
                    .unwrap_or(0);
                let st = format!("%struk.{}", nama_struk);
                let ty_medan = self
                    .sema
                    .struk
                    .get(&nama_struk)
                    .map(|s| s.medan[idx].1.clone())
                    .unwrap_or(Ty::Bil);
                let mt = self.llty(&ty_medan);
                let p = self.tmp();
                self.emit(&format!(
                    "{} = getelementptr {}, {}* {}, i32 0, i32 {}",
                    p, st, st, bp, idx
                ));
                let _ = mt;
                p
            }
            ExprKind::Indeks { dasar, indeks } => {
                let td = self.sema.tipe.get(&dasar.id).cloned().unwrap_or(Ty::Bil);
                if let Ty::Array(_, n) = &td {
                    // Larik tetap harus ditulis ke lokasi aslinya. `ptr_wadah`
                    // menyalin nilai larik ke alloca sementara, sehingga
                    // penulisan ke salinan itu hilang.
                    let base_ptr = self.tempat_ptr(dasar);
                    let ti = self.ekspresi(indeks);
                    let idx64 = self.ke_i64(&ti);
                    self.jaga_batas(&idx64, &n.to_string(), e.span.baris);
                    let at = self.llty(&td);
                    let p = self.tmp();
                    self.emit(&format!(
                        "{} = getelementptr inbounds {}, {}* {}, i64 0, i64 {}",
                        p, at, at, base_ptr, idx64
                    ));
                    return p;
                }
                let (base_ptr, len, elemen) = self.ptr_wadah(dasar);
                let ti = self.ekspresi(indeks);
                let idx64 = self.ke_i64(&ti);
                self.jaga_batas(&idx64, &len, e.span.baris);
                let et = self.llty(&elemen);
                let p = self.tmp();
                self.emit(&format!(
                    "{} = getelementptr inbounds {}, {}* {}, i64 {}",
                    p, et, et, base_ptr, idx64
                ));
                p
            }
            _ => {
                let v = self.ekspresi(e);
                let t = self.llty(&v.ty);
                let p = self.alloca(&t);
                self.simpan(&p, &v.ty, &v.reg);
                p
            }
        }
    }

    pub(super) fn tipe_tetap(t: &Ty) -> bool {
        matches!(t, Ty::Array(_, _))
            || matches!(t, Ty::Ref { dalam, .. } if matches!(&**dalam, Ty::Array(_, _)))
    }

    pub(super) fn tempat_stabil(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Var(_) => true,
            ExprKind::Medan { dasar, .. } | ExprKind::Alamat { dasar, .. } => {
                self.tempat_stabil(dasar)
            }
            ExprKind::Indeks { dasar, .. } => {
                let t = self.sema.tipe.get(&dasar.id).cloned().unwrap_or(Ty::Bil);
                Self::tipe_tetap(&t) && self.tempat_stabil(dasar)
            }
            _ => false,
        }
    }

    pub(super) fn daftar_dari_alamat(&mut self, alamat: &str, elemen: &Ty) -> (String, String) {
        let t = Ty::Daftar(Box::new(elemen.clone()));
        let at = self.llty(&t);
        let v = self.muat(alamat, &t);
        let p = self.tmp();
        let l = self.tmp();
        self.emit(&format!("{} = extractvalue {} {}, 0", p, at, v));
        self.emit(&format!("{} = extractvalue {} {}, 1", l, at, v));
        (p, l)
    }

    /// Baca daftar sekali sekaligus simpan alamat penyimpanan nilainya, agar
    /// indeks akhir tidak perlu mengevaluasi ulang ekspresi penerima.
    pub(super) fn daftar_awal_dan_alamat(
        &mut self,
        e: &Expr,
    ) -> Option<(String, String, Ty, String)> {
        let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
        let (elemen, alamat) = match &t {
            Ty::Daftar(d) => {
                let alamat = self.alamat_tempat(e)?;
                ((**d).clone(), alamat)
            }
            Ty::Ref { dalam, .. } => match &**dalam {
                Ty::Daftar(d) => {
                    let alamat = self.nilai_tanpa_pindah(e).reg;
                    ((**d).clone(), alamat)
                }
                _ => return None,
            },
            _ => return None,
        };
        let (p, l) = self.daftar_dari_alamat(&alamat, &elemen);
        Some((p, l, elemen, alamat))
    }

    /// Alamat asli hanya untuk tempat yang tidak berpindah saat indeks
    /// dievaluasi; tempat berakar pada indeks daftar (bukan larik tetap)
    /// memakai salinan.
    pub(super) fn alamat_tempat(&mut self, e: &Expr) -> Option<String> {
        if !self.tempat_stabil(e) {
            return None;
        }
        let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
        // Untuk tempat bertipe rujukan, alamat yang dimaksud pemanggil adalah
        // alamat nilai yang dirujuk, bukan slot yang menyimpan rujukannya.
        if matches!(t, Ty::Ref { .. }) {
            return Some(self.nilai_tanpa_pindah(e).reg);
        }
        match &e.kind {
            ExprKind::Var(_) | ExprKind::Medan { .. } | ExprKind::Indeks { .. } => {
                Some(self.tempat_ptr(e))
            }
            ExprKind::Alamat { .. } => Some(self.nilai_tanpa_pindah(e).reg),
            _ => None,
        }
    }

    /// (pointer elemen, panjang, tipe elemen) untuk larik/irisan/daftar/teks.
    pub(super) fn ptr_wadah(&mut self, e: &Expr) -> (String, String, Ty) {
        let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
        let t = match t {
            Ty::Ref { dalam, .. } => *dalam,
            lain => lain,
        };
        match &t {
            Ty::Array(d, n) => {
                let ep = match self.alamat_tempat(e) {
                    Some(p) => p,
                    None => {
                        let v = self.nilai_tanpa_pindah(e);
                        let v = self.nilai_ref(v);
                        let at = self.llty(&t);
                        let p = self.alloca(&at);
                        self.simpan(&p, &t, &v.reg);
                        let ep = self.tmp();
                        self.emit(&format!(
                            "{} = getelementptr inbounds {}, {}* {}, i64 0, i64 0",
                            ep, at, at, p
                        ));
                        ep
                    }
                };
                (ep, n.to_string(), (**d).clone())
            }
            Ty::Irisan(d) | Ty::Daftar(d) => {
                let v = self.nilai_tanpa_pindah(e);
                let v = self.nilai_ref(v);
                let at = self.llty(&v.ty);
                let p = self.tmp();
                let l = self.tmp();
                self.emit(&format!("{} = extractvalue {} {}, 0", p, at, v.reg));
                self.emit(&format!("{} = extractvalue {} {}, 1", l, at, v.reg));
                (p, l, (**d).clone())
            }
            Ty::Teks => {
                let v = self.nilai_tanpa_pindah(e);
                let v = self.nilai_ref(v);
                let p = self.tmp();
                let l = self.tmp();
                self.emit(&format!("{} = extractvalue %teks {}, 0", p, v.reg));
                self.emit(&format!("{} = extractvalue %teks {}, 1", l, v.reg));
                (p, l, Ty::Huruf)
            }
            _ => {
                let v = self.nilai_tanpa_pindah(e);
                let et = self.llty(&t);
                let p = self.alloca(&et);
                self.simpan(&p, &t, &v.reg);
                (p, "1".to_string(), t.clone())
            }
        }
    }

    pub(super) fn ke_i64(&mut self, v: &Val) -> String {
        let r = self.tmp();
        match v.ty {
            Ty::Bil | Ty::Nat => self.emit(&format!("{} = add i64 {}, 0", r, v.reg)),
            Ty::Bil32 => self.emit(&format!("{} = sext i32 {} to i64", r, v.reg)),
            Ty::Bil8 | Ty::Huruf => self.emit(&format!("{} = sext i8 {} to i64", r, v.reg)),
            Ty::Nat8 => self.emit(&format!("{} = zext i8 {} to i64", r, v.reg)),
            Ty::Log => self.emit(&format!("{} = zext i1 {} to i64", r, v.reg)),
            _ => self.emit(&format!("{} = add i64 0, 0", r)),
        }
        r
    }

    pub(super) fn ekspresi_pindah(&mut self, e: &Expr) -> Val {
        self.ctx.jangan_pindah += 0;
        self.ekspresi(e)
    }

    pub(super) fn ubah_tipe(&mut self, v: Val, t: &Ty) -> Val {
        if v.ty == *t {
            return v;
        }
        let mut v = v;
        while let (Ty::Ref { dalam, .. }, Ty::Irisan(_)) = (&v.ty, t) {
            if !matches!(**dalam, Ty::Ref { .. }) {
                break;
            }
            v = self.nilai_ref(v);
        }
        if let (Ty::Ref { dalam, .. }, Ty::Irisan(td)) = (&v.ty, t) {
            let dalam = (**dalam).clone();
            match &dalam {
                Ty::Array(d, n) if **d == **td => {
                    // Irisan langsung menunjuk ke larik pemilik: tanpa salinan.
                    let at = self.llty(&dalam);
                    let et = self.llty(d);
                    let ep = self.tmp();
                    self.emit(&format!(
                        "{} = getelementptr inbounds {}, {}* {}, i64 0, i64 0",
                        ep, at, at, v.reg
                    ));
                    return self.buat_irisan(t, &et, &ep, &n.to_string());
                }
                Ty::Irisan(d) if **d == **td => {
                    return self.nilai_ref(v);
                }
                Ty::Daftar(d) if **d == **td => {
                    let w = self.nilai_ref(v);
                    let wt = self.llty(&w.ty);
                    let et = self.llty(d);
                    let ep = self.tmp();
                    let n = self.tmp();
                    self.emit(&format!("{} = extractvalue {} {}, 0", ep, wt, w.reg));
                    self.emit(&format!("{} = extractvalue {} {}, 1", n, wt, w.reg));
                    return self.buat_irisan(t, &et, &ep, &n);
                }
                _ => {}
            }
        }
        if let (Ty::Array(d, n), Ty::Irisan(td)) = (&v.ty, t) {
            if **d == **td {
                let at = self.llty(&v.ty);
                let et = self.llty(d);
                let p = self.alloca(&at);
                self.simpan(&p, &v.ty, &v.reg);
                let ep = self.tmp();
                self.emit(&format!(
                    "{} = getelementptr inbounds {}, {}* {}, i64 0, i64 0",
                    ep, at, at, p
                ));
                let it = self.llty(t);
                let r1 = self.tmp();
                let r2 = self.tmp();
                self.emit(&format!(
                    "{} = insertvalue {} undef, {}* {}, 0",
                    r1, it, et, ep
                ));
                self.emit(&format!("{} = insertvalue {} {}, i64 {}, 1", r2, it, r1, n));
                return Val {
                    reg: r2,
                    ty: t.clone(),
                };
            }
        }
        v
    }

    pub(super) fn buat_irisan(&mut self, t: &Ty, et: &str, ptr: &str, panjang: &str) -> Val {
        let it = self.llty(t);
        let r1 = self.tmp();
        let r2 = self.tmp();
        self.emit(&format!(
            "{} = insertvalue {} undef, {}* {}, 0",
            r1, it, et, ptr
        ));
        self.emit(&format!(
            "{} = insertvalue {} {}, i64 {}, 1",
            r2, it, r1, panjang
        ));
        Val {
            reg: r2,
            ty: t.clone(),
        }
    }
}
