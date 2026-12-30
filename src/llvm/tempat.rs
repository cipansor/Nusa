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
        if kondisi == "true" {
            return;
        }
        let lo = self.lbl("jaga.ok");
        // Satu blok gagal per (kode, baris) dan fungsi, ditulis di akhir
        // oleh `tulis_blok_gagal`: banyak blok mati membuat `llc` lambat.
        let lg = format!("jaga.gagal.{}.{}", kode, baris);
        self.ctx.gagal.insert((kode, baris));
        self.emit(&format!("br i1 {}, label %{}, label %{}", kondisi, lo, lg));
        self.ctx.badan.push_str(&format!("{}:\n", lo));
        self.ctx.buntu = false;
    }

    pub(super) fn tulis_blok_gagal(&mut self) {
        for (kode, baris) in std::mem::take(&mut self.ctx.gagal) {
            self.ctx.badan.push_str(&format!(
                "jaga.gagal.{}.{}:\n  call void @nusa_gagal(i32 {}, i32 {})\n  unreachable\n",
                kode, baris, kode, baris
            ));
        }
    }

    pub(super) fn jaga_batas(&mut self, indeks: &str, panjang: &str, baris: u32) {
        // Indeks konstan pada larik tetap: sudah pasti di dalam batas.
        if let (Ok(i), Ok(n)) = (indeks.parse::<u64>(), panjang.parse::<u64>()) {
            if i < n {
                return;
            }
        }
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
                let reg = self.muat(&v.reg, &dalam);
                let v = Val { reg, ty: *dalam };
                self.lindungi(&v);
                v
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
                // Wadah terkunci selama loop, jadi dibaca di tempat.
                let at = self.llty(&t);
                let p = self.larik_di_memori(e, &t, true);
                let ep = self.tmp();
                self.emit(&format!(
                    "{} = getelementptr inbounds {}, {}* {}, i64 0, i64 0",
                    ep, at, at, p,
                ));
                let _ = d;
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
                let [p, l, _] = self.urai_teks(&v.reg);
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

    /// `p` alamat tempat `e`. Bila `e` pinjaman yang dipakai isinya, hasilnya
    /// alamat isi itu.
    fn tembus(&mut self, e: &Expr, p: String) -> String {
        if !self.sema.baca_lewat.contains(&e.id) {
            return p;
        }
        let dalam = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
        self.muat(
            &p,
            &Ty::Ref {
                ubah: false,
                dalam: Box::new(dalam),
            },
        )
    }

    pub(super) fn tempat_ptr(&mut self, e: &Expr) -> String {
        let p = self.tempat_mentah(e);
        self.tembus(e, p)
    }

    /// Alamat tempat `e` sendiri, walau isinya sebuah pinjaman.
    fn tempat_mentah(&mut self, e: &Expr) -> String {
        match &e.kind {
            ExprKind::Var(n) if !self.sema.fungsi_nilai.contains_key(&e.id) => match self.cari(n) {
                Some(l) => l.ptr,
                None => "%rusak".into(),
            },
            ExprKind::Medan { dasar, nama } => {
                let t = self.sema.tipe.get(&dasar.id).cloned().unwrap_or(Ty::Bil);
                let (bp, nama_struk) = match &t {
                    Ty::Ref { dalam, .. } => {
                        let v = self.ekspresi(dasar);
                        self.tempat_siap.insert(dasar.id, v.reg.clone());
                        let n = match &**dalam {
                            Ty::Nama(n) => n.clone(),
                            _ => String::new(),
                        };
                        (v.reg, n)
                    }
                    Ty::Nama(n) => (self.tempat_ptr(dasar), n.clone()),
                    _ => (self.tempat_ptr(dasar), String::new()),
                };
                self.alamat_medan(&bp, &nama_struk, nama)
            }
            ExprKind::Indeks { dasar, indeks } => {
                if let Some(isi) = self.isi_peta_di(dasar) {
                    return self
                        .nilai_di_kunci(dasar, indeks, &isi, self.letak(e.span))
                        .0;
                }
                let td = self.sema.tipe.get(&dasar.id).cloned().unwrap_or(Ty::Bil);
                if let Ty::Array(_, n) = &td {
                    // Larik tetap harus ditulis ke lokasi aslinya. `ptr_wadah`
                    // menyalin nilai larik ke alloca sementara, sehingga
                    // penulisan ke salinan itu hilang.
                    let mut base_ptr = self.tempat_ptr(dasar);
                    let ti = self.ekspresi(indeks);
                    let idx64 = self.ke_i64(&ti);
                    self.tempat_siap.insert(e.id, idx64.clone());
                    if !indeks.tanpa_panggilan() && self.dapat_pindah(dasar) {
                        base_ptr = self.alamat_ulang(dasar);
                    }
                    self.jaga_batas(&idx64, &n.to_string(), self.letak(e.span));
                    let at = self.llty(&td);
                    let p = self.tmp();
                    self.emit(&format!(
                        "{} = getelementptr inbounds {}, {}* {}, i64 0, i64 {}",
                        p, at, at, base_ptr, idx64
                    ));
                    return p;
                }
                let (mut base_ptr, mut len, elemen) = self.ptr_wadah(dasar, Some(indeks));
                let ti = self.ekspresi(indeks);
                let idx64 = self.ke_i64(&ti);
                self.tempat_siap.insert(e.id, idx64.clone());
                // Indeks boleh menumbuhkan atau memendekkan daftar yang sama
                // (`d[tambah_lalu(&ubah d)] = x`): baca ulang penyimpanannya.
                if !indeks.tanpa_panggilan() && self.dapat_pindah(e) {
                    (base_ptr, len) = self.daftar_ulang(dasar, &elemen);
                }
                self.jaga_batas(&idx64, &len, self.letak(e.span));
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
                // Agregat besar sudah berupa alamat cuplikan milik sendiri.
                let p = if self.besar(&v.ty) {
                    v.reg.clone()
                } else {
                    self.nilai_di_slot(&v)
                };
                // Nilai pindah yang belum bertuan (`buat().medan`): sisanya
                // dilepas dari slot ini setelah medannya dipakai.
                if self.ctx.jangan_pindah == 0 && self.perlu_bebas(&v.ty) {
                    self.titip_slot(&p, &v.ty);
                }
                p
            }
        }
    }

    fn alamat_medan(&mut self, bp: &str, struk: &str, nama: &str) -> String {
        let idx = self
            .sema
            .struk
            .get(struk)
            .and_then(|s| s.indeks.get(nama).copied())
            .unwrap_or(0);
        let p = self.tmp();
        self.emit(&format!(
            "{} = getelementptr %struk.{}, %struk.{}* {}, i32 0, i32 {}",
            p,
            nama_aman(struk),
            nama_aman(struk),
            bp,
            idx
        ));
        p
    }

    fn daftar_di(t: &Ty) -> bool {
        match t {
            Ty::Daftar(_) => true,
            Ty::Ref { dalam, .. } => Self::daftar_di(dalam),
            _ => false,
        }
    }

    /// Jalur tempat `e` melewati elemen `Daftar`, jadi alamatnya dapat
    /// berpindah saat daftar tumbuh. Jalur yang juga melewati `Peta` sudah
    /// dikunci analisis selama indeksnya dihitung.
    fn dapat_pindah(&self, e: &Expr) -> bool {
        let mut daftar = false;
        let mut kini = e;
        loop {
            kini = match &kini.kind {
                ExprKind::Indeks { dasar, .. } => {
                    if self.isi_peta_di(dasar).is_some() {
                        return false;
                    }
                    daftar |= self.sema.tipe.get(&dasar.id).is_some_and(Self::daftar_di);
                    dasar
                }
                ExprKind::Medan { dasar, .. } | ExprKind::Alamat { dasar, .. } => dasar,
                _ => return daftar,
            }
        }
    }

    /// Penyimpanan dan panjang daftar `e` saat ini, tanpa mengevaluasi ulang
    /// ekspresinya.
    fn daftar_ulang(&mut self, e: &Expr, elemen: &Ty) -> (String, String) {
        let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
        let alamat = match t {
            Ty::Ref { dalam, .. } => {
                let mut p = self.rujukan_ulang(e);
                let mut dalam = *dalam;
                while let Ty::Ref { dalam: d, .. } = &dalam {
                    p = self.muat(&p, &dalam);
                    dalam = (**d).clone();
                }
                p
            }
            _ => self.alamat_ulang(e),
        };
        self.daftar_dari_alamat(&alamat, elemen)
    }

    /// Nilai rujukan `e` yang sudah pernah dievaluasi di jalur ini.
    fn rujukan_ulang(&mut self, e: &Expr) -> String {
        match self.tempat_siap.get(&e.id) {
            Some(r) if !e.tanpa_panggilan() => r.clone(),
            _ => self.nilai_tanpa_pindah(e).reg,
        }
    }

    /// Hitung ulang alamat tempat `e` dari indeks yang sudah dievaluasi
    /// (`tempat_siap`): tanpa efek samping, dengan pemeriksaan batas baru
    /// karena daftar di jalurnya bisa memendek.
    fn alamat_ulang(&mut self, e: &Expr) -> String {
        match &e.kind {
            ExprKind::Medan { dasar, nama } => {
                let t = self.sema.tipe.get(&dasar.id).cloned().unwrap_or(Ty::Bil);
                let (bp, struk) = match t {
                    Ty::Ref { dalam, .. } => {
                        let p = self.rujukan_ulang(dasar);
                        (p, *dalam)
                    }
                    t => (self.alamat_ulang(dasar), t),
                };
                let Ty::Nama(n) = struk else { return bp };
                self.alamat_medan(&bp, &n, nama)
            }
            ExprKind::Indeks { dasar, .. } => {
                let Some(idx) = self.tempat_siap.get(&e.id).cloned() else {
                    return self.tempat_ptr(e);
                };
                let td = self.sema.tipe.get(&dasar.id).cloned().unwrap_or(Ty::Bil);
                let (bp, len, elemen) = match &td {
                    Ty::Array(d, n) => (self.alamat_ulang(dasar), n.to_string(), (**d).clone()),
                    t if Self::daftar_di(t) => {
                        let mut t = t.clone();
                        while let Ty::Ref { dalam, .. } = t {
                            t = *dalam;
                        }
                        let Ty::Daftar(d) = t else {
                            return self.tempat_ptr(e);
                        };
                        let (p, l) = self.daftar_ulang(dasar, &d);
                        (p, l, *d)
                    }
                    // Irisan dan rujukan larik: wadahnya terpinjam, jadi
                    // tidak dapat berpindah.
                    _ => self.ptr_wadah(dasar, None),
                };
                self.jaga_batas(&idx, &len, self.letak(e.span));
                let et = self.llty(&elemen);
                let p = self.tmp();
                self.emit(&format!(
                    "{} = getelementptr inbounds {}, {}* {}, i64 {}",
                    p, et, et, bp, idx
                ));
                self.tembus(e, p)
            }
            _ => self.tempat_ptr(e),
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

    /// Alamat penyimpanan daftar `e` beserta tipe elemennya. Isinya dibaca
    /// setelah indeks dievaluasi, karena indeks boleh mengubah daftar.
    pub(super) fn alamat_daftar(&mut self, e: &Expr) -> Option<(String, Ty)> {
        let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
        match &t {
            Ty::Daftar(d) => {
                let alamat = self.alamat_tempat(e)?;
                Some((alamat, (**d).clone()))
            }
            Ty::Ref { dalam, .. } => match &**dalam {
                Ty::Daftar(d) => {
                    let alamat = self.nilai_tanpa_pindah(e).reg;
                    Some((alamat, (**d).clone()))
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// Alamat elemen `dasar[indeks]` untuk dibaca, dengan penjaga batas.
    pub(super) fn elemen_ptr(&mut self, dasar: &Expr, indeks: &Expr, baris: u32) -> (String, Ty) {
        if let Some(isi) = self.isi_peta_di(dasar) {
            return self.nilai_di_kunci(dasar, indeks, &isi, baris);
        }
        let (base, len, elemen, idx) = match self.alamat_daftar(dasar) {
            Some((alamat, elemen)) => {
                let ti = self.ekspresi(indeks);
                let idx = self.ke_i64(&ti);
                let (base, len) = self.daftar_dari_alamat(&alamat, &elemen);
                (base, len, elemen, idx)
            }
            None => {
                let (base, len, elemen) = self.ptr_wadah(dasar, Some(indeks));
                let ti = self.ekspresi(indeks);
                let idx = self.ke_i64(&ti);
                (base, len, elemen, idx)
            }
        };
        self.jaga_batas(&idx, &len, baris);
        let et = self.llty(&elemen);
        let p = self.tmp();
        self.emit(&format!(
            "{} = getelementptr inbounds {}, {}* {}, i64 {}",
            p, et, et, base, idx
        ));
        (p, elemen)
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
    /// `indeks` dievaluasi pemanggil setelah ini; bila memuat panggilan,
    /// larik di dalam elemen `Daftar` dicuplik dulu.
    pub(super) fn ptr_wadah(&mut self, e: &Expr, indeks: Option<&Expr>) -> (String, String, Ty) {
        let t = self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil);
        let t = match t {
            Ty::Ref { dalam, .. } => *dalam,
            lain => lain,
        };
        match &t {
            Ty::Array(d, n) => {
                let di_tempat = indeks.iter().all(|i| i.tanpa_panggilan());
                let p = self.larik_di_memori(e, &t, di_tempat);
                let at = self.llty(&t);
                let ep = self.tmp();
                self.emit(&format!(
                    "{} = getelementptr inbounds {}, {}* {}, i64 0, i64 0",
                    ep, at, at, p
                ));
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
                let [p, l, _] = self.urai_teks(&v.reg);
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
        if matches!(v.ty, Ty::Bil | Ty::Nat) {
            return v.reg.clone();
        }
        let r = self.tmp();
        match v.ty {
            Ty::Bil32 => self.emit(&format!("{} = sext i32 {} to i64", r, v.reg)),
            Ty::Bil8 | Ty::Huruf => self.emit(&format!("{} = sext i8 {} to i64", r, v.reg)),
            Ty::Nat8 => self.emit(&format!("{} = zext i8 {} to i64", r, v.reg)),
            Ty::Log => self.emit(&format!("{} = zext i1 {} to i64", r, v.reg)),
            _ => self.emit(&format!("{} = add i64 0, 0", r)),
        }
        r
    }

    /// Alamat larik hasil `e` (bertipe `t`, rujukan sudah ditembus).
    /// `di_tempat`: elemen `Daftar` boleh dibaca tanpa cuplikan.
    fn larik_di_memori(&mut self, e: &Expr, t: &Ty, di_tempat: bool) -> String {
        let alamat = if di_tempat {
            self.alamat_baca(e)
        } else {
            self.alamat_tempat(e)
        };
        if let Some(p) = alamat {
            return p;
        }
        let v = self.nilai_tanpa_pindah(e);
        let v = self.nilai_ref(v);
        if self.besar(t) {
            return v.reg;
        }
        let at = self.llty(t);
        let p = self.alloca(&at);
        self.simpan(&p, t, &v.reg);
        p
    }

    /// Tipe parameter yang memberi fungsi jalan untuk mengubah memori
    /// pemanggil.
    pub(super) fn dapat_mengubah(&self, t: &Ty) -> bool {
        match t {
            Ty::Ref { ubah: true, .. } => true,
            Ty::Ref { dalam, .. } => self.dapat_mengubah(dalam),
            Ty::Fungsi(t) => t.pegang == Pegang::Ubah,
            // Konservatif: struk dapat memuat rujukan.
            Ty::Nama(n) => self
                .sema
                .struk
                .get(n)
                .is_some_and(|s| s.medan.iter().any(|(_, t)| matches!(t, Ty::Ref { .. }))),
            _ => false,
        }
    }

    /// Irisan ke larik di alamat `v.reg`, tanpa salinan.
    pub(super) fn irisan_dari_larik(&mut self, v: &Val, t: &Ty, n: usize) -> Val {
        let at = self.llty(&v.ty);
        let et = match &v.ty {
            Ty::Array(d, _) => self.llty(d),
            _ => "i64".into(),
        };
        let ep = self.tmp();
        self.emit(&format!(
            "{} = getelementptr inbounds {}, {}* {}, i64 0, i64 0",
            ep, at, at, v.reg
        ));
        self.buat_irisan(t, &et, &ep, &n.to_string())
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
                let n = *n;
                // Irisannya dapat hidup lebih lama dari pernyataan ini, jadi
                // teks di elemennya ditahan selama lingkupnya.
                let p = if self.perlu_rawat(&v.ty) {
                    self.tahan_selingkup(&v)
                } else {
                    self.nilai_di_slot(&v)
                };
                return self.irisan_dari_larik(&Val { reg: p, ty: v.ty }, t, n);
            }
        }
        v
    }

    /// Alamat slot baru berisi `v`.
    pub(super) fn nilai_di_slot(&mut self, v: &Val) -> String {
        let at = self.llty(&v.ty);
        let p = self.alloca(&at);
        self.simpan(&p, &v.ty, &v.reg);
        p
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
