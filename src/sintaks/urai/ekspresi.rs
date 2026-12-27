//! Ekspresi: pengurai presedensi bertingkat dari `atau` sampai postfix
//! dan ekspresi utama (literal, variabel, panggilan, struk, varian).

use super::*;

impl Pengurai<'_> {
    pub(super) fn eks_bil(&mut self, v: i64, sp: Span) -> Expr {
        Expr {
            id: self.id_baru(),
            span: sp,
            kind: ExprKind::Bil(v),
        }
    }

    pub(super) fn kondisi(&mut self) -> Expr {
        self.larang_struk_lit += 1;
        let e = self.ekspresi();
        self.larang_struk_lit -= 1;
        e
    }

    // ---------- ekspresi ----------

    pub(super) fn ekspresi(&mut self) -> Expr {
        let sp = self.intip_span();
        if self.kedalaman >= KEDALAMAN_MAKS {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                sp,
                format!("ekspresi terlalu dalam (batas {} tingkat)", KEDALAMAN_MAKS),
                "E0115",
            ));
            self.lompat_ke_batas();
            return self.eks_bil(0, sp);
        }
        self.kedalaman += 1;
        let e = self.atau();
        self.kedalaman -= 1;
        e
    }

    pub(super) fn atau(&mut self) -> Expr {
        let mut kiri = self.dan();
        loop {
            if matches!(self.intip(), Tok::Atau | Tok::PipaGanda) {
                let sp = self.maju().1;
                let kanan = self.dan();
                let span = kiri.span.gabung(&kanan.span).gabung(&sp);
                kiri = Expr {
                    id: self.id_baru(),
                    span,
                    kind: ExprKind::Biner(BinOp::Atau, Box::new(kiri), Box::new(kanan)),
                };
                if self.terlalu_tinggi(&kiri) {
                    return kiri;
                }
            } else {
                return kiri;
            }
        }
    }

    pub(super) fn dan(&mut self) -> Expr {
        let mut kiri = self.banding();
        loop {
            if self.intip() == &Tok::Dan {
                let sp = self.maju().1;
                let kanan = self.banding();
                let span = kiri.span.gabung(&kanan.span).gabung(&sp);
                kiri = Expr {
                    id: self.id_baru(),
                    span,
                    kind: ExprKind::Biner(BinOp::Dan, Box::new(kiri), Box::new(kanan)),
                };
                if self.terlalu_tinggi(&kiri) {
                    return kiri;
                }
            } else {
                return kiri;
            }
        }
    }

    pub(super) fn banding(&mut self) -> Expr {
        let mut kiri = self.geser();
        loop {
            if self.larang_compound > 0 && self.geser_tugas() {
                return kiri;
            }
            let op = match self.intip() {
                Tok::SamaSama => BinOp::Sama,
                Tok::TidakSama => BinOp::TidakSama,
                Tok::Kecil => BinOp::Kecil,
                Tok::KecilSama => BinOp::KecilSama,
                Tok::Besar => BinOp::Besar,
                Tok::BesarSama => BinOp::BesarSama,
                _ => return kiri,
            };
            let sp = self.maju().1;
            let kanan = self.geser();
            let span = kiri.span.gabung(&kanan.span).gabung(&sp);
            kiri = Expr {
                id: self.id_baru(),
                span,
                kind: ExprKind::Biner(op, Box::new(kiri), Box::new(kanan)),
            };
            if self.terlalu_tinggi(&kiri) {
                return kiri;
            }
        }
    }

    /// Tinggi pohon `e`, memakai memo per ID. Simpul rantai diukur saat
    /// dibuat, jadi setiap simpul dihitung paling banyak sekali.
    fn tinggi_eks(&mut self, e: &Expr) -> u32 {
        if let Some(&t) = self.tinggi.get(&e.id) {
            return t;
        }
        let anak = match &e.kind {
            ExprKind::Bil(_)
            | ExprKind::Huruf(_)
            | ExprKind::Pecah(_)
            | ExprKind::Teks(_)
            | ExprKind::Log(_)
            | ExprKind::Var(_) => return 1,
            ExprKind::Biner(_, a, b)
            | ExprKind::Indeks {
                dasar: a,
                indeks: b,
            } => self.tinggi_eks(a).max(self.tinggi_eks(b)),
            ExprKind::Potong {
                dasar,
                dari,
                sampai,
                ..
            } => {
                let mut t = self.tinggi_eks(dasar);
                for a in dari.iter().chain(sampai) {
                    t = t.max(self.tinggi_eks(a));
                }
                t
            }
            ExprKind::Uner(_, a)
            | ExprKind::Medan { dasar: a, .. }
            | ExprKind::Alamat { dasar: a, .. }
            | ExprKind::Sebagai { nilai: a, .. }
            | ExprKind::Ulang { nilai: a, .. } => self.tinggi_eks(a),
            ExprKind::Panggil { args, .. }
            | ExprKind::ArrayLit(args)
            | ExprKind::Varian { muatan: args, .. } => {
                let mut t = 0;
                for a in args {
                    t = t.max(self.tinggi_eks(a));
                }
                t
            }
            ExprKind::StrukLit { medan, .. } => {
                let mut t = 0;
                for (_, a) in medan {
                    t = t.max(self.tinggi_eks(a));
                }
                t
            }
            ExprKind::PanggilNilai { fungsi, args } => {
                let mut t = self.tinggi_eks(fungsi);
                for a in args {
                    t = t.max(self.tinggi_eks(a));
                }
                t
            }
            ExprKind::Closure(c) => self.tinggi_blok(&c.badan),
            ExprKind::Jika(p) => {
                let t = self.tinggi_eks(&p.kond);
                t.max(self.tinggi_blok(&p.maka))
                    .max(self.tinggi_blok(&p.lain))
            }
            ExprKind::Cocok(p) => {
                let mut t = self.tinggi_eks(&p.nilai);
                for b in p.blok() {
                    t = t.max(self.tinggi_blok(b));
                }
                t
            }
        };
        let t = anak.saturating_add(1);
        self.tinggi.insert(e.id, t);
        t
    }

    /// Tinggi ekspresi tertinggi di dalam cabang, yang ditelusuri dari dalam
    /// ekspresi yang memuatnya. Sarang bloknya sendiri sudah dibatasi
    /// `KEDALAMAN_MAKS`.
    fn tinggi_blok(&mut self, b: &Block) -> u32 {
        let mut t = match &b.nilai {
            Some(n) => self.tinggi_eks(n),
            None => 0,
        };
        for s in &b.stmts {
            s.ekspresi_langsung(&mut |e| t = t.max(self.tinggi_eks(e)));
            s.blok_langsung(&mut |b| t = t.max(self.tinggi_blok(b)));
        }
        t
    }

    /// Sisa `[nilai; N]` setelah titik koma.
    fn larik_ulang(&mut self, awal: Span, nilai: Expr) -> Expr {
        let n = match self.intip().clone() {
            Tok::Bil(v) if v > 0 => {
                self.maju();
                v as usize
            }
            _ => {
                let sp = self.intip_span();
                self.diag.push(Diagnostik::galat(
                    self.berkas,
                    sp,
                    "jumlah ulangan pada `[nilai; N]` haruslah angka bulat positif; untuk jumlah yang baru diketahui saat jalan, pakai `Daftar<T>`".into(),
                    "E0113",
                ));
                if self.intip() != &Tok::RBracket {
                    self.ekspresi_terkurung();
                }
                1
            }
        };
        let akhir = self.harap(Tok::RBracket, "akhir larik").unwrap_or(awal);
        Expr {
            id: self.id_baru(),
            span: awal.gabung(&akhir),
            kind: ExprKind::Ulang {
                nilai: Box::new(nilai),
                n,
            },
        }
    }

    /// Laporkan dan lompati sisa pernyataan bila `e` melampaui
    /// [`TINGGI_EKSPRESI_MAKS`].
    pub(super) fn terlalu_tinggi(&mut self, e: &Expr) -> bool {
        if self.tinggi_eks(e) <= TINGGI_EKSPRESI_MAKS {
            return false;
        }
        self.diag.push(Diagnostik::galat(
            self.berkas,
            e.span,
            format!(
                "ekspresi terlalu panjang (batas tinggi {}); pecah menjadi beberapa variabel",
                TINGGI_EKSPRESI_MAKS
            ),
            "E0121",
        ));
        self.lompat_ke_batas();
        true
    }

    pub(super) fn dua_token(&self, a: &Tok, b: &Tok) -> bool {
        if self.intip() != a {
            return false;
        }
        match self.tok.get(self.pos + 1) {
            Some((t, sp2)) if t == b => {
                let sp1 = self.intip_span();
                sp1.baris == sp2.baris && sp1.kol + sp1.panjang == sp2.kol
            }
            _ => false,
        }
    }

    /// `<<=`/`>>=` di depan. Lexer membaca `<<=` sebagai `<` lalu `<=`.
    pub(super) fn geser_tugas(&self) -> bool {
        self.dua_token(&Tok::Kecil, &Tok::KecilSama) || self.dua_token(&Tok::Besar, &Tok::BesarSama)
    }

    pub(super) fn geser(&mut self) -> Expr {
        let mut kiri = self.tambah();
        loop {
            if self.larang_compound > 0 && (self.intip_n(2) == &Tok::Sama || self.geser_tugas()) {
                return kiri;
            }
            let op = if self.dua_token(&Tok::Kecil, &Tok::Kecil) {
                BinOp::GeserKiri
            } else if self.dua_token(&Tok::Besar, &Tok::Besar) {
                BinOp::GeserKanan
            } else {
                return kiri;
            };
            let sp = self.maju().1;
            self.maju();
            let kanan = self.tambah();
            let span = kiri.span.gabung(&kanan.span).gabung(&sp);
            kiri = Expr {
                id: self.id_baru(),
                span,
                kind: ExprKind::Biner(op, Box::new(kiri), Box::new(kanan)),
            };
            if self.terlalu_tinggi(&kiri) {
                return kiri;
            }
        }
    }

    pub(super) fn tambah(&mut self) -> Expr {
        let mut kiri = self.kali();
        loop {
            let op = match self.intip() {
                Tok::Plus => BinOp::Tambah,
                Tok::Minus => BinOp::Kurang,
                _ => return kiri,
            };
            if self.larang_compound > 0 && self.intip_n(1) == &Tok::Sama {
                return kiri;
            }
            let sp = self.maju().1;
            let kanan = self.kali();
            let span = kiri.span.gabung(&kanan.span).gabung(&sp);
            kiri = Expr {
                id: self.id_baru(),
                span,
                kind: ExprKind::Biner(op, Box::new(kiri), Box::new(kanan)),
            };
            if self.terlalu_tinggi(&kiri) {
                return kiri;
            }
        }
    }

    pub(super) fn kali(&mut self) -> Expr {
        let mut kiri = self.konversi();
        loop {
            let op = match self.intip() {
                Tok::Bintang => BinOp::Kali,
                Tok::GarisMiring => BinOp::Bagi,
                Tok::Persen => BinOp::Sisa,
                _ => return kiri,
            };
            if self.larang_compound > 0 && self.intip_n(1) == &Tok::Sama {
                return kiri;
            }
            let sp = self.maju().1;
            let kanan = self.konversi();
            let span = kiri.span.gabung(&kanan.span).gabung(&sp);
            kiri = Expr {
                id: self.id_baru(),
                span,
                kind: ExprKind::Biner(op, Box::new(kiri), Box::new(kanan)),
            };
            if self.terlalu_tinggi(&kiri) {
                return kiri;
            }
        }
    }

    /// `x sebagai T`: lebih lemah dari operator uner, lebih kuat dari `*`,
    /// seperti `as` di Rust (`-1 sebagai pecah` = `(-1) sebagai pecah`).
    pub(super) fn konversi(&mut self) -> Expr {
        let mut e = self.uner();
        while self.makan(&Tok::Sebagai) {
            let ty = self.tipe_konversi();
            e = Expr {
                id: self.id_baru(),
                span: e.span,
                kind: ExprKind::Sebagai {
                    nilai: Box::new(e),
                    ty,
                },
            };
            if self.terlalu_tinggi(&e) {
                return e;
            }
        }
        e
    }

    pub(super) fn uner(&mut self) -> Expr {
        let sp = self.intip_span();
        if self.kedalaman >= KEDALAMAN_MAKS {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                sp,
                format!("ekspresi terlalu dalam (batas {} tingkat)", KEDALAMAN_MAKS),
                "E0115",
            ));
            self.lompat_ke_batas();
            return self.eks_bil(0, sp);
        }
        self.kedalaman += 1;
        let e = self.uner_dalam();
        self.kedalaman -= 1;
        e
    }

    pub(super) fn uner_dalam(&mut self) -> Expr {
        let sp = self.intip_span();
        match self.intip().clone() {
            Tok::Minus => {
                self.maju();
                if let Tok::Bil(v) = *self.intip() {
                    // Satu literal, bukan negasi: nilai terkecil sebuah tipe
                    // tidak punya pasangan positif (`-128` pada `bil8`).
                    let akses = matches!(self.intip_n(1), Tok::LPar | Tok::LBracket | Tok::Titik);
                    if let (Ok(v), false) = (i64::try_from(-v), akses) {
                        let span = sp.gabung(&self.maju().1);
                        return Expr {
                            id: self.id_baru(),
                            span,
                            kind: ExprKind::Bil(v),
                        };
                    }
                }
                let dalam = self.uner();
                let span = sp.gabung(&dalam.span);
                Expr {
                    id: self.id_baru(),
                    span,
                    kind: ExprKind::Uner(UnOp::Neg, Box::new(dalam)),
                }
            }
            Tok::TandaSeru | Tok::Bukan => {
                self.maju();
                let dalam = self.uner();
                let span = sp.gabung(&dalam.span);
                Expr {
                    id: self.id_baru(),
                    span,
                    kind: ExprKind::Uner(UnOp::Bukan, Box::new(dalam)),
                }
            }
            Tok::Amp => {
                self.maju();
                let ubah = self.makan(&Tok::Ubah);
                let dalam = self.uner();
                let span = sp.gabung(&dalam.span);
                Expr {
                    id: self.id_baru(),
                    span,
                    kind: ExprKind::Alamat {
                        ubah,
                        dasar: Box::new(dalam),
                    },
                }
            }
            _ => self.postfix(),
        }
    }

    pub(super) fn postfix(&mut self) -> Expr {
        let mut e = self.utama();
        let mut panjang = 0u32;
        loop {
            // Kurung di awal baris memulai pernyataan baru, bukan memanggil
            // nilai di akhir baris sebelumnya.
            if self.intip() == &Tok::LPar && self.awal_baris() {
                return e;
            }
            if matches!(self.intip(), Tok::LPar | Tok::LBracket | Tok::Titik) {
                panjang += 1;
                if panjang > RANTAI_POSTFIX_MAKS {
                    self.diag.push(Diagnostik::galat(
                        self.berkas,
                        self.intip_span(),
                        format!(
                            "rantai akses terlalu panjang (batas {} langkah); simpan hasil antara ke variabel",
                            RANTAI_POSTFIX_MAKS
                        ),
                        "E0122",
                    ));
                    self.lompat_ke_batas();
                    return e;
                }
                if self.terlalu_tinggi(&e) {
                    return e;
                }
            }
            match self.intip().clone() {
                Tok::LPar => {
                    let sp = self.maju().1;
                    let cetak = matches!(&e.kind, ExprKind::Var(n) if nama_cetak(n));
                    let args = self.argumen(cetak);
                    let span = e.span.gabung(&sp);
                    let kind = match e.kind {
                        ExprKind::Var(nama) => ExprKind::Panggil {
                            nama,
                            lokal: None,
                            args,
                        },
                        kind => ExprKind::PanggilNilai {
                            fungsi: Box::new(Expr { kind, ..e }),
                            args,
                        },
                    };
                    e = Expr {
                        id: self.id_baru(),
                        span,
                        kind,
                    };
                }
                Tok::LBracket => {
                    let sp = self.maju().1;
                    let awal = e.span;
                    let kind = self.indeks_atau_potong(e);
                    let akhir = self.harap(Tok::RBracket, "indeks").unwrap_or(sp);
                    let span = awal.gabung(&akhir);
                    e = Expr {
                        id: self.id_baru(),
                        span,
                        kind,
                    };
                }
                Tok::Titik => {
                    self.maju();
                    let (nama, nsp) = match self.harap_ident("nama medan") {
                        Some(v) => v,
                        None => return e,
                    };
                    if let ExprKind::Var(enumerasi) = &e.kind {
                        if nama
                            .chars()
                            .next()
                            .map(|c| c.is_uppercase())
                            .unwrap_or(false)
                        {
                            let span = e.span.gabung(&nsp);
                            let muatan = self.muatan_varian();
                            e = Expr {
                                id: self.id_baru(),
                                span,
                                kind: ExprKind::Varian {
                                    enumerasi: enumerasi.clone(),
                                    varian: nama,
                                    muatan,
                                },
                            };
                            continue;
                        }
                    }
                    if self.intip() == &Tok::LPar {
                        self.maju();
                        let mut args = self.argumen(false);
                        let span = e.span.gabung(&nsp);
                        args.insert(0, e);
                        e = Expr {
                            id: self.id_baru(),
                            span,
                            kind: ExprKind::Panggil {
                                nama: format!("__metode__{}", nama),
                                lokal: None,
                                args,
                            },
                        };
                    } else {
                        let span = e.span.gabung(&nsp);
                        e = Expr {
                            id: self.id_baru(),
                            span,
                            kind: ExprKind::Medan {
                                dasar: Box::new(e),
                                nama,
                            },
                        };
                    }
                }
                _ => return e,
            }
        }
    }

    /// Isi kurung siku setelah `dasar[`: indeks tunggal atau potongan
    /// (`a..b`, `a..=b`, `a..`, `..b`, `..`).
    fn indeks_atau_potong(&mut self, dasar: Expr) -> ExprKind {
        let dasar = Box::new(dasar);
        let mut dari = None;
        if !matches!(self.intip(), Tok::Titik2 | Tok::Titik2Sama) {
            let e = Box::new(self.ekspresi_terkurung());
            if !matches!(self.intip(), Tok::Titik2 | Tok::Titik2Sama) {
                return ExprKind::Indeks { dasar, indeks: e };
            }
            dari = Some(e);
        }
        let (tok, sp) = self.maju();
        let inklusif = tok == Tok::Titik2Sama;
        let mut sampai = None;
        if self.intip() != &Tok::RBracket {
            sampai = Some(Box::new(self.ekspresi_terkurung()));
        } else if inklusif {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                sp,
                "`..=` memerlukan batas akhir, mis. `s[0..=3]`; untuk sampai ujung tulis `s[0..]`"
                    .into(),
                "E0123",
            ));
        }
        ExprKind::Potong {
            dasar,
            dari,
            sampai,
            inklusif,
        }
    }

    /// Ekspresi di dalam pembatas (`( )`, `[ ]`, argumen, isi medan): di sini
    /// `{` sesudah sebuah nama selalu literal struk, juga di kondisi
    /// `jika`/`selama`.
    pub(super) fn ekspresi_terkurung(&mut self) -> Expr {
        let larang = std::mem::take(&mut self.larang_struk_lit);
        let e = self.ekspresi();
        self.larang_struk_lit = larang;
        e
    }

    /// Argumen sesudah `(`. Untuk `cetak`, literal berinterpolasi yang berdiri
    /// sendiri menjadi beberapa argumen: bagiannya langsung dicetak tanpa
    /// menyusun teks antara.
    pub(super) fn argumen(&mut self, cetak: bool) -> Vec<Expr> {
        let mut args = Vec::new();
        if self.makan(&Tok::RPar) {
            return args;
        }
        loop {
            match self.intip().clone() {
                Tok::Teks(s)
                    if cetak
                        && berinterpolasi(&s)
                        && matches!(self.intip_n(1), Tok::Koma | Tok::RPar) =>
                {
                    let span = self.maju().1;
                    match self.pecah_interpolasi(&s, span) {
                        Some(bagian) => args.extend(bagian),
                        None => args.push(self.teks_expr(s, span)),
                    }
                }
                _ => args.push(self.ekspresi_terkurung()),
            }
            if !self.makan(&Tok::Koma) {
                break;
            }
            if self.intip() == &Tok::RPar {
                break;
            }
        }
        self.harap(Tok::RPar, "akhir argumen");
        args
    }

    pub(super) fn muatan_varian(&mut self) -> Vec<Expr> {
        if self.makan(&Tok::LPar) {
            self.argumen(false)
        } else {
            Vec::new()
        }
    }

    /// `f<bil>(x)`, `Kotak<bil> { … }`, `Mungkin<bil>::Ada(x)`: isi parameter
    /// tipe tidak ditulis di ekspresi. Dilewati setelah dilaporkan.
    fn tolak_isian(&mut self, nama: &str, sp: Span) {
        let Some(n) = self.panjang_isian() else {
            return;
        };
        let bentuk = match self.intip_n(n) {
            Tok::LPar => format!("{nama}(…)"),
            Tok::LBrace => format!("{nama} {{ … }}"),
            _ => format!("{nama}::…"),
        };
        let pesan = format!("isi parameter tipe `{nama}` tidak ditulis di sini");
        let saran = format!(
            "cukup `{bentuk}`: tipenya mengikuti argumen, atau anotasi seperti `tetap x: Kotak<bil> = …`"
        );
        self.galat_param(sp, pesan, &saran);
        for _ in 0..n {
            self.maju();
        }
    }

    /// Banyaknya token `<…>` di depan bila bukan perbandingan. `a < b > (c)`
    /// tidak pernah sah, tetapi `f(a < b, c > (d))` sah.
    fn panjang_isian(&self) -> Option<usize> {
        const MAKS: usize = 64;
        if self.intip() != &Tok::Kecil {
            return None;
        }
        let (mut sudut, mut siku, mut koma) = (0, 0, false);
        for n in 0..MAKS {
            match self.intip_n(n) {
                Tok::Kecil => sudut += 1,
                Tok::Besar => sudut -= 1,
                Tok::LBracket => siku += 1,
                Tok::RBracket if siku > 0 => siku -= 1,
                Tok::TitikKoma | Tok::Bil(_) if siku > 0 => {}
                Tok::Koma if siku == 0 => koma = true,
                Tok::Ident(_) | Tok::DuaTitik2 => {}
                _ => return None,
            }
            if sudut == 0 {
                let cocok = match self.intip_n(n + 1) {
                    Tok::LPar => !koma,
                    Tok::LBrace => self.larang_struk_lit == 0,
                    Tok::DuaTitik2 => true,
                    _ => false,
                };
                return cocok.then_some(n + 1);
            }
        }
        None
    }

    /// Setelah `awal::`: varian (`E::V`, `modul::E::V`), panggilan
    /// (`modul::f(…)`), atau literal struk (`modul::S { … }`). Nama yang
    /// bukan modul maupun enumerasi ditolak setelah semua berkas dimuat.
    fn jalur(&mut self, awal: String, sp: Span) -> Expr {
        let Some((mut nama, sp2)) = self.harap_ident("nama setelah `::`") else {
            return self.eks_bil(0, sp);
        };
        self.tolak_isian(&nama, sp2);
        let mut span = sp.gabung(&sp2);
        let mut asal = awal;
        if self.makan(&Tok::DuaTitik2) {
            let Some((varian, sp3)) = self.harap_ident("nama varian") else {
                return self.eks_bil(0, sp);
            };
            asal = format!("{asal}::{nama}");
            nama = varian;
            span = span.gabung(&sp3);
        } else {
            let modul = self.modul.contains(&asal);
            if self.awal_medan() || modul && self.awal_struk() {
                return self.struk_literal(format!("{asal}::{nama}"), span);
            }
            if modul && self.makan(&Tok::LPar) {
                let args = self.argumen(false);
                return Expr {
                    id: self.id_baru(),
                    span,
                    kind: ExprKind::Panggil {
                        nama: format!("{asal}::{nama}"),
                        lokal: None,
                        args,
                    },
                };
            }
        }
        let muatan = self.muatan_varian();
        Expr {
            id: self.id_baru(),
            span,
            kind: ExprKind::Varian {
                enumerasi: asal,
                varian: nama,
                muatan,
            },
        }
    }

    /// `{ medan:` di depan. Tidak ada blok yang berawal begitu, jadi ini
    /// literal struk, juga di kondisi `jika` dan kontrak.
    fn awal_medan(&self) -> bool {
        self.intip() == &Tok::LBrace
            && matches!(self.intip_n(1), Tok::Ident(_))
            && self.intip_n(2) == &Tok::TitikDua
    }

    /// `{` sesudah sebuah nama membuka literal struk, bukan blok.
    fn awal_struk(&self) -> bool {
        self.intip() == &Tok::LBrace && self.larang_struk_lit == 0 || self.awal_medan()
    }

    /// `nama { medan: nilai, … }`; `sp` adalah letak namanya.
    fn struk_literal(&mut self, nama: String, sp: Span) -> Expr {
        let awal = self.intip_span();
        self.maju();
        let mut medan = Vec::new();
        if !self.makan(&Tok::RBrace) {
            loop {
                let Some((mn, _)) = self.harap_ident("nama medan") else {
                    self.lompat_ke_batas();
                    break;
                };
                let nilai = if self.makan(&Tok::TitikDua) || self.makan(&Tok::Sama) {
                    self.ekspresi_terkurung()
                } else {
                    let sp2 = self.intip_span();
                    self.diag.push(Diagnostik::galat(
                        self.berkas,
                        sp2,
                        format!("medan `{}` memerlukan `: nilai`", mn),
                        "E0111",
                    ));
                    self.eks_bil(0, sp2)
                };
                medan.push((mn, nilai));
                if !self.makan(&Tok::Koma) {
                    break;
                }
                if self.intip() == &Tok::RBrace {
                    break;
                }
            }
            self.harap(Tok::RBrace, "akhir literal struk");
        }
        Expr {
            id: self.id_baru(),
            span: sp.gabung(&awal),
            kind: ExprKind::StrukLit { nama, medan },
        }
    }

    pub(super) fn teks_expr(&mut self, s: String, span: Span) -> Expr {
        Expr {
            id: self.id_baru(),
            span,
            kind: ExprKind::Teks(s),
        }
    }

    /// `|a, b| nilai`, `|a: bil| -> bil { … }`, atau `|| …`.
    fn closure(&mut self) -> Expr {
        let sp = self.intip_span();
        let mut params = Vec::new();
        if self.maju().0 == Tok::Pipa {
            while self.intip() != &Tok::Pipa {
                let Some((nama, span)) = self.harap_ident("nama parameter closure") else {
                    self.lompat_ke_batas();
                    return self.eks_bil(0, sp);
                };
                let ty = self.makan(&Tok::TitikDua).then(|| self.tipe());
                params.push(ParamClosure { nama, ty, span });
                if !self.makan(&Tok::Koma) {
                    break;
                }
            }
            if self.harap(Tok::Pipa, "akhir parameter closure").is_none() {
                self.lompat_ke_batas();
                return self.eks_bil(0, sp);
            }
        }
        let hasil = self.makan(&Tok::Panah).then(|| self.tipe());
        let mut span = sp;
        let awal = self.intip_span();
        let satu = |s: Option<Stmt>| Block {
            stmts: s.into_iter().collect(),
            span: awal,
            ..Default::default()
        };
        let percabangan = matches!(self.intip(), Tok::Jika | Tok::Cocok);
        let badan = if hasil.is_some() || percabangan || self.intip() == &Tok::LBrace {
            // Isi blok tidak lagi berada di kondisi atau tujuan yang memuat
            // closure ini.
            let larang_struk = std::mem::take(&mut self.larang_struk_lit);
            let larang_compound = std::mem::take(&mut self.larang_compound);
            let b = match percabangan && hasil.is_none() {
                true => satu(self.stmt()),
                false => self.blok(),
            };
            self.larang_struk_lit = larang_struk;
            self.larang_compound = larang_compound;
            b
        } else {
            // `|x| jumlah += x` tidak memerlukan kurung kurawal.
            let s = self.ekspresi_atau_tugas();
            span = span.gabung(match &s {
                Stmt::Tugas { nilai: e, .. } | Stmt::Ekspresi(e) => &e.span,
                _ => &awal,
            });
            satu(Some(s))
        };
        let badan = self.blok_bernilai(badan, true);
        let e = Expr {
            id: self.id_baru(),
            span,
            kind: ExprKind::Closure(Box::new(Closure {
                params,
                hasil,
                badan,
            })),
        };
        self.terlalu_tinggi(&e);
        e
    }

    pub(super) fn utama(&mut self) -> Expr {
        let sp = self.intip_span();
        match self.intip().clone() {
            Tok::Bil(v) => {
                self.maju();
                if v > i64::MAX as i128 {
                    self.diag.push(Diagnostik::galat(
                        self.berkas,
                        sp,
                        format!("angka bulat `{}` di luar jangkauan bil (i64)", v),
                        "E0004",
                    ));
                    return self.eks_bil(0, sp);
                }
                Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::Bil(v as i64),
                }
            }
            Tok::Char(c) => {
                self.maju();
                Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::Huruf(c),
                }
            }
            Tok::Pecah(v) => {
                self.maju();
                Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::Pecah(v),
                }
            }
            Tok::Teks(s) => {
                self.maju();
                if berinterpolasi(&s) {
                    self.interpolasi(s, sp)
                } else {
                    self.teks_expr(s, sp)
                }
            }
            Tok::Benar => {
                self.maju();
                Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::Log(true),
                }
            }
            Tok::Salah => {
                self.maju();
                Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::Log(false),
                }
            }
            Tok::LPar => {
                self.maju();
                let e = self.ekspresi_terkurung();
                self.harap(Tok::RPar, "kurung tutup");
                e
            }
            Tok::LBracket => {
                self.maju();
                let mut isi = Vec::new();
                if !self.makan(&Tok::RBracket) {
                    loop {
                        isi.push(self.ekspresi_terkurung());
                        if isi.len() == 1 && self.makan(&Tok::TitikKoma) {
                            return self.larik_ulang(sp, isi.remove(0));
                        }
                        if !self.makan(&Tok::Koma) {
                            break;
                        }
                        if self.intip() == &Tok::RBracket {
                            break;
                        }
                    }
                    let akhir = self.harap(Tok::RBracket, "akhir larik").unwrap_or(sp);
                    return Expr {
                        id: self.id_baru(),
                        span: sp.gabung(&akhir),
                        kind: ExprKind::ArrayLit(isi),
                    };
                }
                Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::ArrayLit(isi),
                }
            }
            Tok::Ident(nama) => {
                self.maju();
                self.tolak_isian(&nama, sp);
                if self.makan(&Tok::DuaTitik2) {
                    return self.jalur(nama, sp);
                }
                if self.awal_struk() {
                    return self.struk_literal(nama, sp);
                }
                Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::Var(nama),
                }
            }
            Tok::Pipa | Tok::PipaGanda => self.closure(),
            Tok::Jika | Tok::Cocok => self.percabangan_nilai(),
            lain => {
                self.diag.push(Diagnostik::galat(
                    self.berkas,
                    sp,
                    format!("mengharapkan ekspresi, tetapi menemukan {}", lain.sebutan()),
                    "E0112",
                ));
                // Kurung kurawal tetap membuka dan menutup bloknya, supaya sisa
                // berkas terurai benar.
                if !matches!(lain, Tok::LBrace | Tok::RBrace) {
                    self.maju();
                }
                // `lanjut(x)`: seluruh panggilannya sudah tercakup galat ini.
                if self.intip() == &Tok::LPar && crate::sintaks::lex::dari_kata_kunci(&lain) {
                    return Expr {
                        id: self.id_baru(),
                        span: sp,
                        kind: ExprKind::Var(lain.sebutan().trim_matches('`').to_string()),
                    };
                }
                self.eks_bil(0, sp)
            }
        }
    }

    // ---------- tipe ----------
}
