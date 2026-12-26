//! Pohon sintaks abstrak bahasa NUSA.

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Span {
    pub baris: u32,
    pub kol: u32,
    pub panjang: u32,
}

impl Span {
    pub fn baru(baris: u32, kol: u32, panjang: u32) -> Self {
        Span {
            baris,
            kol,
            panjang,
        }
    }
    pub fn gabung(&self, lain: &Span) -> Span {
        let akhir = (lain.baris, lain.kol + lain.panjang);
        let akhir_self = (self.baris, self.kol + self.panjang);
        let (b, k) = if akhir > akhir_self {
            akhir
        } else {
            akhir_self
        };
        // panjang dihitung per baris; cukup untuk penunjuk satu baris.
        let panjang = if b == self.baris && b == lain.baris {
            k.saturating_sub(self.kol)
        } else {
            self.panjang
        };
        Span::baru(self.baris, self.kol, panjang)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Ty {
    Bil,                   // i64
    Bil32,                 // i32
    Bil8,                  // i8
    Nat,                   // u64
    Nat8,                  // u8
    Pecah,                 // f64
    Log,                   // bool
    Huruf,                 // u8 (huruf/byte)
    Teks,                  // deret byte yang isinya tidak pernah berubah
    Kosong,                // unit
    Array(Box<Ty>, usize), // [T; N]
    Irisan(Box<Ty>),       // [T]  (irisan/&[T])
    Ref {
        ubah: bool,
        dalam: Box<Ty>,
    },
    Daftar(Box<Ty>), // Daftar<T>
    Nama(String),    // struk / enumerasi
    /// Ekspresi yang sudah dilaporkan galat, lihat [`SEBUTAN_GALAT`].
    Galat,
}

/// Sebutan [`Ty::Galat`]. Pesan yang memuatnya hanya akibat dari galat lain,
/// jadi analisis tidak menampilkannya.
pub const SEBUTAN_GALAT: &str = "\u{1}galat";

impl Ty {
    /// Tipe yang boleh disalin tanpa memindahkan kepemilikan.
    pub fn boleh_salin(&self) -> bool {
        match self {
            Ty::Bil
            | Ty::Bil32
            | Ty::Bil8
            | Ty::Nat
            | Ty::Nat8
            | Ty::Pecah
            | Ty::Log
            | Ty::Huruf
            | Ty::Teks
            | Ty::Kosong
            | Ty::Galat
            | Ty::Ref { .. }
            // Irisan hanya-baca dan tidak memiliki memorinya, jadi menyalinnya
            // aman; ia juga tidak dapat lolos dari bingkai pemiliknya.
            | Ty::Irisan(_) => true,
            Ty::Array(dalam, _) => dalam.boleh_salin(),
            _ => false,
        }
    }

    pub fn sebutan(&self) -> String {
        match self {
            Ty::Bil => "bil".into(),
            Ty::Bil32 => "bil32".into(),
            Ty::Bil8 => "bil8".into(),
            Ty::Nat => "nat".into(),
            Ty::Nat8 => "nat8".into(),
            Ty::Pecah => "pecah".into(),
            Ty::Log => "log".into(),
            Ty::Huruf => "huruf".into(),
            Ty::Teks => "teks".into(),
            Ty::Kosong => "kosong".into(),
            Ty::Array(t, n) => format!("[{}; {}]", t.sebutan(), n),
            Ty::Irisan(t) => format!("[{}]", t.sebutan()),
            Ty::Ref { ubah, dalam } => {
                if *ubah {
                    format!("&ubah {}", dalam.sebutan())
                } else {
                    format!("&{}", dalam.sebutan())
                }
            }
            Ty::Daftar(t) => format!("Daftar<{}>", t.sebutan()),
            Ty::Nama(n) => n.clone(),
            Ty::Galat => SEBUTAN_GALAT.into(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Tambah,
    Kurang,
    Kali,
    Bagi,
    Sisa,
    Dan,
    Atau,
    Sama,
    TidakSama,
    Kecil,
    KecilSama,
    Besar,
    BesarSama,
    GeserKiri,
    GeserKanan,
}

impl BinOp {
    pub fn simbol(&self) -> &'static str {
        match self {
            BinOp::Tambah => "+",
            BinOp::Kurang => "-",
            BinOp::Kali => "*",
            BinOp::Bagi => "/",
            BinOp::Sisa => "%",
            BinOp::Dan => "dan",
            BinOp::Atau => "atau",
            BinOp::Sama => "==",
            BinOp::TidakSama => "!=",
            BinOp::Kecil => "<",
            BinOp::KecilSama => "<=",
            BinOp::Besar => ">",
            BinOp::BesarSama => ">=",
            BinOp::GeserKiri => "<<",
            BinOp::GeserKanan => ">>",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Bukan,
}

#[derive(Debug)]
pub struct Expr {
    pub id: u32,
    pub span: Span,
    pub kind: ExprKind,
}

impl Expr {
    /// Tidak memuat panggilan, jadi mengevaluasinya tidak dapat mengubah
    /// memori apa pun.
    pub fn tanpa_panggilan(&self) -> bool {
        match &self.kind {
            // Cabangnya boleh berisi pernyataan, jadi diperlakukan seperti
            // panggilan.
            ExprKind::Panggil { .. } | ExprKind::Jika(_) | ExprKind::Cocok(_) => false,
            ExprKind::Bil(_)
            | ExprKind::Huruf(_)
            | ExprKind::Pecah(_)
            | ExprKind::Teks(_)
            | ExprKind::Log(_)
            | ExprKind::Var(_) => true,
            ExprKind::Biner(_, a, b) => a.tanpa_panggilan() && b.tanpa_panggilan(),
            ExprKind::Indeks { dasar, indeks } => {
                dasar.tanpa_panggilan() && indeks.tanpa_panggilan()
            }
            ExprKind::Potong {
                dasar,
                dari,
                sampai,
                ..
            } => dasar.tanpa_panggilan() && dari.iter().chain(sampai).all(|x| x.tanpa_panggilan()),
            ExprKind::Uner(_, a)
            | ExprKind::Medan { dasar: a, .. }
            | ExprKind::Alamat { dasar: a, .. }
            | ExprKind::Sebagai { nilai: a, .. }
            | ExprKind::Ulang { nilai: a, .. } => a.tanpa_panggilan(),
            ExprKind::StrukLit { medan, .. } => medan.iter().all(|(_, m)| m.tanpa_panggilan()),
            ExprKind::Varian { muatan: isi, .. } | ExprKind::ArrayLit(isi) => {
                isi.iter().all(Expr::tanpa_panggilan)
            }
        }
    }

    /// Salinan ekspresi ini, dengan nomor yang sama.
    ///
    /// Hanya untuk tujuan `t op= v`, yang muncul dua kali di `t = t op v`.
    /// Pohon sintaks lainnya sengaja tidak `Clone`: menyalinnya selalu
    /// pemborosan. `jika`/`cocok` tidak ikut disalin, karena tidak pernah ada
    /// di tujuan yang sah: di indeks sudah diangkat ke variabel sendiri, dan
    /// di tempat lain ditolak analisis.
    pub fn salin(&self) -> Expr {
        let kotak = |e: &Expr| Box::new(e.salin());
        let kotak_opsi = |e: &Option<Box<Expr>>| e.as_ref().map(|e| Box::new(e.salin()));
        let kind = match &self.kind {
            ExprKind::Bil(v) => ExprKind::Bil(*v),
            ExprKind::Huruf(v) => ExprKind::Huruf(*v),
            ExprKind::Pecah(v) => ExprKind::Pecah(*v),
            ExprKind::Teks(s) => ExprKind::Teks(s.clone()),
            ExprKind::Log(b) => ExprKind::Log(*b),
            ExprKind::Var(n) => ExprKind::Var(n.clone()),
            ExprKind::Biner(op, a, b) => ExprKind::Biner(*op, kotak(a), kotak(b)),
            ExprKind::Uner(op, a) => ExprKind::Uner(*op, kotak(a)),
            ExprKind::Panggil { nama, args } => ExprKind::Panggil {
                nama: nama.clone(),
                args: args.iter().map(Expr::salin).collect(),
            },
            ExprKind::Indeks { dasar, indeks } => ExprKind::Indeks {
                dasar: kotak(dasar),
                indeks: kotak(indeks),
            },
            ExprKind::Potong {
                dasar,
                dari,
                sampai,
                inklusif,
            } => ExprKind::Potong {
                dasar: kotak(dasar),
                dari: kotak_opsi(dari),
                sampai: kotak_opsi(sampai),
                inklusif: *inklusif,
            },
            ExprKind::Medan { dasar, nama } => ExprKind::Medan {
                dasar: kotak(dasar),
                nama: nama.clone(),
            },
            ExprKind::Alamat { ubah, dasar } => ExprKind::Alamat {
                ubah: *ubah,
                dasar: kotak(dasar),
            },
            ExprKind::Sebagai { nilai, ty } => ExprKind::Sebagai {
                nilai: kotak(nilai),
                ty: ty.clone(),
            },
            ExprKind::StrukLit { nama, medan } => ExprKind::StrukLit {
                nama: nama.clone(),
                medan: medan.iter().map(|(n, m)| (n.clone(), m.salin())).collect(),
            },
            ExprKind::Varian {
                enumerasi,
                varian,
                muatan,
            } => ExprKind::Varian {
                enumerasi: enumerasi.clone(),
                varian: varian.clone(),
                muatan: muatan.iter().map(Expr::salin).collect(),
            },
            ExprKind::ArrayLit(isi) => ExprKind::ArrayLit(isi.iter().map(Expr::salin).collect()),
            ExprKind::Ulang { nilai, n } => ExprKind::Ulang {
                nilai: kotak(nilai),
                n: *n,
            },
            ExprKind::Jika(_) | ExprKind::Cocok(_) => ExprKind::Bil(0),
        };
        Expr {
            id: self.id,
            span: self.span,
            kind,
        }
    }

    /// Hanya literal bilangan bulat dan operatornya (`3`, `-1`, `2 * 8`),
    /// atau `jika` yang memilih di antaranya: tipenya bebas mengikuti konteks.
    pub fn literal_bulat(&self) -> bool {
        match &self.kind {
            ExprKind::Bil(_) => true,
            ExprKind::Uner(UnOp::Neg, x) => x.literal_bulat(),
            ExprKind::Biner(
                BinOp::Tambah
                | BinOp::Kurang
                | BinOp::Kali
                | BinOp::Bagi
                | BinOp::Sisa
                | BinOp::GeserKiri
                | BinOp::GeserKanan,
                a,
                b,
            ) => a.literal_bulat() && b.literal_bulat(),
            ExprKind::Jika(p) => p.literal,
            _ => false,
        }
    }

    /// Tipenya mengikuti konteks: literal bilangan bulat atau `daftar()`.
    pub fn ikut_konteks(&self) -> bool {
        self.literal_bulat()
            || matches!(&self.kind, ExprKind::Panggil { nama, args } if nama == "daftar" && args.is_empty())
    }

    /// `gagal(…)`: menghentikan program, jadi pernyataan sesudahnya tidak
    /// pernah dijalankan.
    pub fn panggil_gagal(&self) -> bool {
        matches!(&self.kind, ExprKind::Panggil { nama, .. } if nama == "gagal")
    }

    /// Blok cabang bila ekspresi ini `jika`/`cocok`.
    pub fn cabang<'a>(&'a self, f: &mut dyn FnMut(&'a Block)) {
        match &self.kind {
            ExprKind::Jika(p) => {
                f(&p.maka);
                f(&p.lain);
            }
            ExprKind::Cocok(p) => p.blok().for_each(f),
            _ => {}
        }
    }

    /// Panggil `f` untuk ekspresi ini dan semua anaknya, kecuali yang ada di
    /// cabang `jika`/`cocok`: tiap blok cabangnya diserahkan ke `blok`.
    /// Kedalaman ekspresi dibatasi pengurai, jadi rekursi aman.
    pub fn telusuri_dangkal<'a>(
        &'a self,
        f: &mut dyn FnMut(&'a Expr),
        blok: &mut dyn FnMut(&'a Block),
    ) {
        f(self);
        match &self.kind {
            ExprKind::Bil(_)
            | ExprKind::Huruf(_)
            | ExprKind::Pecah(_)
            | ExprKind::Teks(_)
            | ExprKind::Log(_)
            | ExprKind::Var(_) => {}
            ExprKind::Biner(_, a, b)
            | ExprKind::Indeks {
                dasar: a,
                indeks: b,
            } => {
                a.telusuri_dangkal(f, blok);
                b.telusuri_dangkal(f, blok);
            }
            ExprKind::Potong {
                dasar,
                dari,
                sampai,
                ..
            } => {
                dasar.telusuri_dangkal(f, blok);
                dari.iter()
                    .chain(sampai)
                    .for_each(|x| x.telusuri_dangkal(f, blok));
            }
            ExprKind::Uner(_, a)
            | ExprKind::Medan { dasar: a, .. }
            | ExprKind::Alamat { dasar: a, .. }
            | ExprKind::Sebagai { nilai: a, .. }
            | ExprKind::Ulang { nilai: a, .. } => a.telusuri_dangkal(f, blok),
            ExprKind::Panggil { args, .. }
            | ExprKind::ArrayLit(args)
            | ExprKind::Varian { muatan: args, .. } => {
                args.iter().for_each(|x| x.telusuri_dangkal(f, blok))
            }
            ExprKind::StrukLit { medan, .. } => {
                medan.iter().for_each(|(_, m)| m.telusuri_dangkal(f, blok))
            }
            ExprKind::Jika(p) => {
                p.kond.telusuri_dangkal(f, blok);
                blok(&p.maka);
                blok(&p.lain);
            }
            ExprKind::Cocok(p) => {
                p.nilai.telusuri_dangkal(f, blok);
                p.blok().for_each(blok);
            }
        }
    }
}

#[derive(Debug)]
pub enum ExprKind {
    Bil(i64),
    Huruf(u8),
    Pecah(f64),
    Teks(String),
    Log(bool),
    Var(String),
    Biner(BinOp, Box<Expr>, Box<Expr>),
    Uner(UnOp, Box<Expr>),
    Panggil {
        nama: String,
        args: Vec<Expr>,
    },
    Indeks {
        dasar: Box<Expr>,
        indeks: Box<Expr>,
    },
    /// Potongan teks `s[a..b]`, `s[a..=b]`, `s[a..]`, `s[..b]`, `s[..]`.
    Potong {
        dasar: Box<Expr>,
        dari: Option<Box<Expr>>,
        sampai: Option<Box<Expr>>,
        inklusif: bool,
    },
    Medan {
        dasar: Box<Expr>,
        nama: String,
    },
    Alamat {
        ubah: bool,
        dasar: Box<Expr>,
    },
    Sebagai {
        nilai: Box<Expr>,
        ty: Ty,
    },
    StrukLit {
        nama: String,
        medan: Vec<(String, Expr)>,
    },
    Varian {
        enumerasi: String,
        varian: String,
        muatan: Vec<Expr>,
    },
    ArrayLit(Vec<Expr>),
    /// `[nilai; n]`: `nilai` dievaluasi sekali lalu disalin `n` kali.
    Ulang {
        nilai: Box<Expr>,
        n: usize,
    },
    /// `jika k { a } lain { b }` yang dipakai sebagai nilai.
    Jika(Box<JikaNilai>),
    /// `cocok x { … }` yang dipakai sebagai nilai.
    Cocok(Box<CocokNilai>),
}

/// `jika` sebagai nilai. Rantai `selain jika` bersarang di `lain`.
#[derive(Debug)]
pub struct JikaNilai {
    pub kond: Expr,
    pub maka: Block,
    pub lain: Block,
    /// Kedua cabang hanya literal bilangan bulat, tanpa pernyataan, dan
    /// kondisinya tanpa panggilan (`jika a { 1 } lain { 2 }`).
    pub literal: bool,
}

impl JikaNilai {
    pub fn baru(kond: Expr, maka: Block, lain: Block) -> JikaNilai {
        let bulat =
            |b: &Block| b.stmts.is_empty() && b.nilai.as_ref().is_some_and(|n| n.literal_bulat());
        JikaNilai {
            literal: bulat(&maka) && bulat(&lain) && kond.tanpa_panggilan(),
            kond,
            maka,
            lain,
        }
    }
}

/// `cocok` sebagai nilai.
#[derive(Debug)]
pub struct CocokNilai {
    pub nilai: Expr,
    pub kasus: Vec<Kasus>,
    pub lainnya: Option<Block>,
    pub span: Span,
}

impl CocokNilai {
    /// Blok semua kasus, lalu `lainnya`.
    pub fn blok(&self) -> impl Iterator<Item = &Block> {
        self.kasus.iter().map(|k| &k.badan).chain(&self.lainnya)
    }
}

#[derive(Debug, Default)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    /// Nilai blok: hanya ada di cabang `jika`/`cocok` yang dipakai sebagai
    /// nilai. `None` di cabang seperti itu berarti blok tidak pernah sampai
    /// ujung (`kembali`, `henti`, `gagal(…)`), atau galat.
    pub nilai: Option<Box<Expr>>,
    /// Tipe nilainya bebas mengikuti cabang lain: literal bilangan bulat atau
    /// `daftar()`.
    pub literal: bool,
    pub span: Span,
}

/// Benar bila `f` benar untuk salah satu pernyataan ini, untuk pernyataan
/// yang bersarang di dalamnya, atau di cabang `jika`/`cocok` yang hasilnya
/// disimpan: semua tempat yang boleh memuat `kembali`, `henti`, dan `lanjut`.
pub fn ada_pernyataan(stmts: &[Stmt], f: &dyn Fn(&Stmt) -> bool) -> bool {
    fn di_blok(b: &Block, f: &dyn Fn(&Stmt) -> bool) -> bool {
        ada_pernyataan(&b.stmts, f) || b.nilai.as_ref().is_some_and(|n| di_cabang(n, f))
    }
    fn di_cabang(e: &Expr, f: &dyn Fn(&Stmt) -> bool) -> bool {
        let mut ada = false;
        e.cabang(&mut |b| ada = ada || di_blok(b, f));
        ada
    }
    stmts.iter().any(|s| {
        let mut ada = f(s) || s.percabangan_disimpan().is_some_and(|e| di_cabang(e, f));
        s.blok_langsung(&mut |b| ada = ada || di_blok(b, f));
        ada
    })
}

impl Block {
    /// Blok ini tidak menentukan tipe hasil percabangannya: nilainya mengikuti
    /// cabang lain, atau tidak ada.
    pub fn bebas_tipe(&self) -> bool {
        self.literal || self.nilai.is_none()
    }
}

#[derive(Debug)]
pub enum Stmt {
    Ikat {
        tetap: bool,
        nama: String,
        ty: Option<Ty>,
        nilai: Expr,
        span: Span,
    },
    Tugas {
        target: Expr,
        nilai: Expr,
        span: Span,
    },
    Jika {
        kond: Expr,
        maka: Block,
        lain: Option<Block>,
        span: Span,
    },
    Selama {
        kond: Expr,
        invarian: Vec<Expr>,
        badan: Block,
        span: Span,
    },
    UntukRentang {
        nama: String,
        dari: Expr,
        sampai: Expr,
        inklusif: bool,
        badan: Block,
        span: Span,
    },
    UntukIsi {
        nama: String,
        wadah: Expr,
        badan: Block,
        span: Span,
    },
    Kembali(Option<Expr>, Span),
    Tegas {
        kond: Expr,
        /// Ekspresi `teks` yang dievaluasi hanya bila kondisinya salah.
        pesan: Option<Expr>,
        span: Span,
    },
    Ekspresi(Expr),
    Henti(Span),
    Lanjut(Span),
    Blok(Block),
    Takaman(Block),
    Cocok {
        nilai: Expr,
        kasus: Vec<Kasus>,
        lainnya: Option<Block>,
        span: Span,
    },
}

impl Stmt {
    /// Ekspresi milik pernyataan ini sendiri, tanpa isi blok di dalamnya.
    /// Tanpa `_`: pernyataan baru yang lupa ditelusuri menjadi galat kompilasi.
    pub fn ekspresi_langsung<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        match self {
            Stmt::Ikat { nilai: e, .. }
            | Stmt::Jika { kond: e, .. }
            | Stmt::UntukIsi { wadah: e, .. }
            | Stmt::Cocok { nilai: e, .. }
            | Stmt::Kembali(Some(e), _)
            | Stmt::Ekspresi(e) => f(e),
            Stmt::Selama { kond, invarian, .. } => {
                f(kond);
                invarian.iter().for_each(f);
            }
            Stmt::Tegas { kond, pesan, .. } => {
                f(kond);
                pesan.iter().for_each(f);
            }
            Stmt::Tugas {
                target: a,
                nilai: b,
                ..
            }
            | Stmt::UntukRentang {
                dari: a, sampai: b, ..
            } => {
                f(a);
                f(b);
            }
            Stmt::Kembali(None, _)
            | Stmt::Henti(_)
            | Stmt::Lanjut(_)
            | Stmt::Blok(_)
            | Stmt::Takaman(_) => {}
        }
    }

    /// `jika`/`cocok` yang hasilnya langsung disimpan atau dikembalikan
    /// pernyataan ini. Hanya cabangnya yang boleh keluar lewat `kembali`,
    /// `henti`, atau `lanjut`.
    pub fn percabangan_disimpan(&self) -> Option<&Expr> {
        match self {
            Stmt::Ikat { nilai: e, .. }
            | Stmt::Tugas { nilai: e, .. }
            | Stmt::Kembali(Some(e), _) => {
                matches!(e.kind, ExprKind::Jika(_) | ExprKind::Cocok(_)).then_some(e)
            }
            _ => None,
        }
    }

    /// Blok yang langsung dimiliki pernyataan ini.
    pub fn blok_langsung<'a>(&'a self, f: &mut dyn FnMut(&'a Block)) {
        match self {
            Stmt::Jika { maka, lain, .. } => {
                f(maka);
                lain.iter().for_each(f);
            }
            Stmt::Selama { badan: b, .. }
            | Stmt::UntukRentang { badan: b, .. }
            | Stmt::UntukIsi { badan: b, .. }
            | Stmt::Blok(b)
            | Stmt::Takaman(b) => f(b),
            Stmt::Cocok { kasus, lainnya, .. } => {
                kasus.iter().for_each(|k| f(&k.badan));
                lainnya.iter().for_each(f);
            }
            Stmt::Ikat { .. }
            | Stmt::Tugas { .. }
            | Stmt::Kembali(..)
            | Stmt::Tegas { .. }
            | Stmt::Ekspresi(_)
            | Stmt::Henti(_)
            | Stmt::Lanjut(_) => {}
        }
    }
}

#[derive(Debug)]
pub struct Kasus {
    pub id: u32,
    pub pola: Pola,
    pub badan: Block,
    pub span: Span,
}

#[derive(Debug)]
pub struct Pola {
    pub jenis: JenisPola,
    pub span: Span,
}

#[derive(Debug)]
pub enum JenisPola {
    /// `_`: apa pun.
    Abai,
    /// `x`: nama untuk isinya, atau varian tanpa kurung bila isinya enumerasi
    /// yang punya varian senama. Pemeriksa yang membedakannya.
    Nama(String),
    /// `A(p, …)` atau `E::A`. `isi` kosong: muatannya diabaikan.
    Varian {
        enumerasi: Option<String>,
        nama: String,
        isi: Vec<Pola>,
    },
    Bulat(i64),
    Huruf(u8),
    Log(bool),
    Teks(String),
}

#[derive(Debug)]
pub struct Param {
    pub nama: String,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Debug)]
pub struct Fungsi {
    pub nama: String,
    /// Berkas sumber tempat deklarasi ditulis (untuk diagnostik modul).
    pub berkas: String,
    /// Indeks berkas itu di [`Prog::berkas`].
    pub modul: u32,
    pub params: Vec<Param>,
    pub hasil: Ty,
    pub perlu: Vec<Expr>,
    pub jamin: Vec<Expr>,
    pub badan: Block,
    pub span: Span,
    pub luar: bool,
}

#[derive(Debug)]
pub struct Struk {
    pub nama: String,
    pub berkas: String,
    pub medan: Vec<Param>,
    pub span: Span,
}

#[derive(Debug)]
pub struct Enumerasi {
    pub nama: String,
    pub berkas: String,
    pub varian: Vec<Varian>,
    pub span: Span,
}

#[derive(Debug)]
pub struct Varian {
    pub nama: String,
    pub muatan: Vec<Ty>,
    pub span: Span,
}

#[derive(Debug)]
pub struct Alias {
    pub nama: String,
    pub berkas: String,
    pub ty: Ty,
    pub span: Span,
}

/// `impor "geometri"`, `impor "geometri" sebagai g`, atau
/// `impor luas, Titik dari "geometri"`.
#[derive(Debug)]
pub struct Impor {
    /// Nama berkas seperti ditulis, relatif terhadap berkas yang mengimpor.
    pub nama: String,
    /// Letak nama berkasnya.
    pub span: Span,
    pub bentuk: BentukImpor,
}

#[derive(Debug)]
pub enum BentukImpor {
    /// Semua nama terlihat, juga lewat `geometri::nama`.
    Semua,
    /// Hanya lewat `g::nama`.
    Sebagai(String, Span),
    /// Hanya nama yang disebut.
    Pilih(Vec<NamaImpor>),
}

/// Satu nama di `impor … dari`.
#[derive(Debug)]
pub struct NamaImpor {
    pub nama: String,
    /// Nama di berkas pengimpor; berbeda bila ditulis `luas sebagai l`.
    pub lokal: String,
    pub span: Span,
}

impl Impor {
    /// Nama untuk `modul::nama`: yang ditulis setelah `sebagai`, atau nama
    /// berkasnya. `None` bila tidak ada, atau nama berkasnya bukan nama yang
    /// sah.
    pub fn modul(&self) -> Option<&str> {
        match &self.bentuk {
            BentukImpor::Semua => nama_modul(&self.nama),
            BentukImpor::Sebagai(n, _) => Some(n),
            BentukImpor::Pilih(_) => None,
        }
    }
}

/// Nama berkas tanpa direktori dan ekstensi, bila sah sebagai nama.
pub fn nama_modul(jalur: &str) -> Option<&str> {
    let nama = std::path::Path::new(jalur).file_stem()?.to_str()?;
    crate::sintaks::lex::nama_sah(nama).then_some(nama)
}

#[derive(Debug, Default)]
pub struct Prog {
    pub fungsi: Vec<Fungsi>,
    pub struk: Vec<Struk>,
    pub enumerasi: Vec<Enumerasi>,
    pub alias: Vec<Alias>,
    pub impor: Vec<Impor>,
    /// Nama berkas untuk galat runtime, relatif terhadap berkas utama yang ada
    /// di indeks 0.
    pub berkas: Vec<String>,
}

/// Bit untuk nomor baris di [`letak`]; sisanya nomor modul.
pub const BIT_BARIS: u32 = 22;

/// Baris `span` dan berkasnya dalam satu angka positif `i32`, untuk galat
/// runtime. Di berkas utama sama dengan nomor barisnya; baris yang tidak muat
/// menjadi 0 dan tidak disebut.
pub fn letak(modul: u32, span: Span) -> u32 {
    let baris = Some(span.baris).filter(|b| b >> BIT_BARIS == 0);
    modul << BIT_BARIS | baris.unwrap_or(0)
}
