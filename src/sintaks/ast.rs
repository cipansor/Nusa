//! Pohon sintaks abstrak bahasa NUSA.

use std::collections::HashMap;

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
    Ref { ubah: bool, dalam: Box<Ty> },
    Daftar(Box<Ty>), // Daftar<T>
    Nama(String),    // struk / enumerasi
}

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

#[derive(Clone, Debug)]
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
            ExprKind::Panggil { .. } => false,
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
            ExprKind::Varian { muatan, .. } => muatan.iter().all(|m| m.tanpa_panggilan()),
            ExprKind::ArrayLit(isi) => isi.iter().all(Expr::tanpa_panggilan),
        }
    }

    /// Panggil `f` untuk ekspresi ini dan semua anaknya. Kedalaman ekspresi
    /// dibatasi pengurai, jadi rekursi aman.
    pub fn telusuri<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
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
                a.telusuri(f);
                b.telusuri(f);
            }
            ExprKind::Potong {
                dasar,
                dari,
                sampai,
                ..
            } => {
                dasar.telusuri(f);
                dari.iter().chain(sampai).for_each(|x| x.telusuri(f));
            }
            ExprKind::Uner(_, a)
            | ExprKind::Medan { dasar: a, .. }
            | ExprKind::Alamat { dasar: a, .. }
            | ExprKind::Sebagai { nilai: a, .. }
            | ExprKind::Ulang { nilai: a, .. } => a.telusuri(f),
            ExprKind::Panggil { args, .. } | ExprKind::ArrayLit(args) => {
                args.iter().for_each(|x| x.telusuri(f))
            }
            ExprKind::StrukLit { medan, .. } => medan.iter().for_each(|(_, m)| m.telusuri(f)),
            ExprKind::Varian { muatan, .. } => muatan.iter().for_each(|m| m.telusuri(f)),
        }
    }
}

#[derive(Clone, Debug)]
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
        muatan: Option<Box<Expr>>,
    },
    ArrayLit(Vec<Expr>),
    /// `[nilai; n]`: `nilai` dievaluasi sekali lalu disalin `n` kali.
    Ulang {
        nilai: Box<Expr>,
        n: usize,
    },
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub span: Span,
}

#[derive(Clone, Debug)]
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

#[derive(Clone, Debug)]
pub struct Kasus {
    pub varian: String,
    pub ikat: Option<String>,
    pub badan: Block,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub nama: String,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Fungsi {
    pub nama: String,
    /// Berkas sumber tempat deklarasi ditulis (untuk diagnostik modul).
    pub berkas: String,
    pub params: Vec<Param>,
    pub hasil: Ty,
    pub perlu: Vec<Expr>,
    pub jamin: Vec<Expr>,
    pub badan: Block,
    pub span: Span,
    pub luar: bool,
}

#[derive(Clone, Debug)]
pub struct Struk {
    pub nama: String,
    pub berkas: String,
    pub medan: Vec<Param>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Enumerasi {
    pub nama: String,
    pub berkas: String,
    pub varian: Vec<String>,
    /// Tipe muatan tiap varian; varian tanpa muatan tidak ada di peta ini.
    pub muatan: HashMap<String, Ty>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Alias {
    pub nama: String,
    pub berkas: String,
    pub ty: Ty,
    pub span: Span,
}

/// `impor "modul"` beserta lokasinya, untuk diagnostik modul yang hilang.
#[derive(Clone, Debug)]
pub struct Impor {
    pub nama: String,
    pub span: Span,
}

#[derive(Clone, Debug, Default)]
pub struct Prog {
    pub fungsi: Vec<Fungsi>,
    pub struk: Vec<Struk>,
    pub enumerasi: Vec<Enumerasi>,
    pub alias: Vec<Alias>,
    pub impor: Vec<Impor>,
}
