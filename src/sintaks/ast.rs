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
    /// `Peta<K, V>`: nilai menurut kuncinya.
    Peta(Box<Ty>, Box<Ty>),
    /// `Himpunan<T>`: tiap nilai paling banyak sekali.
    Himpunan(Box<Ty>),
    /// Nilai fungsi: `fungsi(A, B) -> C`.
    Fungsi(Box<TipeFungsi>),
    /// Struk atau enumerasi. Yang generik ditulis lengkap dengan isinya:
    /// `Kotak<bil>`.
    Nama(String),
    /// Parameter tipe `T` milik deklarasi generik.
    Param(String),
    /// `Kotak<T>` yang masih memuat parameter tipe. Yang isinya sudah pasti
    /// berupa [`Ty::Nama`].
    Terap(String, Vec<Ty>),
    /// Ekspresi yang sudah dilaporkan galat, lihat [`SEBUTAN_GALAT`].
    Galat,
}

/// Cara memegang nilai fungsi.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pegang {
    /// `fungsi(…)`: memiliki yang ditangkapnya, jadi boleh disimpan dan
    /// dikembalikan. Isinya tidak pernah berubah, dan menyalinnya murah.
    Milik,
    /// `&fungsi(…)`: hanya dipinjam, dan boleh membaca variabel di sekitarnya.
    Baca,
    /// `&ubah fungsi(…)`: hanya dipinjam, dan boleh juga mengubah variabel di
    /// sekitarnya, jadi hanya satu yang memegangnya.
    Ubah,
}

/// Tipe nilai fungsi. Pinjaman ke nilai fungsi yang menangkap pinjaman adalah
/// jenis tersendiri, bukan [`Ty::Ref`]: membaca isi `&T` menyalinnya, sedangkan
/// yang dipinjam di sini tidak boleh lolos dari panggilannya.
#[derive(Clone, Debug, PartialEq)]
pub struct TipeFungsi {
    pub pegang: Pegang,
    pub params: Vec<Ty>,
    pub hasil: Ty,
}

impl TipeFungsi {
    /// Bentuknya sama, tanpa memandang cara memegangnya.
    pub fn sebentuk(&self, lain: &TipeFungsi) -> bool {
        self.params == lain.params && self.hasil == lain.hasil
    }
}

/// Sebutan [`Ty::Galat`]. Pesan yang memuatnya hanya akibat dari galat lain,
/// jadi analisis tidak menampilkannya.
pub const SEBUTAN_GALAT: &str = "\u{1}galat";

/// Mengawali sebutan [`Ty::Param`], supaya `Kotak<T>` milik sebuah deklarasi
/// generik tidak tertukar dengan `Kotak<T>` untuk struk yang bernama `T`.
/// Dihapus dari pesan galat sebelum ditampilkan.
pub const TANDA_PARAM: char = '\u{2}';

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
            | Ty::Param(_)
            | Ty::Ref { .. }
            // Irisan hanya-baca dan tidak memiliki memorinya, jadi menyalinnya
            // aman; ia juga tidak dapat lolos dari bingkai pemiliknya.
            | Ty::Irisan(_)
            // Yang memiliki tangkapannya dibagi bersama, bukan disalin.
            | Ty::Fungsi(_) => true,
            Ty::Array(dalam, _) => dalam.boleh_salin(),
            Ty::Daftar(_) | Ty::Peta(..) | Ty::Himpunan(_) | Ty::Nama(_) | Ty::Terap(..) => false,
        }
    }

    /// `Daftar`, `Peta`, atau `Himpunan`: memiliki isinya di heap.
    pub fn wadah(&self) -> bool {
        matches!(self, Ty::Daftar(_) | Ty::Peta(..) | Ty::Himpunan(_))
    }

    /// `Peta` atau `Himpunan`: isinya dicari menurut kunci. Hasilnya tipe
    /// kunci, dan tipe nilai bila ada.
    pub fn berkunci(&self) -> Option<(&Ty, Option<&Ty>)> {
        match self {
            Ty::Peta(k, v) => Some((k, Some(v))),
            Ty::Himpunan(k) => Some((k, None)),
            _ => None,
        }
    }

    /// Benar bila `f` benar untuk tipe ini atau tipe di dalamnya.
    pub fn ada(&self, f: &dyn Fn(&Ty) -> bool) -> bool {
        f(self)
            || match self {
                Ty::Array(d, _)
                | Ty::Irisan(d)
                | Ty::Daftar(d)
                | Ty::Himpunan(d)
                | Ty::Ref { dalam: d, .. } => d.ada(f),
                Ty::Peta(k, v) => k.ada(f) || v.ada(f),
                Ty::Terap(_, isi) => isi.iter().any(|t| t.ada(f)),
                Ty::Fungsi(t) => t.params.iter().any(|t| t.ada(f)) || t.hasil.ada(f),
                _ => false,
            }
    }

    /// Nama tipe generik yang diberi isi: `Kotak<bil, teks>`.
    pub fn nama_terap(dasar: &str, isi: &[Ty]) -> String {
        let isi: Vec<String> = isi.iter().map(Ty::sebutan).collect();
        format!("{dasar}<{}>", isi.join(", "))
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
                let tanda = if *ubah { "&ubah " } else { "&" };
                match **dalam {
                    // Pinjaman ke tempat yang berisi nilai fungsi.
                    Ty::Fungsi(_) => format!("{tanda}({})", dalam.sebutan()),
                    _ => format!("{tanda}{}", dalam.sebutan()),
                }
            }
            Ty::Fungsi(t) => {
                let tanda = match t.pegang {
                    Pegang::Milik => "",
                    Pegang::Baca => "&",
                    Pegang::Ubah => "&ubah ",
                };
                let params: Vec<String> = t.params.iter().map(Ty::sebutan).collect();
                let hasil = match t.hasil {
                    Ty::Kosong => String::new(),
                    _ => format!(" -> {}", t.hasil.sebutan()),
                };
                format!("{tanda}fungsi({}){hasil}", params.join(", "))
            }
            Ty::Daftar(t) => format!("Daftar<{}>", t.sebutan()),
            Ty::Peta(k, v) => format!("Peta<{}, {}>", k.sebutan(), v.sebutan()),
            Ty::Himpunan(t) => format!("Himpunan<{}>", t.sebutan()),
            Ty::Nama(n) => n.clone(),
            Ty::Param(n) => format!("{TANDA_PARAM}{n}"),
            Ty::Terap(n, isi) => Ty::nama_terap(n, isi),
            Ty::Galat => SEBUTAN_GALAT.into(),
        }
    }
}

/// Bawaan yang membuat wadah kosong; tipenya mengikuti konteks.
pub fn wadah_kosong(nama: &str) -> bool {
    nama == "daftar" || nama == PETA_BARU || nama == HIMPUNAN_BARU
}

/// `peta()` dan `himpunan()` bawaan. Kedua namanya boleh dipakai fungsi buatan
/// sendiri, jadi [`crate::ruang`] menandai yang bawaan dengan kurungnya.
pub const PETA_BARU: &str = "peta()";
pub const HIMPUNAN_BARU: &str = "himpunan()";

/// `lama(x)` bawaan: isi parameter `&ubah x` saat fungsinya dipanggil. Seperti
/// `peta()`, fungsi buatan sendiri yang bernama sama didahulukan.
pub const LAMA: &str = "lama()";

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
            ExprKind::Panggil { .. }
            | ExprKind::PanggilNilai { .. }
            | ExprKind::Closure(_)
            | ExprKind::Jika(_)
            | ExprKind::Cocok(_) => false,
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

    /// `daftar()`, `peta()`, atau `himpunan()`.
    pub fn wadah_kosong(&self) -> bool {
        matches!(&self.kind, ExprKind::Panggil { nama, args, .. } if wadah_kosong(nama) && args.is_empty())
    }

    /// Tipenya mengikuti konteks: literal bilangan bulat, `daftar()`,
    /// `peta()`, atau `himpunan()`.
    pub fn ikut_konteks(&self) -> bool {
        self.literal_bulat() || self.wadah_kosong()
    }

    /// Nilai cabang yang tidak menentukan tipe percabangannya.
    pub fn tipe_bebas(&self) -> bool {
        match &self.kind {
            ExprKind::Jika(p) => p.maka.bebas_tipe() && p.lain.bebas_tipe(),
            ExprKind::Cocok(p) => p.blok().all(Block::bebas_tipe),
            _ => self.ikut_konteks(),
        }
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
    /// cabang `jika`/`cocok` atau badan closure: bloknya diserahkan ke `blok`.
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
            ExprKind::PanggilNilai { fungsi, args } => {
                fungsi.telusuri_dangkal(f, blok);
                args.iter().for_each(|x| x.telusuri_dangkal(f, blok));
            }
            ExprKind::Closure(c) => blok(&c.badan),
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
        /// Nama seperti ditulis, bila di sini juga ada variabel bernama itu:
        /// yang dipanggil variabelnya bila berisi fungsi.
        lokal: Option<Box<str>>,
        args: Vec<Expr>,
    },
    /// Memanggil hasil sebuah ekspresi: `d[0](x)`, `(s.f)(x)`.
    PanggilNilai {
        fungsi: Box<Expr>,
        args: Vec<Expr>,
    },
    /// `|a, b| a + b`.
    Closure(Box<Closure>),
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

/// Fungsi tanpa nama yang ditulis di tempat ia dipakai.
#[derive(Debug)]
pub struct Closure {
    pub params: Vec<ParamClosure>,
    /// Tipe hasil yang ditulis sesudah `->`.
    pub hasil: Option<Ty>,
    /// `nilai`-nya hasil closure ini.
    pub badan: Block,
}

#[derive(Clone, Debug)]
pub struct ParamClosure {
    pub nama: String,
    pub ty: Option<Ty>,
    pub span: Span,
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
    /// Nilai blok: hanya ada di badan closure dan di cabang `jika`/`cocok`
    /// yang dipakai sebagai nilai. `None` di cabang seperti itu berarti blok
    /// tidak pernah sampai ujung (`kembali`, `henti`, `gagal(…)`), atau galat.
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
        /// Berlaku untuk nilai `nama` di awal setiap putaran, dan untuk nilai
        /// sesudah putaran terakhir.
        invarian: Vec<Expr>,
        badan: Block,
        span: Span,
    },
    UntukIsi {
        nama: String,
        /// `untuk k, v dalam p`: nilai di kunci `k`. Atas wadah lain, `nama`
        /// letaknya (dari 0) dan `kedua` elemennya.
        kedua: Option<String>,
        wadah: Expr,
        /// Tidak dapat menyebut kedua nama itu: sesudah loop tidak ada
        /// elemennya.
        invarian: Vec<Expr>,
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
            | Stmt::Cocok { nilai: e, .. }
            | Stmt::Kembali(Some(e), _)
            | Stmt::Ekspresi(e) => f(e),
            Stmt::Selama { kond, invarian, .. }
            | Stmt::UntukIsi {
                wadah: kond,
                invarian,
                ..
            } => {
                f(kond);
                invarian.iter().for_each(f);
            }
            Stmt::UntukRentang {
                dari,
                sampai,
                invarian,
                ..
            } => {
                f(dari);
                f(sampai);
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

#[derive(Clone, Debug)]
pub struct Pola {
    pub jenis: JenisPola,
    pub span: Span,
}

#[derive(Clone, Debug)]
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

/// Parameter tipe terbanyak satu deklarasi.
pub const PARAM_TIPE_MAKS: usize = 8;

/// `T` di `fungsi f<T>(…)`.
#[derive(Clone, Debug)]
pub struct ParamTipe {
    pub nama: String,
    pub span: Span,
}

#[derive(Debug)]
pub struct Fungsi {
    pub nama: String,
    /// Kosong untuk fungsi biasa.
    pub generik: Vec<ParamTipe>,
    /// Nomor ekspresi pertama di fungsi ini dan nomor sesudah yang terakhir.
    /// Selisihnya sebanding dengan panjang fungsinya.
    pub nomor: (u32, u32),
    /// Berkas sumber tempat deklarasi ditulis (untuk diagnostik modul).
    pub berkas: String,
    /// Indeks berkas itu di [`Prog::berkas`].
    pub modul: u32,
    pub params: Vec<Param>,
    pub hasil: Ty,
    pub perlu: Vec<Expr>,
    pub jamin: Vec<Expr>,
    /// Ukuran yang mengecil pada setiap panggilan rekursif, dibandingkan
    /// menurut urutan leksikografis. Kosong bila tidak ditulis.
    pub susut: Vec<Expr>,
    pub badan: Block,
    pub span: Span,
    pub luar: bool,
    /// `lemma`: dibuktikan verifier dan tidak pernah dijalankan.
    pub lemma: bool,
}

#[derive(Debug)]
pub struct Struk {
    pub nama: String,
    pub generik: Vec<ParamTipe>,
    pub berkas: String,
    pub medan: Vec<Param>,
    pub span: Span,
}

#[derive(Debug)]
pub struct Enumerasi {
    pub nama: String,
    pub generik: Vec<ParamTipe>,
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

/// `nama` adalah tipe generik `dasar` yang diberi `isi`.
#[derive(Clone, Debug)]
pub struct Terapan {
    pub nama: String,
    pub dasar: String,
    pub isi: Vec<Ty>,
}

/// Panjang terbesar nama tipe generik beserta isinya. Tipe yang terus
/// membesar (`f` memanggil dirinya dengan `Kotak<T>`) berhenti di sini.
pub const NAMA_TERAP_MAKS: usize = 512;

#[derive(Debug, Default)]
pub struct Prog {
    pub fungsi: Vec<Fungsi>,
    pub struk: Vec<Struk>,
    pub enumerasi: Vec<Enumerasi>,
    pub alias: Vec<Alias>,
    pub impor: Vec<Impor>,
    /// Tipe generik yang isinya sudah pasti, seperti ditulis di sumber.
    pub terapan: Vec<Terapan>,
    /// Nama berkas untuk galat runtime, relatif terhadap berkas utama yang ada
    /// di indeks 0.
    pub berkas: Vec<String>,
}

impl Prog {
    /// Ada deklarasi yang punya parameter tipe.
    pub fn ada_generik(&self) -> bool {
        self.fungsi.iter().any(|f| !f.generik.is_empty())
            || self.struk.iter().any(|s| !s.generik.is_empty())
            || self.enumerasi.iter().any(|e| !e.generik.is_empty())
    }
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
