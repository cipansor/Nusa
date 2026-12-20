//! Analisis semantik: keamanan tipe, mutabilitas, kepemilikan (move),
//! dan peminjaman (borrow). Semua galat diberi kode dan lokasi.

use crate::diag::Diagnostik;
use crate::sintaks::ast::*;
use crate::sintaks::lex::KATA_KUNCI;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug)]
pub struct Sig {
    pub params: Vec<Ty>,
    pub hasil: Ty,
}

#[derive(Clone, Debug)]
pub struct StrukInfo {
    pub medan: Vec<(String, Ty)>,
    pub indeks: HashMap<String, usize>,
}

#[derive(Clone, Debug)]
pub struct EnumInfo {
    pub varian: Vec<String>,
    pub muatan: HashMap<String, Ty>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Panggilan {
    Fungsi(String),
    Bawaan(String),
}

pub struct Sema {
    pub diag: Vec<Diagnostik>,
    pub tipe: HashMap<u32, Ty>,
    pub panggil: HashMap<u32, Panggilan>,
    pub elemen_untuk: HashMap<u32, Ty>,
    pub struk: HashMap<String, StrukInfo>,
    pub enumerasi: HashMap<String, EnumInfo>,
    /// Nama enumerasi yang sudah dideklarasikan di berkas ini, dipakai agar
    /// struk dapat merujuk enumerasi yang ditulis sesudahnya.
    enum_dikenal: HashSet<String>,
    /// Nama struk yang sudah dideklarasikan di berkas ini, untuk rujukan maju.
    struk_dikenal: HashSet<String>,
    pub sig: HashMap<String, Sig>,
    pub baatan: Vec<String>,
    /// Ekspresi yang memindahkan nilai (dipakai penafsir untuk menyamakan
    /// pengosongan sumber dengan hasil kompilasi).
    pub pindah: HashSet<u32>,
    /// Panggilan berbentuk metode (`d.tambah(x)`), bukan fungsi bawaan biasa.
    pub metode: HashSet<u32>,
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
struct Var {
    id: u64,
    ty: Ty,
    ubah: bool,
    dipindah: bool,
    /// Jalur medan yang sudah dipindah, mis. `d` atau `d.x`.
    dipindah_medan: Vec<String>,
    kedalaman: usize,
}

#[derive(Clone, Debug)]
struct Pinjaman {
    ubah: bool,
    oleh: Option<String>,
    /// Jalur yang dipinjam; kosong berarti seluruh variabel.
    jalur: String,
    kedalaman: usize,
}

#[derive(Clone, Debug)]
struct Tempat {
    id: u64,
    ty: Ty,
    ubah: bool,
    akar: String,
    /// Jalur medan relatif terhadap `akar` (kosong = seluruh variabel).
    jalur: String,
    /// Tempat ini dicapai lewat pinjaman, jadi `ubah` berasal dari jenis
    /// pinjamannya (`&` atau `&ubah`), bukan dari deklarasi variabelnya.
    lewat_ref: bool,
}

struct FungsiCtx {
    hasil: Ty,
    lingkup: Vec<HashMap<String, Var>>,
    pinjaman: HashMap<u64, Vec<Pinjaman>>,
    id_berikut: u64,
    jangan_pindah: u32,
    /// Sedang mengevaluasi dasar proyeksi (`a.b`, `a[i]`), sehingga pemeriksaan
    /// medan yang sudah dipindah dilakukan oleh simpul proyeksinya, bukan oleh
    /// pemeriksaan variabel di dasarnya.
    sebagai_dasar: u32,
    kedalaman: usize,
    dalam_selama: u32,
    dalam_jamin: bool,
    keluar_loop: Vec<KeluarLoop>,
    /// Pinjaman `&ubah` argumen yang masih "dipesan" (dua fase): bertindak
    /// sebagai pinjaman baca sampai semua argumen panggilan dievaluasi.
    dua_fase: Vec<(u64, usize, Span, String)>,
    /// Parameter mendapat id `1..=jumlah_param`; dipakai untuk memastikan
    /// irisan yang dikembalikan memang parameter, bukan memori lokal.
    jumlah_param: u64,
}

#[derive(Default)]
struct KeluarLoop {
    henti: Vec<Kepemilikan>,
    lanjut: Vec<Kepemilikan>,
}

struct ProbeLoop<'a> {
    badan: &'a Block,
    span: Span,
    kond: Option<&'a Expr>,
    invarian: &'a [Expr],
    binder: Option<(&'a str, Ty)>,
    loan: Option<(u64, String)>,
}

#[derive(Clone)]
struct Kepemilikan {
    lingkup: Vec<HashMap<String, Var>>,
    pinjaman: HashMap<u64, Vec<Pinjaman>>,
}

pub const BAWAAN: &[&str] = &[
    "cetak", "cetakln", "ctk", "tulis", "tls", "daftar", "tambah", "tmb", "panjang", "pjg",
    "ambil", "amb", "gagal", "ggl", "sisip", "ssp", "hapus", "hps",
];

/// Nama kanonik untuk sinonim fungsi bawaan (gaya PR #1/#3).
pub fn bawaan_kanonik(nama: &str) -> &str {
    match nama {
        "cetakln" | "ctk" => "cetak",
        "tls" => "tulis",
        "tmb" => "tambah",
        "pjg" => "panjang",
        "amb" => "ambil",
        "ggl" => "gagal",
        "ssp" => "sisip",
        "hps" => "hapus",
        lain => lain,
    }
}

/// Jarak edit Levenshtein untuk saran "mungkin maksud Anda".
fn jarak_edit(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    let mut cur = vec![0usize; b.len() + 1];
    for i in 1..=a.len() {
        cur[0] = i;
        for j in 1..=b.len() {
            let biaya = if a[i - 1] == b[j - 1] { 0 } else { 1 };
            cur[j] = (prev[j] + 1).min(cur[j - 1] + 1).min(prev[j - 1] + biaya);
        }
        std::mem::swap(&mut prev, &mut cur);
    }
    prev[b.len()]
}

/// Nama kandidat yang paling dekat dengan `target`, bila cukup dekat.
pub fn saran_terdekat<'a>(target: &str, kandidat: impl Iterator<Item = &'a str>) -> Option<String> {
    let mut terbaik: Option<(usize, &'a str)> = None;
    for k in kandidat {
        if k == target || k.is_empty() {
            continue;
        }
        let d = jarak_edit(target, k);
        if terbaik.map(|(bd, _)| d < bd).unwrap_or(true) {
            terbaik = Some((d, k));
        }
    }
    let (d, k) = terbaik?;
    let panjang = target.chars().count().max(k.chars().count());
    if panjang <= 2 {
        return None;
    }
    let ambang = (panjang / 3).max(1);
    if d <= ambang {
        Some(k.to_string())
    } else {
        None
    }
}

pub fn periksa(prog: &Prog, berkas: &str, boleh_takaman: bool, izinkan_ekspresi: bool) -> Sema {
    let mut s = Sema {
        diag: Vec::new(),
        tipe: HashMap::new(),
        panggil: HashMap::new(),
        elemen_untuk: HashMap::new(),
        struk: HashMap::new(),
        enumerasi: HashMap::new(),
        enum_dikenal: HashSet::new(),
        struk_dikenal: HashSet::new(),
        sig: HashMap::new(),
        baatan: BAWAAN.iter().map(|x| x.to_string()).collect(),
        pindah: HashSet::new(),
        metode: HashSet::new(),
    };
    s.daftar_deklarasi(prog, berkas);
    for f in &prog.fungsi {
        if f.luar {
            continue;
        }
        // Hanya `utama` buatan REPL yang boleh memuat ekspresi berdiri sendiri;
        // fungsi yang ditulis pengguna tetap mengikuti aturan ketat.
        let longgar = izinkan_ekspresi && f.nama == "utama";
        s.periksa_fungsi(f, asal(&f.berkas, berkas), boleh_takaman, longgar);
    }
    // Beberapa pemeriksaan (mis. tujuan penugasan, badan loop yang ditelusuri
    // ulang, atau variabel dan medannya) dapat melaporkan pesan yang sama di
    // posisi yang sama; tampilkan sekali saja.
    let mut dilihat = HashSet::new();
    s.diag
        .retain(|d| dilihat.insert((d.berkas.clone(), d.span.baris, d.span.kol, d.pesan.clone())));
    s
}

/// Argumen `&d` / `&a` (pinjaman `Daftar<T>`, larik, atau irisan) boleh
/// diteruskan ke parameter irisan `[T]`: irisan hanya-baca itu menunjuk
/// langsung ke elemen pemiliknya selama pemanggilan, tanpa salinan.
pub(crate) fn pinjaman_jadi_irisan(harap: &Ty, dapat: &Ty) -> bool {
    let (Ty::Irisan(x), Ty::Ref { dalam, .. }) = (harap, dapat) else {
        return false;
    };
    // `&d` dengan `d: &Daftar<T>` juga boleh: pinjaman bertumpuk diikuti.
    let mut t = &**dalam;
    while let Ty::Ref { dalam, .. } = t {
        t = dalam;
    }
    matches!(t, Ty::Daftar(y) | Ty::Irisan(y) | Ty::Array(y, _) if x == y)
}

/// `&d` / `&&d` yang menunjuk ke `Daftar<T>`.
fn pinjaman_daftar(t: &Ty) -> bool {
    let mut t = t;
    while let Ty::Ref { dalam, .. } = t {
        t = dalam;
    }
    matches!(t, Ty::Daftar(_))
}

/// Berkas asal deklarasi; `cadangan` dipakai bila AST dibuat tanpa berkas.
fn asal<'a>(berkas: &'a str, cadangan: &'a str) -> &'a str {
    if berkas.is_empty() {
        cadangan
    } else {
        berkas
    }
}

impl Sema {
    fn galat(&mut self, berkas: &str, span: Span, pesan: String, kode: &str) {
        self.diag.push(Diagnostik::galat(berkas, span, pesan, kode));
    }

    fn daftar_deklarasi(&mut self, prog: &Prog, berkas: &str) {
        self.enum_dikenal = prog.enumerasi.iter().map(|e| e.nama.clone()).collect();
        self.struk_dikenal = prog.struk.iter().map(|s| s.nama.clone()).collect();
        for st in &prog.struk {
            let berkas = asal(&st.berkas, berkas);
            if self.struk.contains_key(&st.nama) || self.enumerasi.contains_key(&st.nama) {
                self.galat(
                    berkas,
                    st.span,
                    format!("tipe `{}` dideklarasikan dua kali", st.nama),
                    "E0201",
                );
            }
            let mut medan = Vec::new();
            let mut indeks = HashMap::new();
            for (i, m) in st.medan.iter().enumerate() {
                if indeks.contains_key(&m.nama) {
                    self.galat(
                        berkas,
                        m.span,
                        format!("medan `{}` ganda pada struk `{}`", m.nama, st.nama),
                        "E0202",
                    );
                }
                if mengandung_pinjaman(&m.ty) {
                    self.galat(
                        berkas,
                        m.span,
                        format!(
                            "medan `{}` tidak boleh menyimpan pinjaman atau irisan pada Nusa v0.1",
                            m.nama
                        ),
                        "E0372",
                    );
                }
                indeks.insert(m.nama.clone(), i);
                medan.push((m.nama.clone(), m.ty.clone()));
            }
            self.struk
                .insert(st.nama.clone(), StrukInfo { medan, indeks });
        }
        for e in &prog.enumerasi {
            let berkas = asal(&e.berkas, berkas);
            if self.enumerasi.contains_key(&e.nama) || self.struk.contains_key(&e.nama) {
                self.galat(
                    berkas,
                    e.span,
                    format!("tipe `{}` dideklarasikan dua kali", e.nama),
                    "E0201",
                );
            }
            if e.varian.is_empty() {
                self.galat(
                    berkas,
                    e.span,
                    format!("enumerasi `{}` harus punya minimal satu varian", e.nama),
                    "E0205",
                );
            }
            let mut unik: Vec<String> = Vec::new();
            for v in &e.varian {
                if unik.contains(v) {
                    self.galat(
                        berkas,
                        e.span,
                        format!("varian `{}` ganda pada enumerasi `{}`", v, e.nama),
                        "E0206",
                    );
                }
                unik.push(v.clone());
            }
            for (v, t) in &e.muatan {
                if !e.varian.iter().any(|x| x == v) {
                    continue;
                }
                if !self.tipe_sah(t) {
                    self.galat(berkas, e.span, self.pesan_tipe("muatan varian", t), "E0203");
                } else if !Self::muatan_sah(t) {
                    self.galat(
                        berkas,
                        e.span,
                        format!(
                            "muatan varian `{}` bertipe `{}` belum didukung; gunakan bilangan, `pecah`, `log`, `huruf`, atau `teks`",
                            v,
                            t.sebutan()
                        ),
                        "E0386",
                    );
                }
            }
            self.enumerasi.insert(
                e.nama.clone(),
                EnumInfo {
                    varian: e.varian.clone(),
                    muatan: e.muatan.clone(),
                },
            );
        }
        // Semua struk dan enumerasi kini dikenal, jadi rujukan maju dan
        // kepemilikan medan dapat diperiksa dengan informasi lengkap.
        for st in &prog.struk {
            let berkas = asal(&st.berkas, berkas);
            for m in &st.medan {
                if !self.tipe_sah(&m.ty) {
                    self.galat(
                        berkas,
                        m.span,
                        self.pesan_tipe(&format!("medan `{}`", m.nama), &m.ty),
                        "E0203",
                    );
                }
                if let Ty::Array(d, _) = &m.ty {
                    if !self.boleh_salin(d) {
                        self.galat(
                            berkas,
                            m.span,
                            format!("elemen larik `{}` harus bertipe yang dapat disalin", m.nama),
                            "E0373",
                        );
                    }
                }
            }
        }
        let mut dilapor: HashSet<String> = HashSet::new();
        for nama in siklus_struk(prog) {
            if !dilapor.insert(nama.clone()) {
                continue;
            }
            let (span, berkas) = prog
                .struk
                .iter()
                .find(|s| s.nama == nama)
                .map(|s| (s.span, asal(&s.berkas, berkas)))
                .unwrap_or((Span::default(), berkas));
            self.galat(
                berkas,
                span,
                format!(
                    "struk `{}` ikut dalam siklus tipe (rekursi tak berujung)",
                    nama
                ),
                "E0204",
            );
        }
        for f in &prog.fungsi {
            let berkas = asal(&f.berkas, berkas);
            if KATA_KUNCI.iter().any(|(k, _)| k == &f.nama) {
                self.galat(
                    berkas,
                    f.span,
                    format!(
                        "`{}` adalah kata kunci, tidak boleh menjadi nama fungsi",
                        f.nama
                    ),
                    "E0207",
                );
            }
            if self.sig.contains_key(&f.nama) {
                self.galat(
                    berkas,
                    f.span,
                    format!("fungsi `{}` dideklarasikan dua kali", f.nama),
                    "E0208",
                );
            }
            if self.baatan.iter().any(|b| b == &f.nama) {
                self.galat(
                    berkas,
                    f.span,
                    format!("`{}` adalah fungsi bawaan; pilih nama lain", f.nama),
                    "E0209",
                );
            }
            for (i, p) in f.params.iter().enumerate() {
                if !self.tipe_sah(&p.ty) {
                    self.galat(
                        berkas,
                        p.span,
                        self.pesan_tipe(&format!("parameter `{}`", p.nama), &p.ty),
                        "E0203",
                    );
                }
                if f.params[..i].iter().any(|q| q.nama == p.nama) {
                    self.galat(
                        berkas,
                        p.span,
                        format!("parameter `{}` ganda", p.nama),
                        "E0210",
                    );
                }
            }
            // Irisan boleh dikembalikan hanya bila fungsi menerima irisan
            // bertipe sama: yang dikembalikan harus parameter itu sendiri
            // (diperiksa di `kembali`), jadi menunjuk ke memori pemanggil.
            let irisan_param =
                matches!(f.hasil, Ty::Irisan(_)) && f.params.iter().any(|p| p.ty == f.hasil);
            if mengandung_pinjaman(&f.hasil) && !irisan_param {
                self.galat(berkas, f.span, format!("fungsi `{}` tidak boleh mengembalikan pinjaman atau irisan pada Nusa v0.1 (hindari referensi menggantung); kembalikan larik, `Daftar<T>`, atau nilai salinan", f.nama), "E0371");
            }
            if !self.tipe_sah(&f.hasil) {
                self.galat(
                    berkas,
                    f.span,
                    self.pesan_tipe("hasil fungsi", &f.hasil),
                    "E0203",
                );
            }
            if f.hasil != Ty::Kosong && !f.luar && !selalu_kembali(&f.badan) {
                self.galat(berkas, f.span, format!("fungsi `{}` bertipe hasil `{}` tetapi tidak semua jalur berakhir dengan `kembali`", f.nama, f.hasil.sebutan()), "E0211");
            }
            self.sig.insert(
                f.nama.clone(),
                Sig {
                    params: f.params.iter().map(|p| p.ty.clone()).collect(),
                    hasil: f.hasil.clone(),
                },
            );
        }
        if !self.sig.contains_key("utama") {
            self.diag.push(Diagnostik::galat(
                berkas,
                Span::baru(1, 1, 1),
                "program tidak memiliki `fungsi utama()` sebagai titik masuk".into(),
                "E0212",
            ));
        } else if let Some(s) = self.sig.get("utama") {
            if !s.params.is_empty() {
                self.diag.push(Diagnostik::galat(
                    berkas,
                    Span::baru(1, 1, 1),
                    "`utama` tidak boleh punya parameter".into(),
                    "E0213",
                ));
            }
            if !matches!(s.hasil, Ty::Kosong | Ty::Bil) {
                self.diag.push(Diagnostik::galat(
                    berkas,
                    Span::baru(1, 1, 1),
                    "`utama` harus mengembalikan `bil` (kode keluar) atau `kosong`".into(),
                    "E0214",
                ));
            }
        }
    }

    fn tipe_sah(&self, t: &Ty) -> bool {
        self.alasan_tipe(t).is_none()
    }

    /// Mengapa sebuah tipe tidak dapat dipakai (`None` = sah). Satu sumber
    /// kebenaran untuk `tipe_sah` dan pesan galat E0203.
    fn alasan_tipe(&self, t: &Ty) -> Option<String> {
        match t {
            Ty::Array(d, _) => self.alasan_tipe(d).or_else(|| {
                (!self.boleh_salin(d) || self.memuat_heap(d)).then(|| {
                    format!(
                        "larik tidak boleh berisi `{}` yang memiliki memori heap atau tidak dapat disalin",
                        d.sebutan()
                    )
                })
            }),
            Ty::Irisan(d) => self.alasan_tipe(d).or_else(|| {
                self.memuat_heap(d).then(|| {
                    format!(
                        "irisan tidak boleh berisi `{}` yang memiliki memori heap",
                        d.sebutan()
                    )
                })
            }),
            Ty::Ref { dalam, .. } => self.alasan_tipe(dalam),
            Ty::Daftar(d) => self.alasan_tipe(d).or_else(|| {
                if self.memuat_heap(d) {
                    Some(format!(
                        "`Daftar<T>` tidak boleh berisi `{}` yang memiliki memori heap (daftar bersarang belum didukung)",
                        d.sebutan()
                    ))
                } else if mengandung_irisan(d) {
                    Some("`Daftar<T>` tidak boleh berisi irisan: irisan tidak boleh hidup lebih lama dari pemiliknya".into())
                } else if mengandung_ref_ubah(d) {
                    // Isi daftar tidak punya nama tempat, jadi pinjaman
                    // `&ubah` di dalamnya tidak dapat dilacak keeksklusifannya.
                    Some("`Daftar<T>` tidak boleh berisi pinjaman `&ubah`: keeksklusifannya tidak dapat dilacak".into())
                } else {
                    None
                }
            }),
            Ty::Nama(n) => {
                let dikenal = self.struk.contains_key(n)
                    || self.enumerasi.contains_key(n)
                    || self.enum_dikenal.contains(n)
                    || self.struk_dikenal.contains(n);
                (!dikenal).then(|| format!("tipe `{}` belum dideklarasikan", n))
            }
            _ => None,
        }
    }

    /// Pesan E0203 untuk tipe yang tidak sah; `untuk` menyebut letaknya,
    /// mis. "parameter `x`" (kosong bila jelas dari posisi galat).
    fn pesan_tipe(&self, untuk: &str, t: &Ty) -> String {
        let alasan = self
            .alasan_tipe(t)
            .unwrap_or_else(|| "tipe belum dikenal".into());
        if untuk.is_empty() {
            format!("tipe `{}` tidak dapat dipakai: {}", t.sebutan(), alasan)
        } else {
            format!(
                "tipe `{}` untuk {} tidak dapat dipakai: {}",
                t.sebutan(),
                untuk,
                alasan
            )
        }
    }

    /// Muatan enumerasi disimpan di dalam nilai enumerasi; hanya tipe salin
    /// berukuran tetap yang aman tanpa manajemen kepemilikan tambahan.
    fn muatan_sah(t: &Ty) -> bool {
        matches!(
            t,
            Ty::Bil
                | Ty::Bil32
                | Ty::Bil8
                | Ty::Nat
                | Ty::Nat8
                | Ty::Pecah
                | Ty::Log
                | Ty::Huruf
                | Ty::Teks
        )
    }

    /// Tipe yang memiliki memori heap di dalamnya (butuh pembebasan).
    fn memuat_heap(&self, t: &Ty) -> bool {
        self.memuat_heap_dalam(t, &mut HashSet::new())
    }

    fn memuat_heap_dalam(&self, t: &Ty, dilihat: &mut HashSet<String>) -> bool {
        match t {
            Ty::Daftar(_) => true,
            Ty::Nama(n) => {
                if !dilihat.insert(n.clone()) {
                    return false;
                }
                let hasil = self
                    .struk
                    .get(n)
                    .map(|s| {
                        s.medan
                            .iter()
                            .any(|(_, m)| self.memuat_heap_dalam(m, dilihat))
                    })
                    .unwrap_or(false);
                dilihat.remove(n);
                hasil
            }
            _ => false,
        }
    }

    fn boleh_salin(&self, t: &Ty) -> bool {
        self.boleh_salin_dalam(t, &mut HashSet::new())
    }

    fn boleh_salin_dalam(&self, t: &Ty, dilihat: &mut HashSet<String>) -> bool {
        match t {
            Ty::Nama(n) => {
                if let Some(e) = self.enumerasi.get(n) {
                    return e.muatan.is_empty();
                }
                if !dilihat.insert(n.clone()) {
                    return true;
                }
                let hasil = match self.struk.get(n) {
                    Some(st) => st
                        .medan
                        .iter()
                        .all(|(_, m)| self.boleh_salin_dalam(m, dilihat)),
                    None => true,
                };
                dilihat.remove(n);
                hasil
            }
            Ty::Array(d, _) => self.boleh_salin_dalam(d, dilihat),
            _ => t.boleh_salin(),
        }
    }

    fn mengandung_enum_bermuatan(&self, t: &Ty) -> bool {
        self.mengandung_enum_bermuatan_dalam(t, &mut HashSet::new())
    }

    fn mengandung_enum_bermuatan_dalam(&self, t: &Ty, dilihat: &mut HashSet<String>) -> bool {
        match t {
            Ty::Nama(n) => {
                if !dilihat.insert(n.clone()) {
                    return false;
                }
                let hasil = if let Some(e) = self.enumerasi.get(n) {
                    !e.muatan.is_empty()
                } else {
                    match self.struk.get(n) {
                        Some(st) => st
                            .medan
                            .iter()
                            .any(|(_, m)| self.mengandung_enum_bermuatan_dalam(m, dilihat)),
                        None => false,
                    }
                };
                dilihat.remove(n);
                hasil
            }
            Ty::Array(d, _) | Ty::Irisan(d) | Ty::Daftar(d) => {
                self.mengandung_enum_bermuatan_dalam(d, dilihat)
            }
            Ty::Ref { dalam, .. } => self.mengandung_enum_bermuatan_dalam(dalam, dilihat),
            _ => false,
        }
    }

    fn periksa_fungsi(
        &mut self,
        f: &Fungsi,
        berkas: &str,
        boleh_takaman: bool,
        izinkan_ekspresi: bool,
    ) {
        let mut ctx = FungsiCtx {
            hasil: f.hasil.clone(),
            lingkup: vec![HashMap::new()],
            pinjaman: HashMap::new(),
            id_berikut: 0,
            jangan_pindah: 0,
            sebagai_dasar: 0,
            kedalaman: 0,
            dalam_selama: 0,
            dalam_jamin: false,
            keluar_loop: Vec::new(),
            dua_fase: Vec::new(),
            jumlah_param: f.params.len() as u64,
        };
        for p in &f.params {
            ctx.id_berikut += 1;
            ctx.lingkup[0].insert(
                p.nama.clone(),
                Var {
                    id: ctx.id_berikut,
                    ty: p.ty.clone(),
                    ubah: p.ty.is_ubah_param(),
                    dipindah: false,
                    dipindah_medan: Vec::new(),
                    kedalaman: 0,
                },
            );
        }
        let mut cek = Pemeriksa {
            s: self,
            ctx: &mut ctx,
            berkas,
            fungsi: &f.nama,
            boleh_takaman,
            takaman: 0,
            izinkan_ekspresi,
            probe_pindah: false,
            probe_pesan: None,
            terjangkau: true,
        };
        for e in f.perlu.iter() {
            let t = cek.eks(e, None);
            if t != Ty::Log {
                cek.s.galat(
                    berkas,
                    e.span,
                    format!("`perlu` harus bertipe `log`, bukan `{}`", t.sebutan()),
                    "E0300",
                );
            }
        }
        cek.ctx.dalam_jamin = true;
        for e in f.jamin.iter() {
            let t = cek.eks(e, Some(&f.hasil));
            if t != Ty::Log {
                cek.s.galat(
                    berkas,
                    e.span,
                    format!("`jamin` harus bertipe `log`, bukan `{}`", t.sebutan()),
                    "E0300",
                );
            }
        }
        cek.ctx.dalam_jamin = false;
        cek.blok(&f.badan);
        cek.akhir_pernyataan();
    }
}

trait UbahParam {
    fn is_ubah_param(&self) -> bool;
}

impl UbahParam for Ty {
    fn is_ubah_param(&self) -> bool {
        matches!(self, Ty::Ref { ubah: true, .. })
    }
}

fn nama_tipe(t: &Ty) -> Option<&str> {
    match t {
        Ty::Nama(n) => Some(n),
        _ => None,
    }
}

/// Nama struk yang tersusun langsung (bukan lewat `Daftar`, `Irisan`, atau
/// referensi) di dalam sebuah tipe. Hanya tipe langsung yang membuat siklus
/// tata letak tak berujung.
fn kumpul_nama_langsung<'a>(t: &'a Ty, keluar: &mut Vec<&'a str>) {
    match t {
        Ty::Nama(n) => keluar.push(n),
        Ty::Array(d, _) => kumpul_nama_langsung(d, keluar),
        _ => {}
    }
}

fn siklus_struk(prog: &Prog) -> Vec<String> {
    let dikenal: HashSet<&str> = prog.struk.iter().map(|s| s.nama.as_str()).collect();
    let mut graf: HashMap<&str, Vec<&str>> = HashMap::new();
    for st in &prog.struk {
        let mut keluar = Vec::new();
        for m in &st.medan {
            kumpul_nama_langsung(&m.ty, &mut keluar);
        }
        keluar.retain(|n| dikenal.contains(n));
        graf.insert(st.nama.as_str(), keluar);
    }
    let mut warna: HashMap<&str, u8> = HashMap::new();
    let mut hasil = Vec::new();
    for st in &prog.struk {
        let mut jalur = Vec::new();
        dfs_siklus(st.nama.as_str(), &graf, &mut warna, &mut jalur, &mut hasil);
    }
    hasil
}

fn dfs_siklus<'a>(
    n: &'a str,
    graf: &HashMap<&'a str, Vec<&'a str>>,
    warna: &mut HashMap<&'a str, u8>,
    jalur: &mut Vec<&'a str>,
    hasil: &mut Vec<String>,
) {
    match warna.get(n).copied() {
        Some(1) => {
            if let Some(pos) = jalur.iter().position(|x| *x == n) {
                hasil.extend(jalur[pos..].iter().map(|x| (*x).to_string()));
            }
            return;
        }
        Some(2) => return,
        _ => {}
    }
    warna.insert(n, 1);
    jalur.push(n);
    if let Some(berikut) = graf.get(n) {
        for m in berikut {
            dfs_siklus(m, graf, warna, jalur, hasil);
        }
    }
    jalur.pop();
    warna.insert(n, 2);
}

fn mengandung_ref_ubah(t: &Ty) -> bool {
    match t {
        Ty::Ref { ubah: true, .. } => true,
        Ty::Array(d, _) => mengandung_ref_ubah(d),
        _ => false,
    }
}

fn mengandung_irisan(t: &Ty) -> bool {
    match t {
        Ty::Irisan(_) => true,
        Ty::Array(d, _) | Ty::Daftar(d) | Ty::Ref { dalam: d, .. } => mengandung_irisan(d),
        _ => false,
    }
}

/// Nilai yang menunjuk ke memori milik pihak lain: pinjaman `&`/`&ubah`
/// dan irisan `[T]`. Nilai seperti ini tidak boleh hidup lebih lama dari
/// pemiliknya, jadi tidak boleh disimpan di medan struk atau dikembalikan
/// (kecuali parameter irisan yang diteruskan kembali).
fn mengandung_pinjaman(t: &Ty) -> bool {
    match t {
        Ty::Ref { .. } | Ty::Irisan(_) => true,
        Ty::Array(d, _) | Ty::Daftar(d) => mengandung_pinjaman(d),
        _ => false,
    }
}

#[derive(Clone, Copy, Default)]
struct Alur {
    jatuh: bool,
    henti: bool,
    lanjut: bool,
    kembali: bool,
    gagal: bool,
}

fn alur_gabung(a: Alur, b: Alur) -> Alur {
    Alur {
        jatuh: a.jatuh || b.jatuh,
        henti: a.henti || b.henti,
        lanjut: a.lanjut || b.lanjut,
        kembali: a.kembali || b.kembali,
        gagal: a.gagal || b.gagal,
    }
}

fn alur_stmt(s: &Stmt) -> Alur {
    match s {
        Stmt::Kembali(..) => Alur {
            kembali: true,
            ..Default::default()
        },
        Stmt::Henti(_) => Alur {
            henti: true,
            ..Default::default()
        },
        Stmt::Lanjut(_) => Alur {
            lanjut: true,
            ..Default::default()
        },
        Stmt::Blok(b) | Stmt::Takaman(b) => alur_blok(b),
        Stmt::Jika { maka, lain, .. } => {
            let a = alur_blok(maka);
            match lain {
                Some(l) => alur_gabung(a, alur_blok(l)),
                None => alur_gabung(
                    a,
                    Alur {
                        jatuh: true,
                        ..Default::default()
                    },
                ),
            }
        }
        Stmt::Cocok { kasus, lainnya, .. } => {
            let mut a = Alur::default();
            for k in kasus {
                a = alur_gabung(a, alur_blok(&k.badan));
            }
            if let Some(l) = lainnya {
                a = alur_gabung(a, alur_blok(l));
            }
            a
        }
        Stmt::Selama { badan, .. }
        | Stmt::UntukRentang { badan, .. }
        | Stmt::UntukIsi { badan, .. } => {
            let b = alur_blok(badan);
            Alur {
                jatuh: true,
                kembali: b.kembali,
                gagal: b.gagal,
                ..Default::default()
            }
        }
        Stmt::Ekspresi(e) => match &e.kind {
            ExprKind::Panggil { nama, .. } if nama == "gagal" => Alur {
                gagal: true,
                ..Default::default()
            },
            _ => Alur {
                jatuh: true,
                ..Default::default()
            },
        },
        _ => Alur {
            jatuh: true,
            ..Default::default()
        },
    }
}

fn alur_blok(b: &Block) -> Alur {
    let mut a = Alur {
        jatuh: true,
        ..Default::default()
    };
    for s in &b.stmts {
        if !a.jatuh {
            break;
        }
        let x = alur_stmt(s);
        a.henti |= x.henti;
        a.lanjut |= x.lanjut;
        a.kembali |= x.kembali;
        a.gagal |= x.gagal;
        a.jatuh = x.jatuh;
    }
    a
}

/// Apakah blok tidak dapat mencapai ujungnya?
pub fn selalu_kembali(b: &Block) -> bool {
    !alur_blok(b).jatuh
}

struct Pemeriksa<'a> {
    s: &'a mut Sema,
    ctx: &'a mut FungsiCtx,
    berkas: &'a str,
    fungsi: &'a str,
    boleh_takaman: bool,
    takaman: u32,
    /// REPL memperbolehkan ekspresi berdiri sendiri (nilainya dicetak).
    izinkan_ekspresi: bool,
    probe_pindah: bool,
    probe_pesan: Option<String>,
    /// Pernyataan saat ini masih dapat dicapai dari awal blok.
    terjangkau: bool,
}

impl Pemeriksa<'_> {
    fn galat(&mut self, span: Span, pesan: String, kode: &str) {
        if self.probe_pindah {
            if !self.terjangkau {
                return;
            }
            if kode == "E0320" && self.probe_pesan.is_none() {
                self.probe_pesan = Some(pesan);
            }
            return;
        }
        if !self.terjangkau && matches!(kode, "E0320" | "E0321" | "E0331") {
            return;
        }
        self.s.galat(self.berkas, span, pesan, kode);
    }

    fn galat_saran(&mut self, span: Span, pesan: String, kode: &str, saran: String) {
        if self.probe_pindah {
            self.galat(span, pesan, kode);
            return;
        }
        self.galat(span, pesan, kode);
        if let Some(d) = self.s.diag.last_mut() {
            d.saran = Some(saran);
        }
    }

    fn masuk(&mut self) {
        self.ctx.kedalaman += 1;
        self.ctx.lingkup.push(HashMap::new());
    }

    fn keluar(&mut self) {
        let k = self.ctx.kedalaman;
        self.ctx.lingkup.pop();
        self.ctx.kedalaman -= 1;
        for p in self.ctx.pinjaman.values_mut() {
            p.retain(|x| !(x.oleh.is_some() && x.kedalaman == k));
        }
    }

    fn cari(&self, nama: &str) -> Option<&Var> {
        for l in self.ctx.lingkup.iter().rev() {
            if let Some(v) = l.get(nama) {
                return Some(v);
            }
        }
        None
    }

    fn cari_mut(&mut self, nama: &str) -> Option<&mut Var> {
        for l in self.ctx.lingkup.iter_mut().rev() {
            if l.contains_key(nama) {
                return l.get_mut(nama);
            }
        }
        None
    }

    fn akhir_pernyataan(&mut self) {
        for p in self.ctx.pinjaman.values_mut() {
            p.retain(|x| x.oleh.is_some());
        }
    }

    fn rekam_kepemilikan(&self) -> Kepemilikan {
        Kepemilikan {
            lingkup: self.ctx.lingkup.clone(),
            pinjaman: self.ctx.pinjaman.clone(),
        }
    }

    fn pulihkan_kepemilikan(&mut self, k: &Kepemilikan) {
        self.ctx.lingkup = k.lingkup.clone();
        self.ctx.pinjaman = k.pinjaman.clone();
    }

    fn gabung_pindah(akhir: &Kepemilikan, gabungan: &mut Kepemilikan) {
        for (i, lap) in akhir.lingkup.iter().enumerate() {
            let Some(gab) = gabungan.lingkup.get_mut(i) else {
                continue;
            };
            for (nama, a) in lap {
                let Some(g) = gab.get_mut(nama) else {
                    continue;
                };
                if g.id != a.id {
                    continue;
                }
                if a.dipindah {
                    g.dipindah = true;
                    g.dipindah_medan.clear();
                } else if !g.dipindah {
                    for p in &a.dipindah_medan {
                        if !g.dipindah_medan.contains(p) {
                            g.dipindah_medan.push(p.clone());
                        }
                    }
                }
            }
        }
    }

    fn gabung_hasil(hasil: &mut Option<Kepemilikan>, state: &Kepemilikan) {
        if let Some(g) = hasil {
            Self::gabung_pindah(state, g);
        } else {
            *hasil = Some(state.clone());
        }
    }

    fn cari_lingkup<'a>(k: &'a Kepemilikan, nama: &str) -> Option<&'a Var> {
        k.lingkup.iter().rev().find_map(|l| l.get(nama))
    }

    /// Buang pengikatan yang cakupannya berakhir bersama iterasi. Hanya
    /// pengikatan dengan id yang sama dengan keadaan masuk loop yang boleh
    /// membawa status pindah ke iterasi berikutnya.
    fn proyeksi_loop(awal: &Kepemilikan, snap: &Kepemilikan) -> Kepemilikan {
        let mut hasil = awal.clone();
        for (i, lap) in awal.lingkup.iter().enumerate() {
            let Some(lap_snap) = snap.lingkup.get(i) else {
                continue;
            };
            for (nama, v) in lap {
                let Some(sv) = lap_snap.get(nama) else {
                    continue;
                };
                if sv.id != v.id {
                    continue;
                }
                if let Some(h) = hasil.lingkup.get_mut(i).and_then(|l| l.get_mut(nama)) {
                    h.dipindah = sv.dipindah;
                    h.dipindah_medan = sv.dipindah_medan.clone();
                }
            }
        }
        let mut pinjaman = awal.pinjaman.clone();
        for (id, daftar) in &snap.pinjaman {
            for p in daftar {
                let Some(oleh) = &p.oleh else {
                    continue;
                };
                let (Some(v_hasil), Some(v_snap)) = (
                    Self::cari_lingkup(&hasil, oleh),
                    Self::cari_lingkup(snap, oleh),
                ) else {
                    continue;
                };
                if v_hasil.id != v_snap.id {
                    continue;
                }
                let sudah = pinjaman.get(id).is_some_and(|d| {
                    d.iter()
                        .any(|q| q.ubah == p.ubah && q.oleh == p.oleh && q.kedalaman == p.kedalaman)
                });
                if !sudah {
                    pinjaman.entry(*id).or_default().push(p.clone());
                }
            }
        }
        hasil.pinjaman = pinjaman;
        hasil
    }

    fn periksa_pindah_loop(&mut self, awal: &Kepemilikan, p: &ProbeLoop) {
        if self.probe_pindah || !self.terjangkau {
            return;
        }
        let simpan_id = self.ctx.id_berikut;
        let simpan_jangan = self.ctx.jangan_pindah;
        let simpan_dasar = self.ctx.sebagai_dasar;
        let simpan_selama = self.ctx.dalam_selama;
        let simpan_jamin = self.ctx.dalam_jamin;
        let simpan_terjangkau = self.terjangkau;

        // Periksa badan sekali lagi dari keadaan akhir iterasi pertama. Ini
        // menangkap pemakaian nilai yang dipindahkan pada iterasi berikutnya,
        // tanpa menolak badan yang menginisialisasi ulang lebih dulu.
        self.pulihkan_kepemilikan(awal);
        self.probe_pindah = true;
        self.probe_pesan = None;
        self.terjangkau = true;
        self.masuk();
        if let Some((nama, ty)) = p.binder.clone() {
            let k = self.ctx.kedalaman;
            let id = self.id_var();
            self.ctx.lingkup.last_mut().unwrap().insert(
                nama.to_string(),
                Var {
                    id,
                    ty,
                    ubah: false,
                    dipindah: false,
                    dipindah_medan: Vec::new(),
                    kedalaman: k,
                },
            );
        }
        if let Some((id, oleh)) = p.loan.clone() {
            self.ctx.pinjaman.entry(id).or_default().push(Pinjaman {
                ubah: false,
                oleh: Some(oleh),
                jalur: String::new(),
                kedalaman: self.ctx.kedalaman,
            });
        }
        if let Some(k) = p.kond {
            self.eks(k, Some(&Ty::Log));
        }
        for inv in p.invarian {
            self.eks(inv, Some(&Ty::Log));
        }
        self.ctx.dalam_selama += 1;
        self.badan_loop(p.badan);
        self.ctx.dalam_selama -= 1;
        self.keluar();
        let pesan = self.probe_pesan.take();
        self.probe_pindah = false;

        self.pulihkan_kepemilikan(awal);
        self.ctx.id_berikut = simpan_id;
        self.ctx.jangan_pindah = simpan_jangan;
        self.ctx.sebagai_dasar = simpan_dasar;
        self.ctx.dalam_selama = simpan_selama;
        self.ctx.dalam_jamin = simpan_jamin;
        self.terjangkau = simpan_terjangkau;

        if let Some(pesan) = pesan {
            if !self.s.diag.iter().any(|d| d.kode == "E0320") {
                self.galat(
                    p.span,
                    format!(
                        "iterasi berikutnya akan memakai nilai yang sudah dipindahkan: {}",
                        pesan
                    ),
                    "E0320",
                );
            }
        }
    }

    fn selesaikan_loop(&mut self, awal: &Kepemilikan, p: &ProbeLoop, keluar: KeluarLoop) {
        let alur = alur_blok(p.badan);
        let akhir_badan = self.rekam_kepemilikan();
        let mut berikut = awal.clone();
        let mut ada_berikut = false;
        if alur.jatuh {
            berikut = akhir_badan.clone();
            ada_berikut = true;
        }
        for st in &keluar.lanjut {
            let proyeksi = Self::proyeksi_loop(awal, st);
            if ada_berikut {
                Self::gabung_pindah(&proyeksi, &mut berikut);
            } else {
                berikut = proyeksi;
                ada_berikut = true;
            }
        }

        let mut keluar_state = awal.clone();
        if alur.jatuh {
            Self::gabung_pindah(&akhir_badan, &mut keluar_state);
        }
        for st in keluar.henti.iter().chain(keluar.lanjut.iter()) {
            let proyeksi = Self::proyeksi_loop(awal, st);
            Self::gabung_pindah(&proyeksi, &mut keluar_state);
        }

        if ada_berikut {
            self.periksa_pindah_loop(&berikut, p);
        }
        self.pulihkan_kepemilikan(&keluar_state);
    }

    fn id_var(&mut self) -> u64 {
        self.ctx.id_berikut += 1;
        self.ctx.id_berikut
    }

    fn jalur_bertumpuk(a: &str, b: &str) -> bool {
        a.is_empty()
            || b.is_empty()
            || a == b
            || a.starts_with(&format!("{}.", b))
            || b.starts_with(&format!("{}.", a))
    }

    fn pinjaman_aktif(&self, id: u64, akar: &str, jalur: &str, ubah_saja: bool) -> Option<String> {
        if let Some(d) = self.ctx.pinjaman.get(&id) {
            for p in d {
                if (!ubah_saja || p.ubah) && Self::jalur_bertumpuk(&p.jalur, jalur) {
                    return Some(match (&p.oleh, p.ubah) {
                        (Some(v), true) => format!("`&ubah {}` yang disimpan di `{}`", akar, v),
                        (Some(v), false) => format!("`&{}` yang disimpan di `{}`", akar, v),
                        (None, true) => format!("`&ubah {}` sementara", akar),
                        (None, false) => format!("`&{}` sementara", akar),
                    });
                }
            }
        }
        None
    }

    /// Pinjaman baca sementara selama indeks dievaluasi agar wadah daftar
    /// tidak dipindahkan; mutasi lewat rujukan yang sudah ada tetap boleh.
    fn pinjam_baca_indeks(&mut self, t: &Ty, e: &Expr) -> (Option<Tempat>, Option<usize>) {
        let penerima = if matches!(t, Ty::Daftar(_)) {
            match &e.kind {
                ExprKind::Alamat { dasar, .. } => self.tempat(dasar),
                _ => self.tempat(e),
            }
        } else {
            None
        };
        let posisi = penerima
            .as_ref()
            .map(|p| self.ctx.pinjaman.entry(p.id).or_default().len());
        if let Some(p) = &penerima {
            let kedalaman = self.ctx.kedalaman;
            self.ctx.pinjaman.entry(p.id).or_default().push(Pinjaman {
                ubah: false,
                oleh: None,
                jalur: p.jalur.clone(),
                kedalaman,
            });
        }
        (penerima, posisi)
    }

    fn lepas_pinjam_baca(&mut self, penerima: &Option<Tempat>, posisi: Option<usize>) {
        if let (Some(p), Some(pos)) = (penerima, posisi) {
            if let Some(d) = self.ctx.pinjaman.get_mut(&p.id) {
                if pos < d.len() {
                    d.remove(pos);
                }
            }
        }
    }

    fn tempat(&mut self, e: &Expr) -> Option<Tempat> {
        match &e.kind {
            ExprKind::Var(n) => {
                let v = self.cari(n)?.clone();
                self.catat_tipe(e.id, v.ty.clone());
                Some(Tempat {
                    id: v.id,
                    ty: v.ty,
                    ubah: v.ubah,
                    akar: n.clone(),
                    jalur: String::new(),
                    lewat_ref: false,
                })
            }
            ExprKind::Medan { dasar, nama } => {
                let d = self.tempat(dasar)?;
                let (ty_dasar, ubah, lewat_ref) = match &d.ty {
                    Ty::Ref { dalam, ubah } => ((**dalam).clone(), *ubah, true),
                    lain => (lain.clone(), d.ubah, d.lewat_ref),
                };
                let nama_struk = nama_tipe(&ty_dasar)?;
                let info = self.s.struk.get(nama_struk)?;
                let idx = *info.indeks.get(nama)?;
                let ty = info.medan[idx].1.clone();
                self.catat_tipe(e.id, ty.clone());
                let jalur = if d.jalur.is_empty() {
                    nama.clone()
                } else {
                    format!("{}.{}", d.jalur, nama)
                };
                Some(Tempat {
                    id: d.id,
                    ty,
                    ubah,
                    akar: d.akar,
                    jalur,
                    lewat_ref,
                })
            }
            ExprKind::Indeks { dasar, .. } => {
                let d = self.tempat(dasar)?;
                let (wadah, ubah, lewat_ref) = match &d.ty {
                    Ty::Ref { dalam, ubah } => (&**dalam, *ubah, true),
                    lain => (lain, d.ubah, d.lewat_ref),
                };
                let ty = match wadah {
                    Ty::Array(t, _) | Ty::Irisan(t) | Ty::Daftar(t) => (**t).clone(),
                    _ => return None,
                };
                self.catat_tipe(e.id, ty.clone());
                let jalur = format!("{}[]", d.jalur);
                Some(Tempat {
                    id: d.id,
                    ty,
                    ubah,
                    akar: d.akar,
                    jalur,
                    lewat_ref,
                })
            }
            _ => None,
        }
    }

    fn tempat_tugas(&mut self, e: &Expr, konteks: &str) -> Option<Tempat> {
        let t = self.tempat(e);
        if t.is_none() {
            self.galat(
                e.span,
                format!(
                    "{} memerlukan variabel atau medan, bukan ekspresi sementara",
                    konteks
                ),
                "E0301",
            );
        }
        t
    }

    fn perlu_tempat(&mut self, e: &Expr, konteks: &str) -> Option<Tempat> {
        let t = self.tempat_tugas(e, konteks);
        if t.is_some() {
            self.periksa_indeks_tempat(e, true);
        }
        t
    }

    /// Tempat yang boleh ditulis harus mengevaluasi indeksnya, supaya
    /// metadata panggilan (dan pemindahan argumen) tidak hilang.
    fn periksa_indeks_tempat(&mut self, e: &Expr, cek_tujuan: bool) {
        match &e.kind {
            ExprKind::Indeks { dasar, indeks } => {
                self.periksa_indeks_tempat(dasar, false);
                let sebelum = if cek_tujuan { self.tempat(e) } else { None };
                let ti = self.eks(indeks, Some(&Ty::Bil));
                if !self.bulat(&ti) {
                    self.galat(
                        indeks.span,
                        format!("indeks harus bilangan bulat, bukan `{}`", ti.sebutan()),
                        "E0335",
                    );
                }
                if let Some(t) = sebelum {
                    if let Some(p) = self.cek_tempat_tujuan_terpindah(&t) {
                        self.galat(
                            e.span,
                            format!("tempat tujuan `{}` tidak lagi hidup: {}", t.akar, p),
                            "E0320",
                        );
                    }
                }
            }
            ExprKind::Medan { dasar, .. } => {
                let sebelum = if cek_tujuan { self.tempat(e) } else { None };
                self.periksa_indeks_tempat(dasar, false);
                if let Some(t) = sebelum {
                    if let Some(p) = self.cek_tempat_tujuan_terpindah(&t) {
                        self.galat(
                            e.span,
                            format!("tempat tujuan `{}` tidak lagi hidup: {}", t.akar, p),
                            "E0320",
                        );
                    }
                }
            }
            _ => {}
        }
    }

    /// Tempat tujuan harus tetap hidup setelah nilai dan indeks dievaluasi.
    /// Pemindahan tepat pada medan tujuan diperbolehkan karena penugasan
    /// mengisinya kembali; pemindahan leluhur/keturunannya tidak.
    fn cek_tempat_tujuan_terpindah(&self, t: &Tempat) -> Option<String> {
        let v = self.cari(&t.akar)?;
        if v.dipindah {
            return Some("seluruh nilai".to_string());
        }
        if t.jalur.is_empty() {
            return None;
        }
        let dasar = t.jalur.split('[').next().unwrap_or(&t.jalur);
        for p in &v.dipindah_medan {
            if p == &t.jalur {
                continue;
            }
            let konflik = p == dasar
                || p.starts_with(&format!("{}.", dasar))
                || dasar.starts_with(&format!("{}.", p));
            if konflik {
                return Some(format!("medan `{}`", p));
            }
        }
        None
    }

    fn periksa_tempat_tujuan(&mut self, t: &Tempat, span: Span) {
        if let Some(p) = self.cek_tempat_tujuan_terpindah(t) {
            self.galat(
                span,
                format!("tempat tujuan `{}` tidak lagi hidup: {}", t.akar, p),
                "E0320",
            );
        }
        if let Some(p) = self.pinjaman_aktif(t.id, &t.akar, &t.jalur, false) {
            if self.pinjaman_dari_lain(t.id) {
                self.galat(
                    span,
                    format!("tidak boleh menulis `{}` selama ada {}", t.akar, p),
                    "E0307",
                );
            }
        }
    }

    /// `Some(jejak)` bila `akar.jalur` tidak boleh dipakai karena sudah
    /// dipindah (seluruhnya, leluhurnya, atau salah satu keturunannya).
    fn cek_terpindah(&self, akar: &str, jalur: &str) -> Option<String> {
        let v = self.cari(akar)?;
        if v.dipindah {
            return Some("seluruh nilai".to_string());
        }
        if jalur.is_empty() {
            return v.dipindah_medan.first().map(|p| format!("medan `{}`", p));
        }
        for p in &v.dipindah_medan {
            let konflik = p == jalur
                || p.starts_with(&format!("{}.", jalur))
                || jalur.starts_with(&format!("{}.", p));
            if konflik {
                return Some(format!("medan `{}`", p));
            }
        }
        None
    }

    fn tandai_pindah(&mut self, akar: &str, jalur: &str) {
        if let Some(v) = self.cari_mut(akar) {
            if jalur.is_empty() {
                v.dipindah = true;
                v.dipindah_medan.clear();
            } else {
                v.dipindah_medan
                    .retain(|p| p != jalur && !p.starts_with(&format!("{}.", jalur)));
                v.dipindah_medan.push(jalur.to_string());
            }
        }
    }

    fn bersihkan_pindah(&mut self, akar: &str, jalur: &str) {
        if let Some(v) = self.cari_mut(akar) {
            if jalur.is_empty() {
                v.dipindah = false;
                v.dipindah_medan.clear();
            } else {
                v.dipindah_medan
                    .retain(|p| p != jalur && !p.starts_with(&format!("{}.", jalur)));
            }
        }
    }

    fn blok(&mut self, b: &Block) {
        self.blok_ikat(b, None);
    }

    fn badan_loop(&mut self, b: &Block) {
        let mut jatuh = self.terjangkau;
        let mut mati: Option<Kepemilikan> = None;
        for st in &b.stmts {
            if !jatuh && mati.is_none() {
                mati = Some(self.rekam_kepemilikan());
            }
            let simpan = self.terjangkau;
            self.terjangkau = jatuh;
            self.stmt(st);
            self.akhir_pernyataan();
            self.terjangkau = simpan;
            jatuh = jatuh && alur_stmt(st).jatuh;
        }
        if let Some(k) = mati {
            self.pulihkan_kepemilikan(&k);
        }
    }

    fn blok_ikat(&mut self, b: &Block, ikat: Option<(&str, Ty)>) {
        self.masuk();
        if let Some((nama, ty)) = ikat {
            let k = self.ctx.kedalaman;
            let id = self.id_var();
            self.ctx.lingkup.last_mut().unwrap().insert(
                nama.to_string(),
                Var {
                    id,
                    ty,
                    ubah: false,
                    dipindah: false,
                    dipindah_medan: Vec::new(),
                    kedalaman: k,
                },
            );
        }
        self.badan_loop(b);
        self.keluar();
    }

    fn stmt(&mut self, st: &Stmt) {
        match st {
            Stmt::Ikat {
                tetap,
                nama,
                ty,
                nilai,
                span,
            } => {
                if let Some(t) = ty {
                    if !self.s.tipe_sah(t) {
                        self.galat(*span, self.s.pesan_tipe("", t), "E0203");
                    }
                }
                let akar_awal = match &nilai.kind {
                    ExprKind::Alamat { dasar, .. } => self.tempat(dasar).map(|t| (t.id, t.akar)),
                    _ => None,
                };
                let t_nilai = self.eks(nilai, ty.as_ref());
                self.larang_salin_ubah(nilai, &t_nilai);
                if matches!(t_nilai, Ty::Ref { .. }) && !*tetap {
                    self.galat(
                        *span,
                        format!("variabel peminjam `{}` harus `tetap`", nama),
                        "E0302",
                    );
                }
                if let Some((id, _akar)) = akar_awal {
                    if let Some(daftar) = self.ctx.pinjaman.get_mut(&id) {
                        if let Some(last) = daftar.last_mut() {
                            last.oleh = Some(nama.clone());
                            last.kedalaman = self.ctx.kedalaman;
                        }
                    }
                }
                let t_final = match ty {
                    Some(t) => {
                        if !self.cocok(t, &t_nilai) {
                            self.galat(
                                nilai.span,
                                format!(
                                    "variabel `{}` bertipe `{}` tetapi nilai bertipe `{}`",
                                    nama,
                                    t.sebutan(),
                                    t_nilai.sebutan()
                                ),
                                "E0303",
                            );
                        }
                        t.clone()
                    }
                    None => {
                        if matches!(t_nilai, Ty::Kosong) {
                            self.galat(
                                *span,
                                format!("variabel `{}` tidak boleh bertipe `kosong`", nama),
                                "E0304",
                            );
                        }
                        t_nilai.clone()
                    }
                };
                if self.ctx.lingkup.last().unwrap().contains_key(nama) {
                    self.galat(
                        *span,
                        format!("`{}` sudah dideklarasikan pada blok ini", nama),
                        "E0305",
                    );
                }
                let k = self.ctx.kedalaman;
                let id = self.id_var();
                self.ctx.lingkup.last_mut().unwrap().insert(
                    nama.clone(),
                    Var {
                        id,
                        ty: t_final.clone(),
                        ubah: !*tetap,
                        dipindah: false,
                        dipindah_medan: Vec::new(),
                        kedalaman: k,
                    },
                );
            }
            Stmt::Tugas {
                target,
                nilai,
                span,
            } => {
                // Nilai dievaluasi lebih dulu (sama seperti penafsir dan
                // codegen). Indeks tujuan baru dievaluasi setelahnya, agar
                // pembacaan nilai tidak salah dianggap terjadi setelah move.
                let tempat = self.tempat_tugas(target, "penugasan");
                if let Some(t) = &tempat {
                    if !t.ubah && self.takaman == 0 {
                        let pesan = if t.lewat_ref {
                            format!(
                                "tidak dapat menulis lewat pinjaman baca `{}`; pinjam dengan `&ubah` bila perlu diubah",
                                t.akar
                            )
                        } else {
                            format!(
                                "`{}` bersifat tetap; deklarasikan dengan `ubah` bila perlu diubah",
                                t.akar
                            )
                        };
                        self.galat(*span, pesan, "E0306");
                    }
                    if let Some(p) = self.pinjaman_aktif(t.id, &t.akar, &t.jalur, false) {
                        if self.pinjaman_dari_lain(t.id) {
                            self.galat(
                                *span,
                                format!("tidak boleh menulis `{}` selama ada {}", t.akar, p),
                                "E0307",
                            );
                        }
                    }
                }
                let t_target = tempat.as_ref().map(|t| t.ty.clone()).unwrap_or_else(|| {
                    self.ctx.jangan_pindah += 1;
                    let t = self.eks(target, None);
                    self.ctx.jangan_pindah -= 1;
                    t
                });
                if matches!(t_target, Ty::Ref { .. }) {
                    self.galat(*span, "pinjaman tidak dapat dipindahkan ke variabel lain; buat pinjaman baru dengan `&`".into(), "E0370");
                }
                let t_nilai = self.eks(nilai, Some(&t_target));
                if !self.cocok(&t_target, &t_nilai) {
                    self.galat(
                        nilai.span,
                        format!(
                            "tidak dapat menugaskan `{}` ke tempat bertipe `{}`",
                            t_nilai.sebutan(),
                            t_target.sebutan()
                        ),
                        "E0308",
                    );
                }
                if let Some(t) = &tempat {
                    if !matches!(target.kind, ExprKind::Var(_)) {
                        self.periksa_indeks_tempat(target, false);
                        self.periksa_tempat_tujuan(t, *span);
                    }
                    self.bersihkan_pindah(&t.akar, &t.jalur);
                }
            }
            Stmt::Jika {
                kond, maka, lain, ..
            } => {
                let t = self.eks(kond, Some(&Ty::Log));
                if t != Ty::Log {
                    self.galat(
                        kond.span,
                        format!("kondisi `jika` harus `log`, bukan `{}`", t.sebutan()),
                        "E0309",
                    );
                }
                let dasar = self.rekam_kepemilikan();
                let mut gabungan: Option<Kepemilikan> = None;
                self.pulihkan_kepemilikan(&dasar);
                self.blok(maka);
                if alur_blok(maka).jatuh {
                    let akhir = self.rekam_kepemilikan();
                    Self::gabung_hasil(&mut gabungan, &akhir);
                }
                if let Some(l) = lain {
                    self.pulihkan_kepemilikan(&dasar);
                    self.blok(l);
                    if alur_blok(l).jatuh {
                        let akhir = self.rekam_kepemilikan();
                        Self::gabung_hasil(&mut gabungan, &akhir);
                    }
                } else {
                    Self::gabung_hasil(&mut gabungan, &dasar);
                }
                match gabungan {
                    Some(g) => self.pulihkan_kepemilikan(&g),
                    None => self.pulihkan_kepemilikan(&dasar),
                }
            }
            Stmt::Selama {
                kond,
                invarian,
                badan,
                span,
            } => {
                let t = self.eks(kond, Some(&Ty::Log));
                if t != Ty::Log {
                    self.galat(
                        kond.span,
                        format!("kondisi `selama` harus `log`, bukan `{}`", t.sebutan()),
                        "E0309",
                    );
                }
                for inv in invarian {
                    let t = self.eks(inv, Some(&Ty::Log));
                    if t != Ty::Log {
                        self.galat(
                            inv.span,
                            format!("invarian harus `log`, bukan `{}`", t.sebutan()),
                            "E0309",
                        );
                    }
                }
                let awal = self.rekam_kepemilikan();
                self.ctx.keluar_loop.push(KeluarLoop::default());
                self.ctx.dalam_selama += 1;
                self.blok(badan);
                self.ctx.dalam_selama -= 1;
                let keluar = self.ctx.keluar_loop.pop().unwrap_or_default();
                let probe = ProbeLoop {
                    badan,
                    span: *span,
                    kond: Some(kond),
                    invarian,
                    binder: None,
                    loan: None,
                };
                self.selesaikan_loop(&awal, &probe, keluar);
            }
            Stmt::UntukRentang {
                nama,
                dari,
                sampai,
                badan,
                span,
                ..
            } => {
                let td = self.eks(dari, Some(&Ty::Bil));
                let ts = self.eks(sampai, Some(&Ty::Bil));
                if !self.bulat(&td) {
                    self.galat(
                        dari.span,
                        format!(
                            "batas `untuk` harus bilangan bulat, bukan `{}`",
                            td.sebutan()
                        ),
                        "E0310",
                    );
                }
                if !self.bulat(&ts) {
                    self.galat(
                        sampai.span,
                        format!(
                            "batas `untuk` harus bilangan bulat, bukan `{}`",
                            ts.sebutan()
                        ),
                        "E0311",
                    );
                }
                let awal = self.rekam_kepemilikan();
                self.ctx.keluar_loop.push(KeluarLoop::default());
                self.masuk();
                self.ctx.dalam_selama += 1;
                let k = self.ctx.kedalaman;
                let id = self.id_var();
                self.ctx.lingkup.last_mut().unwrap().insert(
                    nama.clone(),
                    Var {
                        id,
                        ty: Ty::Bil,
                        ubah: false,
                        dipindah: false,
                        dipindah_medan: Vec::new(),
                        kedalaman: k,
                    },
                );
                self.badan_loop(badan);
                self.ctx.dalam_selama -= 1;
                self.keluar();
                let keluar = self.ctx.keluar_loop.pop().unwrap_or_default();
                let probe = ProbeLoop {
                    badan,
                    span: *span,
                    kond: None,
                    invarian: &[],
                    binder: Some((nama.as_str(), Ty::Bil)),
                    loan: None,
                };
                self.selesaikan_loop(&awal, &probe, keluar);
            }
            Stmt::UntukIsi {
                nama,
                wadah,
                badan,
                span,
            } => {
                self.ctx.jangan_pindah += 1;
                let tw = self.eks(wadah, None);
                self.ctx.jangan_pindah -= 1;
                // Pinjam wadah selama badan loop. Tanpa ini, `tambah` di badan
                // bisa merealokasi buffer sementara kode native masih memakai
                // pointer lama (use-after-free).
                let wadah_tempat = self.tempat(wadah);
                // Rujukan ke wadah (`p: &[bil; 3]`) diiterasi seperti wadahnya.
                let tw = match tw {
                    Ty::Ref { dalam, .. } => *dalam,
                    lain => lain,
                };
                let elemen = match &tw {
                    Ty::Array(t, _) => (**t).clone(),
                    Ty::Irisan(t) => (**t).clone(),
                    Ty::Daftar(t) => (**t).clone(),
                    Ty::Teks => Ty::Huruf,
                    lain => {
                        self.galat(wadah.span, format!("`untuk ... dalam ...` memerlukan larik, irisan, `teks`, atau `Daftar`, bukan `{}`", lain.sebutan()), "E0312");
                        Ty::Bil
                    }
                };
                if !self.s.boleh_salin(&elemen) {
                    self.galat(
                        wadah.span,
                        format!(
                            "elemen `{}` tidak dapat disalin; iterasi dengan indeks lalu `ambil`",
                            elemen.sebutan()
                        ),
                        "E0313",
                    );
                }
                let elemen_probe = elemen.clone();
                let loan_id = wadah_tempat.as_ref().map(|t| t.id);
                if !self.probe_pindah {
                    self.s.elemen_untuk.insert(wadah.id, elemen.clone());
                }
                let awal = self.rekam_kepemilikan();
                self.ctx.keluar_loop.push(KeluarLoop::default());
                self.masuk();
                self.ctx.dalam_selama += 1;
                if let Some(t) = wadah_tempat {
                    self.ctx.pinjaman.entry(t.id).or_default().push(Pinjaman {
                        ubah: false,
                        oleh: Some(format!("iterasi `{}`", nama)),
                        jalur: String::new(),
                        kedalaman: self.ctx.kedalaman,
                    });
                }
                let k = self.ctx.kedalaman;
                let id = self.id_var();
                self.ctx.lingkup.last_mut().unwrap().insert(
                    nama.clone(),
                    Var {
                        id,
                        ty: elemen,
                        ubah: false,
                        dipindah: false,
                        dipindah_medan: Vec::new(),
                        kedalaman: k,
                    },
                );
                self.badan_loop(badan);
                self.ctx.dalam_selama -= 1;
                self.keluar();
                let keluar = self.ctx.keluar_loop.pop().unwrap_or_default();
                let probe = ProbeLoop {
                    badan,
                    span: *span,
                    kond: None,
                    invarian: &[],
                    binder: Some((nama.as_str(), elemen_probe)),
                    loan: loan_id.map(|id| (id, format!("iterasi `{}`", nama))),
                };
                self.selesaikan_loop(&awal, &probe, keluar);
            }
            Stmt::Kembali(nilai, span) => match nilai {
                Some(e) => {
                    if self.ctx.hasil == Ty::Kosong {
                        self.galat(
                            *span,
                            format!("fungsi `{}` tidak mengembalikan nilai", self.fungsi),
                            "E0314",
                        );
                    }
                    let harap = self.ctx.hasil.clone();
                    if matches!(harap, Ty::Irisan(_)) && !self.parameter_irisan(e) {
                        self.galat(
                            e.span,
                            "irisan yang dikembalikan harus salah satu parameter irisan fungsi ini; irisan lain dapat menunjuk ke memori lokal yang hilang saat fungsi selesai".into(),
                            "E0371",
                        );
                    }
                    let t = self.eks(e, Some(&harap));
                    if !self.cocok(&self.ctx.hasil, &t) {
                        self.galat(
                            e.span,
                            format!(
                                "`kembali` mengharapkan `{}`, tetapi nilainya `{}`",
                                self.ctx.hasil.sebutan(),
                                t.sebutan()
                            ),
                            "E0315",
                        );
                    }
                }
                None => {
                    if self.ctx.hasil != Ty::Kosong {
                        self.galat(
                            *span,
                            format!(
                                "fungsi `{}` harus mengembalikan `{}`",
                                self.fungsi,
                                self.ctx.hasil.sebutan()
                            ),
                            "E0316",
                        );
                    }
                }
            },
            Stmt::Tegas { kond, .. } => {
                let t = self.eks(kond, Some(&Ty::Log));
                if t != Ty::Log {
                    self.galat(
                        kond.span,
                        format!("`tegas` memerlukan kondisi `log`, bukan `{}`", t.sebutan()),
                        "E0309",
                    );
                }
            }
            Stmt::Ekspresi(e) => {
                if self.izinkan_ekspresi {
                    // REPL hanya menampilkan nilai; jangan memindahkan kepemilikan.
                    self.ctx.jangan_pindah += 1;
                    self.eks(e, None);
                    self.ctx.jangan_pindah -= 1;
                } else {
                    let t = self.eks(e, None);
                    if t != Ty::Kosong {
                        self.galat(
                            e.span,
                            format!(
                                "ekspresi bertipe `{}` tidak dipakai; buang atau simpan ke variabel",
                                t.sebutan()
                            ),
                            "E0317",
                        );
                    }
                }
            }
            Stmt::Henti(span) => {
                if self.ctx.dalam_selama == 0 {
                    self.galat(
                        *span,
                        "`henti` hanya sah di dalam `selama` atau `untuk`".into(),
                        "E0318",
                    );
                } else if !self.probe_pindah && self.terjangkau {
                    let snap = self.rekam_kepemilikan();
                    if let Some(k) = self.ctx.keluar_loop.last_mut() {
                        k.henti.push(snap);
                    }
                }
            }
            Stmt::Lanjut(span) => {
                if self.ctx.dalam_selama == 0 {
                    self.galat(
                        *span,
                        "`lanjut` hanya sah di dalam `selama` atau `untuk`".into(),
                        "E0318",
                    );
                } else if !self.probe_pindah && self.terjangkau {
                    let snap = self.rekam_kepemilikan();
                    if let Some(k) = self.ctx.keluar_loop.last_mut() {
                        k.lanjut.push(snap);
                    }
                }
            }
            Stmt::Cocok {
                nilai,
                kasus,
                lainnya,
                span,
            } => {
                let t = self.eks(nilai, None);
                let dasar = self.rekam_kepemilikan();
                let mut gabungan: Option<Kepemilikan> = None;
                let info = match &t {
                    Ty::Nama(n) => match self.s.enumerasi.get(n).cloned() {
                        Some(i) => i,
                        None => {
                            self.galat(
                                nilai.span,
                                format!("`cocok` memerlukan enumerasi, bukan `{}`", t.sebutan()),
                                "E0379",
                            );
                            for k in kasus {
                                self.blok(&k.badan);
                            }
                            if let Some(b) = lainnya {
                                self.blok(b);
                            }
                            return;
                        }
                    },
                    _ => {
                        self.galat(
                            nilai.span,
                            format!("`cocok` memerlukan enumerasi, bukan `{}`", t.sebutan()),
                            "E0379",
                        );
                        for k in kasus {
                            self.blok(&k.badan);
                        }
                        if let Some(b) = lainnya {
                            self.blok(b);
                        }
                        return;
                    }
                };
                let mut terlihat = HashSet::new();
                for k in kasus {
                    let muatan = info.muatan.get(&k.varian).cloned();
                    if !info.varian.iter().any(|x| x == &k.varian) {
                        self.galat(
                            k.span,
                            format!(
                                "enumerasi `{}` tidak punya varian `{}` (varian: {})",
                                t.sebutan(),
                                k.varian,
                                info.varian.join(", ")
                            ),
                            "E0380",
                        );
                    } else if !terlihat.insert(k.varian.clone()) {
                        self.galat(
                            k.span,
                            format!(
                                "varian `{}` muncul lebih dari sekali pada `cocok`",
                                k.varian
                            ),
                            "E0381",
                        );
                    }
                    let ikat = match (&k.ikat, &muatan) {
                        (Some(nama), Some(ty)) => Some((nama.as_str(), ty.clone())),
                        (Some(_), None) => {
                            self.galat(
                                k.span,
                                format!("varian `{}` tidak punya muatan untuk diikat", k.varian),
                                "E0390",
                            );
                            None
                        }
                        (None, _) => None,
                    };
                    self.pulihkan_kepemilikan(&dasar);
                    self.blok_ikat(&k.badan, ikat);
                    if alur_blok(&k.badan).jatuh {
                        let akhir = self.rekam_kepemilikan();
                        Self::gabung_hasil(&mut gabungan, &akhir);
                    }
                }
                if lainnya.is_none() && terlihat.len() != info.varian.len() {
                    let kurang: Vec<String> = info
                        .varian
                        .iter()
                        .filter(|v| !terlihat.contains(*v))
                        .cloned()
                        .collect();
                    self.galat(
                        *span,
                        format!("`cocok` belum menangani varian: {}", kurang.join(", ")),
                        "E0382",
                    );
                }
                if let Some(b) = lainnya {
                    self.pulihkan_kepemilikan(&dasar);
                    self.blok(b);
                    if alur_blok(b).jatuh {
                        let akhir = self.rekam_kepemilikan();
                        Self::gabung_hasil(&mut gabungan, &akhir);
                    }
                }
                match gabungan {
                    Some(g) => self.pulihkan_kepemilikan(&g),
                    None => self.pulihkan_kepemilikan(&dasar),
                }
            }
            Stmt::Blok(b) => self.blok(b),
            Stmt::Takaman(b) => {
                if !self.boleh_takaman {
                    self.galat(
                        b.span,
                        "blok `takaman` memerlukan opsi `--boleh-takaman`".into(),
                        "E0385",
                    );
                }
                self.takaman += 1;
                self.blok(b);
                self.takaman -= 1;
            }
        }
    }

    fn pinjaman_dari_lain(&self, id: u64) -> bool {
        self.ctx
            .pinjaman
            .get(&id)
            .map(|d| d.iter().any(|p| p.oleh.is_some()))
            .unwrap_or(false)
    }

    fn bulat(&self, t: &Ty) -> bool {
        matches!(t, Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Nat | Ty::Nat8)
    }

    fn angka(&self, t: &Ty) -> bool {
        matches!(
            t,
            Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Nat | Ty::Nat8 | Ty::Pecah
        )
    }

    fn cocok(&self, harap: &Ty, dapat: &Ty) -> bool {
        if harap == dapat {
            return true;
        }
        matches!((harap, dapat), (Ty::Irisan(a), Ty::Array(b, _)) if a == b)
            || matches!((harap, dapat), (Ty::Irisan(a), Ty::Irisan(b)) if a == b)
    }

    fn catat_tipe(&mut self, id: u32, ty: Ty) {
        if !self.probe_pindah {
            self.s.tipe.insert(id, ty);
        }
    }

    /// Tipe dua operan biner yang harus bertipe sama. Bila konteks tidak
    /// menentukan tipe dan operand kiri hanya literal (`0 - x`, `1 < n`),
    /// operand kanan dianalisis lebih dulu sehingga literal mengikuti
    /// tipenya (aman: literal tidak memindah atau meminjam apa pun).
    fn dua_operan(&mut self, a: &Expr, b: &Expr, harap: Option<&Ty>) -> (Ty, Ty) {
        if harap.is_none() && literal_bulat(a) && !literal_bulat(b) {
            let tb = self.eks(b, None);
            let ta = self.eks(a, Some(&tb));
            (ta, tb)
        } else {
            let ta = self.eks(a, harap);
            let tb = self.eks(b, Some(&ta));
            (ta, tb)
        }
    }

    fn eks(&mut self, e: &Expr, harap: Option<&Ty>) -> Ty {
        let t = self.eks_dalam(e, harap);
        self.catat_tipe(e.id, t.clone());
        t
    }

    fn eks_dalam(&mut self, e: &Expr, harap: Option<&Ty>) -> Ty {
        match &e.kind {
            ExprKind::Bil(v) => {
                let t = match harap {
                    Some(t @ (Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Nat | Ty::Nat8 | Ty::Huruf)) => {
                        t.clone()
                    }
                    _ => Ty::Bil,
                };
                if !nilai_muat(&t, *v) {
                    self.galat(
                        e.span,
                        format!("nilai {} tidak muat dalam tipe `{}`", v, t.sebutan()),
                        "E0319",
                    );
                }
                t
            }
            ExprKind::Huruf(_) => Ty::Huruf,
            ExprKind::Pecah(_) => Ty::Pecah,
            ExprKind::Teks(_) => Ty::Teks,
            ExprKind::Log(_) => Ty::Log,
            ExprKind::Var(n) => {
                if n == "hasil" && self.cari("hasil").is_none() {
                    if !self.ctx.dalam_jamin {
                        self.galat(
                            e.span,
                            "`hasil` hanya boleh dipakai pada klausa `jamin`".into(),
                            "E0374",
                        );
                    }
                    return self.ctx.hasil.clone();
                }
                match self.cari(n).cloned() {
                    Some(v) => {
                        let konflik = if self.ctx.jangan_pindah == 0 || self.ctx.sebagai_dasar == 0
                        {
                            self.cek_terpindah(n, "")
                        } else if v.dipindah {
                            Some("seluruh nilai".to_string())
                        } else {
                            None
                        };
                        if let Some(p) = konflik {
                            self.galat(e.span, format!("`{}` sudah dipindahkan (move): {}; nilai tidak boleh dipakai lagi", n, p), "E0320");
                        }
                        if let Some(p) = self.pinjaman_aktif(v.id, n, "", true) {
                            self.galat(
                                e.span,
                                format!("`{}` sedang dipinjam secara eksklusif oleh {}", n, p),
                                "E0321",
                            );
                        }
                        if !self.s.boleh_salin(&v.ty) && self.ctx.jangan_pindah == 0 {
                            if let Some(p) = self.pinjaman_aktif(v.id, n, "", false) {
                                self.galat(
                                    e.span,
                                    format!("tidak dapat memindahkan `{}` selama ada {}", n, p),
                                    "E0331",
                                );
                            }
                            self.tandai_pindah(n, "");
                            if !self.probe_pindah {
                                self.s.pindah.insert(e.id);
                            }
                        }
                        v.ty
                    }
                    None => {
                        if self.s.sig.contains_key(n) {
                            self.galat(
                                e.span,
                                format!("`{}` adalah fungsi; panggil dengan `{}()`", n, n),
                                "E0322",
                            );
                        } else {
                            let kandidat: Vec<String> = self
                                .ctx
                                .lingkup
                                .iter()
                                .flat_map(|l| l.keys().cloned())
                                .collect();
                            match saran_terdekat(n, kandidat.iter().map(|s| s.as_str())) {
                                Some(s) => self.galat_saran(
                                    e.span,
                                    format!("nama `{}` belum dideklarasikan", n),
                                    "E0323",
                                    format!("mungkin maksud Anda `{}`?", s),
                                ),
                                None => self.galat(
                                    e.span,
                                    format!("nama `{}` belum dideklarasikan", n),
                                    "E0323",
                                ),
                            }
                        }
                        Ty::Bil
                    }
                }
            }
            ExprKind::Biner(op, a, b) => {
                match op {
                    BinOp::Dan | BinOp::Atau => {
                        let ta = self.eks(a, Some(&Ty::Log));
                        let tb = self.eks(b, Some(&Ty::Log));
                        if ta != Ty::Log || tb != Ty::Log {
                            self.galat(
                                e.span,
                                format!("operator `{}` memerlukan dua `log`", op.simbol()),
                                "E0324",
                            );
                        }
                        Ty::Log
                    }
                    BinOp::Sama | BinOp::TidakSama => {
                        let (ta, tb) = self.dua_operan(a, b, None);
                        let setara = ta == tb;
                        if !setara {
                            self.galat(
                                e.span,
                                format!(
                                    "tidak dapat membandingkan `{}` dengan `{}`",
                                    ta.sebutan(),
                                    tb.sebutan()
                                ),
                                "E0325",
                            );
                        }
                        if self.s.mengandung_enum_bermuatan(&ta) {
                            self.galat(
                                e.span,
                                "perbandingan `==`/`!=` untuk tipe yang mengandung enumerasi bermuatan belum didukung; gunakan `cocok` atau bandingkan medannya".into(),
                                "E0389",
                            );
                        }
                        Ty::Log
                    }
                    BinOp::Kecil | BinOp::KecilSama | BinOp::Besar | BinOp::BesarSama => {
                        let (ta, tb) = self.dua_operan(a, b, None);
                        if ta != tb || !(self.angka(&ta) || ta == Ty::Teks) {
                            self.galat(e.span, format!("operator `{}` memerlukan dua nilai bertipe sama (angka atau teks)", op.simbol()), "E0326");
                        }
                        Ty::Log
                    }
                    BinOp::GeserKiri | BinOp::GeserKanan => {
                        // Seperti `+`: operan kiri literal mengikuti tipe
                        // yang diharapkan konteks (`ubah a: nat8 = 1 << 3`).
                        let h = harap.filter(|t| self.bulat(t)).cloned();
                        let ta = self.eks(a, h.as_ref());
                        let tb = self.eks(b, Some(&ta));
                        if !self.bulat(&ta) || !self.bulat(&tb) {
                            self.galat(
                                e.span,
                                format!(
                                    "operator `{}` hanya untuk bilangan bulat, bukan `{}` dan `{}`",
                                    op.simbol(),
                                    ta.sebutan(),
                                    tb.sebutan()
                                ),
                                "E0326",
                            );
                        } else if ta != tb {
                            self.galat(e.span, format!("operator `{}` memerlukan dua nilai bertipe sama, bukan `{}` dan `{}`", op.simbol(), ta.sebutan(), tb.sebutan()), "E0327");
                        }
                        ta
                    }
                    _ => {
                        let (ta, tb) = self.dua_operan(a, b, harap);
                        if ta != tb {
                            self.galat(
                                b.span,
                                format!(
                                    "`{}` memerlukan dua nilai bertipe sama, bukan `{}` dan `{}`",
                                    op.simbol(),
                                    ta.sebutan(),
                                    tb.sebutan()
                                ),
                                "E0327",
                            );
                        }
                        if !self.angka(&ta) {
                            self.galat(
                                e.span,
                                format!(
                                    "operator `{}` hanya untuk angka, bukan `{}`",
                                    op.simbol(),
                                    ta.sebutan()
                                ),
                                "E0328",
                            );
                        }
                        ta
                    }
                }
            }
            ExprKind::Uner(op, a) => match op {
                UnOp::Neg => {
                    let t = self.eks(a, harap);
                    if !matches!(t, Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Pecah) {
                        self.galat(
                            a.span,
                            format!("`-` hanya untuk bilangan bertanda, bukan `{}`", t.sebutan()),
                            "E0329",
                        );
                    }
                    t
                }
                UnOp::Bukan => {
                    let t = self.eks(a, Some(&Ty::Log));
                    if t != Ty::Log {
                        self.galat(
                            a.span,
                            format!("`bukan` memerlukan `log`, bukan `{}`", t.sebutan()),
                            "E0330",
                        );
                    }
                    Ty::Log
                }
            },
            ExprKind::Alamat { ubah, dasar } => {
                if *ubah && matches!(dasar.kind, ExprKind::Medan { .. } | ExprKind::Indeks { .. }) {
                    self.galat(
                        e.span,
                        "peminjaman `&ubah` pada medan atau elemen belum didukung; salin ke variabel lokal lebih dulu".into(),
                        "E0375",
                    );
                    let ty = self.tempat(dasar).map(|t| t.ty).unwrap_or(Ty::Bil);
                    let hasil = Ty::Ref {
                        ubah: *ubah,
                        dalam: Box::new(ty),
                    };
                    self.catat_tipe(e.id, hasil.clone());
                    return hasil;
                }
                let t = match self.perlu_tempat(dasar, "peminjaman") {
                    Some(t) => t,
                    None => return Ty::Kosong,
                };
                if let Some(p) = self.cek_terpindah(&t.akar, &t.jalur) {
                    self.galat(
                        e.span,
                        format!(
                            "tidak dapat meminjam `{}` yang sudah dipindahkan: {}",
                            t.akar, p
                        ),
                        "E0331",
                    );
                }
                if *ubah {
                    if !t.ubah {
                        self.galat(
                            e.span,
                            format!("`&ubah {}` memerlukan variabel `ubah`", t.akar),
                            "E0332",
                        );
                    }
                    if let Some(p) = self.pinjaman_aktif(t.id, &t.akar, &t.jalur, false) {
                        self.galat(
                            e.span,
                            format!(
                                "tidak dapat meminjam `&ubah {}` karena sudah ada {}",
                                t.akar, p
                            ),
                            "E0333",
                        );
                    }
                } else if let Some(p) = self.pinjaman_aktif(t.id, &t.akar, &t.jalur, true) {
                    self.galat(
                        e.span,
                        format!("tidak dapat meminjam `&{}` karena sudah ada {}", t.akar, p),
                        "E0334",
                    );
                }
                let k = self.ctx.kedalaman;
                self.ctx.pinjaman.entry(t.id).or_default().push(Pinjaman {
                    ubah: *ubah,
                    oleh: None,
                    jalur: String::new(),
                    kedalaman: k,
                });
                let hasil = Ty::Ref {
                    ubah: *ubah,
                    dalam: Box::new(t.ty),
                };
                self.catat_tipe(e.id, hasil.clone());
                hasil
            }
            ExprKind::Indeks { dasar, indeks } => {
                self.ctx.jangan_pindah += 1;
                self.ctx.sebagai_dasar += 1;
                let td = self.eks(dasar, None);
                self.ctx.sebagai_dasar -= 1;
                self.ctx.jangan_pindah -= 1;
                let t_dalam = match &td {
                    Ty::Ref { dalam, .. } => &**dalam,
                    lain => lain,
                };
                let (penerima, posisi_pinjaman) = self.pinjam_baca_indeks(t_dalam, dasar);
                let ti = self.eks(indeks, Some(&Ty::Bil));
                self.lepas_pinjam_baca(&penerima, posisi_pinjaman);
                if !self.bulat(&ti) {
                    self.galat(
                        indeks.span,
                        format!("indeks harus bilangan bulat, bukan `{}`", ti.sebutan()),
                        "E0335",
                    );
                }
                if let Some(t) = self.tempat(dasar) {
                    if let Some(p) = self.pinjaman_aktif(t.id, &t.akar, &t.jalur, true) {
                        self.galat(
                            e.span,
                            format!("`{}` sedang dipinjam secara eksklusif oleh {}", t.akar, p),
                            "E0336",
                        );
                    }
                }
                match td.clone() {
                    Ty::Array(t, _) | Ty::Irisan(t) | Ty::Daftar(t) => *t,
                    Ty::Teks => Ty::Huruf,
                    Ty::Ref { dalam, .. } => match (*dalam).clone() {
                        Ty::Array(t, _) | Ty::Irisan(t) | Ty::Daftar(t) => *t,
                        _ => {
                            self.galat(
                                dasar.span,
                                format!("tipe `{}` tidak dapat diindeks", td.sebutan()),
                                "E0337",
                            );
                            Ty::Bil
                        }
                    },
                    lain => {
                        self.galat(
                            dasar.span,
                            format!("tipe `{}` tidak dapat diindeks", lain.sebutan()),
                            "E0337",
                        );
                        Ty::Bil
                    }
                }
            }
            ExprKind::Medan { dasar, nama } => {
                self.ctx.jangan_pindah += 1;
                self.ctx.sebagai_dasar += 1;
                let td = self.eks(dasar, None);
                self.ctx.sebagai_dasar -= 1;
                self.ctx.jangan_pindah -= 1;
                let tempat_dasar = self.tempat(dasar);
                let jalur_medan = tempat_dasar.as_ref().map(|t| {
                    if t.jalur.is_empty() {
                        nama.clone()
                    } else {
                        format!("{}.{}", t.jalur, nama)
                    }
                });
                if let Some(t) = &tempat_dasar {
                    if let Some(p) = self.pinjaman_aktif(t.id, &t.akar, &t.jalur, true) {
                        self.galat(
                            e.span,
                            format!("`{}` sedang dipinjam secara eksklusif oleh {}", t.akar, p),
                            "E0336",
                        );
                    }
                    if let Some(jalur) = &jalur_medan {
                        if let Some(p) = self.cek_terpindah(&t.akar, jalur) {
                            let nama_penuh = format!("{}.{}", t.akar, jalur);
                            self.galat(
                                e.span,
                                format!("`{}` tidak boleh dipakai: {}", nama_penuh, p),
                                "E0320",
                            );
                        }
                    }
                }
                let nama_struk = match &td {
                    Ty::Nama(n) => Some(n.clone()),
                    Ty::Ref { dalam, .. } => match &**dalam {
                        Ty::Nama(n) => Some(n.clone()),
                        _ => None,
                    },
                    _ => None,
                };
                let ty_medan =
                    match nama_struk.and_then(|n| self.s.struk.get(&n).cloned().map(|s| (n, s))) {
                        Some((n, info)) => match info.indeks.get(nama) {
                            Some(i) => info.medan[*i].1.clone(),
                            None => {
                                let daftar: Vec<String> =
                                    info.medan.iter().map(|(m, _)| m.clone()).collect();
                                self.galat(
                                    e.span,
                                    format!(
                                        "struk `{}` tidak punya medan `{}` (medan: {})",
                                        n,
                                        nama,
                                        daftar.join(", ")
                                    ),
                                    "E0338",
                                );
                                Ty::Bil
                            }
                        },
                        None => {
                            self.galat(
                                e.span,
                                format!(
                                    "`{}` bukan struk, jadi tidak punya medan `{}`",
                                    td.sebutan(),
                                    nama
                                ),
                                "E0339",
                            );
                            Ty::Bil
                        }
                    };
                if !self.s.boleh_salin(&ty_medan) && self.ctx.jangan_pindah == 0 {
                    if matches!(td, Ty::Ref { .. }) {
                        self.galat(e.span, "tidak dapat memindahkan medan keluar dari pinjaman; salin dulu ke variabel lokal".into(), "E0377");
                    } else if let (Some(t), Some(jalur)) = (&tempat_dasar, &jalur_medan) {
                        if let Some(p) = self.pinjaman_aktif(t.id, &t.akar, jalur, false) {
                            self.galat(
                                e.span,
                                format!(
                                    "tidak dapat memindahkan `{}.{}` selama ada {}",
                                    t.akar, jalur, p
                                ),
                                "E0331",
                            );
                        }
                        self.tandai_pindah(&t.akar, jalur);
                    }
                    if !self.probe_pindah {
                        self.s.pindah.insert(e.id);
                    }
                }
                ty_medan
            }
            ExprKind::Sebagai { nilai, ty } => {
                let asal = self.eks(nilai, None);
                if !self.s.tipe_sah(ty) {
                    self.galat(e.span, self.s.pesan_tipe("", ty), "E0203");
                }
                let sah =
                    self.angka(&asal) && self.angka(ty) && asal != Ty::Pecah && *ty != Ty::Pecah;
                let sah = sah
                    || (asal == Ty::Pecah && self.bulat(ty))
                    || (self.bulat(&asal) && *ty == Ty::Pecah)
                    || (asal == Ty::Huruf && self.bulat(ty))
                    || (self.bulat(&asal) && *ty == Ty::Huruf)
                    || asal == *ty;
                if !sah {
                    self.galat(
                        e.span,
                        format!(
                            "konversi `sebagai` dari `{}` ke `{}` tidak diizinkan",
                            asal.sebutan(),
                            ty.sebutan()
                        ),
                        "E0340",
                    );
                }
                ty.clone()
            }
            ExprKind::StrukLit { nama, medan } => {
                let info = match self.s.struk.get(nama).cloned() {
                    Some(i) => i,
                    None => {
                        if self.s.enumerasi.contains_key(nama) {
                            self.galat(
                                e.span,
                                format!("`{}` adalah enumerasi; gunakan `{}::Varian`", nama, nama),
                                "E0341",
                            );
                        } else {
                            self.galat(
                                e.span,
                                format!("struk `{}` belum dideklarasikan", nama),
                                "E0342",
                            );
                        }
                        for (_, mv) in medan {
                            self.eks(mv, None);
                        }
                        return Ty::Kosong;
                    }
                };
                let mut dilihat = vec![false; info.medan.len()];
                for (mn, mv) in medan {
                    match info.indeks.get(mn) {
                        Some(i) => {
                            if dilihat[*i] {
                                self.galat(
                                    mv.span,
                                    format!("medan `{}` diisi dua kali", mn),
                                    "E0343",
                                );
                            }
                            dilihat[*i] = true;
                            let harap_m = info.medan[*i].1.clone();
                            let tm = self.eks(mv, Some(&harap_m));
                            if !self.cocok(&harap_m, &tm) {
                                self.galat(
                                    mv.span,
                                    format!(
                                        "medan `{}` bertipe `{}`, tetapi diisi `{}`",
                                        mn,
                                        harap_m.sebutan(),
                                        tm.sebutan()
                                    ),
                                    "E0344",
                                );
                            }
                        }
                        None => {
                            let daftar: Vec<String> =
                                info.medan.iter().map(|(m, _)| m.clone()).collect();
                            self.galat(
                                mv.span,
                                format!(
                                    "struk `{}` tidak punya medan `{}` (medan: {})",
                                    nama,
                                    mn,
                                    daftar.join(", ")
                                ),
                                "E0345",
                            );
                            self.eks(mv, None);
                        }
                    }
                }
                for (i, (mn, _)) in info.medan.iter().enumerate() {
                    if !dilihat[i] {
                        self.galat(
                            e.span,
                            format!("medan `{}` belum diisi pada literal `{}`", mn, nama),
                            "E0346",
                        );
                    }
                }
                Ty::Nama(nama.clone())
            }
            ExprKind::Varian {
                enumerasi,
                varian,
                muatan,
            } => match self.s.enumerasi.get(enumerasi).cloned() {
                Some(info) => {
                    if !info.varian.contains(varian) {
                        self.galat(
                            e.span,
                            format!(
                                "enumerasi `{}` tidak punya varian `{}` (varian: {})",
                                enumerasi,
                                varian,
                                info.varian.join(", ")
                            ),
                            "E0347",
                        );
                        if let Some(m) = muatan {
                            self.eks(m, None);
                        }
                    } else {
                        match (info.muatan.get(varian), muatan) {
                            (Some(pt), Some(m)) => {
                                let t = self.eks(m, Some(pt));
                                if t != *pt {
                                    self.galat(
                                        m.span,
                                        format!(
                                            "muatan varian `{}` harus `{}`, bukan `{}`",
                                            varian,
                                            pt.sebutan(),
                                            t.sebutan()
                                        ),
                                        "E0303",
                                    );
                                }
                            }
                            (Some(pt), None) => self.galat(
                                e.span,
                                format!(
                                    "varian `{}` memerlukan muatan bertipe `{}`",
                                    varian,
                                    pt.sebutan()
                                ),
                                "E0387",
                            ),
                            (None, Some(m)) => {
                                self.eks(m, None);
                                self.galat(
                                    m.span,
                                    format!("varian `{}` tidak punya muatan", varian),
                                    "E0388",
                                );
                            }
                            (None, None) => {}
                        }
                    }
                    Ty::Nama(enumerasi.clone())
                }
                None => {
                    if let Some(m) = muatan {
                        self.eks(m, None);
                    }
                    self.galat(
                        e.span,
                        format!("enumerasi `{}` belum dideklarasikan", enumerasi),
                        "E0348",
                    );
                    Ty::Kosong
                }
            },
            ExprKind::ArrayLit(isi) => {
                let harap_elemen = match harap {
                    Some(Ty::Array(t, _)) => Some((**t).clone()),
                    Some(Ty::Irisan(t)) => Some((**t).clone()),
                    _ => None,
                };
                if isi.is_empty() {
                    self.galat(
                        e.span,
                        "larik kosong `[]` tidak dapat disimpulkan tipenya".into(),
                        "E0349",
                    );
                    return Ty::Array(Box::new(Ty::Bil), 0);
                }
                let t0 = self.eks(&isi[0], harap_elemen.as_ref());
                self.larang_salin_ubah(&isi[0], &t0);
                if self.s.memuat_heap(&t0) || !self.s.boleh_salin(&t0) {
                    self.galat(
                        e.span,
                        format!(
                            "larik tidak boleh berisi tipe `{}` yang memiliki memori heap atau tidak dapat disalin",
                            t0.sebutan()
                        ),
                        "E0203",
                    );
                }
                for x in &isi[1..] {
                    let tx = self.eks(x, Some(&t0));
                    self.larang_salin_ubah(x, &tx);
                    if !self.cocok(&t0, &tx) {
                        self.galat(
                            x.span,
                            format!(
                                "elemen larik bertipe `{}`, sebelumnya `{}`",
                                tx.sebutan(),
                                t0.sebutan()
                            ),
                            "E0350",
                        );
                    }
                }
                if let Some(h) = harap_elemen {
                    if !self.cocok(&h, &t0) {
                        self.galat(
                            e.span,
                            format!(
                                "larik `{}` tidak cocok dengan `{}`",
                                t0.sebutan(),
                                h.sebutan()
                            ),
                            "E0351",
                        );
                    }
                }
                Ty::Array(Box::new(t0), isi.len())
            }
            ExprKind::Panggil { nama, args } => self.panggil(e, nama, args, harap),
        }
    }

    fn metode_ubah(&mut self, e: &Expr, args: &[Expr], nama: &str) -> Ty {
        let butuh = match nama {
            "tambah" | "hapus" => 2,
            _ => 3,
        };
        if args.len() != butuh {
            self.galat(
                e.span,
                format!("metode `{}` memerlukan {} argumen", nama, butuh),
                "E0359",
            );
            for a in args {
                self.eks(a, None);
            }
            return Ty::Kosong;
        }
        if matches!(
            args[0].kind,
            ExprKind::Medan { .. } | ExprKind::Indeks { .. }
        ) {
            self.galat(
                args[0].span,
                "metode pada medan/elemen belum didukung; salin wadah ke variabel lokal".into(),
                "E0375",
            );
            for a in args {
                self.eks(a, None);
            }
            return Ty::Kosong;
        }
        let tempat = match self.perlu_tempat(&args[0], "penerima metode") {
            Some(t) => t,
            None => return Ty::Kosong,
        };
        if let Some(p) = self.cek_terpindah(&tempat.akar, &tempat.jalur) {
            self.galat(
                args[0].span,
                format!("`{}` tidak boleh dipakai: {}", tempat.akar, p),
                "E0320",
            );
        }
        if !tempat.ubah {
            self.galat(
                args[0].span,
                format!("metode `{}` memerlukan penerima `ubah`", nama),
                "E0383",
            );
        }
        if let Some(p) = self.pinjaman_aktif(tempat.id, &tempat.akar, &tempat.jalur, false) {
            self.galat(
                args[0].span,
                format!("tidak dapat mengubah `{}` selama ada {}", tempat.akar, p),
                "E0336",
            );
        }
        // Penerima dipesan (dua fase) selama argumen dievaluasi: boleh
        // dibaca, tetapi tidak boleh dipindah (`d.tambah(g(d))`).
        let kedalaman = self.ctx.kedalaman;
        let daftar_pinjaman = self.ctx.pinjaman.entry(tempat.id).or_default();
        daftar_pinjaman.push(Pinjaman {
            ubah: false,
            oleh: None,
            jalur: String::new(),
            kedalaman,
        });
        let pos = daftar_pinjaman.len() - 1;
        self.ctx
            .dua_fase
            .push((tempat.id, pos, args[0].span, tempat.akar.clone()));
        let elemen = match &tempat.ty {
            Ty::Daftar(t) => (**t).clone(),
            Ty::Ref { ubah: true, dalam } => match &**dalam {
                Ty::Daftar(t) => (**t).clone(),
                _ => {
                    self.galat(
                        args[0].span,
                        format!("metode `{}` hanya berlaku untuk `Daftar<T>`", nama),
                        "E0384",
                    );
                    Ty::Bil
                }
            },
            _ => {
                self.galat(
                    args[0].span,
                    format!("metode `{}` hanya berlaku untuk `Daftar<T>`", nama),
                    "E0384",
                );
                Ty::Bil
            }
        };
        if nama == "tambah" {
            let t1 = self.eks(&args[1], Some(&elemen));
            if !self.cocok(&elemen, &t1) {
                self.galat(
                    args[1].span,
                    format!(
                        "`tambah` mengharapkan `{}`, tetapi diberi `{}`",
                        elemen.sebutan(),
                        t1.sebutan()
                    ),
                    "E0361",
                );
            }
        } else {
            let ti = self.eks(&args[1], Some(&Ty::Bil));
            if !self.bulat(&ti) {
                self.galat(
                    args[1].span,
                    format!(
                        "indeks `{}` harus bilangan bulat, bukan `{}`",
                        nama,
                        ti.sebutan()
                    ),
                    "E0365",
                );
            }
            if nama == "sisip" {
                let tv = self.eks(&args[2], Some(&elemen));
                if !self.cocok(&elemen, &tv) {
                    self.galat(
                        args[2].span,
                        format!(
                            "`sisip` mengharapkan `{}`, tetapi diberi `{}`",
                            elemen.sebutan(),
                            tv.sebutan()
                        ),
                        "E0361",
                    );
                }
            }
        }
        if !self.probe_pindah {
            self.s.metode.insert(e.id);
        }
        self.s
            .panggil
            .insert(e.id, Panggilan::Bawaan(nama.to_string()));
        Ty::Kosong
    }

    /// Pemeriksaan panggilan dengan aturan umur pinjaman argumen:
    ///
    /// * Dua fase: `&ubah x` sebagai argumen baru aktif setelah semua
    ///   argumen dievaluasi, jadi `tambah(&ubah d, panjang(d))` sah, tetapi
    ///   `f(&ubah d, &d)` dan `f(&ubah d, d)` tetap ditolak.
    /// * Fungsi tidak pernah mengembalikan pinjaman, sehingga pinjaman
    ///   sementara milik argumen berakhir bersama panggilannya
    ///   (`cetak(f(&ubah d), panjang(d))` sah).
    fn panggil(&mut self, e: &Expr, nama: &str, args: &[Expr], harap: Option<&Ty>) -> Ty {
        let awal: HashMap<u64, usize> = self
            .ctx
            .pinjaman
            .iter()
            .map(|(id, d)| (*id, d.len()))
            .collect();
        let fase = self.ctx.dua_fase.len();
        let t = self.panggil_dalam(e, nama, args, harap);
        let pesanan: Vec<_> = self.ctx.dua_fase.drain(fase..).collect();
        for (id, pos, span, akar) in &pesanan {
            // Pesanan lain atas variabel yang sama sudah dilaporkan saat
            // dibuat (E0333), jadi tidak dihitung lagi di sini.
            let lain: Vec<usize> = pesanan
                .iter()
                .filter(|q| q.0 == *id && q.1 > *pos)
                .map(|q| q.1)
                .collect();
            self.aktifkan_ubah(*id, *pos, *span, akar, &lain);
        }
        if !mengandung_pinjaman(&t) && !matches!(t, Ty::Irisan(_)) {
            for (id, d) in self.ctx.pinjaman.iter_mut() {
                let batas = awal.get(id).copied().unwrap_or(0);
                let mut i = 0;
                d.retain(|p| {
                    i += 1;
                    i <= batas || p.oleh.is_some()
                });
            }
        }
        t
    }

    /// Argumen `&ubah x` yang baru dievaluasi: turunkan pinjamannya menjadi
    /// baca selama argumen berikutnya dievaluasi.
    fn tunda_ubah(&mut self, a: &Expr) {
        let ExprKind::Alamat { ubah: true, dasar } = &a.kind else {
            return;
        };
        let Some(t) = self.tempat(dasar) else {
            return;
        };
        if let Some(d) = self.ctx.pinjaman.get_mut(&t.id) {
            if let Some(pos) = d.len().checked_sub(1) {
                if d[pos].ubah && d[pos].oleh.is_none() {
                    d[pos].ubah = false;
                    self.ctx.dua_fase.push((t.id, pos, a.span, t.akar));
                }
            }
        }
    }

    /// Meneruskan pinjaman `&ubah` yang tersimpan (`f(r)` dengan
    /// `r: &ubah T`) adalah pinjaman ulang. Ia dicatat sebagai pinjaman
    /// sementara atas `r` selama pemanggilan, supaya `f(r, r)` atau
    /// `h(&r, r)` tidak membuat dua jalan ke data yang sama, terutama irisan
    /// yang menunjuk ke isi daftar yang sedang dapat ditumbuhkan.
    fn pinjam_ulang_argumen(&mut self, a: &Expr, t: &Ty, p: &Ty) {
        if !mengandung_ref_ubah(t) || matches!(a.kind, ExprKind::Alamat { .. }) {
            return;
        }
        let Some(tp) = self.tempat(a) else {
            self.galat(
                a.span,
                "pinjaman `&ubah` dari ekspresi ini tidak dapat dilacak; tulis tempatnya langsung, mis. `rs[0]` alih-alih `ambil(rs, 0)`".into(),
                "E0370",
            );
            return;
        };
        let eksklusif = mengandung_ref_ubah(p);
        if let Some(lain) = self.pinjaman_aktif(tp.id, &tp.akar, &tp.jalur, !eksklusif) {
            let (bentuk, kode) = if eksklusif {
                ("&ubah", "E0333")
            } else {
                ("&", "E0334")
            };
            self.galat(
                a.span,
                format!(
                    "tidak dapat meneruskan `{}` sebagai `{}` karena sudah ada {}",
                    tp.akar, bentuk, lain
                ),
                kode,
            );
        }
        let k = self.ctx.kedalaman;
        let d = self.ctx.pinjaman.entry(tp.id).or_default();
        d.push(Pinjaman {
            ubah: false,
            oleh: None,
            jalur: tp.jalur.clone(),
            kedalaman: k,
        });
        if eksklusif {
            // Dua fase, sama seperti `&ubah x`: argumen berikutnya masih
            // boleh membaca, tetapi tidak boleh menyimpan pinjaman lain.
            let pos = d.len() - 1;
            self.ctx.dua_fase.push((tp.id, pos, a.span, tp.akar));
        }
    }

    /// `&ubah` bersifat eksklusif: menyalinnya ke variabel atau elemen larik
    /// lain membuat dua jalan tulis yang tidak terlacak (mis. `g(r1, r2)`
    /// dengan `r2 = r1`). Meneruskannya langsung sebagai argumen tetap boleh
    /// karena dicatat sebagai pinjaman ulang.
    fn larang_salin_ubah(&mut self, e: &Expr, t: &Ty) {
        if !mengandung_ref_ubah(t)
            || matches!(e.kind, ExprKind::Alamat { .. } | ExprKind::ArrayLit(_))
        {
            return;
        }
        self.galat(
            e.span,
            "pinjaman `&ubah` tidak dapat disalin ke tempat lain; pakai langsung, atau buat pinjaman baru dari pemiliknya dengan `&ubah`".into(),
            "E0370",
        );
    }

    fn parameter_irisan(&self, e: &Expr) -> bool {
        let ExprKind::Var(n) = &e.kind else {
            return false;
        };
        self.cari(n)
            .is_some_and(|v| v.id <= self.ctx.jumlah_param && matches!(v.ty, Ty::Irisan(_)))
    }

    fn aktifkan_ubah(&mut self, id: u64, pos: usize, span: Span, akar: &str, abaikan: &[usize]) {
        let Some(d) = self.ctx.pinjaman.get_mut(&id) else {
            return;
        };
        if pos >= d.len() {
            return;
        }
        d[pos].ubah = true;
        // Pinjaman lain atas variabel yang sama dari argumen sesudahnya
        // masih hidup saat fungsi dipanggil: dua jalan ke data yang sama.
        let berikut = (pos + 1..d.len()).find(|i| !abaikan.contains(i));
        if let Some(p) = berikut.map(|i| &d[i]) {
            let lain = match (&p.oleh, p.ubah) {
                (Some(v), _) => format!("`&{}` yang disimpan di `{}`", akar, v),
                (None, true) => format!("`&ubah {}` sementara", akar),
                (None, false) => format!("`&{}` sementara", akar),
            };
            self.galat(
                span,
                format!(
                    "tidak dapat meminjam `&ubah {}` karena sudah ada {}",
                    akar, lain
                ),
                "E0333",
            );
        }
    }

    fn panggil_dalam(
        &mut self,
        e: &Expr,
        nama_awal: &str,
        args: &[Expr],
        harap: Option<&Ty>,
    ) -> Ty {
        let mut nama = nama_awal.to_string();
        let metode = nama.starts_with("__metode__");
        if metode {
            nama = nama.trim_start_matches("__metode__").to_string();
        }
        nama = bawaan_kanonik(&nama).to_string();
        if metode && !self.s.baatan.iter().any(|b| b == &nama) {
            self.galat(e.span, format!("tipe tidak punya metode `{}` (v0.1 hanya punya metode bawaan: panjang, ambil, tambah, sisip, hapus)", nama), "E0352");
            for a in args {
                self.eks(a, None);
            }
            return Ty::Bil;
        }
        if !self.s.baatan.iter().any(|b| b == &nama) {
            let sig = match self.s.sig.get(&nama).cloned() {
                Some(s) => s,
                None => {
                    let kandidat: Vec<String> = self
                        .s
                        .sig
                        .keys()
                        .cloned()
                        .chain(self.s.baatan.iter().cloned())
                        .collect();
                    match saran_terdekat(&nama, kandidat.iter().map(|s| s.as_str())) {
                        Some(s) => self.galat_saran(
                            e.span,
                            format!("fungsi `{}` belum dideklarasikan", nama),
                            "E0353",
                            format!("mungkin maksud Anda `{}`?", s),
                        ),
                        None => self.galat(
                            e.span,
                            format!("fungsi `{}` belum dideklarasikan", nama),
                            "E0353",
                        ),
                    }
                    for a in args {
                        self.eks(a, None);
                    }
                    return Ty::Kosong;
                }
            };
            if args.len() != sig.params.len() {
                self.galat(
                    e.span,
                    format!(
                        "`{}` memerlukan {} argumen, tetapi diberi {}",
                        nama,
                        sig.params.len(),
                        args.len()
                    ),
                    "E0354",
                );
            }
            for (i, a) in args.iter().enumerate() {
                match sig.params.get(i) {
                    Some(p) => {
                        let simpan = self.ctx.jangan_pindah;
                        self.ctx.jangan_pindah = 0;
                        let t = self.eks(a, Some(p));
                        self.ctx.jangan_pindah = simpan;
                        self.tunda_ubah(a);
                        self.pinjam_ulang_argumen(a, &t, p);
                        if matches!(sig.hasil, Ty::Irisan(_))
                            && pinjaman_jadi_irisan(p, &t)
                            && pinjaman_daftar(&t)
                        {
                            self.galat(
                                a.span,
                                format!(
                                    "`{}` mengembalikan irisan, jadi argumen irisannya tidak boleh berasal dari `Daftar<T>`: isi daftar dapat berpindah saat ditumbuhkan",
                                    nama
                                ),
                                "E0355",
                            );
                        }
                        if !self.cocok(p, &t) && !pinjaman_jadi_irisan(p, &t) {
                            let pesan = format!(
                                "argumen ke-{} `{}` bertipe `{}`, diharapkan `{}`",
                                i + 1,
                                nama,
                                t.sebutan(),
                                p.sebutan()
                            );
                            match (p, &t) {
                                (Ty::Irisan(x), Ty::Daftar(y)) if x == y => self.galat_saran(
                                    a.span,
                                    pesan,
                                    "E0355",
                                    "pinjam daftarnya sebagai irisan dengan `&`, mis. `f(&d)`; tanpa `&` daftar akan dipindahkan".into(),
                                ),
                                _ => self.galat(a.span, pesan, "E0355"),
                            }
                        }
                    }
                    None => {
                        self.eks(a, None);
                    }
                }
            }
            if !self.probe_pindah {
                self.s.panggil.insert(e.id, Panggilan::Fungsi(nama));
            }
            return sig.hasil;
        }
        if metode && (nama == "tambah" || nama == "sisip" || nama == "hapus") {
            return self.metode_ubah(e, args, &nama);
        }
        if !self.probe_pindah {
            self.s.panggil.insert(e.id, Panggilan::Bawaan(nama.clone()));
        }
        match nama.as_str() {
            "cetak" | "tulis" => {
                for a in args {
                    let simpan = self.ctx.jangan_pindah;
                    self.ctx.jangan_pindah += 1;
                    let t = self.eks(a, None);
                    self.ctx.jangan_pindah = simpan;
                    let enum_sah = matches!(&t, Ty::Nama(n) if self.s.enumerasi.contains_key(n));
                    if !enum_sah
                        && !matches!(
                            t,
                            Ty::Bil
                                | Ty::Bil32
                                | Ty::Bil8
                                | Ty::Nat
                                | Ty::Nat8
                                | Ty::Pecah
                                | Ty::Log
                                | Ty::Teks
                                | Ty::Huruf
                        )
                    {
                        self.galat(
                            a.span,
                            format!("`{}` tidak dapat mencetak tipe `{}`", nama, t.sebutan()),
                            "E0356",
                        );
                    }
                }
                Ty::Kosong
            }
            "daftar" => {
                if !args.is_empty() {
                    self.galat(e.span, "`daftar()` tidak menerima argumen".into(), "E0357");
                }
                match harap {
                    Some(Ty::Daftar(t)) => Ty::Daftar(t.clone()),
                    _ => {
                        self.galat(e.span, "`daftar()` memerlukan anotasi tipe, mis. `ubah d: Daftar<bil> = daftar()`".into(), "E0358");
                        Ty::Daftar(Box::new(Ty::Bil))
                    }
                }
            }
            "tambah" => {
                if args.len() != 2 {
                    self.galat(
                        e.span,
                        "`tambah` memerlukan 2 argumen: wadah dan nilai".into(),
                        "E0359",
                    );
                    for a in args {
                        self.eks(a, None);
                    }
                    return Ty::Kosong;
                }
                self.ctx.jangan_pindah += 1;
                let t0 = self.eks(&args[0], None);
                self.ctx.jangan_pindah -= 1;
                self.tunda_ubah(&args[0]);
                let elemen = match &t0 {
                    Ty::Ref { ubah: true, dalam } => match &**dalam {
                        Ty::Daftar(t) => (**t).clone(),
                        _ => {
                            self.galat(
                                args[0].span,
                                "`tambah` memerlukan `&ubah Daftar<T>`".into(),
                                "E0360",
                            );
                            Ty::Bil
                        }
                    },
                    _ => {
                        self.galat(
                            args[0].span,
                            "`tambah` memerlukan `&ubah Daftar<T>` (tulis `tambah(&ubah d, x)`)"
                                .into(),
                            "E0360",
                        );
                        Ty::Bil
                    }
                };
                let t1 = self.eks(&args[1], Some(&elemen));
                if !self.cocok(&elemen, &t1) {
                    self.galat(
                        args[1].span,
                        format!(
                            "`tambah` mengharapkan `{}`, tetapi diberi `{}`",
                            elemen.sebutan(),
                            t1.sebutan()
                        ),
                        "E0361",
                    );
                }
                Ty::Kosong
            }
            "sisip" => {
                if args.len() != 3 {
                    self.galat(
                        e.span,
                        "`sisip` memerlukan 3 argumen: wadah, indeks, dan nilai".into(),
                        "E0359",
                    );
                    for a in args {
                        self.eks(a, None);
                    }
                    return Ty::Kosong;
                }
                self.ctx.jangan_pindah += 1;
                let t0 = self.eks(&args[0], None);
                self.ctx.jangan_pindah -= 1;
                self.tunda_ubah(&args[0]);
                let elemen = match &t0 {
                    Ty::Ref { ubah: true, dalam } => match &**dalam {
                        Ty::Daftar(t) => (**t).clone(),
                        _ => {
                            self.galat(
                                args[0].span,
                                "`sisip` memerlukan `&ubah Daftar<T>`".into(),
                                "E0360",
                            );
                            Ty::Bil
                        }
                    },
                    _ => {
                        self.galat(
                            args[0].span,
                            "`sisip` memerlukan `&ubah Daftar<T>` (tulis `sisip(&ubah d, i, x)`)"
                                .into(),
                            "E0360",
                        );
                        Ty::Bil
                    }
                };
                let ti = self.eks(&args[1], Some(&Ty::Bil));
                if !self.bulat(&ti) {
                    self.galat(
                        args[1].span,
                        format!(
                            "indeks `sisip` harus bilangan bulat, bukan `{}`",
                            ti.sebutan()
                        ),
                        "E0365",
                    );
                }
                let tv = self.eks(&args[2], Some(&elemen));
                if !self.cocok(&elemen, &tv) {
                    self.galat(
                        args[2].span,
                        format!(
                            "`sisip` mengharapkan `{}`, tetapi diberi `{}`",
                            elemen.sebutan(),
                            tv.sebutan()
                        ),
                        "E0361",
                    );
                }
                Ty::Kosong
            }
            "hapus" => {
                if args.len() != 2 {
                    self.galat(
                        e.span,
                        "`hapus` memerlukan 2 argumen: wadah dan indeks".into(),
                        "E0359",
                    );
                    for a in args {
                        self.eks(a, None);
                    }
                    return Ty::Kosong;
                }
                self.ctx.jangan_pindah += 1;
                let t0 = self.eks(&args[0], None);
                self.ctx.jangan_pindah -= 1;
                self.tunda_ubah(&args[0]);
                let sah = matches!(
                    &t0,
                    Ty::Ref { ubah: true, dalam } if matches!(&**dalam, Ty::Daftar(_))
                );
                if !sah {
                    self.galat(
                        args[0].span,
                        "`hapus` memerlukan `&ubah Daftar<T>` (tulis `hapus(&ubah d, i)`)".into(),
                        "E0360",
                    );
                }
                let ti = self.eks(&args[1], Some(&Ty::Bil));
                if !self.bulat(&ti) {
                    self.galat(
                        args[1].span,
                        format!(
                            "indeks `hapus` harus bilangan bulat, bukan `{}`",
                            ti.sebutan()
                        ),
                        "E0365",
                    );
                }
                Ty::Kosong
            }
            "panjang" => {
                if args.len() != 1 {
                    self.galat(e.span, "`panjang` memerlukan 1 argumen".into(), "E0362");
                }
                let t = match args.first() {
                    Some(a) => {
                        self.ctx.jangan_pindah += 1;
                        let t = self.eks(a, None);
                        self.ctx.jangan_pindah -= 1;
                        t
                    }
                    None => Ty::Kosong,
                };
                let t = match t {
                    Ty::Ref { dalam, .. } => *dalam,
                    lain => lain,
                };
                if !matches!(
                    t,
                    Ty::Teks | Ty::Irisan(_) | Ty::Array(_, _) | Ty::Daftar(_)
                ) {
                    self.galat(
                        e.span,
                        format!("`panjang` tidak berlaku untuk `{}`", t.sebutan()),
                        "E0363",
                    );
                }
                Ty::Bil
            }
            "ambil" => {
                if args.len() != 2 {
                    self.galat(
                        e.span,
                        "`ambil` memerlukan 2 argumen: wadah dan indeks".into(),
                        "E0364",
                    );
                    for a in args {
                        self.eks(a, None);
                    }
                    return Ty::Kosong;
                }
                self.ctx.jangan_pindah += 1;
                let t = self.eks(&args[0], None);
                self.ctx.jangan_pindah -= 1;
                let t = match t {
                    Ty::Ref { dalam, .. } => *dalam,
                    lain => lain,
                };
                let (penerima, posisi_pinjaman) = self.pinjam_baca_indeks(&t, &args[0]);
                let ti = self.eks(&args[1], Some(&Ty::Bil));
                self.lepas_pinjam_baca(&penerima, posisi_pinjaman);
                if !self.bulat(&ti) {
                    self.galat(
                        args[1].span,
                        format!("indeks harus bilangan bulat, bukan `{}`", ti.sebutan()),
                        "E0365",
                    );
                }
                match &t {
                    Ty::Array(e2, _) | Ty::Irisan(e2) | Ty::Daftar(e2) => (**e2).clone(),
                    Ty::Teks => Ty::Huruf,
                    _ => {
                        self.galat(
                            args[0].span,
                            format!("`ambil` tidak berlaku untuk `{}`", t.sebutan()),
                            "E0366",
                        );
                        Ty::Bil
                    }
                }
            }
            "gagal" => {
                if args.len() != 1 {
                    self.galat(e.span, "`gagal` memerlukan 1 argumen teks".into(), "E0368");
                }
                for a in args {
                    let t = self.eks(a, Some(&Ty::Teks));
                    if t != Ty::Teks {
                        self.galat(
                            a.span,
                            format!("`gagal` memerlukan `teks`, bukan `{}`", t.sebutan()),
                            "E0369",
                        );
                    }
                }
                Ty::Kosong
            }
            lain => {
                self.galat(
                    e.span,
                    format!("fungsi bawaan `{}` tidak dikenal", lain),
                    "E0367",
                );
                for a in args {
                    self.eks(a, None);
                }
                Ty::Kosong
            }
        }
    }
}

/// Ekspresi yang hanya berisi literal bilangan bulat (`3`, `-1`, `2 * 8`):
/// tipenya bebas mengikuti operand lain.
fn literal_bulat(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Bil(_) => true,
        ExprKind::Uner(UnOp::Neg, x) => literal_bulat(x),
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
        ) => literal_bulat(a) && literal_bulat(b),
        _ => false,
    }
}

fn nilai_muat(t: &Ty, v: i64) -> bool {
    match t {
        Ty::Bil => true,
        Ty::Bil32 => v >= i32::MIN as i64 && v <= i32::MAX as i64,
        Ty::Bil8 => v >= i8::MIN as i64 && v <= i8::MAX as i64,
        Ty::Nat => v >= 0,
        Ty::Nat8 => v >= 0 && v <= u8::MAX as i64,
        Ty::Huruf => v >= 0 && v <= u8::MAX as i64,
        _ => false,
    }
}
