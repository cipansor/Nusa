//! Analisis semantik: keamanan tipe, mutabilitas, kepemilikan (move),
//! dan peminjaman (borrow). Semua galat diberi kode dan lokasi.

use crate::diag::Diagnostik;
use crate::pustaka::Pustaka;
use crate::ruang::{nama_akhir, Ruang};
use crate::sintaks::ast::*;
use crate::sintaks::lex::KATA_KUNCI;
use crate::sistem::Sistem;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

mod alur;
mod closure;
mod deklarasi;
mod ekspresi;
mod generik;
mod keadaan;
mod kepemilikan;
mod kontrak;
mod panggilan;
mod percabangan;
mod pernyataan;
mod peta;
pub mod pola;
mod rekursif;

use alur::{alur_blok, alur_nilai, alur_stmt, selalu_kembali};
pub use closure::{urutan_nilai, Cara, Dipanggil, InfoClosure, Tangkapan};
use closure::{DiClosure, HarapFungsi};
use deklarasi::{mengandung_pinjaman, mengandung_ref_ubah, nama_tipe};
use generik::Pabrik;
use keadaan::{Delta, Gabungan, Keadaan, Tanda};
pub(crate) use panggilan::metode_mengubah;
use percabangan::{Cabang, NilaiCabang};
use peta::{tanpa_pinjaman, BukanKunci};
use pola::PohonCocok;

#[derive(Clone, Debug)]
pub struct Sig {
    pub params: Vec<Ty>,
    pub hasil: Ty,
    /// Dideklarasikan `luar fungsi`: tidak punya badan.
    pub luar: bool,
    pub lemma: bool,
    /// Parameter tipe; hanya ada selama pemeriksaan.
    generik: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct StrukInfo {
    pub medan: Vec<(String, Ty)>,
    pub indeks: HashMap<String, usize>,
    /// Parameter tipe; hanya ada selama pemeriksaan.
    generik: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct EnumInfo {
    pub varian: Vec<String>,
    pub indeks: HashMap<String, usize>,
    /// Tipe muatan tiap varian, menurut posisinya.
    pub muatan: Vec<Vec<Ty>>,
    /// Ada varian yang membawa muatan.
    pub bermuatan: bool,
    /// Parameter tipe; hanya ada selama pemeriksaan.
    generik: Vec<String>,
}

/// Cara `kasus A(x)` mengikat satu muatan.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ikatan {
    /// `x` mendapat salinannya sendiri.
    Salin,
    /// `x` dibaca langsung dari muatannya, tanpa menyalin: tidak ada yang
    /// dapat mengubahnya selama cabang itu.
    Pandang,
    /// Muatannya berpindah ke `x`.
    Pindah,
    /// `x` rujukan ke muatannya.
    Rujuk { ubah: bool },
}

impl Sema {
    fn memo(&self) -> std::sync::MutexGuard<'_, HashMap<String, [Option<bool>; 3]>> {
        self.memo_sifat.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn sifat_tercatat(&self, sifat: Sifat, nama: &str) -> Option<bool> {
        self.memo().get(nama).and_then(|m| m[sifat as usize])
    }

    /// Tipe medan struk atau semua muatan enumerasi `nama`.
    pub fn isi_tipe(&self, nama: &str) -> Vec<&Ty> {
        if let Some(s) = self.struk.get(nama) {
            return s.medan.iter().map(|(_, t)| t).collect();
        }
        let e = self.enumerasi.get(nama);
        e.iter().flat_map(|e| e.muatan.iter().flatten()).collect()
    }

    /// Cara cabang `kasus` mengikat muatan bertipe `muatan` bila nilai yang
    /// dicocokkan bertipe `nilai`. Satu sumber kebenaran untuk pemeriksa,
    /// penafsir, dan pembangkit kode.
    pub fn ikatan(&self, nilai: &Ty, kasus: u32, muatan: &Ty) -> Ikatan {
        let agregat = match muatan {
            Ty::Array(..) => true,
            t if t.wadah() => true,
            Ty::Nama(n) => self.enumerasi.get(n).is_none_or(|e| e.bermuatan),
            _ => false,
        };
        let salin = self.boleh_salin(muatan);
        match nilai {
            Ty::Ref { ubah: true, .. } if agregat || self.kasus_tulis.contains(&kasus) => {
                Ikatan::Rujuk { ubah: true }
            }
            Ty::Ref { ubah: true, .. } => Ikatan::Salin,
            _ if !agregat && !matches!(muatan, Ty::Teks | Ty::Fungsi(_)) => Ikatan::Salin,
            Ty::Ref { .. } if !salin => Ikatan::Rujuk { ubah: false },
            Ty::Ref { .. } => Ikatan::Pandang,
            _ if !salin => Ikatan::Pindah,
            _ if self.kasus_pandang.contains(&kasus) => Ikatan::Pandang,
            _ => Ikatan::Salin,
        }
    }

    fn catat_sifat(&self, sifat: Sifat, nama: &str, nilai: bool) {
        self.memo().entry(nama.to_string()).or_default()[sifat as usize] = Some(nilai);
    }
}

impl EnumInfo {
    /// Posisi varian (nilai tag-nya).
    pub fn posisi(&self, varian: &str) -> Option<usize> {
        self.indeks.get(varian).copied()
    }

    /// Tipe muatan `varian`; kosong bila tidak membawa apa pun.
    pub fn muatan_varian(&self, varian: &str) -> &[Ty] {
        self.posisi(varian)
            .and_then(|i| self.muatan.get(i))
            .map_or(&[], Vec::as_slice)
    }
}

/// Daftar nama untuk pesan galat, paling banyak 8 lalu jumlah sisanya:
/// tipe dengan ribuan medan tidak membuat setiap pesan sebesar itu.
pub fn daftar_ringkas<'a>(nama: impl ExactSizeIterator<Item = &'a str>) -> String {
    const MAKS: usize = 8;
    let total = nama.len();
    let mut s: Vec<&str> = nama.take(MAKS).collect();
    let sisa = format!("… ({} lagi)", total.saturating_sub(MAKS));
    if total > MAKS {
        s.push(&sisa);
    }
    s.join(", ")
}

#[derive(Clone, Debug, PartialEq)]
pub enum Panggilan {
    Fungsi(String),
    Bawaan(String),
    /// Metode `teks`: `s.cari(x)`.
    Pustaka(Pustaka),
    /// Lewat nilai fungsi, lihat [`Sema::dipanggil`].
    Nilai,
    /// Pernyataan yang memanggil lemma; hanya berarti bagi verifier.
    Lemma(String),
}

pub struct Sema {
    pub diag: Vec<Diagnostik>,
    /// Nama yang terlihat di setiap berkas, untuk saran dan pesan galat.
    ruang: Arc<Ruang>,
    pub tipe: HashMap<u32, Ty>,
    pub panggil: HashMap<u32, Panggilan>,
    pub elemen_untuk: HashMap<u32, Ty>,
    /// Info struk dan enumerasi dibagi lewat `Arc`: pemeriksa dan pembangkit
    /// kode memegangnya sambil memeriksa anak, tanpa menyalin daftar medan
    /// yang bisa sangat panjang.
    pub struk: HashMap<String, Arc<StrukInfo>>,
    pub enumerasi: HashMap<String, Arc<EnumInfo>>,
    /// Nama enumerasi yang sudah dideklarasikan di berkas ini, dipakai agar
    /// struk dapat merujuk enumerasi yang ditulis sesudahnya.
    enum_dikenal: HashSet<String>,
    /// Nama struk yang sudah dideklarasikan di berkas ini, untuk rujukan maju.
    struk_dikenal: HashSet<String>,
    pub sig: HashMap<String, Sig>,
    /// Salinan deklarasi generik.
    pabrik: Pabrik,
    /// Fungsi generik yang tidak pernah dipanggil, jadi tidak punya salinan.
    pub generik_menganggur: Vec<String>,
    /// Ekspresi yang memindahkan nilai (dipakai penafsir untuk menyamakan
    /// pengosongan sumber dengan hasil kompilasi).
    pub pindah: HashSet<u32>,
    /// Panggilan berbentuk metode (`d.tambah(x)`), bukan fungsi bawaan biasa.
    pub metode: HashSet<u32>,
    /// `Kasus::id` yang nilainya tidak tersentuh selama cabangnya berjalan:
    /// muatannya dibaca di tempat, lihat [`Ikatan::Pandang`].
    pub kasus_pandang: HashSet<u32>,
    /// `kasus` atas `&ubah` yang menulis salah satu namanya, jadi semua
    /// namanya merujuk muatannya. Tanpa itu angka dan teks disalin, supaya
    /// cabangnya boleh menulis ulang enumerasinya sendiri.
    pub kasus_tulis: HashSet<u32>,
    /// Pohon keputusan tiap `cocok`, menurut `Expr::id` nilai yang dicocokkan.
    pub pohon: HashMap<u32, Arc<PohonCocok>>,
    /// Sisa anggaran bersama untuk pola yang saling tumpang tindih.
    sisa_pola: usize,
    /// Ekspresi (nama atau elemen) bertipe pinjaman yang dipakai isinya:
    /// `x + 1`, `x = v`, atau `&x` dengan `x: &ubah bil`. [`Sema::tipe`]
    /// mencatat tipe isinya, bukan tipe pinjamannya.
    pub baca_lewat: HashSet<u32>,
    /// Closure menurut `Expr::id`-nya.
    pub closure: HashMap<u32, Arc<InfoClosure>>,
    /// Panggilan lewat nilai fungsi, menurut `Expr::id`-nya.
    pub dipanggil: HashMap<u32, Arc<Dipanggil>>,
    /// Nama fungsi yang dipakai sebagai nilai, menurut `Expr::id`-nya.
    pub fungsi_nilai: HashMap<u32, String>,
    /// Nomor terkecil yang sudah dipakai ekspresi buatan analisis.
    id_sintetis: u32,
    /// Memo sifat tipe bernama (dapat disalin, memuat heap). Tanpa memo, setiap pemakaian variabel struk menelusuri
    /// semua medannya, dan struk bersarang berbentuk DAG eksponensial.
    /// Dikosongkan setiap kali deklarasi tipe bertambah.
    memo_sifat: std::sync::Mutex<HashMap<String, [Option<bool>; 3]>>,
    /// Tipe yang saling memuat, lihat [`Sema::dikotakkan`].
    memo_komponen: std::sync::Mutex<rekursif::Komponen>,
    /// Memo (ukuran, perataan) struk dan enumerasi dalam byte.
    memo_ukuran: std::sync::Mutex<HashMap<String, (u64, u64)>>,
    /// Tipe bernama yang sudah diperiksa sebagai kunci `Peta`.
    memo_kunci: std::sync::Mutex<HashMap<String, Option<BukanKunci>>>,
}

/// Sifat tipe yang dimemo per nama.
#[derive(Clone, Copy)]
enum Sifat {
    Salin,
    Heap,
    Fungsi,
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

impl Pinjaman {
    /// Sebutan pinjaman atas variabel `akar` untuk pesan galat.
    fn sebutan(&self, akar: &str) -> String {
        let tanda = if self.ubah { "&ubah " } else { "&" };
        let tempat = sebutan_tempat(akar, &self.jalur);
        match &self.oleh {
            None => format!("`{}{}` sementara", tanda, tempat),
            Some(v) if v.starts_with("iterasi ") || v == "perbandingan" || v == "`cocok`" => {
                format!("`{}{}` yang dipakai {}", tanda, tempat, v)
            }
            Some(v) => format!("`{}{}` yang disimpan di `{}`", tanda, tempat, v),
        }
    }
}

/// `akar` dengan jalurnya untuk pesan galat: `s.d`, `a[…]`, `a[…].x`.
fn sebutan_tempat(akar: &str, jalur: &str) -> String {
    let jalur = jalur.replace("[]", "[…]");
    if jalur.is_empty() || jalur.starts_with('[') {
        format!("{}{}", akar, jalur)
    } else {
        format!("{}.{}", akar, jalur)
    }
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
    /// Jalurnya melewati nilai sebuah `Peta`.
    lewat_peta: bool,
}

struct FungsiCtx {
    hasil: Ty,
    /// Lingkup, status pindah, dan pinjaman aktif (dengan jurnal undo).
    kd: Keadaan,
    id_berikut: u64,
    jangan_pindah: u32,
    /// Sedang mengevaluasi dasar proyeksi (`a.b`, `a[i]`), sehingga pemeriksaan
    /// medan yang sudah dipindah dilakukan oleh simpul proyeksinya, bukan oleh
    /// pemeriksaan variabel di dasarnya.
    sebagai_dasar: u32,
    dalam_selama: u32,
    dalam_jamin: bool,
    /// Bagian kontrak yang boleh menyebut keadaan awal dengan `lama(x)`.
    boleh_lama: bool,
    /// Memeriksa klausa kontrak atau lemma, yang tidak pernah dijalankan.
    dalam_kontrak: bool,
    dalam_lemma: bool,
    /// Ekspresi yang berdiri sendiri sebagai pernyataan.
    pernyataan: Option<u32>,
    keluar_loop: Vec<KeluarLoop>,
    /// Ekspresi yang hasilnya langsung disimpan atau dikembalikan.
    disimpan: Option<u32>,
    /// Pinjaman `&ubah` di lingkup yang masih terbuka yang isinya pernah
    /// dipindahkan keluar, lihat [`Pemeriksa::catat_kosong`].
    kosong: Vec<Kosong>,
    /// Pemakaian nilai yang sudah dipindahkan pernah dilaporkan di fungsi ini.
    ada_terpindah: bool,
    /// Variabel ikatan `kasus`, dan tempat enumerasi yang dicocokkannya.
    ikatan_kasus: HashMap<u64, Option<Rc<str>>>,
    /// Pinjaman `&ubah` argumen yang masih "dipesan" (dua fase): bertindak
    /// sebagai pinjaman baca sampai semua argumen panggilan dievaluasi.
    dua_fase: Vec<(u64, usize, Span, String)>,
    /// Parameter mendapat id `1..=jumlah_param`; dipakai untuk memastikan
    /// irisan yang dikembalikan memang parameter, bukan memori lokal.
    jumlah_param: u64,
    /// Ekspresi di ujung badan closure: `jika`/`cocok` di sana boleh tidak
    /// menghasilkan nilai.
    boleh_kosong: Option<u32>,
    /// Closure yang badannya sedang diperiksa, bila bukan fungsi biasa.
    closure: Option<DiClosure>,
}

impl FungsiCtx {
    fn baru(hasil: Ty, jumlah_param: u64) -> Self {
        FungsiCtx {
            hasil,
            kd: Keadaan::baru(),
            id_berikut: 0,
            jangan_pindah: 0,
            sebagai_dasar: 0,
            dalam_selama: 0,
            dalam_jamin: false,
            boleh_lama: false,
            dalam_kontrak: false,
            dalam_lemma: false,
            pernyataan: None,
            keluar_loop: Vec::new(),
            disimpan: None,
            kosong: Vec::new(),
            ada_terpindah: false,
            ikatan_kasus: HashMap::new(),
            dua_fase: Vec::new(),
            jumlah_param,
            boleh_kosong: None,
            closure: None,
        }
    }
}

/// Pinjaman `&ubah` yang isinya dipindahkan keluar di `span`.
struct Kosong {
    id: u64,
    nama: String,
    kedalaman: usize,
    span: Span,
}

/// Titik keluar sebuah loop: tanda keadaan saat masuk loop, serta gabungan
/// keadaan di setiap `henti` dan `lanjut`.
struct KeluarLoop {
    tanda: Tanda,
    henti: Gabungan,
    lanjut: Gabungan,
}

struct ProbeLoop<'a> {
    badan: &'a Block,
    span: Span,
    kond: Option<&'a Expr>,
    invarian: &'a [Expr],
    /// Variabel loop beserta tipenya.
    binder: Vec<(&'a str, Ty)>,
    loan: Option<(u64, String, String)>,
}

pub const BAWAAN: &[&str] = &[
    "cetak",
    "cetakln",
    "ctk",
    "tulis",
    "tls",
    "daftar",
    PETA_BARU,
    HIMPUNAN_BARU,
    LAMA,
    "tambah",
    "tmb",
    "panjang",
    "pjg",
    "ambil",
    "amb",
    "gagal",
    "ggl",
    "sisip",
    "ssp",
    "hapus",
    "hps",
    "baca_baris",
    "ada_baris",
    "baca_berkas",
    "bisa_baca",
    "tulis_berkas",
    "tambah_berkas",
    "bisa_tulis",
    "argumen",
];

/// Benar bila `nama` milik fungsi bawaan, termasuk sinonimnya.
pub fn nama_bawaan(nama: &str) -> bool {
    BAWAAN.contains(&nama)
}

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

/// Jumlah diagnostik terkumpul yang masih diberi saran nama terdekat.
const MAKS_GALAT_BERSARAN: usize = 64;

/// Nama yang lebih panjang dari ini tidak dibandingkan untuk saran.
const PANJANG_NAMA_BERSARAN: usize = 64;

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
    // Jarak edit kuadratik terhadap panjang nama: nama yang sangat panjang
    // tidak diberi saran.
    let pt = target.chars().count();
    if pt > PANJANG_NAMA_BERSARAN {
        return None;
    }
    let mut terbaik: Option<(usize, &'a str)> = None;
    for k in kandidat {
        if k == target || k.is_empty() {
            continue;
        }
        // Jarak edit minimal selisih panjang; lewati yang pasti di atas ambang.
        let pk = k.chars().count();
        if pk > PANJANG_NAMA_BERSARAN || pt.abs_diff(pk) > pt.max(pk) / 3 {
            continue;
        }
        let d = jarak_edit(target, k);
        // Yang sama dekat diurut menurut namanya, supaya saran tidak bergantung
        // pada urutan kandidat.
        if terbaik.is_none_or(|b| (d, k) < b) {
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

/// Periksa program hasil [`crate::ruang::satukan`]. Semua nama di dalamnya
/// sudah berupa nama dalam; `ruang` mengembalikannya ke bentuk yang ditulis di
/// tiap berkas untuk pesan galat.
///
/// Fungsi generik di `prog` diganti dengan salinannya untuk setiap susunan
/// tipe yang dipakai.
pub fn periksa(
    prog: &mut Prog,
    ruang: &Arc<Ruang>,
    berkas: &str,
    boleh_takaman: bool,
    izinkan_ekspresi: bool,
) -> Sema {
    let mut s = Sema {
        diag: Vec::new(),
        ruang: ruang.clone(),
        tipe: HashMap::new(),
        panggil: HashMap::new(),
        elemen_untuk: HashMap::new(),
        struk: HashMap::new(),
        enumerasi: HashMap::new(),
        enum_dikenal: HashSet::new(),
        struk_dikenal: HashSet::new(),
        sig: HashMap::new(),
        pabrik: Pabrik::default(),
        generik_menganggur: Vec::new(),
        pindah: HashSet::new(),
        metode: HashSet::new(),
        kasus_pandang: HashSet::new(),
        kasus_tulis: HashSet::new(),
        pohon: HashMap::new(),
        sisa_pola: pola::ANGGARAN_PROGRAM,
        baca_lewat: HashSet::new(),
        closure: HashMap::new(),
        dipanggil: HashMap::new(),
        fungsi_nilai: HashMap::new(),
        id_sintetis: u32::MAX,
        memo_sifat: Default::default(),
        memo_komponen: Default::default(),
        memo_ukuran: Default::default(),
        memo_kunci: Default::default(),
    };
    s.daftar_deklarasi(prog, berkas);
    for f in &prog.fungsi {
        if f.luar {
            continue;
        }
        if !f.generik.is_empty() {
            s.periksa_definisi(f, asal(&f.berkas, berkas), boleh_takaman);
            continue;
        }
        // Hanya `utama` buatan REPL yang boleh memuat ekspresi berdiri sendiri;
        // fungsi yang ditulis pengguna tetap mengikuti aturan ketat.
        let longgar = izinkan_ekspresi && f.nama == "utama";
        s.periksa_fungsi(f, asal(&f.berkas, berkas), boleh_takaman, longgar);
    }
    if prog.ada_generik() {
        let mut fungsi = std::mem::take(&mut prog.fungsi);
        let salinan = s.buat_salinan(&fungsi, &prog.berkas, berkas, boleh_takaman);
        s.tutup_generik(prog, &fungsi);
        fungsi.retain(|f| f.generik.is_empty());
        fungsi.extend(salinan);
        prog.fungsi = fungsi;
    }
    let habis = s.pabrik.habis.take();
    s.diag.extend(habis);
    if s.diag.is_empty() {
        let akibat = s.pabrik.akibat.take();
        s.diag.extend(akibat);
    }
    // Beberapa pemeriksaan (mis. tujuan penugasan, badan loop yang ditelusuri
    // ulang, atau variabel dan medannya) dapat melaporkan pesan yang sama di
    // posisi yang sama; tampilkan sekali saja.
    let mut dilihat = HashSet::new();
    s.diag
        .retain(|d| dilihat.insert((d.berkas.clone(), d.span.baris, d.span.kol, d.pesan.clone())));
    for d in &mut s.diag {
        if let Some(p) = ruang.tampilan(&d.berkas, &d.pesan) {
            d.pesan = p;
        }
        let saran = d.saran.as_ref();
        if let Some(p) = saran.and_then(|s| ruang.tampilan(&d.berkas, s)) {
            d.saran = Some(p);
        }
    }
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
        self.ctx.ada_terpindah |= kode == "E0320";
        self.s.galat(self.berkas, span, pesan, kode);
    }

    /// Saran "mungkin maksud Anda" hanya dihitung untuk beberapa galat
    /// pertama: tiap saran memindai semua nama, jadi tanpa batas berkas
    /// dengan banyak nama salah ketik menjadi kuadratik.
    fn boleh_saran(&self) -> bool {
        !self.probe_pindah && self.s.diag.len() < MAKS_GALAT_BERSARAN
    }

    fn galat_saran(&mut self, span: Span, pesan: String, kode: &str, saran: String) {
        let awal = self.s.diag.len();
        self.galat(span, pesan, kode);
        if let Some(d) = self.s.diag.get_mut(awal) {
            d.saran = Some(saran);
        }
    }

    fn masuk(&mut self) {
        self.ctx.kd.masuk();
    }

    fn keluar(&mut self) {
        self.ctx.kd.keluar();
    }

    fn kedalaman(&self) -> usize {
        self.ctx.kd.kedalaman()
    }

    fn cari(&self, nama: &str) -> Option<&Var> {
        self.ctx.kd.cari(nama)
    }

    fn akhir_pernyataan(&mut self) {
        self.ctx.kd.akhir_pernyataan();
    }

    /// Ada pinjaman atas `id` di luar milik pernyataan ini sendiri: disimpan
    /// sebuah variabel, atau dipegang ekspresi luar yang belum selesai.
    fn pinjaman_dari_lain(&self, id: u64) -> bool {
        let luar = self.ctx.kd.batas_sementara();
        let d = self.ctx.kd.pinjaman(id);
        d.iter().any(|p| p.oleh.is_some() || p.kedalaman < luar)
    }

    /// Catat pinjaman baru atas `id`; posisinya dikembalikan. Bila batas
    /// pinjaman serentak terlampaui, galat dilaporkan dan `None` kembali.
    fn dorong_pinjaman(&mut self, id: u64, akar: &str, p: Pinjaman, span: Span) -> Option<usize> {
        let pos = self.ctx.kd.dorong(id, p);
        if pos.is_none() {
            self.galat(
                span,
                format!(
                    "terlalu banyak pinjaman `{}` yang hidup bersamaan (batas {}); akhiri sebagian pinjaman lebih dulu",
                    akar,
                    keadaan::MAKS_PINJAMAN
                ),
                "E0392",
            );
        }
        pos
    }

    fn deklarasi_var(&mut self, nama: &str, ty: Ty, ubah: bool) {
        let id = self.id_var();
        let kedalaman = self.kedalaman();
        self.ctx.kd.deklarasi(
            nama.to_string(),
            Var {
                id,
                ty,
                ubah,
                dipindah: false,
                dipindah_medan: Vec::new(),
                kedalaman,
            },
        );
    }

    /// Parameter tipe dianggap angka: salinannya yang memastikan.
    fn bulat(&self, t: &Ty) -> bool {
        matches!(
            t,
            Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Nat | Ty::Nat8 | Ty::Param(_)
        )
    }

    fn angka(&self, t: &Ty) -> bool {
        matches!(
            t,
            Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Nat | Ty::Nat8 | Ty::Pecah | Ty::Param(_)
        )
    }

    fn cocok(&self, harap: &Ty, dapat: &Ty) -> bool {
        if harap == dapat {
            return true;
        }
        // Larik yang isinya tidak dapat disalin harus dipinjam: `f(&a)`.
        matches!((harap, dapat), (Ty::Irisan(a), Ty::Array(b, _)) if a == b && self.s.boleh_salin(a))
            || matches!((harap, dapat), (Ty::Irisan(a), Ty::Irisan(b)) if a == b)
    }

    fn catat_tipe(&mut self, id: u32, ty: Ty) {
        // Tempat yang dipakai isinya tetap tercatat sebagai isinya, walau
        // ditelusuri lagi sebagai tempat.
        let mentah = matches!(ty, Ty::Ref { .. }) && self.s.baca_lewat.contains(&id);
        if !self.probe_pindah && !mentah {
            self.s.tipe.insert(id, ty);
        }
    }
}
