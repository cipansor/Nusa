//! Pembangkit kode LLVM IR (teks) untuk NUSA.
//! Tanpa pustaka LLVM di sisi kompiler: berkas .ll dihasilkan lalu
//! dirakit oleh `llc`/`clang`. Kompiler tetap kecil dan cepat dibangun.

use crate::analisis::{urutan_nilai, Sema, StrukInfo};
use crate::ruang::nama_aman;
use crate::sintaks::ast::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

mod agregat;
mod banding;
mod ekspresi;
mod enumerasi;
mod fungsi;
mod panggilan;
mod percabangan;
mod pernyataan;
mod peta;
mod pola;
mod pustaka;
mod teks;
mod tempat;

/// Opsi pembangkitan IR.
#[derive(Clone, Copy, Debug)]
pub struct Opsi {
    /// Sisipkan pemeriksaan runtime (batas, luber, bagi nol).
    pub jaga: bool,
    /// Tingkat optimasi yang akan dipakai perakit (hanya dicatat di IR).
    pub opt: u8,
}

#[derive(Clone, Debug)]
struct Val {
    reg: String,
    ty: Ty,
}

#[derive(Clone, Debug)]
struct Lokal {
    ptr: String,
    ty: Ty,
    /// Slot ini memiliki isinya: `Daftar` dan teks di dalamnya dilepas saat
    /// lingkupnya berakhir.
    pemilik: bool,
    /// Slotnya boleh dipakai ulang setelah cakupannya berakhir.
    daur: bool,
}

pub struct Codegen<'a> {
    prog: &'a Prog,
    sema: &'a Sema,
    #[allow(dead_code)]
    pub out: String,
    teks: Vec<(String, Vec<u8>)>,
    teks_idx: HashMap<Vec<u8>, String>,
    daftar: BTreeMap<String, Ty>,
    irisan: BTreeMap<String, Ty>,
    tmp: u32,
    label: u32,
    opsi: Opsi,
    fns: Vec<FungsiIr>,
    ctx: FnCtx,
    varian: BTreeMap<String, String>,
    takaman: u32,
    /// Fungsi bantu per tipe struk (pembebas, kesetaraan), dibangkitkan
    /// sekali lalu dipanggil. Kode inline per pemakaian tumbuh eksponensial
    /// untuk struk bersarang berbentuk DAG (`A { a: B, b: B }`, dst.).
    bantu: Vec<String>,
    bantu_ada: HashSet<String>,
    /// Memo `perlu_bebas` per nama struk.
    perlu_bebas_memo: std::cell::RefCell<HashMap<String, bool>>,
    /// Memo `berteks` per nama struk.
    berteks_memo: std::cell::RefCell<HashMap<String, bool>>,
    /// Memo `bobot` per nama struk.
    bobot_memo: std::cell::RefCell<HashMap<String, u64>>,
    /// Memo `hampa` per nama struk.
    hampa_memo: std::cell::RefCell<HashMap<String, bool>>,
    /// Literal agregat konstan sebagai global hanya-baca.
    konst: Vec<String>,
    /// Register indeks dan rujukan yang sudah dievaluasi di jalur tempat,
    /// per id ekspresi (lihat `alamat_ulang`).
    tempat_siap: HashMap<u32, String>,
    /// Fungsi yang dipanggil fungsi yang sedang diturunkan.
    dipanggil: HashSet<String>,
    /// Fungsi dan closure yang dipakai sebagai nilai, per simpul graf
    /// panggilan untuk tipenya.
    sebagai_nilai: BTreeMap<String, HashSet<String>>,
    /// Deklarasi tipe lingkungan closure.
    tipe_bantu: String,
}

/// Fungsi pengguna yang sudah diturunkan. Prolog pemeriksa tumpukan disisipkan
/// belakangan, setelah graf panggilan diketahui.
struct FungsiIr {
    nama: String,
    tanda: String,
    alloca: String,
    badan: String,
    dipanggil: HashSet<String>,
}

/// Atribut setiap fungsi: `probe-stack` menyentuh bingkai besar halaman demi
/// halaman, sehingga tumpukan habis selalu mengenai halaman penjaga dan tidak
/// melompatinya ke memori lain.
const ATRIBUT: &str = "sanitize_address \"probe-stack\"=\"inline-asm\"";

/// Fungsi dengan baris IR lebih dari ini diturunkan tanpa optimasi
/// (`optnone`): CSE mesin dan alokasi register `llc` super-linear terhadap
/// ukuran satu fungsi (1.000 `jika` dalam satu fungsi dulu 9 detik).
const BARIS_OPT_MAKS: usize = 30_000;

/// Batas serupa untuk jumlah blok: penyederhanaan graf alir juga super-linear
/// terhadap banyaknya blok (`cocok` dengan ribuan `kasus`).
const BLOK_OPT_MAKS: usize = 3_000;

/// Atribut tambahan untuk fungsi berbadan `badan`.
fn tanda_raksasa(badan: &str) -> &'static str {
    let baris = badan.lines().count();
    let blok = badan.lines().filter(|b| b.ends_with(':')).count();
    if baris > BARIS_OPT_MAKS || blok > BLOK_OPT_MAKS {
        " noinline optnone"
    } else {
        ""
    }
}

/// Panggilan berturut-turut paling banyak dalam satu blok. Alokasi register
/// `llc` kuadratik terhadap pemakaian satu alamat dalam satu blok: 1.600
/// pernyataan lurus yang memanggil fungsi dengan struk yang sama dulu butuh
/// 60 detik.
const PANGGILAN_LURUS_MAKS: u32 = 64;

/// Titik masuk biner: runtime menyiapkan tumpukan lalu memanggil program.
const MAIN: &str = "
define i32 @main(i32 %argc, i8** %argv) {
  %kode = call i32 @nusa_mulai(i32 ()* @nusa.masuk, i32 %argc, i8** %argv)
  ret i32 %kode
}
";

/// Prolog fungsi rekursif: berhenti dengan pesan sebelum tumpukan habis.
const PROLOG_TUMPUKAN: &str = "  %tumpukan.sp = call i8* @llvm.stacksave()
  %tumpukan.kini = ptrtoint i8* %tumpukan.sp to i64
  %tumpukan.batas = load i64, i64* @nusa_batas_tumpukan
  %tumpukan.kurang = icmp ult i64 %tumpukan.kini, %tumpukan.batas
  br i1 %tumpukan.kurang, label %tumpukan.habis, label %tumpukan.ok
tumpukan.habis:
  call void @nusa_rekursi()
  unreachable
tumpukan.ok:
";

/// Loop yang sedang diturunkan.
#[derive(Clone)]
struct LoopCtx {
    /// Label lanjut (cek kondisi atau langkah penghitung).
    lanjut: String,
    /// Label setelah loop.
    tamat: String,
    /// Posisi `FnCtx::milik` saat loop dimulai: lokal sesudahnya
    /// dideklarasikan di dalam badan loop.
    mulai_milik: usize,
    /// Blok pembersih bersama untuk `henti` dan `lanjut` (dibuat bila perlu).
    blok_henti: Option<String>,
    blok_lanjut: Option<String>,
}

struct FnCtx {
    alloca: String,
    badan: String,
    scope: Vec<HashMap<String, Lokal>>,
    buntu: bool,
    loop_stack: Vec<LoopCtx>,
    jangan_pindah: u32,
    hasil: Ty,
    nama: String,
    /// Berkas fungsi ini, lihat [`letak`].
    modul: u32,
    /// Semua lokal fungsi ini yang memiliki memori heap, urut deklarasi.
    /// Slotnya dinolkan di blok masuk dan setelah setiap pembebasan, jadi
    /// membebaskan semuanya dari satu blok bersama selalu aman.
    milik: Vec<Lokal>,
    /// Label epilog bersama dan slot nilai kembali (dibuat bila perlu).
    epilog: Option<(String, Option<String>)>,
    /// Slot agregat besar yang siap dipakai ulang, per tipe LLVM.
    slot_bebas: HashMap<String, Vec<String>>,
    /// Slot cuplikan yang dipakai pernyataan yang sedang diturunkan.
    slot_pakai: Vec<(String, String)>,
    /// Blok gagal penjaga yang dirujuk: (kode, baris).
    gagal: BTreeSet<(i32, u32)>,
    /// Nilai baru berhitungan rujukan yang dilepas di akhir pernyataan.
    sisa: Vec<teks::Sisa>,
    /// Pernyataan yang sedang diturunkan dapat menimpa atau membuang teks
    /// yang sudah dibacanya (lihat `lindungi`).
    bahaya: bool,
    /// `jika`/`cocok` berikutnya langsung disimpan atau dikembalikan
    /// pernyataan yang sedang diturunkan.
    cabang_disimpan: bool,
    /// Lingkup variabel irisan yang sedang ditugasi: teks di larik sementara
    /// yang ditunjuknya harus hidup selama variabel itu.
    lingkup_irisan: Option<usize>,
    /// Slot hasil bersama untuk fungsi runtime pembuat teks.
    slot_teks: Option<String>,
    /// Slot bersama per tipe LLVM untuk kunci dan alamat entri `Peta`, yang
    /// hanya hidup dari penyimpanannya sampai panggilan runtime sesudahnya.
    slot_peta: HashMap<String, String>,
    /// Panggilan sejak percabangan terakhir, lihat `PANGGILAN_LURUS_MAKS`.
    panggilan_lurus: u32,
}

impl FnCtx {
    fn kosong() -> Self {
        FnCtx {
            alloca: String::new(),
            badan: String::new(),
            scope: vec![HashMap::new()],
            buntu: false,
            loop_stack: Vec::new(),
            jangan_pindah: 0,
            hasil: Ty::Kosong,
            nama: String::new(),
            modul: 0,
            milik: Vec::new(),
            epilog: None,
            slot_bebas: HashMap::new(),
            slot_pakai: Vec::new(),
            gagal: BTreeSet::new(),
            sisa: Vec::new(),
            bahaya: false,
            cabang_disimpan: false,
            lingkup_irisan: None,
            slot_teks: None,
            slot_peta: HashMap::new(),
            panggilan_lurus: 0,
        }
    }
}

/// Simbol fungsi pengguna. Titiknya memisahkan nama itu dari semua fungsi
/// runtime (`nusa_baris`, `nusa_rekursi`, …) dan fungsi bantu di IR.
fn simbol_fungsi(nama: &str) -> String {
    format!("@nusa.fungsi.{}", nama_aman(nama))
}

impl<'a> Codegen<'a> {
    fn emit(&mut self, s: &str) {
        if s.starts_with("br ") || s.starts_with("ret ") {
            self.ctx.panggilan_lurus = 0;
        } else if s.starts_with("call ") || s.contains(" = call ") {
            self.ctx.panggilan_lurus += 1;
            if self.ctx.panggilan_lurus > PANGGILAN_LURUS_MAKS {
                self.pecah_blok();
            }
        }
        if self.ctx.buntu {
            let l = self.lbl("buntu");
            self.ctx.badan.push_str(&format!("{}:\n", l));
            self.ctx.buntu = false;
        }
        self.ctx.badan.push_str("  ");
        self.ctx.badan.push_str(s);
        self.ctx.badan.push('\n');
    }

    /// Akhiri blok yang terlalu panjang dengan cabang yang tidak bisa dilebur
    /// `opt`. Aman di mana saja: IR ini tidak memakai `phi`.
    fn pecah_blok(&mut self) {
        self.ctx.panggilan_lurus = 0;
        let (n, c) = (self.tmp(), self.tmp());
        self.emit(&format!("{} = load volatile i8, i8* @nusa.pisah", n));
        self.emit(&format!("{} = icmp eq i8 {}, 0", c, n));
        self.jaga_selalu(&c, 0, 0);
    }

    /// Letak `span` di berkas fungsi ini, untuk galat runtime.
    fn letak(&self, span: Span) -> u32 {
        letak(self.ctx.modul, span)
    }

    fn alloca(&mut self, ty: &str) -> String {
        let n = self.tmp();
        let nm = format!("%a{}", &n[2..]);
        self.ctx
            .alloca
            .push_str(&format!("  {} = alloca {}\n", nm, ty));
        nm
    }

    fn muat(&mut self, ptr: &str, ty: &Ty) -> String {
        if self.besar(ty) {
            let a = self.sementara(ty);
            self.salin_memori(&a, ty, ptr);
            return a;
        }
        if self.hampa(ty) {
            return "zeroinitializer".to_string();
        }
        let t = self.llty(ty);
        let n = self.tmp();
        self.emit(&format!("{} = load {}, {}* {}", n, t, t, ptr));
        n
    }

    fn simpan(&mut self, ptr: &str, ty: &Ty, val: &str) {
        if self.besar(ty) {
            if val == "zeroinitializer" {
                self.nolkan_memori(ptr, ty);
            } else {
                self.salin_memori(ptr, ty, val);
            }
            return;
        }
        if self.hampa(ty) {
            return;
        }
        let t = self.llty(ty);
        self.emit(&format!("store {} {}, {}* {}", t, val, t, ptr));
    }

    fn masuk(&mut self) {
        self.ctx.scope.push(HashMap::new());
    }

    /// Tipe yang memiliki memori heap (wadah, muatan berkotak): nilainya
    /// berpindah, tidak disalin.
    fn perlu_bebas(&self, ty: &Ty) -> bool {
        match ty {
            t if t.wadah() => true,
            Ty::Array(d, _) => self.perlu_bebas(d),
            Ty::Nama(n) => {
                if let Some(&b) = self.perlu_bebas_memo.borrow().get(n) {
                    return b;
                }
                let b = self.sema.memuat_heap(ty);
                self.perlu_bebas_memo.borrow_mut().insert(n.clone(), b);
                b
            }
            _ => false,
        }
    }

    /// Bangkitkan fungsi bantu `nama` sekali: `isi` menulis badannya ke
    /// konteks fungsi baru, lalu konteks fungsi yang sedang diturunkan
    /// dipulihkan.
    fn fungsi_bantu(&mut self, nama: &str, tanda_tangan: &str, isi: impl FnOnce(&mut Self)) {
        if !self.bantu_ada.insert(nama.to_string()) {
            return;
        }
        let lama = std::mem::replace(&mut self.ctx, FnCtx::kosong());
        isi(self);
        self.tulis_blok_gagal();
        let ctx = std::mem::replace(&mut self.ctx, lama);
        self.bantu.push(format!(
            "define internal {} {}{} {{\nmasuk:\n{}{}}}\n",
            tanda_tangan,
            ATRIBUT,
            tanda_raksasa(&ctx.badan),
            ctx.alloca,
            ctx.badan
        ));
    }

    /// Bebaskan memori lokal lalu nolkan slotnya, sehingga pembebasan
    /// berikutnya (blok bersama `kembali`/`henti`/`lanjut`) tidak ganda.
    fn bebas_lokal(&mut self, l: &Lokal) {
        if l.pemilik {
            let v = self.lihat(&l.ptr, &l.ty);
            self.lepas_nilai(&v, &l.ty);
            self.simpan(&l.ptr, &l.ty, "zeroinitializer");
        }
    }

    /// Blok pembersih bersama: bebaskan `milik[mulai..]` lalu lompat.
    fn blok_bersih(&mut self, label: &str, mulai: usize, tujuan: &str) {
        self.ctx.badan.push_str(&format!("{}:\n", label));
        self.ctx.buntu = false;
        let lok: Vec<Lokal> = self.ctx.milik[mulai..].to_vec();
        for l in &lok {
            self.bebas_lokal(l);
        }
        self.emit(&format!("br label %{}", tujuan));
        self.ctx.buntu = true;
    }

    /// Tinggalkan loop terdalam lewat `henti` (`lanjut = false`) atau
    /// `lanjut`. Lokal badan loop dibebaskan di satu blok bersama per loop,
    /// jadi banyak `henti` tidak menggandakan kode pembebasan.
    fn lompat_loop(&mut self, lanjut: bool) {
        let Some(lp) = self.ctx.loop_stack.last().cloned() else {
            return;
        };
        let tujuan = if self.ctx.milik.len() > lp.mulai_milik {
            let ada = if lanjut {
                &lp.blok_lanjut
            } else {
                &lp.blok_henti
            };
            match ada {
                Some(l) => l.clone(),
                None => {
                    let l = self.lbl(if lanjut {
                        "lanjut.bersih"
                    } else {
                        "henti.bersih"
                    });
                    if let Some(top) = self.ctx.loop_stack.last_mut() {
                        if lanjut {
                            top.blok_lanjut = Some(l.clone());
                        } else {
                            top.blok_henti = Some(l.clone());
                        }
                    }
                    l
                }
            }
        } else if lanjut {
            lp.lanjut.clone()
        } else {
            lp.tamat.clone()
        };
        self.emit(&format!("br label %{}", tujuan));
        self.ctx.buntu = true;
    }

    fn mulai_loop(&mut self, lanjut: &str, tamat: &str) {
        let mulai_milik = self.ctx.milik.len();
        self.ctx.loop_stack.push(LoopCtx {
            lanjut: lanjut.to_string(),
            tamat: tamat.to_string(),
            mulai_milik,
            blok_henti: None,
            blok_lanjut: None,
        });
    }

    /// Tutup loop terdalam: tulis blok pembersih bersamanya bila dipakai.
    fn selesai_loop(&mut self) {
        let Some(lp) = self.ctx.loop_stack.pop() else {
            return;
        };
        if !self.ctx.buntu {
            self.emit(&format!("br label %{}", lp.lanjut));
            self.ctx.buntu = true;
        }
        if let Some(l) = &lp.blok_henti {
            self.blok_bersih(l, lp.mulai_milik, &lp.tamat);
        }
        if let Some(l) = &lp.blok_lanjut {
            self.blok_bersih(l, lp.mulai_milik, &lp.lanjut);
        }
    }

    /// `kembali`: lewat epilog bersama bila fungsi memiliki lokal ber-heap,
    /// supaya n `kembali` tidak masing-masing membebaskan n lokal.
    fn kembali(&mut self, nilai: Option<Val>) {
        // Agregat besar ditulis langsung ke slot pemanggil.
        let nilai = match nilai {
            Some(v) if self.besar(&v.ty) => {
                self.simpan("%hasil", &v.ty, &v.reg);
                None
            }
            lain => lain,
        };
        if self.ctx.milik.is_empty() {
            match nilai {
                Some(v) => {
                    let t = self.llty(&v.ty);
                    self.emit(&format!("ret {} {}", t, v.reg));
                }
                None => self.emit("ret void"),
            }
            self.ctx.buntu = true;
            return;
        }
        if self.ctx.epilog.is_none() {
            let l = self.lbl("epilog");
            let bernilai = self.ctx.hasil != Ty::Kosong && !self.besar(&self.ctx.hasil);
            let slot = bernilai.then(|| {
                let t = self.llty(&self.ctx.hasil.clone());
                self.alloca(&t)
            });
            self.ctx.epilog = Some((l, slot));
        }
        let Some((label, slot)) = self.ctx.epilog.clone() else {
            return;
        };
        if let (Some(v), Some(slot)) = (nilai, &slot) {
            let hasil = self.ctx.hasil.clone();
            self.simpan(slot, &hasil, &v.reg);
        }
        self.emit(&format!("br label %{}", label));
        self.ctx.buntu = true;
    }

    fn tulis_epilog(&mut self) {
        let Some((label, slot)) = self.ctx.epilog.take() else {
            return;
        };
        self.ctx.badan.push_str(&format!("{}:\n", label));
        self.ctx.buntu = false;
        let lok: Vec<Lokal> = self.ctx.milik.clone();
        for l in &lok {
            if l.pemilik {
                let v = self.lihat(&l.ptr, &l.ty);
                self.lepas_nilai(&v, &l.ty);
            }
        }
        match slot {
            Some(slot) => {
                let hasil = self.ctx.hasil.clone();
                let t = self.llty(&hasil);
                let v = self.muat(&slot, &hasil);
                self.emit(&format!("ret {} {}", t, v));
            }
            None => self.emit("ret void"),
        }
        self.ctx.buntu = true;
    }

    /// Bebaskan lokal pada cakupan `mulai..` tanpa mem-pop-nya. Dipakai pada
    /// `kembali`/`henti`/`lanjut`, yang meninggalkan cakupan lewat cabang
    /// kontrol dan tidak melewati `keluar()`.
    fn bebas_lingkup_dari(&mut self, mulai: usize) {
        let mut lok: Vec<Lokal> = self
            .ctx
            .scope
            .iter()
            .skip(mulai)
            .flat_map(|s| s.values().cloned())
            .collect();
        lok.sort_by(|a, b| a.ptr.cmp(&b.ptr));
        for l in &lok {
            self.bebas_lokal(l);
        }
    }

    fn keluar(&mut self) {
        let skop = self.ctx.scope.pop().unwrap_or_default();
        let mut nama: Vec<&String> = skop.keys().collect();
        nama.sort();
        for n in nama {
            if let Some(l) = skop.get(n) {
                self.bebas_lokal(l);
                if l.daur {
                    let t = self.llty(&l.ty);
                    self.ctx
                        .slot_bebas
                        .entry(t)
                        .or_default()
                        .push(l.ptr.clone());
                }
            }
        }
    }

    /// Lingkup tempat variabel akar tempat `e` dideklarasikan.
    fn lingkup_akar(&self, e: &Expr) -> Option<usize> {
        match &e.kind {
            ExprKind::Var(n) => self.ctx.scope.iter().rposition(|s| s.contains_key(n)),
            ExprKind::Medan { dasar, .. } | ExprKind::Indeks { dasar, .. } => {
                self.lingkup_akar(dasar)
            }
            _ => None,
        }
    }

    fn cari(&self, nama: &str) -> Option<Lokal> {
        for s in self.ctx.scope.iter().rev() {
            if let Some(l) = s.get(nama) {
                return Some(l.clone());
            }
        }
        None
    }

    fn ikat(&mut self, nama: &str, l: Lokal) {
        let lingkup = self.ctx.scope.len() - 1;
        self.ikat_di(lingkup, nama, l);
    }

    fn ikat_di(&mut self, lingkup: usize, nama: &str, l: Lokal) {
        if l.pemilik {
            // Nolkan di blok masuk: blok pembersih bersama boleh membebaskan
            // lokal yang belum diinisialisasi pada jalur tertentu.
            let badan = std::mem::take(&mut self.ctx.badan);
            let buntu = std::mem::replace(&mut self.ctx.buntu, false);
            self.simpan(&l.ptr, &l.ty, "zeroinitializer");
            let nol = std::mem::replace(&mut self.ctx.badan, badan);
            self.ctx.buntu = buntu;
            self.ctx.alloca.push_str(&nol);
            self.ctx.milik.push(l.clone());
        }
        self.ctx.scope[lingkup].insert(nama.to_string(), l);
    }

    pub fn baru(prog: &'a Prog, sema: &'a Sema, opsi: Opsi) -> Self {
        Codegen {
            prog,
            sema,
            out: String::new(),
            teks: Vec::new(),
            teks_idx: HashMap::new(),
            daftar: BTreeMap::new(),
            irisan: BTreeMap::new(),
            tmp: 0,
            label: 0,
            opsi,
            fns: Vec::new(),
            ctx: FnCtx::kosong(),
            varian: sema
                .enumerasi
                .keys()
                .map(|k| (k.clone(), format!("@.varian.{}", nama_aman(k))))
                .collect(),
            takaman: 0,
            bantu: Vec::new(),
            bantu_ada: HashSet::new(),
            perlu_bebas_memo: Default::default(),
            berteks_memo: Default::default(),
            bobot_memo: Default::default(),
            hampa_memo: Default::default(),
            konst: Vec::new(),
            tempat_siap: HashMap::new(),
            dipanggil: HashSet::new(),
            sebagai_nilai: BTreeMap::new(),
            tipe_bantu: String::new(),
        }
    }

    fn tmp(&mut self) -> String {
        self.tmp += 1;
        format!("%t{}", self.tmp)
    }

    fn lbl(&mut self, dasar: &str) -> String {
        self.label += 1;
        format!("{}{}", dasar, self.label)
    }

    fn mangle(t: &Ty) -> String {
        match t {
            Ty::Bil => "bil".into(),
            Ty::Bil32 => "bil32".into(),
            Ty::Bil8 => "bil8".into(),
            Ty::Nat => "nat".into(),
            Ty::Nat8 => "nat8".into(),
            Ty::Pecah => "pc".into(),
            Ty::Log => "lg".into(),
            Ty::Huruf => "hr".into(),
            Ty::Teks => "tk".into(),
            Ty::Kosong | Ty::Galat | Ty::Param(_) | Ty::Terap(..) => "ks".into(),
            Ty::Array(d, n) => format!("a{}_{}", n, Self::mangle(d)),
            Ty::Irisan(d) => format!("i_{}", Self::mangle(d)),
            Ty::Ref { ubah, dalam } => {
                format!("r{}_{}", if *ubah { "u" } else { "s" }, Self::mangle(dalam))
            }
            Ty::Daftar(d) => format!("d_{}", Self::mangle(d)),
            Ty::Himpunan(d) => format!("h_{}", Self::mangle(d)),
            Ty::Peta(k, v) => {
                // Panjangnya memisahkan kedua nama tanpa ragu.
                let k = Self::mangle(k);
                format!("p{}_{}_{}", k.len(), k, Self::mangle(v))
            }
            Ty::Nama(n) => format!("n_{}", nama_aman(n)),
            Ty::Fungsi(_) => "f".into(),
        }
    }

    fn llty(&mut self, t: &Ty) -> String {
        match t {
            Ty::Bil | Ty::Nat => "i64".into(),
            Ty::Bil32 => "i32".into(),
            Ty::Bil8 | Ty::Nat8 | Ty::Huruf => "i8".into(),
            Ty::Pecah => "double".into(),
            Ty::Log => "i1".into(),
            // Parameter tipe tidak pernah sampai ke sini, lihat
            // `analisis::generik`.
            Ty::Kosong | Ty::Galat | Ty::Param(_) | Ty::Terap(..) => "void".into(),
            Ty::Teks => "%teks".into(),
            Ty::Fungsi(_) => "%fungsi".into(),
            Ty::Array(d, n) => {
                let d = self.llty(d);
                format!("[{} x {}]", n, d)
            }
            Ty::Irisan(d) => {
                let m = Self::mangle(&Ty::Irisan(d.clone()));
                self.irisan.insert(m.clone(), (**d).clone());
                format!("%irisan.{}", m)
            }
            Ty::Daftar(d) => {
                let m = Self::mangle(&Ty::Daftar(d.clone()));
                self.daftar.insert(m.clone(), (**d).clone());
                format!("%daftar.{}", m)
            }
            Ty::Peta(..) | Ty::Himpunan(_) => "i8*".into(),
            Ty::Ref { dalam, .. } => {
                let d = self.llty(dalam);
                format!("{}*", d)
            }
            Ty::Nama(n) => {
                if let Some(e) = self.sema.enumerasi.get(n) {
                    if e.bermuatan {
                        format!("%enum.{}", nama_aman(n))
                    } else {
                        "i32".into()
                    }
                } else {
                    format!("%struk.{}", nama_aman(n))
                }
            }
        }
    }

    /// Ukuran tepat tipe `t` dalam byte menurut tata letak target, termasuk
    /// padding, dihitung LLVM sendiri (`getelementptr` dari null). Dipakai
    /// untuk elemen `Daftar<T>`: ukuran yang terlalu kecil membuat runtime
    /// menyalin sebagian elemen lalu membaca di luar batas.
    fn ukuran(&mut self, t: &Ty) -> String {
        if *t == Ty::Kosong {
            return "0".into();
        }
        let lt = self.llty(t);
        let g = self.tmp();
        let n = self.tmp();
        self.emit(&format!(
            "{} = getelementptr {}, {}* null, i32 1",
            g, lt, lt
        ));
        self.emit(&format!("{} = ptrtoint {}* {} to i64", n, lt, g));
        n
    }

    fn label_mulai(&mut self, l: &str) {
        self.ctx.badan.push_str(&format!("{}:\n", l));
        self.ctx.buntu = false;
    }

    fn teks_konst(&mut self, isi: &str) -> String {
        let bytes = isi.as_bytes().to_vec();
        if let Some(n) = self.teks_idx.get(&bytes) {
            return n.clone();
        }
        let nama = format!("@.t{}", self.teks.len());
        self.teks.push((nama.clone(), bytes.clone()));
        self.teks_idx.insert(bytes, nama.clone());
        nama
    }

    fn tutup_blok(&mut self) {
        let perlu = match self.ctx.badan.lines().rev().find(|l| !l.trim().is_empty()) {
            Some(l) => {
                let l = l.trim_start();
                !(l.starts_with("ret ")
                    || l.starts_with("br ")
                    || l == "unreachable"
                    || l.ends_with(':'))
            }
            None => false,
        };
        if perlu {
            self.emit("unreachable");
        }
    }

    fn fungsi(&mut self, f: &Fungsi) {
        self.tmp = 0;
        self.label = 0;
        self.ctx = FnCtx::kosong();
        self.ctx.hasil = f.hasil.clone();
        self.ctx.nama = f.nama.clone();
        self.ctx.modul = f.modul;
        let params = f.params.iter().map(|p| (p.nama.as_str(), &p.ty));
        let sig = self.param_ir(params, &f.hasil);
        for s in &f.badan.stmts {
            self.stmt(s);
        }
        self.tutup_fungsi(&f.nama, &simbol_fungsi(&f.nama), "define", &sig);
    }

    /// Ikat parameter fungsi yang sedang diturunkan; hasilnya tanda tangannya.
    fn param_ir<'t>(
        &mut self,
        params: impl Iterator<Item = (&'t str, &'t Ty)>,
        hasil: &Ty,
    ) -> Vec<String> {
        let mut sig = Vec::new();
        if self.besar(hasil) {
            sig.push(format!("{} noalias %hasil", self.llty_nilai(hasil)));
        }
        for (nama, ty) in params {
            let t = self.llty_nilai(ty);
            let pn = format!("%p.{}", nama);
            sig.push(format!("{} {}", t, pn));
            // Nilai pindah menjadi milik fungsi ini; nilai salin (termasuk
            // teksnya) tetap milik pemanggil selama panggilan.
            let pemilik = self.perlu_bebas(ty);
            // Parameter tidak dapat diubah dan pemanggil tidak menulis
            // cuplikannya selama panggilan, jadi agregat besar tanpa heap
            // dipakai langsung dari alamat yang dikirim.
            let ptr = if self.besar(ty) && !pemilik {
                pn
            } else {
                let lt = self.llty(ty);
                let a = self.alloca(&lt);
                self.simpan(&a, ty, &pn);
                a
            };
            self.ikat(
                nama,
                Lokal {
                    ptr,
                    ty: ty.clone(),
                    pemilik,
                    daur: false,
                },
            );
        }
        sig
    }

    /// Akhiri badan yang sedang diturunkan dan catat fungsinya.
    fn tutup_fungsi(&mut self, nama: &str, simbol: &str, awalan: &str, sig: &[String]) {
        let hasil = self.ctx.hasil.clone();
        if !self.ctx.buntu {
            if hasil == Ty::Kosong {
                self.kembali(None);
            } else {
                self.bebas_lingkup_dari(0);
                self.emit("unreachable");
            }
        }
        self.tulis_epilog();
        self.ctx.scope.clear();
        self.tutup_blok();
        self.tulis_blok_gagal();
        let ret = if self.besar(&hasil) {
            "void".to_string()
        } else {
            self.llty(&hasil)
        };
        self.fns.push(FungsiIr {
            nama: nama.to_string(),
            tanda: format!(
                "{} {} {}({}) {}",
                awalan,
                ret,
                simbol,
                sig.join(", "),
                ATRIBUT
            ),
            alloca: std::mem::take(&mut self.ctx.alloca),
            badan: std::mem::take(&mut self.ctx.badan),
            dipanggil: std::mem::take(&mut self.dipanggil),
        });
    }

    fn utama(&mut self) -> String {
        let hasil = self
            .sema
            .sig
            .get("utama")
            .map(|s| s.hasil.clone())
            .unwrap_or(Ty::Kosong);
        let masuk = simbol_fungsi("utama");
        let (mut daftar, mut awal) = (String::new(), String::new());
        if self.prog.berkas.len() > 1 {
            // Nama modul untuk galat runtime, lihat `letak`.
            let nama = self.prog.berkas.clone();
            let isi: Vec<String> = nama
                .iter()
                .map(|n| format!("i8* {}", self.teks_konst(&format!("{n}\0"))))
                .collect();
            let t = format!("[{} x i8*]", isi.len());
            daftar = format!(
                "declare void @nusa_atur_berkas(i8**)\n@nusa.berkas = private constant {t} [{}]\n",
                isi.join(", ")
            );
            awal = format!("  call void @nusa_atur_berkas(i8** getelementptr ({t}, {t}* @nusa.berkas, i64 0, i64 0))\n");
        }
        let badan = if hasil == Ty::Kosong {
            format!("  call void {masuk}()\n  ret i32 0\n")
        } else {
            let r = self.tmp();
            format!("  {r} = call i64 {masuk}()\n  %kode = trunc i64 {r} to i32\n  ret i32 %kode\n")
        };
        format!("{daftar}define internal i32 @nusa.masuk() {ATRIBUT} {{\n{awal}{badan}}}\n{MAIN}")
    }

    pub fn hasil(mut self) -> String {
        for f in &self.prog.fungsi {
            if !f.luar && !f.lemma {
                self.fungsi(f);
            }
        }
        let utama = self.utama();
        let mut m = String::new();
        m.push_str(&format!("; Modul Nusa (opt={})\n", self.opsi.opt));
        // Triple target sengaja tidak ditulis: `llc`/`clang` memakai target
        // mesin tuan rumah, sehingga IR yang sama dapat dirakit di Linux,
        // macOS, x86-64, maupun AArch64.
        m.push('\n');
        m.push_str("%teks = type { i8*, i64, i8* }\n%fungsi = type { i8*, i8* }\n");
        m.push_str(peta::RUNTIME);
        let tipe_enum = self.tipe_enumerasi();
        m.push_str(&tipe_enum);
        let mut struk_urut: Vec<(String, Arc<StrukInfo>)> = self
            .sema
            .struk
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        struk_urut.sort_by(|a, b| a.0.cmp(&b.0));
        for (nama, info) in struk_urut {
            let mut medan = Vec::new();
            for (_, t) in &info.medan {
                medan.push(self.llty(t));
            }
            m.push_str(&format!(
                "%struk.{} = type {{ {} }}\n",
                nama_aman(&nama),
                medan.join(", ")
            ));
        }
        self.tipe_wadah(&mut m);
        m.push_str(&self.tipe_bantu);
        let mut enum_urut: Vec<(String, String, Vec<String>)> = self
            .sema
            .enumerasi
            .iter()
            .map(|(k, v)| {
                (
                    k.clone(),
                    self.varian.get(k).cloned().unwrap_or_default(),
                    v.varian.clone(),
                )
            })
            .collect();
        enum_urut.sort();
        for (_nama_enum, label, varian) in enum_urut {
            let mut isi = Vec::new();
            for v in &varian {
                let l = self.teks_konst(v);
                isi.push(format!("%teks {{ i8* {}, i64 {}, i8* null }}", l, v.len()));
            }
            m.push_str(&format!(
                "{} = private unnamed_addr constant [{} x %teks] [{}]\n",
                label,
                varian.len(),
                isi.join(", ")
            ));
        }
        m.push('\n');
        for (nama, isi) in &self.teks {
            let mut s = String::new();
            for b in isi {
                match *b {
                    0x20..=0x21 | 0x23..=0x5B | 0x5D..=0x7E => s.push(*b as char),
                    lain => s.push_str(&format!("\\{:02X}", lain)),
                }
            }
            m.push_str(&format!(
                "{} = private unnamed_addr constant [{} x i8] c\"{}\"\n",
                nama,
                isi.len(),
                s
            ));
        }
        let huruf: String = (0..=255u8).map(|b| format!("\\{:02X}", b)).collect();
        m.push_str(&format!(
            "{} = private unnamed_addr constant [256 x i8] c\"{}\"\n",
            teks::TABEL_HURUF,
            huruf
        ));
        for k in &self.konst {
            m.push_str(k);
        }
        m.push('\n');
        m.push_str(&self.ekstern());
        m.push('\n');
        for (f, rekursif) in self.fns.iter().zip(self.rekursif()) {
            m.push_str(&f.tanda);
            m.push_str(tanda_raksasa(&f.badan));
            m.push_str(" {\n");
            m.push_str(&f.alloca);
            if rekursif {
                m.push_str(PROLOG_TUMPUKAN);
            }
            m.push_str(&f.badan);
            m.push_str("}\n\n");
        }
        for f in &self.bantu {
            m.push_str(f);
            m.push('\n');
        }
        m.push_str("@nusa.pisah = internal global i8 0\n");
        m.push_str(teks::HITUNGAN);
        m.push_str(fungsi::HITUNGAN);
        m.push_str(&utama);
        m
    }

    /// Definisi semua tipe `Daftar` dan irisan. Elemennya boleh menyebut wadah
    /// lain yang baru ketahuan di sini (`Daftar<Daftar<T>>`).
    fn tipe_wadah(&mut self, m: &mut String) {
        let mut ada: HashSet<String> = HashSet::new();
        loop {
            let daftar = self
                .daftar
                .iter()
                .map(|(k, t)| (k, t, "daftar", ", i64, i64"));
            let irisan = self.irisan.iter().map(|(k, t)| (k, t, "irisan", ", i64"));
            let baru: Vec<_> = daftar
                .chain(irisan)
                .filter(|(k, ..)| !ada.contains(*k))
                .map(|(k, t, jenis, sisa)| (k.clone(), t.clone(), jenis, sisa))
                .collect();
            if baru.is_empty() {
                return;
            }
            for (k, t, jenis, sisa) in baru {
                let e = self.llty(&t);
                m.push_str(&format!("%{jenis}.{k} = type {{ {e}*{sisa} }}\n"));
                ada.insert(k);
            }
        }
    }

    /// Fungsi yang ikut dalam siklus graf panggilan, seurut `fns`.
    fn rekursif(&self) -> Vec<bool> {
        let fungsi = self.fns.iter().map(|f| (f.nama.as_str(), &f.dipanggil));
        let nilai = self.sebagai_nilai.iter().map(|(n, f)| (n.as_str(), f));
        let semua: Vec<_> = fungsi.chain(nilai).collect();
        let idx: HashMap<&str, usize> = semua
            .iter()
            .enumerate()
            .map(|(i, (nama, _))| (*nama, i))
            .collect();
        let graf: Vec<Vec<usize>> = semua
            .iter()
            .map(|(_, tujuan)| {
                let tujuan = tujuan.iter();
                tujuan
                    .filter_map(|n| idx.get(n.as_str()).copied())
                    .collect()
            })
            .collect();
        let mut siklus = crate::graf::dalam_siklus(&graf);
        siklus.truncate(self.fns.len());
        siklus
    }

    fn ekstern(&self) -> String {
        let mut s = String::new();
        for w in [8u32, 32, 64] {
            for (tanda, op) in [
                ("s", "add"),
                ("s", "sub"),
                ("s", "mul"),
                ("u", "add"),
                ("u", "sub"),
                ("u", "mul"),
            ] {
                s.push_str(&format!(
                    "declare {{ i{}, i1 }} @llvm.{}{}.with.overflow.i{}(i{}, i{})\n",
                    w, tanda, op, w, w, w
                ));
            }
        }
        s.push_str("@nusa_batas_tumpukan = external global i64\n");
        s.push_str("declare i8* @llvm.stacksave()\n");
        s.push_str("declare i32 @nusa_mulai(i32 ()*, i32, i8**)\n");
        s.push_str("declare void @nusa_rekursi() cold noreturn\n");
        s.push_str("declare void @nusa_gagal(i32, i32) cold noreturn\n");
        s.push_str("declare void @nusa_tegas(i8*, i64, i32) cold noreturn\n");
        s.push_str("declare void @nusa_panic(i8*, i64) cold noreturn\n");
        s.push_str("declare void @nusa_baris()\n");
        s.push_str("declare void @nusa_daftar_tambah(i8**, i64*, i64*, i8*, i64)\n");
        s.push_str("declare void @nusa_daftar_sisip(i8**, i64*, i64*, i64, i8*, i64)\n");
        s.push_str("declare void @nusa_daftar_hapus(i8**, i64*, i64, i8*, i64)\n");
        s.push_str("declare void @nusa_daftar_tukar(i8**, i64, i64, i64, i64)\n");
        s.push_str("declare void @nusa_daftar_bebas(i8*)\n");
        s.push_str("declare void @nusa_urutkan(i8*, i64, i64, i32 (i8*, i8*, i8*)*, i8*)\n");
        s.push_str("declare void @nusa_urutkan_biasa(i8*, i64, i32)\n");
        s.push_str("declare void @nusa_env_bebas(i8*) cold\n");
        s.push_str("declare i8* @nusa_kotak(i64)\n");
        s.push_str("declare void @nusa_lepas_isi(i8*, i64, i64, void (i8*)*)\n");
        s.push_str("declare i32 @nusa_sama_isi(i8*, i64, i8*, i64, i64, i32 (i8*, i8*)*)\n");
        s.push_str("declare void @llvm.memcpy.p0i8.p0i8.i64(i8*, i8*, i64, i1)\n");
        s.push_str("declare void @llvm.memset.p0i8.i64(i8*, i8, i64, i1)\n");
        s.push_str("declare i128 @llvm.fptosi.sat.i128.f64(double)\n");
        s.push_str("declare i1 @nusa_teks_sama(i8*, i64, i8*, i64)\n");
        s.push_str("declare i32 @nusa_teks_banding(i8*, i64, i8*, i64)\n");
        s.push_str("declare i64 @nusa_teks_pilih(i8*, i64, %teks*, i64)\n");
        s.push_str("declare void @nusa_teks_bebas(i8*) cold\n");
        s.push_str("declare void @nusa_teks_sambung(%teks*, i8*, i64, i8*, i8*, i64, i8*)\n");
        s.push_str("declare void @nusa_teks_bil(%teks*, i64)\n");
        s.push_str("declare void @nusa_teks_nat(%teks*, i64)\n");
        s.push_str("declare void @nusa_teks_pecah(%teks*, double)\n");
        s.push_str("declare i32 @nusa_banding_memori(i8*, i8*, i64)\n");
        s.push_str("declare i64 @nusa_teks_cari(i8*, i64, i8*, i64)\n");
        s.push_str("declare void @nusa_teks_pisah(i8*, i8*, i64, i8*, i8*, i64)\n");
        s.push_str("declare void @nusa_teks_ganti(%teks*, i8*, i64, i8*, i8*, i64, i8*, i64)\n");
        s.push_str("declare void @nusa_teks_gabung(%teks*, %teks*, i64, i8*, i64)\n");
        s.push_str("declare void @nusa_teks_baris(i8*, i8*, i64, i8*)\n");
        s.push_str("declare void @nusa_baca_baris(%teks*, i8*, i64, i32)\n");
        s.push_str("declare void @nusa_baca_berkas(%teks*, i8*, i64, i32)\n");
        s.push_str("declare i32 @nusa_ada_baris(i32)\n");
        s.push_str("declare i32 @nusa_bisa_baca(i8*, i64)\n");
        s.push_str("declare void @nusa_tulis_berkas(i8*, i64, i8*, i64, i32, i32)\n");
        s.push_str("declare i32 @nusa_bisa_tulis(i8*, i64)\n");
        s.push_str("declare void @nusa_argumen(i8*)\n");
        s.push_str("declare i32 @nusa_teks_bisa_bil(i8*, i64)\n");
        s.push_str("declare i32 @nusa_teks_bisa_pecah(i8*, i64)\n");
        s.push_str("declare i64 @nusa_teks_ke_bulat(i8*, i64, i64, i64, i32)\n");
        s.push_str("declare double @nusa_teks_ke_pecah(i8*, i64, i32)\n");
        for e in ["cetak", "tulis"] {
            s.push_str(&format!("declare void @nusa_{}_bil(i64)\n", e));
            s.push_str(&format!("declare void @nusa_{}_nat(i64)\n", e));
            s.push_str(&format!("declare void @nusa_{}_pecah(double)\n", e));
            s.push_str(&format!("declare void @nusa_{}_log(i32)\n", e));
            s.push_str(&format!("declare void @nusa_{}_teks(i8*, i64)\n", e));
            s.push_str(&format!("declare void @nusa_{}_huruf(i8)\n", e));
            s.push_str(&format!(
                "declare void @nusa_{}_varian(i32, %teks*, i32)\n",
                e
            ));
        }
        s
    }
}
