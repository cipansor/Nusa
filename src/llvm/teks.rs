//! Kepemilikan dan pembuatan `teks` di biner.
//!
//! `%teks = { byte, panjang, pemilik }`. Pemiliknya penyangga berhitungan
//! rujukan di runtime, atau null untuk teks tetap (literal, nama varian,
//! satu huruf). Isi teks tidak pernah berubah, jadi menyalin dan memotong
//! cukup berbagi penyangga.
//!
//! Aturan hitungannya:
//!
//! - Nilai SSA bertipe *salin* yang memuat teks hanya meminjam: penyangganya
//!   dijamin hidup sampai pernyataannya selesai. Nilai baru (hasil fungsi,
//!   sambungan) dititipkan di `FnCtx::sisa` dan dilepas di sana.
//! - Menyimpan ke tempat (variabel, medan, elemen, hasil fungsi) menambah
//!   hitungan ([`Codegen::miliki`]); menimpa atau membuang isinya
//!   menguranginya.
//! - Nilai bertipe *pindah* (memuat `Daftar`) membawa teksnya sendiri:
//!   yang menerima nilainya juga menerima hitungannya.

use super::*;

/// Nilai baru yang dilepas di akhir pernyataan.
#[derive(Clone, Debug)]
pub(super) struct Sisa {
    reg: String,
    ty: Ty,
    /// `reg` adalah alamat slot; isinya dibaca saat dilepas, karena sebagian
    /// medannya boleh sudah dipindahkan keluar.
    slot: bool,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Rawat {
    Tahan,
    Lepas,
}

impl Rawat {
    pub(super) fn nama(self) -> &'static str {
        match self {
            Rawat::Tahan => "tahan",
            Rawat::Lepas => "lepas",
        }
    }
}

/// Fungsi hitungan rujukan, ditulis dalam IR supaya dapat disisipkan `opt`:
/// untuk teks tetap (pemilik null) seluruhnya terlipat habis.
pub(super) const HITUNGAN: &str = "
define internal void @nusa.teks.tahan(i8* %p) {
  %kosong = icmp eq i8* %p, null
  br i1 %kosong, label %tamat, label %naik
naik:
  %c = bitcast i8* %p to i64*
  %n = load i64, i64* %c
  %m = add i64 %n, 1
  store i64 %m, i64* %c
  br label %tamat
tamat:
  ret void
}

define internal void @nusa.teks.lepas(i8* %p) {
  %kosong = icmp eq i8* %p, null
  br i1 %kosong, label %tamat, label %turun
turun:
  %c = bitcast i8* %p to i64*
  %n = load i64, i64* %c
  %m = add i64 %n, -1
  store i64 %m, i64* %c
  %nol = icmp eq i64 %m, 0
  br i1 %nol, label %bebas, label %tamat
bebas:
  call void @nusa_teks_bebas(i8* %p)
  br label %tamat
tamat:
  ret void
}
";

/// Tabel 256 byte untuk teks satu huruf.
pub(super) const TABEL_HURUF: &str = "@nusa.huruf";

impl<'a> Codegen<'a> {
    /// Nilai `ty` memuat `teks` atau `fungsi(…)`, yang keduanya berhitungan
    /// rujukan, secara langsung (bukan lewat `Daftar`, irisan, atau rujukan).
    pub(super) fn berteks(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Teks => true,
            Ty::Fungsi(t) => t.pegang == Pegang::Milik,
            Ty::Array(d, _) => self.berteks(d),
            Ty::Nama(n) => {
                if let Some(&b) = self.berteks_memo.borrow().get(n) {
                    return b;
                }
                // Muatan di kotaknya sendiri tidak dihitung, jadi rekursi ini
                // berhenti.
                let b = match self.sema.enumerasi.get(n) {
                    Some(e) => {
                        let mut muatan = e.muatan.iter().flatten();
                        muatan.any(|t| !self.sema.dikotakkan(n, t) && self.berteks(t))
                    }
                    None => self.sema.isi_tipe(n).iter().any(|t| self.berteks(t)),
                };
                self.berteks_memo.borrow_mut().insert(n.clone(), b);
                b
            }
            _ => false,
        }
    }

    /// Tempat bertipe `ty` harus dilepas saat dibuang atau ditimpa.
    pub(super) fn perlu_rawat(&self, ty: &Ty) -> bool {
        self.perlu_bebas(ty) || self.berteks(ty)
    }

    /// Tipe salin yang memuat teks: nilainya hanya meminjam penyangga.
    fn salin_berteks(&self, ty: &Ty) -> bool {
        self.berteks(ty) && !self.perlu_bebas(ty)
    }

    /// Lepaskan semua yang dimiliki nilai `reg`.
    pub(super) fn lepas_nilai(&mut self, reg: &str, ty: &Ty) {
        self.rawat(Rawat::Lepas, reg, ty);
    }

    /// Tambah hitungan setiap teks di nilai salin `reg`.
    fn tahan_nilai(&mut self, reg: &str, ty: &Ty) {
        self.rawat(Rawat::Tahan, reg, ty);
    }

    pub(super) fn rawat(&mut self, op: Rawat, reg: &str, ty: &Ty) {
        let perlu = match op {
            Rawat::Tahan => self.berteks(ty),
            Rawat::Lepas => self.perlu_rawat(ty),
        };
        if !perlu {
            return;
        }
        match ty {
            Ty::Teks => {
                let p = self.tmp();
                self.emit(&format!("{} = extractvalue %teks {}, 2", p, reg));
                self.emit(&format!("call void @nusa.teks.{}(i8* {})", op.nama(), p));
            }
            Ty::Fungsi(_) => {
                let p = self.tmp();
                self.emit(&format!("{} = extractvalue %fungsi {}, 1", p, reg));
                // Hitungannya di awal, seperti penyangga teks.
                let f = match op {
                    Rawat::Tahan => "teks.tahan",
                    Rawat::Lepas => "env.lepas",
                };
                self.emit(&format!("call void @nusa.{}(i8* {})", f, p));
            }
            Ty::Daftar(d) if op == Rawat::Lepas => {
                let t = self.llty(ty);
                let p = self.tmp();
                self.emit(&format!("{} = extractvalue {} {}, 0", p, t, reg));
                if self.perlu_rawat(d) {
                    let n = self.tmp();
                    self.emit(&format!("{} = extractvalue {} {}, 1", n, t, reg));
                    if self.perlu_bebas(d) {
                        self.lepas_isi(&p, &n, d);
                        return;
                    }
                    self.rawat_urutan(op, &p, &n, d);
                }
                self.emit(&format!("call void @nusa_daftar_bebas(i8* {})", p));
            }
            t if op == Rawat::Lepas && t.berkunci().is_some() => {
                if let Some(isi) = peta::isi_peta(t) {
                    self.lepas_peta(reg, &isi);
                }
            }
            Ty::Array(d, n) => {
                if self.besar(ty) {
                    let at = self.llty(ty);
                    let p = self.tmp();
                    self.emit(&format!(
                        "{} = getelementptr inbounds {}, {}* {}, i64 0, i64 0",
                        p, at, at, reg
                    ));
                    self.rawat_urutan(op, &p, &n.to_string(), d);
                } else {
                    for i in 0..*n {
                        let p = self.komponen(reg, ty, i, d);
                        self.rawat(op, &p, d);
                    }
                }
            }
            Ty::Nama(n) => {
                let t = self.llty_nilai(ty);
                let f = if self.enum_bermuatan(n) {
                    self.fungsi_rawat_enum(op, n)
                } else {
                    self.fungsi_rawat_struk(op, n)
                };
                self.emit(&format!("call void {}({} {})", f, t, reg));
            }
            _ => {}
        }
    }

    /// Lepas `n` nilai bertipe `d` di blok heap `p`, lalu bloknya. Nilainya
    /// memiliki blok lain, jadi runtime mengantrekannya: strukturnya boleh
    /// sedalam apa pun.
    pub(super) fn lepas_isi(&mut self, p: &str, n: &str, d: &Ty) {
        let nama = format!("@nusa.lepas_isi.{}", Self::mangle(d));
        let et = self.llty(d);
        self.fungsi_bantu(&nama, &format!("void {}(i8* %p)", nama), |g| {
            let a = g.tmp();
            g.emit(&format!("{} = bitcast i8* %p to {}*", a, et));
            let v = g.lihat(&a, d);
            g.lepas_nilai(&v, d);
            g.emit("ret void");
        });
        let ukuran = self.ukuran_konst(d);
        let b = self.tmp();
        self.emit(&format!("{} = bitcast {}* {} to i8*", b, et, p));
        self.emit(&format!(
            "call void @nusa_lepas_isi(i8* {}, i64 {}, i64 {}, void (i8*)* {})",
            b, n, ukuran, nama
        ));
    }

    /// `@nusa.tahan.<Struk>` / `@nusa.lepas.<Struk>`: satu fungsi per struk.
    fn fungsi_rawat_struk(&mut self, op: Rawat, n: &str) -> String {
        let nama = format!("@nusa.{}.{}", op.nama(), nama_aman(n));
        let ty = Ty::Nama(n.to_string());
        let st = self.llty_nilai(&ty);
        let tanda = format!("void {}({} %nilai)", nama, st);
        self.fungsi_bantu(&nama, &tanda, |g| {
            let medan: Vec<Ty> = g
                .sema
                .struk
                .get(n)
                .map(|s| s.medan.iter().map(|(_, t)| t.clone()).collect())
                .unwrap_or_default();
            for (i, fty) in medan.iter().enumerate() {
                if g.perlu_rawat(fty) {
                    let p = g.komponen("%nilai", &ty, i, fty);
                    g.rawat(op, &p, fty);
                }
            }
            g.emit("ret void");
        });
        nama
    }

    /// Rawat `n` elemen berurutan bertipe `d` mulai dari alamat `p`.
    fn rawat_urutan(&mut self, op: Rawat, p: &str, n: &str, d: &Ty) {
        let nama = format!("@nusa.{}.urut.{}", op.nama(), Self::mangle(d));
        self.tiap_elemen(&nama, p, n, d, None, |g, v| g.rawat(op, v, d));
    }

    /// Kerjakan `isi` untuk `n` elemen berurutan bertipe `d` mulai dari alamat
    /// `p`, lewat satu fungsi berisi loop bernama `nama`. `sisa`: parameter
    /// tambahannya, yang diteruskan apa adanya.
    pub(super) fn tiap_elemen(
        &mut self,
        nama: &str,
        p: &str,
        n: &str,
        d: &Ty,
        sisa: Option<&str>,
        isi: impl FnOnce(&mut Self, &str),
    ) {
        let et = self.llty(d);
        let sisa = sisa.map_or(String::new(), |s| format!(", {}", s));
        let tanda = format!("void {}({}* %awal, i64 %n{})", nama, et, sisa);
        self.fungsi_bantu(nama, &tanda, |g| {
            let idx = g.alloca("i64");
            g.emit(&format!("store i64 0, i64* {}", idx));
            let (cek, satu, tamat) = (g.lbl("urut.cek"), g.lbl("urut.isi"), g.lbl("urut.tamat"));
            g.emit(&format!("br label %{}", cek));
            g.label_mulai(&cek);
            let (i, c) = (g.tmp(), g.tmp());
            g.emit(&format!("{} = load i64, i64* {}", i, idx));
            g.emit(&format!("{} = icmp slt i64 {}, %n", c, i));
            g.emit(&format!("br i1 {}, label %{}, label %{}", c, satu, tamat));
            g.label_mulai(&satu);
            let ep = g.tmp();
            g.emit(&format!(
                "{} = getelementptr inbounds {}, {}* %awal, i64 {}",
                ep, et, et, i
            ));
            let v = g.lihat(&ep, d);
            isi(g, &v);
            let lanjut = g.tmp();
            g.emit(&format!("{} = add nuw nsw i64 {}, 1", lanjut, i));
            g.emit(&format!("store i64 {}, i64* {}", lanjut, idx));
            g.emit(&format!("br label %{}", cek));
            g.label_mulai(&tamat);
            g.emit("ret void");
        });
        self.emit(&format!(
            "call void {}({}* {}, i64 {}{})",
            nama, et, p, n, sisa
        ));
    }

    /// Titipkan nilai baru: hitungannya dilepas di akhir pernyataan.
    pub(super) fn titip(&mut self, reg: &str, ty: &Ty) {
        if self.perlu_rawat(ty) {
            self.ctx.sisa.push(Sisa {
                reg: reg.to_string(),
                ty: ty.clone(),
                slot: false,
            });
        }
    }

    /// Titipkan isi slot `p`.
    pub(super) fn titip_slot(&mut self, p: &str, ty: &Ty) {
        self.ctx.sisa.push(Sisa {
            reg: p.to_string(),
            ty: ty.clone(),
            slot: true,
        });
    }

    /// `v` akan disimpan ke sebuah tempat, yang lalu ikut memiliki teksnya.
    /// Nilai baru yang terakhir dititipkan diambil alih langsung; nilai lain
    /// ditambah hitungannya. Nilai pindah sudah membawa hitungannya sendiri.
    pub(super) fn miliki(&mut self, v: &Val) {
        if !self.salin_berteks(&v.ty) {
            return;
        }
        if self
            .ctx
            .sisa
            .last()
            .is_some_and(|s| !s.slot && s.reg == v.reg)
        {
            self.ctx.sisa.pop();
            return;
        }
        self.tahan_nilai(&v.reg, &v.ty);
    }

    /// Nilai yang dibaca dari sebuah tempat dipakai di pernyataan yang
    /// memanggil fungsi yang dapat menimpa atau membuang isi tempat itu:
    /// tahan sampai pernyataannya selesai.
    pub(super) fn lindungi(&mut self, v: &Val) {
        if self.ctx.bahaya && self.salin_berteks(&v.ty) {
            self.tahan_nilai(&v.reg, &v.ty);
            self.titip(&v.reg, &v.ty);
        }
    }

    /// Lepas titipan sejak `mulai`.
    pub(super) fn kuras(&mut self, mulai: usize) {
        let mulai = mulai.min(self.ctx.sisa.len());
        let sisa = self.ctx.sisa.split_off(mulai);
        if self.ctx.buntu {
            return;
        }
        for s in sisa.iter().rev() {
            let v = if s.slot {
                self.lihat(&s.reg, &s.ty)
            } else {
                s.reg.clone()
            };
            self.lepas_nilai(&v, &s.ty);
        }
    }

    /// Pindahkan titipan sejak `mulai` ke lokal tersembunyi di lingkup kini:
    /// nilainya masih dipakai oleh blok-blok di dalam pernyataan ini.
    pub(super) fn simpan_titipan(&mut self, mulai: usize) {
        let mulai = mulai.min(self.ctx.sisa.len());
        for s in self.ctx.sisa.split_off(mulai) {
            let v = if s.slot {
                self.muat(&s.reg, &s.ty)
            } else {
                s.reg
            };
            let p = self.lokal_tersembunyi(&s.ty, self.ctx.scope.len() - 1);
            self.simpan(&p, &s.ty, &v);
        }
    }

    /// Slot yang dilepas bersama lingkup ke-`lingkup`. Isi lamanya dilepas dulu,
    /// karena kondisi `selama` menjalankan pernyataan yang sama berkali-kali
    /// di satu lingkup.
    fn lokal_tersembunyi(&mut self, ty: &Ty, lingkup: usize) -> String {
        let t = self.llty(ty);
        let ptr = self.alloca(&t);
        let l = Lokal {
            ptr: ptr.clone(),
            ty: ty.clone(),
            pemilik: true,
            daur: false,
        };
        self.ikat_di(lingkup, &format!("#{}", ptr), l.clone());
        self.bebas_lokal(&l);
        ptr
    }

    /// Simpan nilai salin `v` di slot yang hidup selama irisan yang akan
    /// menunjuknya: lingkup kini, atau lingkup variabel yang ditugasi.
    pub(super) fn tahan_selingkup(&mut self, v: &Val) -> String {
        self.miliki(v);
        let kini = self.ctx.scope.len() - 1;
        let lingkup = self.ctx.lingkup_irisan.unwrap_or(kini);
        let p = self.lokal_tersembunyi(&v.ty, lingkup);
        self.simpan(&p, &v.ty, &v.reg);
        p
    }

    /// Pernyataan ini dapat menimpa atau membuang teks yang sudah dibaca
    /// bagian lain pernyataannya. `jika`/`cocok` yang langsung disimpan tidak
    /// dihitung di sini: tidak ada bacaan lain yang menunggunya, dan
    /// bagian-bagiannya menghitung sendiri (lihat `percabangan`).
    pub(super) fn pernyataan_berbahaya(&self, st: &Stmt) -> bool {
        let disimpan = st.percabangan_disimpan().map(|e| e.id);
        let mut bahaya = false;
        st.ekspresi_langsung(&mut |e| {
            bahaya = bahaya || (Some(e.id) != disimpan && self.berbahaya(e));
        });
        bahaya
    }

    /// Ekspresi ini memanggil fungsi yang dapat menimpa atau membuang teks,
    /// atau menjalankan pernyataan di dalam cabangnya.
    pub(super) fn berbahaya(&self, e: &Expr) -> bool {
        let bahaya = std::cell::Cell::new(false);
        // Badan closure dijalankan nanti, bukan di sini.
        let closure = std::cell::Cell::new(false);
        let mut antre = vec![e];
        while let Some(e) = antre.pop() {
            e.telusuri_dangkal(
                &mut |x| {
                    closure.set(matches!(x.kind, ExprKind::Closure(_)));
                    let panggilan = matches!(
                        x.kind,
                        ExprKind::Panggil { .. } | ExprKind::PanggilNilai { .. }
                    );
                    if !bahaya.get() && panggilan {
                        bahaya.set(self.panggilan_berbahaya(x));
                    }
                },
                &mut |b| {
                    if closure.take() {
                        return;
                    }
                    if !b.stmts.is_empty() {
                        bahaya.set(true);
                    }
                    antre.extend(b.nilai.as_deref());
                },
            );
            if bahaya.get() {
                return true;
            }
        }
        false
    }

    fn panggilan_berbahaya(&self, e: &Expr) -> bool {
        use crate::analisis::Panggilan;
        let params = match self.sema.panggil.get(&e.id) {
            Some(Panggilan::Fungsi(n)) => self.sema.sig.get(n).map(|s| &s.params),
            Some(Panggilan::Nilai) => match self.sema.dipanggil.get(&e.id) {
                Some(d) if d.tipe.pegang == Pegang::Ubah => return true,
                d => d.map(|d| &d.tipe.params),
            },
            _ => None,
        };
        let mut params = params.into_iter().flatten();
        params.any(|p| self.dapat_mengubah(p) || self.perlu_bebas(p))
    }

    /// `(byte, panjang, pemilik)` dari nilai teks.
    pub(super) fn urai_teks(&mut self, reg: &str) -> [String; 3] {
        [0, 1, 2].map(|i| {
            let r = self.tmp();
            self.emit(&format!("{} = extractvalue %teks {}, {}", r, reg, i));
            r
        })
    }

    pub(super) fn buat_teks(&mut self, byte: &str, panjang: &str, pemilik: &str) -> Val {
        let mut reg = "undef".to_string();
        for (i, k) in [
            format!("i8* {}", byte),
            format!("i64 {}", panjang),
            format!("i8* {}", pemilik),
        ]
        .iter()
        .enumerate()
        {
            let r = self.tmp();
            self.emit(&format!("{} = insertvalue %teks {}, {}, {}", r, reg, k, i));
            reg = r;
        }
        Val { reg, ty: Ty::Teks }
    }

    /// Panggil fungsi runtime yang menulis teks baru ke slot hasil bersama.
    pub(super) fn teks_baru(&mut self, fungsi: &str, args: &str) -> Val {
        let slot = match &self.ctx.slot_teks {
            Some(s) => s.clone(),
            None => {
                let s = self.alloca("%teks");
                self.ctx.slot_teks = Some(s.clone());
                s
            }
        };
        self.emit(&format!("call void @{}(%teks* {}, {})", fungsi, slot, args));
        let reg = self.muat(&slot, &Ty::Teks);
        self.titip(&reg, &Ty::Teks);
        Val { reg, ty: Ty::Teks }
    }

    /// `a + b` dengan sedikitnya satu teks; yang lain boleh `huruf`.
    pub(super) fn sambung(&mut self, a: &Expr, b: &Expr) -> Val {
        let x = self.ekspresi(a);
        let x = self.ke_teks(x);
        let y = self.ekspresi(b);
        let y = self.ke_teks(y);
        let [xp, xn, xo] = self.urai_teks(&x.reg);
        let [yp, yn, yo] = self.urai_teks(&y.reg);
        self.teks_baru(
            "nusa_teks_sambung",
            &format!(
                "i8* {}, i64 {}, i8* {}, i8* {}, i64 {}, i8* {}",
                xp, xn, xo, yp, yn, yo
            ),
        )
    }

    /// `v sebagai teks`: bentuk yang sama dengan yang dicetak `cetak`.
    pub(super) fn ke_teks(&mut self, v: Val) -> Val {
        match &v.ty {
            Ty::Teks => v,
            Ty::Huruf => {
                let i = self.tmp();
                let p = self.tmp();
                self.emit(&format!("{} = zext i8 {} to i64", i, v.reg));
                self.emit(&format!(
                    "{} = getelementptr inbounds [256 x i8], [256 x i8]* {}, i64 0, i64 {}",
                    p, TABEL_HURUF, i
                ));
                self.buat_teks(&p, "1", "null")
            }
            Ty::Log => {
                let (b, s) = (self.teks_konst("benar"), self.teks_konst("salah"));
                let p = self.tmp();
                self.emit(&format!(
                    "{} = select i1 {}, i8* {}, i8* {}",
                    p, v.reg, b, s
                ));
                self.buat_teks(&p, "5", "null")
            }
            Ty::Nama(n) => {
                let n = n.clone();
                let tag = self.tag_varian(&v, &n);
                let tabel = self.varian.get(&n).cloned().unwrap_or_default();
                let jml = self
                    .sema
                    .enumerasi
                    .get(&n)
                    .map(|e| e.varian.len())
                    .unwrap_or(0);
                let i = self.tmp();
                let p = self.tmp();
                self.emit(&format!("{} = zext i32 {} to i64", i, tag));
                self.emit(&format!(
                    "{} = getelementptr inbounds [{} x %teks], [{} x %teks]* {}, i64 0, i64 {}",
                    p, jml, jml, tabel, i
                ));
                let reg = self.muat(&p, &Ty::Teks);
                Val { reg, ty: Ty::Teks }
            }
            Ty::Pecah => self.teks_baru("nusa_teks_pecah", &format!("double {}", v.reg)),
            t => {
                let fungsi = if self.bertanda(t) {
                    "nusa_teks_bil"
                } else {
                    "nusa_teks_nat"
                };
                let r = self.ke_i64(&v);
                self.teks_baru(fungsi, &format!("i64 {}", r))
            }
        }
    }

    /// `s[a..b]`: berbagi penyangga dengan `s`. Batasnya selalu diperiksa,
    /// juga di `takaman`: potongan yang salah tetap akan dibaca nanti.
    pub(super) fn potong(
        &mut self,
        dasar: &Expr,
        dari: Option<&Expr>,
        sampai: Option<&Expr>,
        inklusif: bool,
        baris: u32,
    ) -> Val {
        let v = self.nilai_tanpa_pindah(dasar);
        let v = self.nilai_ref(v);
        let [p, n, o] = self.urai_teks(&v.reg);
        let batas = |g: &mut Self, e: Option<&Expr>| {
            e.map(|e| {
                let v = g.ekspresi(e);
                g.ke_i64(&v)
            })
        };
        let a = batas(self, dari);
        let b = batas(self, sampai);
        let b = b.map(|b| {
            if !inklusif {
                return b;
            }
            let r = self.tmp();
            self.emit(&format!("{} = add i64 {}, 1", r, b));
            r
        });
        let akhir = b.clone().unwrap_or_else(|| n.clone());
        // Tanpa tanda: batas negatif menjadi raksasa, jadi ikut tertolak.
        let mut syarat = Vec::new();
        if let Some(a) = &a {
            syarat.push((a.clone(), akhir.clone()));
        }
        if b.is_some() {
            syarat.push((akhir.clone(), n));
        }
        for (x, y) in syarat {
            let c = self.tmp();
            self.emit(&format!("{} = icmp ule i64 {}, {}", c, x, y));
            self.jaga_selalu(&c, 6, baris);
        }
        let Some(a) = a else {
            return self.buat_teks(&p, &akhir, &o);
        };
        let (q, l) = (self.tmp(), self.tmp());
        self.emit(&format!(
            "{} = getelementptr inbounds i8, i8* {}, i64 {}",
            q, p, a
        ));
        self.emit(&format!("{} = sub i64 {}, {}", l, akhir, a));
        self.buat_teks(&q, &l, &o)
    }
}
