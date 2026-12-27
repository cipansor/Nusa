//! `Peta<K, V>` dan `Himpunan<T>` di biner.
//!
//! Nilainya penunjuk ke `nusa_peta` di runtime, null selama kosong. Isinya
//! deretan entri `{ hash, kunci, nilai }`. Runtime mencari dan memindahkan
//! entri menurut `nusa_jenis`-nya; isi entri (hitungan teks, isi `Daftar`)
//! dirawat di sini.
//!
//! Analisis mengunci petanya selama kunci dihitung dan selama nilainya
//! dipinjam, jadi alamat yang ditemukan tetap berlaku sampai dipakai.

use super::*;

pub(super) const RUNTIME: &str = "
%nusa.jenis = type { i64, i64, i64, i64, i64, void (i8*, i8*)*, i32 (i8*, i8*)* }
declare i8* @nusa_peta_cari(i8*, %nusa.jenis*, i8*)
declare i32 @nusa_peta_masuk(i8**, %nusa.jenis*, i8*, i8**)
declare i8* @nusa_peta_hapus(i8*, %nusa.jenis*, i8*)
declare i8* @nusa_peta_maju(i8*, i64, i8*)
declare i32 @nusa_peta_sama(i8*, i8*, %nusa.jenis*, i32 (i8*, i8*)*)
declare void @nusa_peta_lepas(i8*, i64, void (i8*)*)
declare void @nusa_serap(i8*, i64)
declare void @nusa_serap_teks(i8*, i8*, i64)

define internal i64 @nusa.peta.panjang(i8* %p) {
  %kosong = icmp eq i8* %p, null
  br i1 %kosong, label %nol, label %ada
ada:
  %c = bitcast i8* %p to i64*
  %n = load i64, i64* %c
  ret i64 %n
nol:
  ret i64 0
}
";

const SAMA: &str = "i32 (i8*, i8*)*";

/// Letak bagian entri.
const KUNCI: u32 = 1;
const NILAI: u32 = 2;

/// Tipe kunci dan nilai (kosong untuk `Himpunan`).
pub(super) type Isi = (Ty, Option<Ty>);

pub(super) fn isi_peta(t: &Ty) -> Option<Isi> {
    match t {
        Ty::Ref { dalam, .. } => isi_peta(dalam),
        t => t.berkunci().map(|(k, v)| (k.clone(), v.cloned())),
    }
}

fn hasil_kosong() -> Val {
    Val {
        reg: "0".into(),
        ty: Ty::Kosong,
    }
}

impl<'a> Codegen<'a> {
    /// Isi `e` bila bertipe `Peta` atau `Himpunan`, atau pinjaman ke sana.
    pub(super) fn isi_peta_di(&self, e: &Expr) -> Option<Isi> {
        self.sema.tipe.get(&e.id).and_then(isi_peta)
    }

    fn tipe_entri(&mut self, (k, v): &Isi) -> String {
        let k = self.llty(k);
        match v {
            Some(v) => format!("{{ i64, {}, {} }}", k, self.llty(v)),
            None => format!("{{ i64, {} }}", k),
        }
    }

    fn mangle_isi((k, v): &Isi) -> String {
        let k = Box::new(k.clone());
        Self::mangle(&match v {
            Some(v) => Ty::Peta(k, Box::new(v.clone())),
            None => Ty::Himpunan(k),
        })
    }

    /// Letak bagian ke-`i` tipe entri `ent`, sebagai konstanta.
    fn letak_entri(ent: &str, i: u32, ty: &str) -> String {
        format!("ptrtoint ({ty}* getelementptr ({ent}, {ent}* null, i32 0, i32 {i}) to i64)")
    }

    fn langkah_entri(ent: &str) -> String {
        format!("ptrtoint ({ent}* getelementptr ({ent}, {ent}* null, i32 1) to i64)")
    }

    /// `nusa_jenis` untuk peta berisi `isi`.
    fn jenis_peta(&mut self, isi: &Isi) -> String {
        let nama = format!("@nusa.jenis.{}", Self::mangle_isi(isi));
        if !self.bantu_ada.insert(nama.clone()) {
            return format!("%nusa.jenis* {nama}");
        }
        let k = &isi.0;
        let (ent, tk) = (self.tipe_entri(isi), self.llty(k));
        let ukuran = self.ukuran_konst(k);
        let bertingkat = match k {
            Ty::Nama(n) => self.enum_bermuatan(n) || self.sema.struk.contains_key(n),
            k => matches!(k, Ty::Array(..)),
        };
        // Selain yang bertingkat, runtime membaca kuncinya sendiri: sebagai
        // teks, atau satu kata selebar `macam` byte.
        let (macam, serap, sama) = match (bertingkat, k) {
            (true, k) => ("-1".into(), self.fungsi_serap(k), self.fungsi_sama_isi(k)),
            (_, Ty::Teks) => ("0".into(), "null".into(), "null".into()),
            _ => (ukuran.clone(), "null".into(), "null".into()),
        };
        let baris = format!(
            "{nama} = private unnamed_addr constant %nusa.jenis {{ i64 {}, i64 {}, i64 {}, i64 {ukuran}, i64 {macam}, void (i8*, i8*)* {serap}, {SAMA} {sama} }}\n",
            Self::langkah_entri(&ent),
            Self::letak_entri(&ent, KUNCI, &tk),
            match &isi.1 {
                Some(v) => {
                    let tv = self.llty(v);
                    Self::letak_entri(&ent, NILAI, &tv)
                }
                None => "0".into(),
            },
        );
        self.konst.push(baris);
        format!("%nusa.jenis* {nama}")
    }

    /// Alamat bagian ke-`i` dari entri `e`.
    fn bagian_entri(&mut self, e: &str, isi: &Isi, i: u32) -> String {
        let ent = self.tipe_entri(isi);
        let (c, p) = (self.tmp(), self.tmp());
        self.emit(&format!("{c} = bitcast i8* {e} to {ent}*"));
        self.emit(&format!(
            "{p} = getelementptr inbounds {ent}, {ent}* {c}, i32 0, i32 {i}"
        ));
        p
    }

    /// Penunjuk peta `e`.
    fn nilai_peta(&mut self, e: &Expr) -> String {
        let mut v = self.nilai_tanpa_pindah(e);
        while matches!(v.ty, Ty::Ref { .. }) {
            v = self.nilai_ref(v);
        }
        v.reg
    }

    /// Alamat tempat peta `e`, untuk ditambahi.
    fn alamat_peta(&mut self, e: &Expr) -> String {
        match self.sema.tipe.get(&e.id) {
            Some(Ty::Ref { dalam, .. }) => {
                let mut ty = (**dalam).clone();
                let mut p = self.nilai_tanpa_pindah(e).reg;
                while let Ty::Ref { dalam, .. } = &ty {
                    p = self.muat(&p, &ty);
                    ty = (**dalam).clone();
                }
                p
            }
            _ => self.tempat_ptr(e),
        }
    }

    /// Slot bersama bertipe LLVM `t`, lihat `slot_peta`.
    fn slot_peta(&mut self, t: &str) -> String {
        if let Some(s) = self.ctx.slot_peta.get(t) {
            return s.clone();
        }
        let s = self.alloca(t);
        self.ctx.slot_peta.insert(t.into(), s.clone());
        s
    }

    /// Kunci `e` beserta alamatnya untuk runtime.
    fn kunci(&mut self, e: &Expr, k: &Ty) -> (Val, String) {
        // Cuplikan, sebab menambah kunci dapat memindahkan isi petanya.
        let v = self.ekspresi(e);
        let v = self.ubah_tipe(v, k);
        let (t, b) = (self.llty(k), self.tmp());
        let p = match self.besar(k) {
            true => v.reg.clone(),
            false => {
                let p = self.slot_peta(&t);
                self.simpan(&p, k, &v.reg);
                p
            }
        };
        self.emit(&format!("{b} = bitcast {t}* {p} to i8*"));
        (v, b)
    }

    /// Entri berkunci `kunci` di peta `dasar`, null bila tidak ada.
    fn cari_entri(&mut self, dasar: &Expr, kunci: &Expr, isi: &Isi) -> String {
        let p = self.nilai_peta(dasar);
        let (_, k) = self.kunci(kunci, &isi.0);
        let jenis = self.jenis_peta(isi);
        let e = self.tmp();
        self.emit(&format!(
            "{e} = call i8* @nusa_peta_cari(i8* {p}, {jenis}, i8* {k})"
        ));
        e
    }

    fn ada_entri(&mut self, e: &str) -> String {
        let c = self.tmp();
        self.emit(&format!("{c} = icmp ne i8* {e}, null"));
        c
    }

    /// Alamat nilai di kunci `kunci`. Tanpa kuncinya tidak ada yang dapat
    /// dibaca, jadi penjaganya selalu dipasang.
    pub(super) fn nilai_di_kunci(
        &mut self,
        dasar: &Expr,
        kunci: &Expr,
        isi: &Isi,
        baris: u32,
    ) -> (String, Ty) {
        let e = self.cari_entri(dasar, kunci, isi);
        let c = self.ada_entri(&e);
        self.jaga_selalu(&c, 11, baris);
        let p = self.bagian_entri(&e, isi, NILAI);
        (p, isi.1.clone().unwrap_or(Ty::Galat))
    }

    /// Entri untuk kunci `kunci` di peta beralamat `p`, ditambahkan bila belum
    /// ada. Kunci barunya ikut dimiliki, dan nilai lamanya sudah dilepas.
    fn sediakan_entri(&mut self, p: &str, kunci: &Expr, isi: &Isi) -> String {
        let (k, v) = isi;
        let (kv, kp) = self.kunci(kunci, k);
        let jenis = self.jenis_peta(isi);
        let slot = self.slot_peta("i8*");
        let (baru, e) = (self.tmp(), self.tmp());
        self.emit(&format!(
            "{baru} = call i32 @nusa_peta_masuk(i8** {p}, {jenis}, i8* {kp}, i8** {slot})"
        ));
        self.emit(&format!("{e} = load i8*, i8** {slot}"));
        let lepas = v.as_ref().filter(|v| self.perlu_rawat(v));
        if self.berteks(k) || lepas.is_some() {
            let c = self.tmp();
            let (lb, ll, lt) = (
                self.lbl("kunci.baru"),
                self.lbl("kunci.lama"),
                self.lbl("kunci.siap"),
            );
            self.emit(&format!("{c} = icmp ne i32 {baru}, 0"));
            self.emit(&format!("br i1 {c}, label %{lb}, label %{ll}"));
            self.label_mulai(&lb);
            self.rawat(teks::Rawat::Tahan, &kv.reg, k);
            self.emit(&format!("br label %{lt}"));
            self.label_mulai(&ll);
            if let Some(v) = lepas {
                let vp = self.bagian_entri(&e, isi, NILAI);
                let lama = self.lihat(&vp, v);
                self.lepas_nilai(&lama, v);
            }
            self.emit(&format!("br label %{lt}"));
            self.label_mulai(&lt);
        }
        e
    }

    /// `dasar[kunci] = nilai`; `target` seluruh tempatnya.
    pub(super) fn tugas_kunci(&mut self, target: &Expr, isi: &Isi, nilai: &Expr) {
        let (ExprKind::Indeks { dasar, indeks }, Some(v)) = (&target.kind, &isi.1) else {
            return;
        };
        // Isi peta itu sendiri dapat berpindah saat kuncinya ditambahkan.
        let diam = target.tanpa_panggilan() && self.tempat_stabil(nilai);
        let vv = match diam {
            true => self.ekspresi_lihat(nilai),
            false => self.ekspresi(nilai),
        };
        let vv = self.ubah_tipe(vv, v);
        self.miliki(&vv);
        let p = self.alamat_peta(dasar);
        let e = self.sediakan_entri(&p, indeks, isi);
        let vp = self.bagian_entri(&e, isi, NILAI);
        self.simpan(&vp, v, &vv.reg);
    }

    /// Bawaan `nama` atas peta `args[0]`.
    pub(super) fn bawaan_peta(
        &mut self,
        e: &Expr,
        nama: &str,
        args: &[Expr],
        isi: &Isi,
    ) -> Option<Val> {
        let log = |reg| Val { reg, ty: Ty::Log };
        Some(match nama {
            "panjang" => {
                let p = self.nilai_peta(&args[0]);
                let n = self.tmp();
                self.emit(&format!("{n} = call i64 @nusa.peta.panjang(i8* {p})"));
                Val {
                    reg: n,
                    ty: Ty::Bil,
                }
            }
            "punya" => {
                let e = self.cari_entri(&args[0], &args[1], isi);
                log(self.ada_entri(&e))
            }
            "ambil" => self.ambil_kunci(args, isi),
            "tambah" => {
                let p = self.alamat_peta(&args[0]);
                self.sediakan_entri(&p, &args[1], isi);
                hasil_kosong()
            }
            "hapus" | "keluarkan" => {
                let p = self.nilai_peta(&args[0]);
                let (_, k) = self.kunci(&args[1], &isi.0);
                let jenis = self.jenis_peta(isi);
                let ent = self.tmp();
                self.emit(&format!(
                    "{ent} = call i8* @nusa_peta_hapus(i8* {p}, {jenis}, i8* {k})"
                ));
                match nama {
                    "keluarkan" => self.keluarkan_entri(&ent, isi, self.letak(e.span)),
                    _ => {
                        self.buang_entri(&ent, isi);
                        hasil_kosong()
                    }
                }
            }
            _ => return None,
        })
    }

    /// Nilai dari entri yang sudah dihapus; kuncinya dilepas.
    fn keluarkan_entri(&mut self, e: &str, isi: &Isi, baris: u32) -> Val {
        let c = self.ada_entri(e);
        self.jaga_selalu(&c, 11, baris);
        let (k, v) = isi;
        let v = v.clone().unwrap_or(Ty::Galat);
        let vp = self.bagian_entri(e, isi, NILAI);
        let reg = self.muat(&vp, &v);
        if self.perlu_rawat(k) {
            let kp = self.bagian_entri(e, isi, KUNCI);
            let kv = self.lihat(&kp, k);
            self.lepas_nilai(&kv, k);
        }
        let v = Val { reg, ty: v };
        self.hasil_baru(&v);
        v
    }

    /// Lepas kunci dan nilai entri yang sudah dihapus, bila ada.
    fn buang_entri(&mut self, e: &str, isi: &Isi) {
        if !self.entri_dirawat(isi) {
            return;
        }
        let c = self.ada_entri(e);
        let (ada, tamat) = (self.lbl("hapus.ada"), self.lbl("hapus.tamat"));
        self.emit(&format!("br i1 {c}, label %{ada}, label %{tamat}"));
        self.label_mulai(&ada);
        self.lepas_bagian(e, isi);
        self.emit(&format!("br label %{tamat}"));
        self.label_mulai(&tamat);
    }

    fn entri_dirawat(&self, (k, v): &Isi) -> bool {
        self.perlu_rawat(k) || v.as_ref().is_some_and(|v| self.perlu_rawat(v))
    }

    fn lepas_bagian(&mut self, e: &str, isi: &Isi) {
        for (i, t) in [(KUNCI, Some(&isi.0)), (NILAI, isi.1.as_ref())] {
            if let Some(t) = t.filter(|t| self.perlu_rawat(t)) {
                let p = self.bagian_entri(e, isi, i);
                let v = self.lihat(&p, t);
                self.lepas_nilai(&v, t);
            }
        }
    }

    /// `p.ambil(k, bawaan)`.
    fn ambil_kunci(&mut self, args: &[Expr], isi: &Isi) -> Val {
        let Some(v) = &isi.1 else {
            return hasil_kosong();
        };
        let e = self.cari_entri(&args[0], &args[1], isi);
        let bawaan = self.ekspresi(&args[2]);
        let bawaan = self.ubah_tipe(bawaan, v);
        let hasil = self.sementara(v);
        self.simpan(&hasil, v, &bawaan.reg);
        let c = self.ada_entri(&e);
        let (ada, tamat) = (self.lbl("ambil.ada"), self.lbl("ambil.tamat"));
        self.emit(&format!("br i1 {c}, label %{ada}, label %{tamat}"));
        self.label_mulai(&ada);
        let vp = self.bagian_entri(&e, isi, NILAI);
        let isinya = self.lihat(&vp, v);
        self.simpan(&hasil, v, &isinya);
        self.emit(&format!("br label %{tamat}"));
        self.label_mulai(&tamat);
        let hasil = Val {
            reg: self.lihat(&hasil, v),
            ty: v.clone(),
        };
        self.lindungi(&hasil);
        hasil
    }

    /// `untuk k dalam p` atau `untuk k, v dalam p`.
    pub(super) fn ulang_peta(
        &mut self,
        nama: [Option<&str>; 2],
        wadah: &Expr,
        isi: &Isi,
        badan: &Block,
        sisa: usize,
    ) {
        // Peta sementara (`untuk k dalam buat()`) hidup selama loop.
        self.masuk();
        let p = self.nilai_peta(wadah);
        self.simpan_titipan(sisa);
        let kini = self.alloca("i8*");
        self.emit(&format!("store i8* null, i8** {kini}"));
        let (lc, lb, le) = (
            self.lbl("peta.cek"),
            self.lbl("peta.badan"),
            self.lbl("peta.tamat"),
        );
        self.emit(&format!("br label %{lc}"));
        self.label_mulai(&lc);
        let ent = self.tipe_entri(isi);
        let (lama, e) = (self.tmp(), self.tmp());
        self.emit(&format!("{lama} = load i8*, i8** {kini}"));
        self.emit(&format!(
            "{e} = call i8* @nusa_peta_maju(i8* {p}, i64 {}, i8* {lama})",
            Self::langkah_entri(&ent)
        ));
        self.emit(&format!("store i8* {e}, i8** {kini}"));
        let c = self.ada_entri(&e);
        self.emit(&format!("br i1 {c}, label %{lb}, label %{le}"));
        self.label_mulai(&lb);
        self.masuk();
        let bagian = [(KUNCI, Some(&isi.0)), (NILAI, isi.1.as_ref())];
        for (nama, (i, t)) in nama.into_iter().zip(bagian) {
            if let (Some(nama), Some(t)) = (nama, t) {
                let ep = self.bagian_entri(&e, isi, i);
                self.ikat_elemen(nama, ep, t);
            }
        }
        self.mulai_loop(&lc, &le);
        for s in &badan.stmts {
            self.stmt(s);
        }
        self.keluar();
        self.selesai_loop();
        self.label_mulai(&le);
        self.keluar();
    }

    /// Lepas peta `p` beserta seluruh isinya.
    pub(super) fn lepas_peta(&mut self, p: &str, isi: &Isi) {
        let ent = self.tipe_entri(isi);
        let lepas = match self.entri_dirawat(isi) {
            false => "null".to_string(),
            true => {
                let nama = format!("@nusa.lepas_entri.{}", Self::mangle_isi(isi));
                self.fungsi_bantu(&nama, &format!("void {nama}(i8* %p)"), |g| {
                    let (h, a, c) = (g.tmp(), g.tmp(), g.tmp());
                    let (ada, tamat) = (g.lbl("entri.ada"), g.lbl("entri.tamat"));
                    g.emit(&format!("{a} = bitcast i8* %p to i64*"));
                    g.emit(&format!("{h} = load i64, i64* {a}"));
                    // Bit teratas hash hanya terpasang di entri yang hidup.
                    g.emit(&format!("{c} = icmp slt i64 {h}, 0"));
                    g.emit(&format!("br i1 {c}, label %{ada}, label %{tamat}"));
                    g.label_mulai(&ada);
                    g.lepas_bagian("%p", isi);
                    g.emit(&format!("br label %{tamat}"));
                    g.label_mulai(&tamat);
                    g.emit("ret void");
                });
                nama
            }
        };
        self.emit(&format!(
            "call void @nusa_peta_lepas(i8* {p}, i64 {}, void (i8*)* {lepas})",
            Self::langkah_entri(&ent)
        ));
    }

    /// Apakah isi peta `x` dan `y` sama, dalam urutan apa pun?
    pub(super) fn sama_peta(&mut self, x: &str, y: &str, isi: &Isi) -> String {
        let jenis = self.jenis_peta(isi);
        let sama = match &isi.1 {
            Some(v) => self.fungsi_sama_isi(v),
            None => "null".into(),
        };
        let (r, c) = (self.tmp(), self.tmp());
        self.emit(&format!(
            "{r} = call i32 @nusa_peta_sama(i8* {x}, i8* {y}, {jenis}, {SAMA} {sama})"
        ));
        self.emit(&format!("{c} = icmp ne i32 {r}, 0"));
        c
    }

    /// `void f(i8* kunci, i8* keadaan)`: serap kunci bertipe `k` ke hash.
    fn fungsi_serap(&mut self, k: &Ty) -> String {
        let nama = format!("@nusa.serap_isi.{}", Self::mangle(k));
        let t = self.llty(k);
        self.fungsi_bantu(&nama, &format!("void {nama}(i8* %p, i8* %s)"), |g| {
            let a = g.tmp();
            g.emit(&format!("{a} = bitcast i8* %p to {t}*"));
            let v = g.lihat(&a, k);
            g.serap(&v, k);
            g.emit("ret void");
        });
        nama
    }

    /// Serap nilai `reg` ke keadaan hash `%s`. Nilai yang berbeda selalu
    /// menghasilkan deretan kata yang berbeda.
    fn serap(&mut self, reg: &str, ty: &Ty) {
        if self.hampa(ty) {
            return;
        }
        match ty {
            Ty::Teks => {
                let [p, n, _] = self.urai_teks(reg);
                self.emit(&format!(
                    "call void @nusa_serap_teks(i8* %s, i8* {p}, i64 {n})"
                ));
            }
            Ty::Array(d, n) if self.besar(ty) => {
                let at = self.llty(ty);
                let p = self.tmp();
                self.emit(&format!(
                    "{p} = getelementptr inbounds {at}, {at}* {reg}, i64 0, i64 0"
                ));
                let nama = format!("@nusa.serap.urut.{}", Self::mangle(d));
                self.tiap_elemen(&nama, &p, &n.to_string(), d, Some("i8* %s"), |g, v| {
                    g.serap(v, d)
                });
            }
            Ty::Array(d, n) => {
                for i in 0..*n {
                    let v = self.komponen(reg, ty, i, d);
                    self.serap(&v, d);
                }
            }
            Ty::Nama(n) if self.enum_bermuatan(n) || self.sema.struk.contains_key(n) => {
                let nama = format!("@nusa.serap.{}", nama_aman(n));
                let t = self.llty_nilai(ty);
                let tanda = format!("void {nama}({t} %nilai, i8* %s)");
                self.fungsi_bantu(&nama, &tanda, |g| match g.enum_bermuatan(n) {
                    true => g.serap_enum(n, ty),
                    false => g.serap_struk(n, ty),
                });
                self.emit(&format!("call void {nama}({t} {reg}, i8* %s)"));
            }
            Ty::Nama(_) => {
                let w = self.tmp();
                self.emit(&format!("{w} = zext i32 {reg} to i64"));
                self.emit(&format!("call void @nusa_serap(i8* %s, i64 {w})"));
            }
            _ => {
                let w = self.ke_i64(&Val {
                    reg: reg.into(),
                    ty: ty.clone(),
                });
                self.emit(&format!("call void @nusa_serap(i8* %s, i64 {w})"));
            }
        }
    }

    fn serap_struk(&mut self, n: &str, ty: &Ty) {
        let medan = self.sema.struk.get(n).cloned();
        for (i, (_, t)) in medan.iter().flat_map(|s| &s.medan).enumerate() {
            let v = self.komponen("%nilai", ty, i, t);
            self.serap(&v, t);
        }
        self.emit("ret void");
    }

    fn serap_enum(&mut self, n: &str, ty: &Ty) {
        let p = self.alamat_varian("%nilai", ty);
        let tag = self.muat_tag(&p, n);
        self.serap(&tag, &Ty::Bil32);
        self.per_varian(
            n,
            &tag,
            |_, m| !m.is_empty(),
            |g, i, muatan| {
                for (j, t) in muatan.iter().enumerate() {
                    let mp = g.alamat_muatan(&p, n, i, j);
                    let v = g.lihat(&mp, t);
                    g.serap(&v, t);
                }
                g.emit("ret void");
            },
        );
        self.emit("ret void");
    }
}
