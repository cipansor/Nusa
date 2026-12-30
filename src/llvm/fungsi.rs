//! Nilai fungsi di biner: closure, nama fungsi sebagai nilai, dan
//! pemanggilannya.
//!
//! `%fungsi = { kode, lingkungan }`. Kodenya menerima lingkungan itu sebagai
//! parameter terakhir. Lingkungan null berarti tidak ada tangkapan.
//!
//! Lingkungan `fungsi(…)` yang dimiliki ada di heap, `{ acuan, pelepas,
//! tangkapan… }`, dan hitungannya mengikuti aturan yang sama dengan `teks`.
//! Lingkungan `&fungsi(…)` hanya hidup selama satu panggilan, jadi cukup di
//! tumpukan pemanggil: `{ tangkapan… }`, berisi alamat variabelnya.

use super::*;
use crate::analisis::{Cara, InfoClosure, Tangkapan};
use std::borrow::Cow;

/// Pelepas lingkungan, seperti `@nusa.teks.lepas`. Penambahnya sama persis
/// dengan milik teks.
pub(super) const HITUNGAN: &str = "
define internal void @nusa.env.lepas(i8* %p) {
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
  call void @nusa_env_bebas(i8* %p)
  br label %tamat
tamat:
  ret void
}
";

/// Banyaknya kata sebelum tangkapan di lingkungan yang dimiliki.
const KEPALA: usize = 2;

/// Simpul graf panggilan untuk semua fungsi bertipe `t` yang dipakai sebagai
/// nilai: panggilan lewat nilai dapat sampai ke salah satunya.
fn simpul_nilai(t: &TipeFungsi) -> String {
    let t = TipeFungsi {
        pegang: Pegang::Milik,
        ..t.clone()
    };
    format!("#{}", Ty::Fungsi(Box::new(t)).sebutan())
}

/// Lingkungannya menyimpan alamat variabel itu, bukan nilainya.
fn lewat_alamat(t: &Tangkapan) -> bool {
    t.cara == Cara::Pinjam && !matches!(t.ty, Ty::Ref { .. })
}

fn dimiliki(info: &InfoClosure) -> bool {
    info.tipe.pegang == Pegang::Milik
}

impl<'a> Codegen<'a> {
    /// Tipe LLVM kode bertipe `t`.
    fn tipe_kode(&mut self, t: &TipeFungsi) -> String {
        let mut params: Vec<String> = Vec::new();
        let hasil = match self.besar(&t.hasil) {
            true => {
                params.push(self.llty_nilai(&t.hasil));
                "void".into()
            }
            false => self.llty(&t.hasil),
        };
        for p in &t.params {
            params.push(self.llty_nilai(p));
        }
        params.push("i8*".into());
        format!("{} ({})", hasil, params.join(", "))
    }

    fn buat_fungsi(&mut self, tipe: &TipeFungsi, simbol: &str, env: &str) -> Val {
        let kode = self.tipe_kode(tipe);
        let (a, b) = (self.tmp(), self.tmp());
        self.emit(&format!(
            "{a} = insertvalue %fungsi undef, i8* bitcast ({kode}* {simbol} to i8*), 0"
        ));
        self.emit(&format!("{b} = insertvalue %fungsi {a}, i8* {env}, 1"));
        Val {
            reg: b,
            ty: Ty::Fungsi(Box::new(tipe.clone())),
        }
    }

    /// Nama fungsi `n` sebagai nilai bertipe `tipe`.
    pub(super) fn nilai_fungsi(&mut self, n: &str, tipe: &TipeFungsi) -> Val {
        let simbol = format!("@nusa.nilai.{}", nama_aman(n));
        let mut params = Vec::new();
        let ret = match self.besar(&tipe.hasil) {
            true => {
                params.push(format!("{} %hasil", self.llty_nilai(&tipe.hasil)));
                "void".into()
            }
            false => self.llty(&tipe.hasil),
        };
        for (i, p) in tipe.params.iter().enumerate() {
            params.push(format!("{} %p{i}", self.llty_nilai(p)));
        }
        let args = params.join(", ");
        params.push("i8* %env".into());
        let tanda = format!("{ret} {simbol}({})", params.join(", "));
        self.fungsi_bantu(&simbol, &tanda, |g| {
            let tujuan = simbol_fungsi(n);
            if ret == "void" {
                g.emit(&format!("call void {tujuan}({args})"));
                g.emit("ret void");
            } else {
                g.emit(&format!("%nilai = call {ret} {tujuan}({args})"));
                g.emit(&format!("ret {ret} %nilai"));
            }
        });
        self.sebagai_nilai
            .entry(simpul_nilai(tipe))
            .or_default()
            .insert(n.to_string());
        self.buat_fungsi(tipe, &simbol, "null")
    }

    /// Nama tipe LLVM lingkungan closure `id`.
    fn tipe_env(&mut self, id: u32, info: &InfoClosure) -> String {
        let nama = format!("%env.{id}");
        if info.tangkapan.is_empty() || self.bantu_ada.contains(&nama) {
            return nama;
        }
        let mut isi = Vec::new();
        if dimiliki(info) {
            isi.push("i64".to_string());
            isi.push("void (i8*)*".to_string());
        }
        for t in &info.tangkapan {
            let l = self.llty(&t.ty);
            isi.push(match lewat_alamat(t) {
                true => format!("{l}*"),
                false => l,
            });
        }
        self.tipe_bantu
            .push_str(&format!("{nama} = type {{ {} }}\n", isi.join(", ")));
        self.bantu_ada.insert(nama.clone());
        nama
    }

    /// Alamat bagian ke-`i` lingkungan `env` bertipe `et`.
    fn bagian_env(&mut self, et: &str, env: &str, i: usize) -> String {
        let p = self.tmp();
        self.emit(&format!(
            "{p} = getelementptr inbounds {et}, {et}* {env}, i32 0, i32 {i}"
        ));
        p
    }

    pub(super) fn closure(&mut self, e: &Expr, c: &Closure) -> Val {
        let Some(info) = self.sema.closure.get(&e.id).cloned() else {
            return Val {
                reg: "zeroinitializer".into(),
                ty: Ty::Kosong,
            };
        };
        let simbol = self.badan_closure(e, c, &info);
        if info.tangkapan.is_empty() {
            return self.buat_fungsi(&info.tipe, &simbol, "null");
        }
        let milik = dimiliki(&info);
        let et = self.tipe_env(e.id, &info);
        let env = if milik {
            let ukuran = format!("ptrtoint ({et}* getelementptr ({et}, {et}* null, i32 1) to i64)");
            let (b, k) = (self.tmp(), self.tmp());
            self.emit(&format!("{b} = call i8* @nusa_kotak(i64 {ukuran})"));
            self.emit(&format!("{k} = bitcast i8* {b} to {et}*"));
            let pelepas = self.pelepas_env(e.id, &et, &info);
            let p = self.bagian_env(&et, &k, 0);
            self.emit(&format!("store i64 1, i64* {p}"));
            let p = self.bagian_env(&et, &k, 1);
            self.emit(&format!("store void (i8*)* {pelepas}, void (i8*)** {p}"));
            k
        } else {
            self.alloca(&et)
        };
        let jangan = std::mem::take(&mut self.ctx.jangan_pindah);
        for (i, t) in info.tangkapan.iter().enumerate() {
            let v = match t.cara {
                Cara::Milik => {
                    let v = self.ekspresi_lihat(&t.sumber);
                    let v = self.ubah_tipe(v, &t.ty);
                    self.miliki(&v);
                    v
                }
                Cara::Pinjam => self.ekspresi(&t.sumber),
                Cara::Lihat => self.nilai_tanpa_pindah(&t.sumber),
            };
            let p = self.bagian_env(&et, &env, i + if milik { KEPALA } else { 0 });
            if lewat_alamat(t) {
                let l = self.llty(&t.ty);
                self.emit(&format!("store {l}* {}, {l}** {p}", v.reg));
            } else {
                self.simpan(&p, &t.ty, &v.reg);
            }
        }
        self.ctx.jangan_pindah = jangan;
        let b = self.tmp();
        self.emit(&format!("{b} = bitcast {et}* {env} to i8*"));
        let v = self.buat_fungsi(&info.tipe, &simbol, &b);
        self.titip(&v.reg, &v.ty);
        v
    }

    /// Fungsi yang melepas semua tangkapan sebuah lingkungan, atau null.
    fn pelepas_env(&mut self, id: u32, et: &str, info: &InfoClosure) -> String {
        if !info.tangkapan.iter().any(|t| self.perlu_rawat(&t.ty)) {
            return "null".into();
        }
        let nama = format!("@nusa.lepas_env.{id}");
        self.fungsi_bantu(&nama, &format!("void {nama}(i8* %p)"), |g| {
            let k = g.tmp();
            g.emit(&format!("{k} = bitcast i8* %p to {et}*"));
            for (i, t) in info.tangkapan.iter().enumerate() {
                if g.perlu_rawat(&t.ty) {
                    let p = g.bagian_env(et, &k, i + KEPALA);
                    let v = g.lihat(&p, &t.ty);
                    g.lepas_nilai(&v, &t.ty);
                }
            }
            g.emit("ret void");
        });
        nama
    }

    /// Turunkan badan closure menjadi fungsi tersendiri; hasilnya simbolnya.
    fn badan_closure(&mut self, e: &Expr, c: &Closure, info: &InfoClosure) -> String {
        let simbol = format!("@nusa.closure.{}", e.id);
        if !self.bantu_ada.insert(simbol.clone()) {
            return simbol;
        }
        self.sebagai_nilai
            .entry(simpul_nilai(&info.tipe))
            .or_default()
            .insert(simbol.clone());
        let mut ctx = FnCtx::kosong();
        ctx.modul = self.ctx.modul;
        ctx.nama = simbol.clone();
        ctx.hasil = info.tipe.hasil.clone();
        let ctx = std::mem::replace(&mut self.ctx, ctx);
        let dipanggil = std::mem::take(&mut self.dipanggil);
        let takaman = std::mem::take(&mut self.takaman);

        if !info.tangkapan.is_empty() {
            let et = self.tipe_env(e.id, info);
            let k = self.tmp();
            self.emit(&format!("{k} = bitcast i8* %env to {et}*"));
            let kepala = if dimiliki(info) { KEPALA } else { 0 };
            for (i, t) in info.tangkapan.iter().enumerate() {
                let mut ptr = self.bagian_env(&et, &k, i + kepala);
                if lewat_alamat(t) {
                    let l = self.llty(&t.ty);
                    let isi = self.tmp();
                    self.emit(&format!("{isi} = load {l}*, {l}** {ptr}"));
                    ptr = isi;
                }
                // Tangkapan tetap milik lingkungannya.
                let l = Lokal {
                    ptr,
                    ty: t.ty.clone(),
                    pemilik: false,
                    daur: false,
                };
                self.ikat(&t.nama, l);
            }
        }
        self.masuk();
        // `_` tidak mengikat nama dan boleh lebih dari satu.
        let nama = c.params.iter().enumerate().map(|(i, p)| match &*p.nama {
            "_" => format!("_.{i}").into(),
            n => Cow::Borrowed(n),
        });
        let nama: Vec<Cow<str>> = nama.collect();
        let nama = nama.iter().map(|n| &**n);
        let mut sig = self.param_ir(nama.zip(&info.tipe.params), &info.tipe.hasil);
        sig.push("i8* %env".into());
        self.masuk();
        for s in &c.badan.stmts {
            self.stmt(s);
        }
        if let Some(n) = &c.badan.nilai {
            self.nilai_akhir(n);
        }
        self.tutup_fungsi(&simbol, &simbol, "define internal", &sig);

        self.takaman = takaman;
        self.dipanggil = dipanggil;
        self.ctx = ctx;
        simbol
    }

    /// Nilai di akhir badan closure: hasilnya, atau pernyataan terakhir bila
    /// closure itu tidak menghasilkan apa pun.
    fn nilai_akhir(&mut self, n: &Expr) {
        if self.ctx.hasil == Ty::Kosong {
            return self.buang_nilai(n);
        }
        let mulai = self.ctx.slot_pakai.len();
        let sisa = self.ctx.sisa.len();
        let bercabang = matches!(n.kind, ExprKind::Jika(_) | ExprKind::Cocok(_));
        self.ctx.bahaya = !bercabang && self.berbahaya(n);
        self.ctx.cabang_disimpan = bercabang;
        let v = self.ekspresi_lihat(n);
        self.miliki(&v);
        self.kuras(sisa);
        self.kembali(Some(v));
        self.lepas_sementara(mulai);
    }

    /// Panggilan lewat nilai fungsi.
    pub(super) fn panggil_nilai(&mut self, e: &Expr, args: &[Expr]) -> Val {
        let sema = self.sema;
        let sendiri = match &e.kind {
            ExprKind::PanggilNilai { fungsi, .. } => Some(&**fungsi),
            _ => None,
        };
        let d = sema.dipanggil.get(&e.id);
        let Some((d, fungsi)) = d.and_then(|d| Some((d, d.fungsi.as_ref().or(sendiri)?))) else {
            return Val {
                reg: "0".into(),
                ty: Ty::Kosong,
            };
        };
        // Tempat fungsinya terkunci sampai panggilannya selesai.
        let bahaya = std::mem::take(&mut self.ctx.bahaya);
        let f = self.nilai_tanpa_pindah(fungsi);
        let f = self.nilai_ref(f);
        self.ctx.bahaya = bahaya;
        self.dipanggil.insert(simpul_nilai(&d.tipe));
        let (kode, env) = self.urai_fungsi(&f.reg, &d.tipe);
        let tujuan = Tujuan {
            simbol: kode,
            env: Some(env),
            mengubah: d.tipe.pegang == Pegang::Ubah,
        };
        self.kirim(tujuan, &d.tipe.params, &d.tipe.hasil, &args[d.lewati..])
    }

    /// Kode, dengan tipe aslinya, dan lingkungan nilai fungsi `reg`.
    fn urai_fungsi(&mut self, reg: &str, tipe: &TipeFungsi) -> (String, String) {
        let (k, env, kode) = (self.tmp(), self.tmp(), self.tmp());
        let t = self.tipe_kode(tipe);
        self.emit(&format!("{k} = extractvalue %fungsi {reg}, 0"));
        self.emit(&format!("{env} = extractvalue %fungsi {reg}, 1"));
        self.emit(&format!("{kode} = bitcast i8* {k} to {t}*"));
        (kode, env)
    }

    /// Hitung `args` lalu panggil `tujuan`.
    pub(super) fn kirim(
        &mut self,
        tujuan: Tujuan,
        params: &[Ty],
        hasil: &Ty,
        args: &[Expr],
    ) -> Val {
        // Hasil yang dapat menunjuk ke argumen (irisan, rujukan) hidup lebih
        // lama dari pernyataan ini.
        let hasil_menunjuk = !matches!(
            hasil,
            Ty::Kosong
                | Ty::Bil
                | Ty::Bil32
                | Ty::Bil8
                | Ty::Nat
                | Ty::Nat8
                | Ty::Pecah
                | Ty::Log
                | Ty::Huruf
                | Ty::Teks
                | Ty::Fungsi(_)
                | Ty::Daftar(_)
                | Ty::Peta(..)
                | Ty::Himpunan(_)
        );
        // Agregat besar dikirim tanpa cuplikan bila tidak ada yang dapat
        // mengubah atau membuang aslinya sebelum fungsi selesai (`f(d[0], d)`
        // memindahkan `d` ke fungsi yang membuangnya).
        let tanpa_salinan = !hasil_menunjuk
            && !tujuan.mengubah
            && args.iter().all(Expr::tanpa_panggilan)
            && !params
                .iter()
                .any(|p| self.dapat_mengubah(p) || self.perlu_bebas(p));
        let mut argv = vec![String::new(); args.len()];
        for i in urutan_nilai(args) {
            let a = &args[i];
            let simpan = std::mem::take(&mut self.ctx.jangan_pindah);
            let v = if tanpa_salinan {
                self.ekspresi_lihat(a)
            } else {
                self.ekspresi(a)
            };
            self.ctx.jangan_pindah = simpan;
            let harap = params.get(i).cloned().unwrap_or(v.ty.clone());
            let v = match (&v.ty, &harap) {
                (Ty::Array(_, n), Ty::Irisan(_)) if !hasil_menunjuk => {
                    let n = *n;
                    let v = if self.besar(&v.ty) {
                        v
                    } else {
                        let reg = self.nilai_di_slot(&v);
                        Val { reg, ty: v.ty }
                    };
                    self.irisan_dari_larik(&v, &harap, n)
                }
                _ => self.ubah_tipe(v, &harap),
            };
            let t = self.llty_nilai(&v.ty);
            argv[i] = format!("{} {}", t, v.reg);
        }
        if let Some(env) = tujuan.env {
            argv.push(format!("i8* {env}"));
        }
        let simbol = tujuan.simbol;
        if *hasil == Ty::Kosong {
            self.emit(&format!("call void {}({})", simbol, argv.join(", ")));
            return Val {
                reg: "0".into(),
                ty: Ty::Kosong,
            };
        }
        let reg = if self.besar(hasil) {
            let r = self.sementara(hasil);
            let t = self.llty_nilai(hasil);
            argv.insert(0, format!("{} {}", t, r));
            self.emit(&format!("call void {}({})", simbol, argv.join(", ")));
            r
        } else {
            let ret = self.llty(hasil);
            let r = self.tmp();
            self.emit(&format!("{r} = call {ret} {simbol}({})", argv.join(", ")));
            r
        };
        let v = Val {
            reg,
            ty: hasil.clone(),
        };
        self.hasil_baru(&v);
        v
    }

    /// `d.urutkan()` dan `d.urutkan(|a, b| …)`; daftarnya `n` elemen bertipe
    /// `elemen` di `data`, dibaca setelah pembandingnya dihitung.
    pub(super) fn urutkan(&mut self, dp: &str, lp: &str, elemen: &Ty, pembanding: Option<&Expr>) {
        let Some(f) = pembanding else {
            let jenis = match elemen {
                Ty::Nat => 1,
                Ty::Bil32 => 2,
                Ty::Bil8 => 3,
                Ty::Nat8 | Ty::Huruf => 4,
                Ty::Pecah => 5,
                Ty::Teks => 6,
                _ => 0,
            };
            let (d, n) = self.isi_daftar(dp, lp);
            self.emit(&format!(
                "call void @nusa_urutkan_biasa(i8* {d}, i64 {n}, i32 {jenis})"
            ));
            return;
        };
        let tipe = self.sema.tipe_pembanding(elemen);
        self.dipanggil.insert(simpul_nilai(&tipe));
        // Closure yang ditulis langsung dipanggil langsung, supaya `opt` dapat
        // menyisipkannya ke adaptornya.
        let v = self.nilai_tanpa_pindah(f);
        let v = self.nilai_ref(v);
        let (nama, env) = match &f.kind {
            ExprKind::Closure(_) => {
                let env = self.tmp();
                self.emit(&format!("{env} = extractvalue %fungsi {}, 1", v.reg));
                let nama = format!("@nusa.urut.{}", f.id);
                let simbol = format!("@nusa.closure.{}", f.id);
                self.adaptor(&nama, elemen, &tipe, Some(&simbol));
                (nama, env)
            }
            _ => {
                let p = self.nilai_di_slot(&v);
                let env = self.tmp();
                self.emit(&format!("{env} = bitcast %fungsi* {p} to i8*"));
                let nama = format!("@nusa.urut.{}", Self::mangle(elemen));
                self.adaptor(&nama, elemen, &tipe, None);
                (nama, env)
            }
        };
        let (d, n) = self.isi_daftar(dp, lp);
        let ukuran = self.ukuran_konst(elemen);
        self.emit(&format!(
            "call void @nusa_urutkan(i8* {d}, i64 {n}, i64 {ukuran}, i32 (i8*, i8*, i8*)* {nama}, i8* {env})"
        ));
    }

    fn isi_daftar(&mut self, dp: &str, lp: &str) -> (String, String) {
        let (d, n) = (self.tmp(), self.tmp());
        self.emit(&format!("{d} = load i8*, i8** {dp}"));
        self.emit(&format!("{n} = load i64, i64* {lp}"));
        (d, n)
    }

    /// Pembanding untuk runtime, yang hanya mengenal alamat elemen. `simbol`
    /// dipanggil dengan `%env`; tanpa itu, `%env` alamat nilai fungsinya.
    fn adaptor(&mut self, nama: &str, elemen: &Ty, tipe: &TipeFungsi, simbol: Option<&str>) {
        let tanda = format!("i32 {nama}(i8* %a, i8* %b, i8* %env)");
        self.fungsi_bantu(nama, &tanda, |g| {
            let (kode, env) = match simbol {
                Some(s) => (s.to_string(), "%env".to_string()),
                None => {
                    let (p, f) = (g.tmp(), g.tmp());
                    g.emit(&format!("{p} = bitcast i8* %env to %fungsi*"));
                    g.emit(&format!("{f} = load %fungsi, %fungsi* {p}"));
                    g.urai_fungsi(&f, tipe)
                }
            };
            let et = g.llty(elemen);
            let mut args = Vec::new();
            for (x, p) in ["%a", "%b"].iter().zip(&tipe.params) {
                let a = g.tmp();
                g.emit(&format!("{a} = bitcast i8* {x} to {et}*"));
                let v = match p {
                    Ty::Ref { .. } => a,
                    _ => g.lihat(&a, elemen),
                };
                args.push(format!("{} {}", g.llty_nilai(p), v));
            }
            let r = g.tmp();
            g.emit(&format!(
                "{r} = call i1 {kode}({}, i8* {env})",
                args.join(", ")
            ));
            let hasil = g.tmp();
            g.emit(&format!("{hasil} = zext i1 {r} to i32"));
            g.emit(&format!("ret i32 {hasil}"));
        });
    }
}

/// Yang dipanggil [`Codegen::kirim`].
pub(super) struct Tujuan {
    pub(super) simbol: String,
    /// Lingkungan nilai fungsi, dikirim sesudah semua argumen.
    pub(super) env: Option<String>,
    /// Dapat mengubah variabel pemanggil tanpa menerimanya sebagai argumen.
    pub(super) mengubah: bool,
}
