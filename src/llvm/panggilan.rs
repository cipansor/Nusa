//! Panggilan fungsi pengguna dan bawaan (`cetak`, `panjang`, `tambah`, ...).

use super::*;
use crate::analisis::Panggilan;

impl<'a> Codegen<'a> {
    pub(super) fn panggilan(&mut self, e: &Expr, _nama: &str, args: &[Expr]) -> Val {
        let jenis = self.sema.panggil.get(&e.id).cloned();
        match jenis {
            Some(Panggilan::Fungsi(n)) => {
                let sig = self.sema.sig.get(&n).cloned();
                let simbol = simbol_fungsi(&n);
                self.dipanggil.insert(n.clone());
                let (params, hasil) = match sig {
                    Some(s) => (s.params, s.hasil),
                    None => (vec![], Ty::Kosong),
                };
                let mut argv = Vec::new();
                // Hasil yang dapat menunjuk ke argumen (irisan, rujukan)
                // hidup lebih lama dari pernyataan ini.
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
                        | Ty::Daftar(_)
                );
                // Agregat besar dikirim tanpa cuplikan bila tidak ada yang
                // dapat mengubah atau membuang aslinya sebelum fungsi selesai
                // (`f(d[0], d)` memindahkan `d` ke fungsi yang membuangnya).
                let tanpa_salinan = !hasil_menunjuk
                    && args.iter().all(Expr::tanpa_panggilan)
                    && !params
                        .iter()
                        .any(|p| self.dapat_mengubah(p) || self.perlu_bebas(p));
                for (i, a) in args.iter().enumerate() {
                    let simpan = self.ctx.jangan_pindah;
                    self.ctx.jangan_pindah = 0;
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
                    argv.push(format!("{} {}", t, v.reg));
                }
                if self.besar(&hasil) {
                    let r = self.sementara(&hasil);
                    let t = self.llty_nilai(&hasil);
                    argv.insert(0, format!("{} {}", t, r));
                    self.emit(&format!("call void {}({})", simbol, argv.join(", ")));
                    let v = Val { reg: r, ty: hasil };
                    self.hasil_baru(&v);
                    return v;
                }
                let ret = self.llty(&hasil);
                let r = self.tmp();
                if hasil == Ty::Kosong {
                    self.emit(&format!("call void {}({})", simbol, argv.join(", ")));
                    let _ = r;
                    Val {
                        reg: "0".into(),
                        ty: Ty::Kosong,
                    }
                } else {
                    self.emit(&format!(
                        "{} = call {} {}({})",
                        r,
                        ret,
                        simbol,
                        argv.join(", ")
                    ));
                    let v = Val { reg: r, ty: hasil };
                    self.hasil_baru(&v);
                    v
                }
            }
            Some(Panggilan::Bawaan(n)) => self.bawaan(e, &n, args),
            Some(Panggilan::Pustaka(p)) => self.pustaka(p, args),
            None => Val {
                reg: "0".into(),
                ty: Ty::Kosong,
            },
        }
    }

    /// Hasil fungsi membawa hitungannya sendiri. Nilai pindah diterima
    /// pemakainya, kecuali di konteks yang hanya melihat (`panjang(buat())`).
    pub(super) fn hasil_baru(&mut self, v: &Val) {
        if self.ctx.jangan_pindah > 0 || !self.perlu_bebas(&v.ty) {
            self.titip(&v.reg, &v.ty);
        }
    }

    pub(super) fn cetak_satu(&mut self, etiket: &str, v: &Val) {
        match &v.ty {
            Ty::Bil => self.emit(&format!("call void @nusa_{}_bil(i64 {})", etiket, v.reg)),
            Ty::Nat => self.emit(&format!("call void @nusa_{}_nat(i64 {})", etiket, v.reg)),
            Ty::Bil32 => {
                let r = self.tmp();
                self.emit(&format!("{} = sext i32 {} to i64", r, v.reg));
                self.emit(&format!("call void @nusa_{}_bil(i64 {})", etiket, r));
            }
            Ty::Bil8 => {
                let r = self.tmp();
                self.emit(&format!("{} = sext i8 {} to i64", r, v.reg));
                self.emit(&format!("call void @nusa_{}_bil(i64 {})", etiket, r));
            }
            Ty::Nat8 => {
                let r = self.tmp();
                self.emit(&format!("{} = zext i8 {} to i64", r, v.reg));
                self.emit(&format!("call void @nusa_{}_nat(i64 {})", etiket, r));
            }
            Ty::Huruf => self.emit(&format!("call void @nusa_{}_huruf(i8 {})", etiket, v.reg)),
            Ty::Pecah => self.emit(&format!(
                "call void @nusa_{}_pecah(double {})",
                etiket, v.reg
            )),
            Ty::Log => {
                let r = self.tmp();
                self.emit(&format!("{} = zext i1 {} to i32", r, v.reg));
                self.emit(&format!("call void @nusa_{}_log(i32 {})", etiket, r));
            }
            Ty::Teks => {
                let [p, l, _] = self.urai_teks(&v.reg);
                self.emit(&format!(
                    "call void @nusa_{}_teks(i8* {}, i64 {})",
                    etiket, p, l
                ));
            }
            Ty::Nama(n) => {
                let tabel = match self.varian.get(n) {
                    Some(t) => t.clone(),
                    None => String::new(),
                };
                let tag = self.tag_varian(v, n);
                if tabel.is_empty() {
                    let r = self.tmp();
                    self.emit(&format!("{} = sext i32 {} to i64", r, tag));
                    self.emit(&format!("call void @nusa_{}_bil(i64 {})", etiket, r));
                } else {
                    let jml = self
                        .sema
                        .enumerasi
                        .get(n)
                        .map(|e| e.varian.len())
                        .unwrap_or(0);
                    let p = self.tmp();
                    self.emit(&format!(
                        "{} = getelementptr inbounds [{} x %teks], [{} x %teks]* {}, i64 0, i64 0",
                        p, jml, jml, tabel,
                    ));
                    self.emit(&format!(
                        "call void @nusa_{}_varian(i32 {}, %teks* {}, i32 {})",
                        etiket, tag, p, jml
                    ));
                }
            }
            _ => {}
        }
    }

    /// Alamat data, panjang, dan kapasitas daftar yang diubah metode `e`,
    /// beserta tipe elemennya.
    fn daftar_penerima(&mut self, e: &Expr, penerima: &Expr) -> ([String; 3], Ty) {
        let t0 = self.sema.tipe.get(&penerima.id).cloned();
        let t0 = t0.unwrap_or(Ty::Bil);
        let elemen = match &t0 {
            Ty::Ref { dalam, .. } => match &**dalam {
                Ty::Daftar(t) => (**t).clone(),
                _ => Ty::Bil,
            },
            Ty::Daftar(t) => (**t).clone(),
            _ => Ty::Bil,
        };
        let d = if self.sema.metode.contains(&e.id) && !matches!(&t0, Ty::Ref { .. }) {
            self.tempat_ptr(penerima)
        } else {
            self.ekspresi(penerima).reg
        };
        let dt = self.llty(&Ty::Daftar(Box::new(elemen.clone())));
        let bagian = [0, 1, 2].map(|i| {
            let p = self.tmp();
            self.emit(&format!(
                "{} = getelementptr {}, {}* {}, i32 0, i32 {}",
                p, dt, dt, d, i
            ));
            p
        });
        (bagian, elemen)
    }

    pub(super) fn bawaan(&mut self, e: &Expr, nama: &str, args: &[Expr]) -> Val {
        if let Some(apa) = crate::sistem::Sistem::dari_nama(nama) {
            return self.sistem(apa, args, self.letak(e.span));
        }
        match nama {
            "cetak" | "tulis" => {
                let simpan = self.ctx.jangan_pindah;
                self.ctx.jangan_pindah += 1;
                for a in args {
                    let v = self.ekspresi(a);
                    self.cetak_satu("tulis", &v);
                }
                self.ctx.jangan_pindah = simpan;
                if nama == "cetak" {
                    self.emit("call void @nusa_baris()");
                }
                Val {
                    reg: "0".into(),
                    ty: Ty::Kosong,
                }
            }
            "daftar" => {
                let t = self
                    .sema
                    .tipe
                    .get(&e.id)
                    .cloned()
                    .unwrap_or(Ty::Daftar(Box::new(Ty::Bil)));
                let dt = self.llty(&t);
                let r1 = self.tmp();
                let r2 = self.tmp();
                let r3 = self.tmp();
                self.emit(&format!("{} = insertvalue {} undef, i8* null, 0", r1, dt));
                self.emit(&format!("{} = insertvalue {} {}, i64 0, 1", r2, dt, r1));
                self.emit(&format!("{} = insertvalue {} {}, i64 0, 2", r3, dt, r2));
                Val { reg: r3, ty: t }
            }
            "tambah" | "sisip" => {
                let ([dp, lp, cp], elemen) = self.daftar_penerima(e, &args[0]);
                let idx = if nama == "sisip" {
                    Some(self.ekspresi(&args[1]))
                } else {
                    None
                };
                let nilai_idx = if nama == "sisip" { 2 } else { 1 };
                let v = self.ekspresi_lihat(&args[nilai_idx]);
                let v = self.ubah_tipe(v, &elemen);
                let et = self.llty(&elemen);
                // Runtime menyalin elemen; `realloc` tidak menyentuh asalnya
                // kecuali elemen daftar itu sendiri, yang karena itu
                // dicuplik lebih dulu.
                let tmp = if self.besar(&elemen) {
                    self.muat(&v.reg, &elemen)
                } else {
                    let tmp = self.alloca(&et);
                    self.simpan(&tmp, &elemen, &v.reg);
                    tmp
                };
                self.miliki(&Val {
                    reg: v.reg,
                    ty: elemen.clone(),
                });
                let uk = self.ukuran(&elemen);
                let bc = self.tmp();
                self.emit(&format!("{} = bitcast {}* {} to i8*", bc, et, tmp));
                if let Some(iv) = idx {
                    let idx64 = self.ke_i64(&iv);
                    let lv = self.muat(&lp, &Ty::Bil);
                    let c = self.tmp();
                    self.emit(&format!("{} = icmp ule i64 {}, {}", c, idx64, lv));
                    self.jaga(&c, 2, self.letak(e.span));
                    self.emit(&format!(
                        "call void @nusa_daftar_sisip(i8** {}, i64* {}, i64* {}, i64 {}, i8* {}, i64 {})",
                        dp, lp, cp, idx64, bc, uk
                    ));
                } else {
                    self.emit(&format!(
                        "call void @nusa_daftar_tambah(i8** {}, i64* {}, i64* {}, i8* {}, i64 {})",
                        dp, lp, cp, bc, uk
                    ));
                }
                Val {
                    reg: "0".into(),
                    ty: Ty::Kosong,
                }
            }
            "hapus" | "keluarkan" => {
                let ([dp, lp, _], elemen) = self.daftar_penerima(e, &args[0]);
                let idx = args.get(1).map(|i| {
                    let v = self.ekspresi(i);
                    self.ke_i64(&v)
                });
                let lv = self.muat(&lp, &Ty::Bil);
                // Tanpa indeks: elemen terakhir. Di daftar kosong -1, yang
                // tertolak penjaga batas.
                let idx = idx.unwrap_or_else(|| {
                    let r = self.tmp();
                    self.emit(&format!("{} = sub i64 {}, 1", r, lv));
                    r
                });
                self.jaga_batas(&idx, &lv, self.letak(e.span));
                let uk = self.ukuran(&elemen);
                // Elemennya disalin keluar oleh runtime (setelah batasnya
                // diperiksa), lalu menjadi nilai baru atau dilepas di sini.
                let ambil = nama == "keluarkan";
                let keluar = (ambil || self.perlu_rawat(&elemen)).then(|| {
                    let et = self.llty(&elemen);
                    let p = match ambil && self.besar(&elemen) {
                        true => self.sementara(&elemen),
                        false => self.alloca(&et),
                    };
                    let b = self.tmp();
                    self.emit(&format!("{} = bitcast {}* {} to i8*", b, et, p));
                    (p, b)
                });
                let tujuan = keluar.as_ref().map_or("null", |(_, b)| b.as_str());
                self.emit(&format!(
                    "call void @nusa_daftar_hapus(i8** {}, i64* {}, i64 {}, i8* {}, i64 {})",
                    dp, lp, idx, tujuan, uk
                ));
                if let Some((p, _)) = keluar {
                    let reg = self.lihat(&p, &elemen);
                    if ambil {
                        let v = Val { reg, ty: elemen };
                        self.hasil_baru(&v);
                        return v;
                    }
                    self.lepas_nilai(&reg, &elemen);
                }
                Val {
                    reg: "0".into(),
                    ty: Ty::Kosong,
                }
            }
            "tukar" => {
                let ([dp, lp, _], elemen) = self.daftar_penerima(e, &args[0]);
                let [i, j] = [&args[1], &args[2]].map(|x| {
                    let v = self.ekspresi(x);
                    self.ke_i64(&v)
                });
                let lv = self.muat(&lp, &Ty::Bil);
                self.jaga_batas(&i, &lv, self.letak(e.span));
                self.jaga_batas(&j, &lv, self.letak(e.span));
                let uk = self.ukuran(&elemen);
                self.emit(&format!(
                    "call void @nusa_daftar_tukar(i8** {}, i64 {}, i64 {}, i64 {}, i64 {})",
                    dp, lv, i, j, uk
                ));
                Val {
                    reg: "0".into(),
                    ty: Ty::Kosong,
                }
            }
            "panjang" => {
                let a = &args[0];
                let t = self.sema.tipe.get(&a.id).cloned().unwrap_or(Ty::Bil);
                let t = match t {
                    Ty::Ref { dalam, .. } => *dalam,
                    lain => lain,
                };
                if let Ty::Array(_, n) = t {
                    return Val {
                        reg: n.to_string(),
                        ty: Ty::Bil,
                    };
                }
                let v = self.nilai_tanpa_pindah(a);
                let v = self.nilai_ref(v);
                let at = self.llty(&v.ty);
                let r = self.tmp();
                self.emit(&format!("{} = extractvalue {} {}, 1", r, at, v.reg));
                Val {
                    reg: r,
                    ty: Ty::Bil,
                }
            }
            "ambil" => {
                let (p, elemen) = self.elemen_ptr(&args[0], &args[1], self.letak(e.span));
                let reg = self.muat(&p, &elemen);
                let v = Val { reg, ty: elemen };
                self.lindungi(&v);
                v
            }
            "gagal" => {
                let v = self.ekspresi(&args[0]);
                let [p, l, _] = self.urai_teks(&v.reg);
                self.emit(&format!("call void @nusa_panic(i8* {}, i64 {})", p, l));
                self.emit("unreachable");
                self.ctx.buntu = true;
                Val {
                    reg: "0".into(),
                    ty: Ty::Kosong,
                }
            }
            _ => Val {
                reg: "0".into(),
                ty: Ty::Kosong,
            },
        }
    }
}
