//! Enumerasi bermuatan: tata letak, konstruksi, dan perawatan varian.
//!
//! `%enum.E = { i32, [K x i64] }`: nomor varian, lalu ruang sebesar varian
//! terbesar yang ditafsirkan sebagai `%muatan.E.<nomor>`, struk berisi muatan
//! varian itu. Nilai yang seluruh bitnya nol adalah varian pertama dengan
//! muatan kosong, sehingga tempat yang dinolkan aman dilepas.
//!
//! Muatan yang memuat enumerasinya sendiri ([`Sema::dikotakkan`]) disimpan
//! sebagai penunjuk ke kotak di heap yang dimiliki varian itu. Kotak dilepas
//! dan dibandingkan lewat antrean di runtime, bukan rekursi, jadi senarai
//! sejuta simpul tidak menghabiskan tumpukan.

use super::teks::Rawat;
use super::*;
use crate::analisis::EnumInfo;

impl<'a> Codegen<'a> {
    pub(super) fn enum_bermuatan(&self, nama: &str) -> bool {
        self.sema.enumerasi.get(nama).is_some_and(|e| e.bermuatan)
    }

    /// Definisi tipe LLVM semua enumerasi bermuatan.
    pub(super) fn tipe_enumerasi(&mut self) -> String {
        let mut semua: Vec<(&String, &Arc<EnumInfo>)> = self
            .sema
            .enumerasi
            .iter()
            .filter(|(_, e)| e.bermuatan)
            .collect();
        semua.sort_by_key(|(n, _)| *n);
        let mut m = String::new();
        for (asli, e) in semua {
            let kata = self.sema.kata_muatan(asli);
            let n = nama_aman(asli);
            m.push_str(&format!("%enum.{} = type {{ i32, [{} x i64] }}\n", n, kata));
            for (i, muatan) in e.muatan.iter().enumerate() {
                if !muatan.is_empty() {
                    let isi: Vec<String> = muatan
                        .iter()
                        .map(|t| match self.sema.dikotakkan(asli, t) {
                            true => format!("{}*", self.llty(t)),
                            false => self.llty(t),
                        })
                        .collect();
                    let isi = isi.join(", ");
                    m.push_str(&format!("%muatan.{}.{} = type {{ {} }}\n", n, i, isi));
                }
            }
        }
        m
    }

    /// Nomor varian yang tersimpan di alamat `p`.
    pub(super) fn muat_tag(&mut self, p: &str, nama: &str) -> String {
        let nama = nama_aman(nama);
        let g = self.tmp();
        self.emit(&format!(
            "{} = getelementptr inbounds %enum.{}, %enum.{}* {}, i32 0, i32 0",
            g, nama, nama, p
        ));
        let r = self.tmp();
        self.emit(&format!("{} = load i32, i32* {}", r, g));
        r
    }

    pub(super) fn tag_varian(&mut self, v: &Val, nama: &str) -> String {
        if !self.enum_bermuatan(nama) {
            return v.reg.clone();
        }
        if self.besar(&v.ty) {
            return self.muat_tag(&v.reg, nama);
        }
        let r = self.tmp();
        self.emit(&format!(
            "{} = extractvalue %enum.{} {}, 0",
            r,
            nama_aman(nama),
            v.reg
        ));
        r
    }

    /// Alamat isi muatan ke-`i`, di dalam kotaknya bila dikotakkan.
    pub(super) fn alamat_muatan(&mut self, p: &str, nama: &str, varian: usize, i: usize) -> String {
        let m = self.ptr_muatan(p, nama, varian, i);
        let info = self.sema.enumerasi.get(nama);
        let ty = info.and_then(|e| e.muatan.get(varian)?.get(i)).cloned();
        match ty.filter(|t| self.sema.dikotakkan(nama, t)) {
            Some(t) => self.muat_penunjuk(&m, &t),
            None => m,
        }
    }

    /// Penunjuk ke nilai bertipe `ty` yang tersimpan di alamat `p`.
    fn muat_penunjuk(&mut self, p: &str, ty: &Ty) -> String {
        let t = self.llty(ty);
        let r = self.tmp();
        self.emit(&format!("{} = load {}*, {}** {}", r, t, t, p));
        r
    }

    /// Simpan `v` di sebuah kotak dan penunjuknya di `p`. `milik`: kotaknya
    /// ikut dilepas bersama varian ini; bila tidak, varian itu hanya dilihat
    /// selama pernyataan ini dan kotaknya cukup di tumpukan.
    fn kotakkan(&mut self, p: &str, ty: &Ty, v: &str, milik: bool) {
        let t = self.llty(ty);
        let kotak = if milik {
            let n = self.ukuran_konst(ty);
            let (b, k) = (self.tmp(), self.tmp());
            self.emit(&format!("{} = call i8* @nusa_kotak(i64 {})", b, n));
            self.emit(&format!("{} = bitcast i8* {} to {}*", k, b, t));
            k
        } else {
            self.alloca(&t)
        };
        self.simpan(&kotak, ty, v);
        self.emit(&format!("store {}* {}, {}** {}", t, kotak, t, p));
    }

    /// Alamat muatan ke-`i` varian nomor `varian` dari enumerasi di `p`. Yang
    /// dikotakkan berupa penunjuk ke isinya, lihat [`Self::alamat_muatan`].
    fn ptr_muatan(&mut self, p: &str, nama: &str, varian: usize, i: usize) -> String {
        let kata = self.sema.kata_muatan(nama);
        let nama = nama_aman(nama);
        let (g, b, r) = (self.tmp(), self.tmp(), self.tmp());
        self.emit(&format!(
            "{} = getelementptr inbounds %enum.{}, %enum.{}* {}, i32 0, i32 1",
            g, nama, nama, p
        ));
        self.emit(&format!(
            "{} = bitcast [{} x i64]* {} to %muatan.{}.{}*",
            b, kata, g, nama, varian
        ));
        self.emit(&format!(
            "{} = getelementptr inbounds %muatan.{}.{}, %muatan.{}.{}* {}, i32 0, i32 {}",
            r, nama, varian, nama, varian, b, i
        ));
        r
    }

    /// `Enumerasi::Varian(muatan, …)`.
    pub(super) fn varian_baru(&mut self, nama: &str, varian: &str, muatan: &[Expr]) -> Val {
        let ty = Ty::Nama(nama.to_string());
        let Some(info) = self.sema.enumerasi.get(nama).cloned() else {
            return Val {
                reg: "0".into(),
                ty,
            };
        };
        let nomor = info.posisi(varian).unwrap_or(0);
        if !info.bermuatan {
            return Val {
                reg: nomor.to_string(),
                ty,
            };
        }
        let p = self.sementara(&ty);
        let pindah = self.ctx.jangan_pindah == 0 && self.perlu_bebas(&ty);
        let tipe = info.muatan_varian(varian);
        for i in urutan_nilai(muatan) {
            let (Some(m), Some(t)) = (muatan.get(i), tipe.get(i)) else {
                continue;
            };
            let v = self.ekspresi_lihat(m);
            let v = self.ubah_tipe(v, t);
            if pindah {
                self.miliki(&v);
            }
            let mp = self.ptr_muatan(&p, nama, nomor, i);
            if self.sema.dikotakkan(nama, t) {
                self.kotakkan(&mp, t, &v.reg, pindah);
            } else {
                self.simpan(&mp, t, &v.reg);
            }
        }
        let tag = self.tmp();
        let nama = nama_aman(nama);
        self.emit(&format!(
            "{} = getelementptr inbounds %enum.{}, %enum.{}* {}, i32 0, i32 0",
            tag, nama, nama, p
        ));
        self.emit(&format!("store i32 {}, i32* {}", nomor, tag));
        if self.besar(&ty) {
            return Val { reg: p, ty };
        }
        let reg = self.muat(&p, &ty);
        self.kembalikan_sementara(&p);
        Val { reg, ty }
    }

    /// Alamat nilai enumerasi `v`.
    pub(super) fn alamat_varian(&mut self, v: &str, ty: &Ty) -> String {
        if self.besar(ty) {
            return v.to_string();
        }
        let t = self.llty(ty);
        let p = self.alloca(&t);
        self.simpan(&p, ty, v);
        p
    }

    /// Di dalam fungsi bantu: jalankan `isi(varian, tipe muatannya)` di blok
    /// tersendiri untuk tiap varian yang lolos `perlu`, menurut `tag`. Tiap
    /// blok harus ditutup `isi`; varian lain menuju blok yang ditulis
    /// pemanggil sesudahnya.
    pub(super) fn per_varian(
        &mut self,
        nama: &str,
        tag: &str,
        perlu: impl Fn(&Self, &[Ty]) -> bool,
        mut isi: impl FnMut(&mut Self, usize, &[Ty]),
    ) {
        let Some(info) = self.sema.enumerasi.get(nama).cloned() else {
            return;
        };
        let lain = self.lbl("varian.lain");
        let mut blok = Vec::new();
        let mut cabang = String::new();
        for (i, m) in info.muatan.iter().enumerate() {
            if perlu(self, m) {
                let l = self.lbl("varian");
                cabang.push_str(&format!(" i32 {}, label %{}", i, l));
                blok.push((i, m, l));
            }
        }
        self.emit(&format!(
            "switch i32 {}, label %{} [{} ]",
            tag, lain, cabang
        ));
        for (i, m, l) in blok {
            self.label_mulai(&l);
            isi(self, i, m);
        }
        self.label_mulai(&lain);
    }

    /// `@nusa.tahan.<E>` / `@nusa.lepas.<E>`.
    pub(super) fn fungsi_rawat_enum(&mut self, op: Rawat, n: &str) -> String {
        let nama = format!("@nusa.{}.{}", op.nama(), nama_aman(n));
        let ty = Ty::Nama(n.to_string());
        let st = self.llty_nilai(&ty);
        let tanda = format!("void {}({} %nilai)", nama, st);
        self.fungsi_bantu(&nama, &tanda, |g| {
            let p = g.alamat_varian("%nilai", &ty);
            let tag = g.muat_tag(&p, n);
            let perlu = |g: &Self, m: &[Ty]| m.iter().any(|t| g.perlu_rawat(t));
            g.per_varian(n, &tag, perlu, |g, i, muatan| {
                for (j, t) in muatan.iter().enumerate() {
                    if g.perlu_rawat(t) {
                        let mp = g.alamat_muatan(&p, n, i, j);
                        if g.sema.dikotakkan(n, t) {
                            g.lepas_isi(&mp, "1", t);
                        } else {
                            let v = g.lihat(&mp, t);
                            g.rawat(op, &v, t);
                        }
                    }
                }
                g.emit("ret void");
            });
            g.emit("ret void");
        });
        nama
    }

    /// `@nusa.sama.<E>`: varian yang sama dengan muatan yang sama.
    pub(super) fn fungsi_sama_enum(&mut self, n: &str) -> String {
        let nama = format!("@nusa.sama.{}", nama_aman(n));
        let ty = Ty::Nama(n.to_string());
        let st = self.llty_nilai(&ty);
        let tanda = format!("i1 {}({} %x, {} %y)", nama, st, st);
        self.fungsi_bantu(&nama, &tanda, |g| {
            let px = g.alamat_varian("%x", &ty);
            let py = g.alamat_varian("%y", &ty);
            let (tx, ty_) = (g.muat_tag(&px, n), g.muat_tag(&py, n));
            let c = g.tmp();
            let (serupa, beda) = (g.lbl("varian.serupa"), g.lbl("varian.beda"));
            g.emit(&format!("{} = icmp eq i32 {}, {}", c, tx, ty_));
            g.emit(&format!("br i1 {}, label %{}, label %{}", c, serupa, beda));
            g.label_mulai(&beda);
            g.emit("ret i1 false");
            g.label_mulai(&serupa);
            let ada = |_: &Self, m: &[Ty]| !m.is_empty();
            g.per_varian(n, &tx, ada, |g, i, muatan| {
                let mut hasil = "true".to_string();
                for (j, t) in muatan.iter().enumerate() {
                    let mx = g.alamat_muatan(&px, n, i, j);
                    let my = g.alamat_muatan(&py, n, i, j);
                    let r = if g.sema.dikotakkan(n, t) {
                        g.sama_isi(&mx, "1", &my, "1", t)
                    } else {
                        let (vx, vy) = (g.lihat(&mx, t), g.lihat(&my, t));
                        g.sama_nilai(&vx, &vy, t)
                    };
                    let gabung = g.tmp();
                    g.emit(&format!("{} = and i1 {}, {}", gabung, hasil, r));
                    hasil = gabung;
                }
                g.emit(&format!("ret i1 {}", hasil));
            });
            g.emit("ret i1 true");
        });
        nama
    }
}
