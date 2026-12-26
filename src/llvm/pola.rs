//! `cocok`: pohon keputusan dari `analisis::pola` menjadi blok IR.
//!
//! Tiap simpul menjadi satu `switch`; pola teks dicari lebih dulu nomornya.
//! Rantai perbandingan membuat `llc` lambat dan programnya mencoba setiap
//! kasus berurutan.

use super::percabangan::Tujuan;
use super::*;
use crate::analisis::pola::{PohonCocok, Simpul, Tuju, Uji};
use crate::analisis::Ikatan;

/// Sebanyak ini pola teks masih dibandingkan satu per satu.
const TEKS_LANGSUNG: usize = 4;

/// Nilai yang sedang dicocokkan.
pub(super) struct Dicocokkan<'k> {
    pohon: &'k PohonCocok,
    /// Alamat nilainya.
    ptr: String,
    /// Tipenya, termasuk rujukannya.
    ty: Ty,
}

/// Satu kasus dari nilai yang dicocokkan.
pub(super) struct KasusTerpilih<'k> {
    nilai: &'k Dicocokkan<'k>,
    id: u32,
    nomor: usize,
}

/// Alamat tempat-tempat yang sudah dihitung di jalur pohon menuju blok kini.
/// Blok di atasnya mendominasi blok ini, jadi registernya masih berlaku.
#[derive(Default)]
struct Alamat {
    ada: HashMap<u32, String>,
    urutan: Vec<u32>,
}

impl Alamat {
    fn mundur(&mut self, panjang: usize) {
        for t in self.urutan.drain(panjang..) {
            self.ada.remove(&t);
        }
    }
}

impl<'a> Codegen<'a> {
    pub(super) fn cocok(
        &mut self,
        nilai: &Expr,
        kasus: &[Kasus],
        lainnya: Option<&Block>,
        tujuan: Option<&Tujuan>,
    ) {
        let sema = self.sema;
        let Some(pohon) = sema.pohon.get(&nilai.id) else {
            return;
        };
        // Lingkup ini memegang nilai sementara (`cocok f()`) sampai semua
        // kasus selesai.
        self.masuk();
        let sisa = self.ctx.sisa.len();
        self.hitung_bahaya(nilai, tujuan);
        let ty = self.sema.tipe.get(&nilai.id).cloned().unwrap_or(Ty::Bil);
        let c = Dicocokkan {
            pohon,
            ptr: self.alamat_cocok(nilai, &ty),
            ty,
        };
        self.kuras(sisa);
        let tamat = self.lbl("cocok.tamat");
        let bawaan = match lainnya {
            Some(_) => self.lbl("cocok.lain"),
            None => tamat.clone(),
        };
        let label_kasus: Vec<String> = kasus.iter().map(|_| self.lbl("cocok.kasus")).collect();
        self.pohon(&c, &label_kasus, &bawaan);
        for (i, (k, l)) in kasus.iter().zip(&label_kasus).enumerate() {
            self.label_mulai(l);
            let terpilih = KasusTerpilih {
                nilai: &c,
                id: k.id,
                nomor: i,
            };
            self.cabang(&k.badan, Some(terpilih), tujuan, &tamat);
        }
        if let Some(b) = lainnya {
            self.label_mulai(&bawaan);
            self.cabang(b, None, tujuan, &tamat);
        }
        self.label_mulai(&tamat);
        self.keluar();
    }

    /// Alamat `nilai` selama `cocok`. Nilai sementara menjadi lokal
    /// tersembunyi di lingkup `cocok`-nya.
    fn alamat_cocok(&mut self, nilai: &Expr, ty: &Ty) -> String {
        if matches!(ty, Ty::Ref { .. }) {
            return self.ekspresi(nilai).reg;
        }
        if self.lingkup_akar(nilai).is_some() {
            return self.tempat_ptr(nilai);
        }
        let v = self.ekspresi(nilai);
        let l = self.slot_lokal(&v);
        let p = l.ptr.clone();
        self.ikat("#cocok", l);
        p
    }

    /// Semua simpul, dari akar ke daun, dengan tumpukan eksplisit: jalurnya
    /// dapat sepanjang jumlah polanya.
    fn pohon(&mut self, c: &Dicocokkan, kasus: &[String], lainnya: &str) {
        let mut antre: Vec<(&Simpul, Option<String>, usize)> = Vec::new();
        let mut alamat = Alamat::default();
        let label = |g: &mut Self, antre: &mut Vec<_>, t: Tuju, n: usize| match t {
            Tuju::Kasus(i) => kasus[i as usize].clone(),
            Tuju::Lainnya => lainnya.to_string(),
            Tuju::Simpul(i) => {
                let l = g.lbl("cocok.uji");
                antre.push((&c.pohon.simpul[i as usize], Some(l.clone()), n));
                l
            }
        };
        match c.pohon.akar {
            Tuju::Simpul(i) => antre.push((&c.pohon.simpul[i as usize], None, 0)),
            t => {
                let l = label(self, &mut antre, t, 0);
                self.emit(&format!("br label %{}", l));
            }
        }
        while let Some((s, mulai, panjang)) = antre.pop() {
            alamat.mundur(panjang);
            if let Some(l) = mulai {
                self.label_mulai(&l);
            }
            let ty = &c.pohon.tempat[s.tempat as usize].ty;
            let p = self.alamat_pola(c, s.tempat, &mut alamat);
            let n = alamat.urutan.len();
            // Tanpa `lain`, cabangnya sudah mencakup semua nilai.
            let lain = label(self, &mut antre, s.lain.unwrap_or(Tuju::Lainnya), n);
            let cabang: Vec<(&Uji, String)> = s
                .cabang
                .iter()
                .map(|(u, t)| (u, label(self, &mut antre, *t, n)))
                .collect();
            if *ty == Ty::Teks {
                self.pilih_teks(&p, cabang, &lain);
                continue;
            }
            let (v, t) = match ty {
                Ty::Nama(e) if self.enum_bermuatan(e) => (self.muat_tag(&p, e), "i32".to_string()),
                _ => (self.muat(&p, ty), self.llty(ty)),
            };
            let mut tujuan = String::new();
            for (u, l) in cabang {
                let k = match u {
                    Uji::Varian(v) => i64::from(*v),
                    Uji::Bulat(v) => *v,
                    Uji::Log(b) => i64::from(*b),
                    Uji::Teks(_) => continue,
                };
                tujuan.push_str(&format!(" {} {}, label %{}", t, k, l));
            }
            self.emit(&format!(
                "switch {} {}, label %{} [{} ]",
                t, v, lain, tujuan
            ));
        }
    }

    /// Pola teks: sedikit dibandingkan langsung, banyak lewat pencarian biner
    /// di tabel tetap. Ribuan blok perbandingan yang memakai register yang
    /// sama membuat `llc` super-linear.
    fn pilih_teks(&mut self, p: &str, cabang: Vec<(&Uji, String)>, lain: &str) {
        let mut urut: Vec<(&str, String)> = cabang
            .into_iter()
            .filter_map(|(u, l)| match u {
                Uji::Teks(t) => Some((&**t, l)),
                _ => None,
            })
            .collect();
        let v = self.muat(p, &Ty::Teks);
        let (d, n) = (self.tmp(), self.tmp());
        self.emit(&format!("{} = extractvalue %teks {}, 0", d, v));
        self.emit(&format!("{} = extractvalue %teks {}, 1", n, v));
        if urut.len() <= TEKS_LANGSUNG {
            for (isi, ke) in &urut {
                let k = self.teks_konst(isi);
                let (r, beda) = (self.tmp(), self.lbl("cocok.teks"));
                self.emit(&format!(
                    "{} = call i1 @nusa_teks_sama(i8* {}, i64 {}, i8* {}, i64 {})",
                    r,
                    d,
                    n,
                    k,
                    isi.len()
                ));
                self.emit(&format!("br i1 {}, label %{}, label %{}", r, ke, beda));
                self.label_mulai(&beda);
            }
            self.emit(&format!("br label %{}", lain));
            return;
        }
        // Urutan byte, sama dengan `memcmp` di runtime.
        urut.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
        let (mut isi, mut tujuan) = (String::new(), String::new());
        for (i, (t, l)) in urut.iter().enumerate() {
            let k = self.teks_konst(t);
            let koma = if i == 0 { "" } else { ", " };
            isi.push_str(&format!(
                "{koma}%teks {{ i8* {k}, i64 {}, i8* null }}",
                t.len()
            ));
            tujuan.push_str(&format!(" i64 {i}, label %{l}"));
        }
        let tabel = format!("@.pola{}", self.konst.len());
        self.konst.push(format!(
            "{} = private unnamed_addr constant [{} x %teks] [{}]\n",
            tabel,
            urut.len(),
            isi
        ));
        let r = self.tmp();
        self.emit(&format!(
            "{} = call i64 @nusa_teks_pilih(i8* {}, i64 {}, %teks* {}, i64 {})",
            r,
            d,
            n,
            tabel,
            urut.len()
        ));
        self.emit(&format!("switch i64 {}, label %{} [{} ]", r, lain, tujuan));
    }

    /// Alamat `tempat` di dalam nilai yang dicocokkan.
    fn alamat_pola(&mut self, c: &Dicocokkan, tempat: u32, alamat: &mut Alamat) -> String {
        let mut naik = Vec::new();
        let mut t = tempat;
        let mut p = loop {
            if let Some(p) = alamat.ada.get(&t) {
                break p.clone();
            }
            match c.pohon.tempat[t as usize].asal {
                Some(a) => {
                    naik.push((t, a));
                    t = a.tempat;
                }
                None => break c.ptr.clone(),
            }
        };
        for (t, a) in naik.into_iter().rev() {
            if let Ty::Nama(e) = &c.pohon.tempat[a.tempat as usize].ty {
                p = self.alamat_muatan(&p, e, a.varian as usize, a.muatan as usize);
            }
            alamat.ada.insert(t, p.clone());
            alamat.urutan.push(t);
        }
        p
    }

    /// Deklarasikan nama-nama di pola kasus ini di lingkup kini.
    pub(super) fn ikat_pola(&mut self, k: &KasusTerpilih) {
        let c = k.nilai;
        let mut alamat = Alamat::default();
        for (nama, tempat) in &c.pohon.ikat[k.nomor] {
            let t = &c.pohon.tempat[*tempat as usize].ty;
            let p = self.alamat_pola(c, *tempat, &mut alamat);
            let cara = self.sema.ikatan(&c.ty, k.id, t);
            let l = match cara {
                Ikatan::Pandang => Lokal {
                    ptr: p,
                    ty: t.clone(),
                    pemilik: false,
                    daur: false,
                },
                Ikatan::Rujuk { ubah } => self.slot_lokal(&Val {
                    reg: p,
                    ty: Ty::Ref {
                        ubah,
                        dalam: Box::new(t.clone()),
                    },
                }),
                Ikatan::Salin | Ikatan::Pindah => {
                    let reg = self.lihat(&p, t);
                    let l = self.slot_lokal(&Val { reg, ty: t.clone() });
                    if cara == Ikatan::Pindah {
                        self.simpan(&p, t, "zeroinitializer");
                    }
                    l
                }
            };
            self.ikat(nama, l);
        }
    }
}
