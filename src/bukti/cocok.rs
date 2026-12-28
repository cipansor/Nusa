//! `cocok`: setiap kasus menjadi satu jalur dengan syarat polanya.
//!
//! Kasus yang menuntut hal berbeda dari nilai terluarnya sudah pasti saling
//! terpisah, jadi sebuah jalur hanya memuat ingkaran kasus sebelumnya yang
//! tuntutan terluarnya sama. Jalur-jalurnya digabung sebagai pohon biner
//! seimbang menurut nomor kasus yang terpilih: N kasus yang masing-masing
//! mengubah satu variabel menghasilkan O(N log N) suku, bukan O(N²).

use super::*;
use crate::analisis::pola::{PohonCocok, Uji};
use crate::analisis::Ikatan;
use std::collections::BTreeMap;

/// Yang dicocokkan.
struct Sasaran<'a> {
    pohon: &'a PohonCocok,
    nilai: Nl,
    /// Tipenya menurut analisis, termasuk pinjamannya.
    ty: Ty,
    /// Isi tempat-tempat di dalamnya yang sudah dibaca.
    isi: HashMap<u32, Nl>,
    /// Tempat asalnya bila isinya boleh diubah.
    tempat: Option<Jejak>,
    /// Variabel yang dicocokkan langsung.
    nama: Option<&'a str>,
}

/// Hasil memeriksa satu tuntutan.
#[derive(Clone, PartialEq, Eq)]
enum Syarat {
    Pasti(bool),
    Suku(String),
}

impl Syarat {
    fn suku(self) -> String {
        match self {
            Syarat::Pasti(b) => b.to_string(),
            Syarat::Suku(s) => s,
        }
    }
}

/// Pohon keputusan `cocok` atas `nilai`. `&` pada nilai sementara tidak ikut
/// dicatat analisis.
pub(super) fn pohon<'a>(sema: &'a Sema, nilai: &Expr) -> Option<&'a PohonCocok> {
    let dalam = match &nilai.kind {
        ExprKind::Alamat { dasar, .. } => Some(dasar.id),
        _ => None,
    };
    let p = sema.pohon.get(&nilai.id);
    p.or_else(|| sema.pohon.get(&dalam?)).map(|p| &**p)
}

/// Langkah dari yang dicocokkan ke tempat ke-`t` di dalamnya.
fn jalur_muatan(pohon: &PohonCocok, t: u32) -> Vec<Langkah> {
    let mut hasil = Vec::new();
    let mut kini = t;
    while let Some(a) = pohon.tempat[kini as usize].asal {
        hasil.push(Langkah::Muatan(a.varian as usize, a.muatan as usize));
        kini = a.tempat;
    }
    hasil.reverse();
    hasil
}

impl<'a> Vc<'a> {
    fn sasaran(&mut self, e: &'a Expr, j: &mut Jalur) -> Option<Sasaran<'a>> {
        let sema = self.sema;
        let pohon = pohon(sema, e)?;
        let ty = self.tipe(e);
        let ubah = matches!(ty, Ty::Ref { ubah: true, .. });
        let (nilai, tempat) = match &e.kind {
            ExprKind::Alamat { ubah: true, dasar } => self.telusuri(dasar, j),
            _ if ubah => self.telusuri(e, j),
            _ => (self.eks_dasar(e, j), None),
        };
        let isi = lihat(&pohon.tempat.first()?.ty);
        let nilai = match nilai.ty {
            // Lewat `&ubah` yang tidak dilacak.
            Ty::Ref { .. } => self.buram("isi", isi),
            _ => self.simpan_atomik("cocok", nilai),
        };
        Some(Sasaran {
            pohon,
            nilai,
            ty,
            isi: HashMap::new(),
            tempat: tempat.filter(|_| ubah),
            nama: match &e.kind {
                ExprKind::Var(n) => Some(n),
                _ => None,
            },
        })
    }

    /// Nilai di tempat ke-`t` milik `nilai`; `isi` mencatat yang sudah dibaca.
    fn isi_tempat(
        &mut self,
        pohon: &PohonCocok,
        nilai: &Nl,
        isi: &mut HashMap<u32, Nl>,
        t: u32,
    ) -> Nl {
        let mut jalur = Vec::new();
        let mut kini = t;
        let mut n = loop {
            if let Some(n) = isi.get(&kini) {
                break n.clone();
            }
            let Some(asal) = pohon.tempat.get(kini as usize).and_then(|p| p.asal) else {
                break nilai.clone();
            };
            jalur.push((kini, asal));
            kini = asal.tempat;
        };
        for (t, a) in jalur.into_iter().rev() {
            if let Some(m) = self.muatan(&n, a.varian as usize, a.muatan as usize) {
                n = m;
            }
            isi.insert(t, n.clone());
        }
        n
    }

    fn uji(&mut self, n: &Nl, uji: &Uji) -> Syarat {
        let bulat = |n: &Nl, k: i128| match n.batas() {
            Some((a, b)) if a == b && a == k => Syarat::Pasti(true),
            Some((a, b)) if k < a || b < k => Syarat::Pasti(false),
            _ => Syarat::Suku(format!("(= {} {})", n.term, num(k))),
        };
        match uji {
            Uji::Varian(v) => match self.varian(n) {
                (_, Some(pasti)) => Syarat::Pasti(pasti == *v as usize),
                (suku, None) => Syarat::Suku(format!("(= {suku} {v})")),
            },
            Uji::Bulat(k) => bulat(n, *k as i128),
            Uji::Log(b) => match (n.konstan(), b) {
                (Some(k), _) => Syarat::Pasti((k == 1) == *b),
                (None, true) => Syarat::Suku(n.term.clone()),
                (None, false) => Syarat::Suku(format!("(not {})", n.term)),
            },
            Uji::Teks(t) => {
                let t = self.literal_teks(t);
                match self.sama(n, &t).as_str() {
                    "true" => Syarat::Pasti(true),
                    s => Syarat::Suku(s.to_string()),
                }
            }
        }
    }

    /// Syarat agar kasus ke-`i` cocok, tanpa memperhitungkan kasus
    /// sebelumnya.
    fn syarat_kasus(&mut self, s: &mut Sasaran, i: usize) -> Syarat {
        let mut hasil = Vec::new();
        for (t, uji) in &s.pohon.uji[i] {
            let n = self.isi_tempat(s.pohon, &s.nilai, &mut s.isi, *t);
            match self.uji(&n, uji) {
                Syarat::Pasti(true) => {}
                Syarat::Pasti(false) => return Syarat::Pasti(false),
                Syarat::Suku(s) => hasil.push(s),
            }
        }
        let suku = match hasil.len() {
            0 => return Syarat::Pasti(true),
            1 => hasil.remove(0),
            _ => format!("(and {})", hasil.join(" ")),
        };
        Syarat::Suku(match suku.len() > BATAS_SUKU {
            true => self.definisi("kasus", &Ty::Log, suku),
            false => suku,
        })
    }

    /// Nama yang diikat kasus ke-`i` beserta nilainya.
    fn nilai_ikatan(&mut self, s: &mut Sasaran<'a>, i: usize) -> Vec<(String, Nl)> {
        let ikat = s.pohon.ikat[i].iter();
        ikat.map(|(n, t)| {
            let isi = self.isi_tempat(s.pohon, &s.nilai, &mut s.isi, *t);
            (n.clone(), isi)
        })
        .collect()
    }

    /// Badan kasus `k`, yang ke-`i`. Ikatan yang boleh diubah menjadi nama lain
    /// untuk tempatnya di dalam yang dicocokkan.
    fn badan_kasus(&mut self, s: &mut Sasaran<'a>, i: usize, k: &'a Kasus, j: &mut Jalur) {
        let Some(asal) = s.tempat.clone() else {
            let nama = self.nilai_ikatan(s, i);
            return self.di_lingkup(nama, j, |vc, j| vc.blok(&k.badan, j));
        };
        let mut nama = Vec::new();
        let mut pinjaman = Vec::new();
        for (n, t) in &s.pohon.ikat[i] {
            let ty = &s.pohon.tempat[*t as usize].ty;
            match self.sema.ikatan(&s.ty, k.id, ty) {
                Ikatan::Rujuk { ubah: true } => pinjaman.push((n, *t)),
                _ => {
                    let isi = self.isi_tempat(s.pohon, &s.nilai, &mut s.isi, *t);
                    nama.push((n.clone(), isi));
                }
            }
        }
        self.pastikan_varian(&asal, s.pohon, &pinjaman, j);
        self.di_lingkup(nama, j, |vc, j| {
            for (n, t) in pinjaman {
                let mut asal = asal.clone();
                asal.langkah.extend(jalur_muatan(s.pohon, t));
                if !vc.ikat_pinjaman(n, asal, j) {
                    let isi = vc.isi_tempat(s.pohon, &s.nilai, &mut s.isi, t);
                    vc.deklarasikan(n, isi, j);
                }
            }
            vc.blok(&k.badan, j)
        });
    }

    /// Varian semua nilai yang memuat `pinjaman` sudah pasti di `j`, dan tetap
    /// begitu selama pinjamannya hidup.
    fn pastikan_varian(
        &mut self,
        asal: &Jejak,
        pohon: &PohonCocok,
        pinjaman: &[(&'a String, u32)],
        j: &mut Jalur,
    ) {
        // Yang memuat selalu bernomor lebih kecil daripada isinya.
        let mut varian = BTreeMap::new();
        for (_, t) in pinjaman {
            let mut kini = *t;
            while let Some(a) = pohon.tempat[kini as usize].asal {
                if varian.insert(a.tempat, a.varian as usize).is_some() {
                    break;
                }
                kini = a.tempat;
            }
        }
        for (t, varian) in varian {
            let mut asal = asal.clone();
            asal.langkah.extend(jalur_muatan(pohon, t));
            let Ok(asal) = asal.dangkal() else {
                continue;
            };
            if let Some(n) = self.baca(&asal, j) {
                let n = self.uraikan_varian(&n, varian);
                self.tulis(&asal, n, j);
            }
        }
    }

    pub(super) fn cocok(
        &mut self,
        nilai: &'a Expr,
        kasus: &'a [Kasus],
        lainnya: Option<&'a Block>,
        j: &mut Jalur,
    ) {
        let Some(mut s) = self.sasaran(nilai, j) else {
            self.lewat
                .get_or_insert_with(|| "`cocok` ini belum dimodelkan oleh verifier".into());
            return;
        };
        let mut cabang: Vec<(String, Jalur)> = Vec::with_capacity(kasus.len() + 1);
        // Ingkaran kasus sebelumnya, menurut tuntutan terluarnya.
        let mut rantai: HashMap<&Uji, Pc> = HashMap::new();
        let mut sisa = j.clone();
        let mut habis = false;
        for (i, k) in kasus.iter().enumerate() {
            let syarat = self.syarat_kasus(&mut s, i);
            if syarat == Syarat::Pasti(false) {
                continue;
            }
            habis = syarat == Syarat::Pasti(true);
            let syarat = syarat.suku();
            let akar = s.pohon.uji[i].first().map(|(_, u)| u);
            let pc = akar.and_then(|u| rantai.get(u)).unwrap_or(&j.pc).clone();
            let mut c = Jalur {
                env: j.env.clone(),
                pc: pc.clone(),
                hidup: true,
            };
            c.pc.push(syarat.clone());
            if let (Some(n), [(_, uji)]) = (s.nama, s.pohon.uji[i].as_slice()) {
                self.pastikan(n, uji, &mut c);
            }
            self.badan_kasus(&mut s, i, k, &mut c);
            cabang.push((syarat.clone(), c));
            if habis {
                break;
            }
            let bukan = format!("(not {syarat})");
            if let Some(u) = akar {
                let mut pc = pc;
                pc.push(bukan.clone());
                rantai.insert(u, pc);
            }
            sisa.pc.push(bukan);
        }
        if let (Some(b), false) = (lainnya, habis) {
            if let Some(n) = s.nama {
                self.sempitkan_lainnya(n, s.pohon, &mut sisa);
            }
            self.blok(b, &mut sisa);
            cabang.push((String::new(), sisa));
        }
        *j = self.gabung_cabang(j, cabang);
    }

    /// Variabel `n` memenuhi `uji`.
    fn pastikan(&self, n: &str, uji: &Uji, j: &mut Jalur) {
        let Some(mut v) = j.env.get(n).cloned() else {
            return;
        };
        v.rentang = match uji {
            Uji::Bulat(k) => titik(*k as i128),
            Uji::Log(b) => titik(*b as i128),
            Uji::Varian(k) if !self.bertingkat(&v.ty) => titik(*k as i128),
            _ => return,
        };
        j.env.ubah(n, v);
    }

    /// `n` bukan salah satu literal yang sudah ditangani.
    fn sempitkan_lainnya(&mut self, n: &str, pohon: &PohonCocok, j: &mut Jalur) {
        let mut angka: Vec<i128> = Vec::new();
        for u in &pohon.uji {
            if let [(_, Uji::Bulat(v))] = u.as_slice() {
                angka.push(*v as i128);
            }
        }
        angka.sort_unstable();
        for v in angka.iter().chain(angka.iter().rev()) {
            sempitkan_var(j, n, BinOp::TidakSama, (*v, *v));
        }
    }

    /// Gabungkan cabang-cabang yang bermula dari `asal`. Tepat satu di
    /// antaranya yang berjalan.
    fn gabung_cabang(&mut self, asal: &Jalur, cabang: Vec<(String, Jalur)>) -> Jalur {
        let mut hidup: Vec<(String, Jalur)> = cabang.into_iter().filter(|(_, c)| c.hidup).collect();
        if hidup.len() > 2 {
            let pilih = self.segar("kasus", &Ty::Bil);
            self.simbol.remove(&pilih);
            let mut lapis: Vec<(usize, Jalur)> = Vec::with_capacity(hidup.len());
            for (i, (_, mut c)) in hidup.into_iter().enumerate() {
                c.pc.push(format!("(= {pilih} {i})"));
                lapis.push((i, c));
            }
            while lapis.len() > 1 {
                let mut baru = Vec::with_capacity(lapis.len().div_ceil(2));
                let mut isi = lapis.into_iter();
                while let Some((awal, a)) = isi.next() {
                    baru.push(match isi.next() {
                        Some((tengah, b)) => {
                            let k = format!("(< {pilih} {tengah})");
                            (awal, self.gabung(&k, &asal.pc, a, b))
                        }
                        None => (awal, a),
                    });
                }
                lapis = baru;
            }
            hidup = lapis.into_iter().map(|(_, c)| (String::new(), c)).collect();
        }
        match (hidup.pop(), hidup.pop()) {
            (Some((_, b)), Some((k, a))) => self.gabung(&k, &asal.pc, a, b),
            (Some((_, c)), None) => c,
            _ => Jalur {
                hidup: false,
                ..asal.clone()
            },
        }
    }

    /// `cocok` sebagai nilai.
    pub(super) fn cocok_nilai(&mut self, p: &'a CocokNilai, ty: &Ty, j: &mut Jalur) -> Nl {
        if !self.spek {
            return self.nilai_cabang("cocok", ty, j, |vc, j| {
                vc.cocok(&p.nilai, &p.kasus, p.lainnya.as_ref(), j)
            });
        }
        let mut fakta = Vec::new();
        let hasil = self.pilih_kasus(
            &p.nilai,
            &p.kasus,
            p.lainnya.as_ref(),
            true,
            j,
            |vc, b, c| {
                let sebelum = c.pc.clone();
                let n = match &b.nilai {
                    Some(n) => vc.eks(n, c),
                    None => vc.buram("cocok", ty),
                };
                fakta.push((c.pc.sama(&sebelum), c.pc.clone()));
                n
            },
        );
        if fakta.iter().any(|(sama, _)| !sama) {
            let g: Vec<String> = fakta.iter().map(|(_, pc)| self.penjaga(pc)).collect();
            j.pc.push(match g.as_slice() {
                [satu] => satu.clone(),
                _ => format!("(or {})", g.join(" ")),
            });
        }
        let mut hasil = hasil.into_iter().rev();
        let Some((_, mut nilai)) = hasil.next() else {
            return self.buram("cocok", ty);
        };
        let mut fakta = Vec::new();
        for (k, n) in hasil {
            nilai = self.pilih(&k, &n, &nilai, &mut fakta);
        }
        fakta.into_iter().for_each(|f| j.pc.push(f));
        nilai
    }

    /// Hitung `isi` untuk setiap kasus yang mungkin terpilih, tanpa
    /// menjalankan pernyataannya. Setiap hasil berlaku bila syaratnya benar
    /// dan syarat hasil sebelumnya salah.
    ///
    /// `bersyarat`: `isi` dihitung di jalur kasusnya sendiri, dan jalur itu
    /// urusan `isi`. Selain itu fakta dari semua `isi` dikumpulkan di `j`; itu
    /// hanya sah untuk definisi, yang faktanya tidak bergantung pada jalurnya.
    pub(super) fn pilih_kasus<T>(
        &mut self,
        nilai: &'a Expr,
        kasus: &'a [Kasus],
        lainnya: Option<&'a Block>,
        bersyarat: bool,
        j: &mut Jalur,
        mut isi: impl FnMut(&mut Self, &'a Block, &mut Jalur) -> T,
    ) -> Vec<(String, T)> {
        let Some(mut s) = self.sasaran(nilai, j) else {
            self.lewat
                .get_or_insert_with(|| "`cocok` ini belum dimodelkan oleh verifier".into());
            return Vec::new();
        };
        let mut hasil = Vec::with_capacity(kasus.len() + 1);
        let mut c = j.clone();
        let mut habis = false;
        for (i, k) in kasus.iter().enumerate() {
            let syarat = self.syarat_kasus(&mut s, i);
            if syarat == Syarat::Pasti(false) {
                continue;
            }
            habis = syarat == Syarat::Pasti(true);
            let syarat = syarat.suku();
            let nama = self.nilai_ikatan(&mut s, i);
            let mut dalam = Jalur {
                env: j.env.clone(),
                pc: c.pc.clone(),
                hidup: true,
            };
            if bersyarat {
                dalam.pc.push(syarat.clone());
            }
            for (n, v) in nama {
                dalam.env.ikat(&n, v);
            }
            let n = isi(self, &k.badan, &mut dalam);
            hasil.push((syarat.clone(), n));
            match bersyarat {
                true => c.pc.push(format!("(not {syarat})")),
                false => c.pc = dalam.pc,
            }
            if habis {
                break;
            }
        }
        if let (Some(b), false) = (lainnya, habis) {
            let n = isi(self, b, &mut c);
            hasil.push(("true".into(), n));
        }
        if !bersyarat {
            j.pc = c.pc;
        }
        hasil
    }
}
