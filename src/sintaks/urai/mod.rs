//! Pengurai (parser) bahasa NUSA.

use crate::diag::{Diagnostik, Tingkat};
use crate::sintaks::ast::*;
use crate::sintaks::lex::Tok;
use interpolasi::berinterpolasi;
use std::collections::HashMap;

mod deklarasi;
mod ekspresi;
mod interpolasi;
mod pernyataan;

pub struct Pengurai<'a> {
    tok: &'a [(Tok, Span)],
    pos: usize,
    berkas: &'a str,
    diag: Vec<Diagnostik>,
    id: u32,
    larang_struk_lit: u32,
    larang_compound: u32,
    /// Penomoran variabel tersembunyi hasil `tugas_majemuk`.
    nomor_angkat: u32,
    kedalaman: u32,
    /// Panjang rantai `selain jika` yang sedang diurai. Rantai bersarang di
    /// AST, jadi panjangnya dibatasi tersendiri.
    rantai_jika: u32,
    /// Hanya untuk program sintetis REPL: titik koma pemisah entri boleh
    /// berdiri sendiri. Berkas `.ns` tetap menolak pernyataan kosong.
    abaikan_titik_koma: bool,
    /// Tinggi pohon ekspresi per ID (memo; daun tidak disimpan). Rantai
    /// operator dibangun dalam loop, bukan rekursi, jadi tingginya harus
    /// dihitung terpisah agar pass rekursif sesudahnya tidak kehabisan
    /// tumpukan.
    tinggi: HashMap<u32, u32>,
}

/// Batas rekursi pengurai. Cukup dalam untuk program nyata, cukup dangkal
/// agar berkas jahat tidak menghabiskan tumpukan.
const KEDALAMAN_MAKS: u32 = 64;

/// Batas panjang rantai `jika … selain jika …`. Jauh di atas program nyata;
/// mencegah berkas jahat membuat analisis kuadratik dan rekursi dalam.
const RANTAI_JIKA_MAKS: u32 = 1000;

/// Tinggi maksimum pohon satu ekspresi (`a + b + ...`, `x.y.z`, dst.).
/// Setiap pass sesudah pengurai (tipe, kepemilikan, penafsir, LLVM,
/// verifier) menelusuri ekspresi secara rekursif.
const TINGGI_EKSPRESI_MAKS: u32 = 1000;

/// Panjang maksimum rantai akses postfix (`a.b[0].c(...)`). Pemeriksa
/// menelusuri ulang dasar rantai di setiap tingkat untuk mencari tempatnya.
const RANTAI_POSTFIX_MAKS: u32 = 256;

pub struct HasilUrai {
    pub prog: Prog,
    pub diag: Vec<Diagnostik>,
    /// ID ekspresi berikutnya. Pemanggil yang menggabungkan beberapa berkas
    /// harus memakai nilai ini agar ID tetap unik lintas modul.
    pub id_berikut: u32,
}

#[allow(dead_code)]
pub fn urai(tok: &[(Tok, Span)], berkas: &str) -> HasilUrai {
    urai_mulai(tok, berkas, 1)
}

pub fn urai_mulai(tok: &[(Tok, Span)], berkas: &str, id_awal: u32) -> HasilUrai {
    urai_dengan(tok, berkas, id_awal, false)
}

/// Varian untuk program sintetis REPL, yang memisahkan entri dengan titik
/// koma pada baris tersendiri.
pub fn urai_mulai_repl(tok: &[(Tok, Span)], berkas: &str, id_awal: u32) -> HasilUrai {
    urai_dengan(tok, berkas, id_awal, true)
}

fn urai_dengan(
    tok: &[(Tok, Span)],
    berkas: &str,
    id_awal: u32,
    abaikan_titik_koma: bool,
) -> HasilUrai {
    let mut p = Pengurai {
        tok,
        pos: 0,
        berkas,
        diag: Vec::new(),
        id: id_awal,
        larang_struk_lit: 0,
        larang_compound: 0,
        nomor_angkat: 0,
        kedalaman: 0,
        rantai_jika: 0,
        abaikan_titik_koma,
        tinggi: HashMap::new(),
    };
    let prog = p.program();
    HasilUrai {
        prog,
        diag: p.diag,
        id_berikut: p.id,
    }
}

fn nama_cetak(nama: &str) -> bool {
    matches!(nama, "cetak" | "cetakln" | "ctk" | "tulis" | "tls")
}

impl Pengurai<'_> {
    fn id_baru(&mut self) -> u32 {
        let i = self.id;
        self.id += 1;
        i
    }

    fn intip(&self) -> &Tok {
        self.cap();
        self.tok
            .get(self.pos)
            .map(|t| &t.0)
            .unwrap_or(&Tok::Selesai)
    }

    fn cap(&self) {
        if self.pos > self.tok.len() * 64 + 10000 {
            panic!(
                "pengurai berputar tanpa kemajuan pada posisi {} ({:?})",
                self.pos,
                self.intip()
            );
        }
    }

    fn intip_span(&self) -> Span {
        self.tok.get(self.pos).map(|t| t.1).unwrap_or_default()
    }

    #[allow(dead_code)]
    fn intip_n(&self, n: usize) -> &Tok {
        self.tok
            .get(self.pos + n)
            .map(|t| &t.0)
            .unwrap_or(&Tok::Selesai)
    }

    fn maju(&mut self) -> (Tok, Span) {
        self.cap();
        let t = self
            .tok
            .get(self.pos)
            .cloned()
            .unwrap_or((Tok::Selesai, Span::default()));
        if self.pos < self.tok.len() {
            self.pos += 1;
        }
        t
    }

    /// Pemulihan setelah rantai `selain jika` melewati batas: sisa rantai
    /// dilewati secara iteratif (tanpa rekursi) agar penguraian berlanjut.
    fn lewati_rantai_jika(&mut self) {
        while self.makan(&Tok::Jika) {
            let _ = self.kondisi();
            let _ = self.blok();
            if !self.makan(&Tok::Selain) {
                return;
            }
            if self.intip() != &Tok::Jika {
                let _ = self.blok();
                return;
            }
        }
    }

    fn makan(&mut self, t: &Tok) -> bool {
        if self.intip() == t {
            self.maju();
            true
        } else {
            false
        }
    }

    fn harap(&mut self, t: Tok, konteks: &str) -> Option<Span> {
        if self.intip() == &t {
            Some(self.maju().1)
        } else {
            let sp = self.intip_span();
            self.diag.push(Diagnostik::galat(
                self.berkas,
                sp,
                format!(
                    "mengharapkan {} pada {}, tetapi menemukan {}",
                    t.sebutan(),
                    konteks,
                    self.intip().sebutan()
                ),
                "E0101",
            ));
            None
        }
    }

    fn harap_ident(&mut self, konteks: &str) -> Option<(String, Span)> {
        match self.intip().clone() {
            Tok::Ident(n) => {
                let sp = self.maju().1;
                Some((n, sp))
            }
            lain => {
                let sp = self.intip_span();
                let kata_kunci = crate::sintaks::lex::dari_kata_kunci(&lain);
                let pesan = if kata_kunci {
                    format!(
                        "{} adalah kata kunci, jadi tidak boleh dipakai sebagai {}; pilih nama lain",
                        crate::sintaks::lex::ejaan(&lain, sp.panjang),
                        konteks
                    )
                } else {
                    format!(
                        "mengharapkan nama pada {}, tetapi menemukan {}",
                        konteks,
                        lain.sebutan()
                    )
                };
                self.diag
                    .push(Diagnostik::galat(self.berkas, sp, pesan, "E0102"));
                // Kata kunci yang ditulis sebagai nama tetap dianggap namanya,
                // supaya sisa deklarasinya tidak menjadi galat ikutan.
                let sebaris = self.pos > 0 && self.tok[self.pos - 1].1.baris == sp.baris;
                let pembuka = matches!(lain, Tok::Fungsi | Tok::Struk | Tok::Enumerasi);
                if !kata_kunci || !sebaris || pembuka {
                    return None;
                }
                self.maju();
                Some((lain.sebutan().trim_matches('`').to_string(), sp))
            }
        }
    }

    fn lompat_medan(&mut self) {
        while !matches!(self.intip(), Tok::Koma | Tok::RBrace | Tok::Selesai) {
            self.maju();
        }
    }

    fn lompat_ke_batas(&mut self) {
        let awal = self.pos;
        loop {
            match self.intip() {
                Tok::TitikKoma => {
                    self.maju();
                    break;
                }
                Tok::RBrace | Tok::Selesai => break,
                Tok::Fungsi | Tok::Struk | Tok::Enumerasi => break,
                _ => {
                    self.maju();
                }
            }
        }
        // Kata kunci yang muncul di posisi nama (mis. medan `bentuk`) membuat
        // pemulihan berhenti tanpa maju; paksa satu langkah agar tidak berputar.
        if self.pos == awal && !matches!(self.intip(), Tok::Selesai | Tok::RBrace) {
            self.maju();
        }
    }
}

/// Ganti nama `jenis` dengan tipe yang dirujuknya. Dilakukan setelah seluruh
/// program diurai agar alias boleh dideklarasikan lebih dulu atau sesudahnya.
fn substitusi_alias(prog: &mut Prog) {
    let map: HashMap<String, Ty> = prog
        .alias
        .iter()
        .map(|a| (a.nama.clone(), a.ty.clone()))
        .collect();
    fn res(t: &Ty, map: &HashMap<String, Ty>, d: u32) -> Ty {
        if d > 64 {
            return t.clone();
        }
        match t {
            Ty::Nama(n) => match map.get(n) {
                Some(x) => res(x, map, d + 1),
                None => t.clone(),
            },
            Ty::Array(a, n) => Ty::Array(Box::new(res(a, map, d + 1)), *n),
            Ty::Daftar(a) => Ty::Daftar(Box::new(res(a, map, d + 1))),
            Ty::Irisan(a) => Ty::Irisan(Box::new(res(a, map, d + 1))),
            Ty::Ref { ubah, dalam } => Ty::Ref {
                ubah: *ubah,
                dalam: Box::new(res(dalam, map, d + 1)),
            },
            lain => lain.clone(),
        }
    }
    fn eks(e: &mut Expr, map: &HashMap<String, Ty>) {
        match &mut e.kind {
            ExprKind::Biner(_, a, b) => {
                eks(a, map);
                eks(b, map);
            }
            ExprKind::Uner(_, a) | ExprKind::Ulang { nilai: a, .. } => eks(a, map),
            ExprKind::Panggil { args, .. } | ExprKind::ArrayLit(args) => {
                for a in args {
                    eks(a, map);
                }
            }
            ExprKind::Indeks { dasar, indeks } => {
                eks(dasar, map);
                eks(indeks, map);
            }
            ExprKind::Potong {
                dasar,
                dari,
                sampai,
                ..
            } => {
                eks(dasar, map);
                for x in dari.iter_mut().chain(sampai) {
                    eks(x, map);
                }
            }
            ExprKind::Medan { dasar, .. } | ExprKind::Alamat { dasar, .. } => eks(dasar, map),
            ExprKind::Sebagai { nilai, ty } => {
                eks(nilai, map);
                *ty = res(ty, map, 0);
            }
            ExprKind::StrukLit { medan, .. } => {
                for (_, v) in medan {
                    eks(v, map);
                }
            }
            ExprKind::Varian { muatan, .. } => {
                for m in muatan {
                    eks(m, map);
                }
            }
            ExprKind::Jika(p) => {
                eks(&mut p.kond, map);
                blok(&mut p.maka, map);
                blok(&mut p.lain, map);
            }
            ExprKind::Cocok(p) => {
                eks(&mut p.nilai, map);
                for k in &mut p.kasus {
                    blok(&mut k.badan, map);
                }
                if let Some(b) = &mut p.lainnya {
                    blok(b, map);
                }
            }
            ExprKind::Var(_)
            | ExprKind::Bil(_)
            | ExprKind::Huruf(_)
            | ExprKind::Pecah(_)
            | ExprKind::Teks(_)
            | ExprKind::Log(_) => {}
        }
    }
    // Tanpa `_`: pernyataan baru yang lupa ditelusuri menjadi galat kompilasi.
    fn blok(b: &mut Block, map: &HashMap<String, Ty>) {
        for s in &mut b.stmts {
            match s {
                Stmt::Ikat { ty, nilai, .. } => {
                    if let Some(t) = ty {
                        *t = res(t, map, 0);
                    }
                    eks(nilai, map);
                }
                Stmt::Tugas { target, nilai, .. } => {
                    eks(target, map);
                    eks(nilai, map);
                }
                Stmt::Jika {
                    kond, maka, lain, ..
                } => {
                    eks(kond, map);
                    blok(maka, map);
                    if let Some(l) = lain {
                        blok(l, map);
                    }
                }
                Stmt::Selama {
                    kond,
                    invarian,
                    badan,
                    ..
                } => {
                    eks(kond, map);
                    for i in invarian {
                        eks(i, map);
                    }
                    blok(badan, map);
                }
                Stmt::UntukRentang {
                    dari,
                    sampai,
                    badan,
                    ..
                } => {
                    eks(dari, map);
                    eks(sampai, map);
                    blok(badan, map);
                }
                Stmt::UntukIsi { wadah, badan, .. } => {
                    eks(wadah, map);
                    blok(badan, map);
                }
                Stmt::Kembali(Some(v), _) => eks(v, map),
                Stmt::Tegas { kond, pesan, .. } => {
                    eks(kond, map);
                    if let Some(p) = pesan {
                        eks(p, map);
                    }
                }
                Stmt::Ekspresi(e) => eks(e, map),
                Stmt::Cocok {
                    nilai,
                    kasus,
                    lainnya,
                    ..
                } => {
                    eks(nilai, map);
                    for k in kasus {
                        blok(&mut k.badan, map);
                    }
                    if let Some(b) = lainnya {
                        blok(b, map);
                    }
                }
                Stmt::Blok(b) | Stmt::Takaman(b) => blok(b, map),
                Stmt::Kembali(None, _) | Stmt::Henti(_) | Stmt::Lanjut(_) => {}
            }
        }
        if let Some(n) = &mut b.nilai {
            eks(n, map);
        }
    }
    for a in &mut prog.alias {
        a.ty = res(&a.ty, &map, 0);
    }
    for f in &mut prog.fungsi {
        for p in &mut f.params {
            p.ty = res(&p.ty, &map, 0);
        }
        f.hasil = res(&f.hasil, &map, 0);
        for k in f.perlu.iter_mut().chain(&mut f.jamin) {
            eks(k, &map);
        }
        blok(&mut f.badan, &map);
    }
    for s in &mut prog.struk {
        for m in &mut s.medan {
            m.ty = res(&m.ty, &map, 0);
        }
    }
    for e in &mut prog.enumerasi {
        for t in e.varian.iter_mut().flat_map(|v| &mut v.muatan) {
            *t = res(t, &map, 0);
        }
    }
}
