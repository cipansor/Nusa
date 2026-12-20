//! Pengurai (parser) bahasa NUSA.

use crate::diag::{Diagnostik, Tingkat};
use crate::sintaks::ast::*;
use crate::sintaks::lex::Tok;
use std::collections::HashMap;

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
}

/// Batas rekursi pengurai. Cukup dalam untuk program nyata, cukup dangkal
/// agar berkas jahat tidak menghabiskan tumpukan.
const KEDALAMAN_MAKS: u32 = 64;

/// Batas panjang rantai `jika … selain jika …`. Jauh di atas program nyata;
/// mencegah berkas jahat membuat analisis kuadratik dan rekursi dalam.
const RANTAI_JIKA_MAKS: u32 = 1000;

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
    };
    let prog = p.program();
    HasilUrai {
        prog,
        diag: p.diag,
        id_berikut: p.id,
    }
}

/// Apakah evaluasi `e` bisa berefek samping (memanggil fungsi). Kedalaman
/// ekspresi sudah dibatasi pengurai, jadi rekursi aman.
fn mengandung_panggilan(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Panggil { .. } => true,
        ExprKind::Biner(_, a, b) => mengandung_panggilan(a) || mengandung_panggilan(b),
        ExprKind::Uner(_, x)
        | ExprKind::Alamat { dasar: x, .. }
        | ExprKind::Medan { dasar: x, .. }
        | ExprKind::Sebagai { nilai: x, .. } => mengandung_panggilan(x),
        ExprKind::Indeks { dasar, indeks } => {
            mengandung_panggilan(dasar) || mengandung_panggilan(indeks)
        }
        ExprKind::StrukLit { medan, .. } => medan.iter().any(|(_, x)| mengandung_panggilan(x)),
        ExprKind::Varian { muatan, .. } => muatan.as_deref().is_some_and(mengandung_panggilan),
        ExprKind::ArrayLit(isi) => isi.iter().any(mengandung_panggilan),
        ExprKind::Bil(_)
        | ExprKind::Huruf(_)
        | ExprKind::Pecah(_)
        | ExprKind::Teks(_)
        | ExprKind::Log(_)
        | ExprKind::Var(_) => false,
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
                let pesan = if crate::sintaks::lex::KATA_KUNCI
                    .iter()
                    .any(|(_, t)| *t == lain)
                {
                    format!(
                        "{} adalah kata kunci, jadi tidak boleh dipakai sebagai {}; pilih nama lain",
                        lain.sebutan(),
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
                None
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

    fn program(&mut self) -> Prog {
        let mut prog = Prog::default();
        loop {
            match self.intip() {
                Tok::Selesai => break,
                Tok::Impor => {
                    self.maju();
                    if let Tok::Teks(nama) = self.intip().clone() {
                        let sp = self.maju().1;
                        prog.impor.push(Impor { nama, span: sp });
                    } else {
                        let sp = self.intip_span();
                        self.diag.push(Diagnostik::galat(
                            self.berkas,
                            sp,
                            "`impor` memerlukan teks nama modul, mis. `impor \"matematika\"`"
                                .into(),
                            "E0103",
                        ));
                        self.lompat_ke_batas();
                    }
                    self.makan(&Tok::TitikKoma);
                }
                Tok::Jenis => {
                    if let Some(a) = self.alias() {
                        prog.alias.push(a);
                    }
                }
                Tok::Struk => {
                    if let Some(s) = self.struk() {
                        prog.struk.push(s);
                    }
                }
                Tok::Enumerasi => {
                    if let Some(e) = self.enumerasi() {
                        prog.enumerasi.push(e);
                    }
                }
                Tok::Luar | Tok::Fungsi => {
                    if let Some(f) = self.fungsi() {
                        prog.fungsi.push(f);
                    }
                }
                _ => {
                    let sp = self.intip_span();
                    self.diag.push(Diagnostik::galat(
                        self.berkas,
                        sp,
                        format!(
                            "hanya `fungsi`, `struk`, `enumerasi`, atau `impor` yang boleh di tingkat teratas, bukan {}",
                            self.intip().sebutan()
                        ),
                        "E0104",
                    ));
                    let sebelum = self.pos;
                    self.lompat_ke_batas();
                    if self.pos == sebelum {
                        self.maju();
                    }
                    if self.intip() == &Tok::Selesai {
                        break;
                    }
                }
            }
        }
        substitusi_alias(&mut prog);
        prog
    }

    fn alias(&mut self) -> Option<Alias> {
        let mulai = self.maju().1;
        let (nama, _) = self.harap_ident("nama jenis")?;
        self.harap(Tok::Sama, "deklarasi `jenis`")?;
        let ty = self.tipe();
        self.makan(&Tok::TitikKoma);
        Some(Alias {
            berkas: self.berkas.to_string(),
            nama,
            ty,
            span: mulai,
        })
    }

    fn struk(&mut self) -> Option<Struk> {
        let mulai = self.maju().1;
        let (nama, _) = self.harap_ident("`struk`")?;
        self.harap(Tok::LBrace, "badan struk")?;
        let mut medan = Vec::new();
        loop {
            if self.makan(&Tok::RBrace) {
                break;
            }
            if self.intip() == &Tok::Selesai {
                self.diag.push(Diagnostik::galat(
                    self.berkas,
                    mulai,
                    format!("struk `{}` tidak ditutup dengan `}}`", nama),
                    "E0105",
                ));
                return None;
            }
            let Some((mn, msp)) = self.harap_ident("nama medan") else {
                self.lompat_medan();
                if self.makan(&Tok::Koma) {
                    continue;
                }
                if self.intip() == &Tok::Selesai {
                    return None;
                }
                self.makan(&Tok::RBrace);
                break;
            };
            self.harap(Tok::TitikDua, "medan struk");
            let ty = self.tipe();
            medan.push(Param {
                nama: mn,
                ty,
                span: msp,
            });
            if !self.makan(&Tok::Koma) {
                self.harap(Tok::RBrace, "akhir daftar medan")?;
                break;
            }
        }
        self.makan(&Tok::TitikKoma);
        Some(Struk {
            berkas: self.berkas.to_string(),
            nama,
            medan,
            span: mulai,
        })
    }

    fn enumerasi(&mut self) -> Option<Enumerasi> {
        let mulai = self.maju().1;
        let (nama, _) = self.harap_ident("`enumerasi`")?;
        self.harap(Tok::LBrace, "badan enumerasi")?;
        let mut varian = Vec::new();
        let mut muatan = HashMap::new();
        loop {
            if self.makan(&Tok::RBrace) {
                break;
            }
            if self.intip() == &Tok::Selesai {
                return None;
            }
            let Some((v, vsp)) = self.harap_ident("nama varian") else {
                self.lompat_medan();
                if self.makan(&Tok::Koma) {
                    continue;
                }
                if self.intip() == &Tok::Selesai {
                    return None;
                }
                self.makan(&Tok::RBrace);
                break;
            };
            if self.makan(&Tok::LPar) {
                let t = self.tipe();
                if self.makan(&Tok::Koma) {
                    self.diag.push(Diagnostik::galat(
                        self.berkas,
                        vsp,
                        "varian hanya boleh punya satu muatan; bungkus beberapa nilai dalam `struk`"
                            .into(),
                        "E0391",
                    ));
                    while !self.makan(&Tok::RPar) && self.intip() != &Tok::Selesai {
                        self.maju();
                    }
                } else if self.harap(Tok::RPar, "akhir muatan varian").is_none() {
                    return None;
                }
                muatan.insert(v.clone(), t);
            }
            varian.push(v);
            if !self.makan(&Tok::Koma) {
                self.harap(Tok::RBrace, "akhir daftar varian")?;
                break;
            }
        }
        self.makan(&Tok::TitikKoma);
        Some(Enumerasi {
            berkas: self.berkas.to_string(),
            nama,
            varian,
            muatan,
            span: mulai,
        })
    }

    fn fungsi(&mut self) -> Option<Fungsi> {
        let mulai = self.intip_span();
        let luar = self.makan(&Tok::Luar);
        self.harap(Tok::Fungsi, "awal fungsi")?;
        let (nama, _) = self.harap_ident("nama fungsi")?;
        self.harap(Tok::LPar, "daftar parameter")?;
        let mut params = Vec::new();
        if !self.makan(&Tok::RPar) {
            loop {
                let Some((pn, psp)) = self.harap_ident("nama parameter") else {
                    self.lompat_ke_batas();
                    return None;
                };
                let ty = if self.makan(&Tok::TitikDua) {
                    self.tipe()
                } else {
                    let sp = self.intip_span();
                    self.diag.push(
                        Diagnostik::galat(
                            self.berkas,
                            sp,
                            format!(
                                "parameter `{}` memerlukan anotasi tipe, mis. `{}: bil`",
                                pn, pn
                            ),
                            "E0106",
                        )
                        .saran("NUSA selalu menuntut tipe pada batas fungsi agar aman tipe."),
                    );
                    Ty::Bil
                };
                params.push(Param {
                    nama: pn,
                    ty,
                    span: psp,
                });
                if !self.makan(&Tok::Koma) {
                    break;
                }
            }
            self.harap(Tok::RPar, "akhir parameter")?;
        }
        let hasil = if self.makan(&Tok::Panah) {
            self.tipe()
        } else {
            Ty::Kosong
        };
        let mut perlu = Vec::new();
        let mut jamin = Vec::new();
        loop {
            match self.intip() {
                Tok::Perlu => {
                    self.maju();
                    let e = self.kondisi();
                    perlu.push(e);
                }
                Tok::Jamin => {
                    self.maju();
                    let e = self.kondisi();
                    jamin.push(e);
                }
                _ => break,
            }
        }
        let badan = if luar {
            if let Some(sp) = self.harap(Tok::TitikKoma, "akhir deklarasi `luar fungsi`") {
                Block {
                    stmts: Vec::new(),
                    span: sp,
                }
            } else {
                Block {
                    stmts: Vec::new(),
                    span: mulai,
                }
            }
        } else {
            self.blok()
        };
        Some(Fungsi {
            berkas: self.berkas.to_string(),
            nama,
            params,
            hasil,
            perlu,
            jamin,
            badan,
            span: mulai,
            luar,
        })
    }

    fn blok(&mut self) -> Block {
        let sp = self.intip_span();
        if self.kedalaman >= KEDALAMAN_MAKS {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                sp,
                format!("blok terlalu dalam (batas {} tingkat)", KEDALAMAN_MAKS),
                "E0115",
            ));
            while self.intip() != &Tok::Selesai {
                self.maju();
            }
            return Block {
                stmts: Vec::new(),
                span: sp,
            };
        }
        if self.harap(Tok::LBrace, "awal blok").is_none() {
            return Block {
                stmts: Vec::new(),
                span: sp,
            };
        }
        self.kedalaman += 1;
        let mut stmts = Vec::new();
        loop {
            if self.makan(&Tok::RBrace) {
                break;
            }
            // Hanya program sintetis REPL memakai titik koma pemisah entri,
            // dan hanya di tingkat teratas `utama`. Pernyataan kosong di dalam
            // blok bersarang tetap ditolak seperti berkas `.ns`.
            if self.abaikan_titik_koma && self.kedalaman == 1 && self.makan(&Tok::TitikKoma) {
                continue;
            }
            if self.intip() == &Tok::Selesai {
                self.diag.push(Diagnostik::galat(
                    self.berkas,
                    sp,
                    "blok tidak ditutup dengan `}`".into(),
                    "E0107",
                ));
                break;
            }
            let sebelum = self.pos;
            if let Some(s) = self.stmt() {
                stmts.push(s);
            }
            if self.pos == sebelum {
                self.maju();
            }
        }
        self.kedalaman -= 1;
        Block { stmts, span: sp }
    }

    fn stmt(&mut self) -> Option<Stmt> {
        let sp = self.intip_span();
        match self.intip().clone() {
            Tok::Tetap | Tok::Ubah => {
                let tetap = self.intip() == &Tok::Tetap;
                self.maju();
                let (nama, nsp) = self.harap_ident("nama variabel")?;
                let ty = if self.makan(&Tok::TitikDua) {
                    Some(self.tipe())
                } else {
                    None
                };
                let nilai = if self.makan(&Tok::Sama) {
                    self.ekspresi()
                } else {
                    self.diag.push(Diagnostik::galat(
                        self.berkas,
                        nsp,
                        format!("variabel `{}` harus langsung diberi nilai awal", nama),
                        "E0108",
                    ));
                    self.eks_bil(0, nsp)
                };
                self.makan(&Tok::TitikKoma);
                Some(Stmt::Ikat {
                    tetap,
                    nama,
                    ty,
                    nilai,
                    span: sp,
                })
            }
            Tok::Jika => {
                self.maju();
                let kond = self.kondisi();
                let maka = self.blok();
                let lain = if self.makan(&Tok::Selain) {
                    if self.intip() == &Tok::Jika && self.rantai_jika >= RANTAI_JIKA_MAKS {
                        let sp2 = self.intip_span();
                        self.diag.push(
                            Diagnostik::galat(
                                self.berkas,
                                sp2,
                                format!(
                                    "rantai `selain jika` terlalu panjang (batas {})",
                                    RANTAI_JIKA_MAKS
                                ),
                                "E0115",
                            )
                            .saran(
                                "gunakan `cocok`, tabel larik, atau pecah menjadi beberapa fungsi",
                            ),
                        );
                        self.lewati_rantai_jika();
                        None
                    } else if self.intip() == &Tok::Jika {
                        let sp2 = self.intip_span();
                        self.rantai_jika += 1;
                        let dalam = self.stmt();
                        self.rantai_jika -= 1;
                        Some(Block {
                            stmts: vec![dalam?],
                            span: sp2,
                        })
                    } else {
                        Some(self.blok())
                    }
                } else {
                    None
                };
                Some(Stmt::Jika {
                    kond,
                    maka,
                    lain,
                    span: sp,
                })
            }
            Tok::Selama => {
                self.maju();
                let kond = self.kondisi();
                let mut invarian = Vec::new();
                while self.makan(&Tok::Invarian) {
                    invarian.push(self.kondisi());
                }
                let badan = self.blok();
                Some(Stmt::Selama {
                    kond,
                    invarian,
                    badan,
                    span: sp,
                })
            }
            Tok::Untuk => {
                self.maju();
                let (nama, _) = self.harap_ident("variabel `untuk`")?;
                let gaya_dari = if self.makan(&Tok::Dari) {
                    true
                } else {
                    self.harap(Tok::Dalam, "`untuk`")?;
                    false
                };
                self.larang_struk_lit += 1;
                let awal = self.ekspresi();
                let rentang = if gaya_dari {
                    if self
                        .harap(Tok::Sampai, "batas `untuk ... sampai ...`")
                        .is_some()
                    {
                        Some((self.ekspresi(), true))
                    } else {
                        None
                    }
                } else if self.makan(&Tok::Titik2) || self.makan(&Tok::Titik2Sama) {
                    let inklusif = matches!(&self.tok[self.pos - 1].0, Tok::Titik2Sama);
                    Some((self.ekspresi(), inklusif))
                } else {
                    None
                };
                self.larang_struk_lit -= 1;
                let badan = self.blok();
                match rentang {
                    Some((akhir, inklusif)) => Some(Stmt::UntukRentang {
                        nama,
                        dari: awal,
                        sampai: akhir,
                        inklusif,
                        badan,
                        span: sp,
                    }),
                    None => Some(Stmt::UntukIsi {
                        nama,
                        wadah: awal,
                        badan,
                        span: sp,
                    }),
                }
            }
            Tok::Kembali => {
                self.maju();
                let nilai = if matches!(self.intip(), Tok::TitikKoma | Tok::RBrace) {
                    None
                } else {
                    Some(self.ekspresi())
                };
                self.makan(&Tok::TitikKoma);
                Some(Stmt::Kembali(nilai, sp))
            }
            Tok::Tegas => {
                self.maju();
                let kond = self.ekspresi();
                let pesan = if self.makan(&Tok::Koma) {
                    if let Tok::Teks(t) = self.intip().clone() {
                        self.maju();
                        Some(t)
                    } else {
                        None
                    }
                } else {
                    None
                };
                self.makan(&Tok::TitikKoma);
                Some(Stmt::Tegas {
                    kond,
                    pesan,
                    span: sp,
                })
            }
            Tok::Henti => {
                self.maju();
                self.makan(&Tok::TitikKoma);
                Some(Stmt::Henti(sp))
            }
            Tok::Lanjut => {
                self.maju();
                self.makan(&Tok::TitikKoma);
                Some(Stmt::Lanjut(sp))
            }
            Tok::Ulang => {
                self.maju();
                let badan = self.blok();
                let kond = Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::Log(true),
                };
                Some(Stmt::Selama {
                    kond,
                    invarian: Vec::new(),
                    badan,
                    span: sp,
                })
            }
            Tok::Cocok => {
                self.maju();
                self.larang_struk_lit += 1;
                let nilai = self.ekspresi();
                self.larang_struk_lit -= 1;
                self.harap(Tok::LBrace, "badan `cocok`")?;
                let mut kasus = Vec::new();
                let mut lainnya = None;
                while !self.makan(&Tok::RBrace) && self.intip() != &Tok::Selesai {
                    if self.makan(&Tok::Kasus) {
                        let ksp = self.intip_span();
                        let (nama, _) = match self.harap_ident("nama varian") {
                            Some(x) => x,
                            None => break,
                        };
                        let mut ikat = None;
                        if self.makan(&Tok::LPar) && !self.makan(&Tok::RPar) {
                            let Some((n, _)) = self.harap_ident("nama ikatan muatan") else {
                                break;
                            };
                            if n != "_" {
                                ikat = Some(n);
                            }
                            if self.harap(Tok::RPar, "akhir ikatan muatan").is_none() {
                                break;
                            }
                        }
                        self.makan(&Tok::TitikDua);
                        self.makan(&Tok::Panah);
                        let b = self.blok();
                        kasus.push(Kasus {
                            varian: nama,
                            ikat,
                            badan: b,
                            span: ksp,
                        });
                    } else if self.makan(&Tok::Lainnya) {
                        self.makan(&Tok::TitikDua);
                        self.makan(&Tok::Panah);
                        lainnya = Some(self.blok());
                    } else {
                        let s2 = self.intip_span();
                        self.diag.push(Diagnostik::galat(
                            self.berkas,
                            s2,
                            "di dalam `cocok` hanya boleh `kasus` atau `lainnya`".into(),
                            "E0117",
                        ));
                        self.lompat_ke_batas();
                        break;
                    }
                }
                Some(Stmt::Cocok {
                    nilai,
                    kasus,
                    lainnya,
                    span: sp,
                })
            }
            Tok::LBrace => Some(Stmt::Blok(self.blok())),
            Tok::Takaman => {
                self.maju();
                Some(Stmt::Takaman(self.blok()))
            }
            Tok::Fungsi => {
                let fsp = self.intip_span();
                self.diag.push(Diagnostik::galat(
                    self.berkas,
                    fsp,
                    "fungsi bersarang tidak didukung; pindahkan ke tingkat teratas".into(),
                    "E0109",
                ));
                self.lompat_ke_batas();
                None
            }
            _ => {
                self.larang_compound += 1;
                let e = self.ekspresi();
                self.larang_compound -= 1;
                // `<<=` dilex sebagai `<` `<=` (dua token); bentuk lama
                // `<` `<` `=` tetap diterima.
                let geser_dua = self.geser_tugas();
                let op_tugas = if self.dua_token(&Tok::Kecil, &Tok::Kecil)
                    && self.intip_n(2) == &Tok::Sama
                    || self.dua_token(&Tok::Kecil, &Tok::KecilSama)
                {
                    Some(BinOp::GeserKiri)
                } else if self.dua_token(&Tok::Besar, &Tok::Besar) && self.intip_n(2) == &Tok::Sama
                    || self.dua_token(&Tok::Besar, &Tok::BesarSama)
                {
                    Some(BinOp::GeserKanan)
                } else if self.dua_token(&Tok::Plus, &Tok::Sama) {
                    Some(BinOp::Tambah)
                } else if self.dua_token(&Tok::Minus, &Tok::Sama) {
                    Some(BinOp::Kurang)
                } else if self.dua_token(&Tok::Bintang, &Tok::Sama) {
                    Some(BinOp::Kali)
                } else if self.dua_token(&Tok::GarisMiring, &Tok::Sama) {
                    Some(BinOp::Bagi)
                } else if self.dua_token(&Tok::Persen, &Tok::Sama) {
                    Some(BinOp::Sisa)
                } else {
                    None
                };
                if let Some(op) = op_tugas {
                    self.maju();
                    self.maju();
                    if matches!(op, BinOp::GeserKiri | BinOp::GeserKanan) && !geser_dua {
                        self.maju();
                    }
                    let nilai = self.ekspresi();
                    self.makan(&Tok::TitikKoma);
                    Some(self.tugas_majemuk(op, e, nilai, sp))
                } else if self.makan(&Tok::Sama) {
                    let nilai = self.ekspresi();
                    self.makan(&Tok::TitikKoma);
                    Some(Stmt::Tugas {
                        target: e,
                        nilai,
                        span: sp,
                    })
                } else {
                    self.makan(&Tok::TitikKoma);
                    Some(Stmt::Ekspresi(e))
                }
            }
        }
    }

    /// `t op= v` menjadi `t = t op v`. Target dipakai dua kali, jadi indeks
    /// yang memanggil fungsi diangkat dulu ke variabel tersembunyi agar
    /// dievaluasi tepat sekali (`a[f()] += 1` memanggil `f` sekali):
    /// `{ tetap #indeksN = f(); a[#indeksN] = a[#indeksN] + 1 }`.
    fn tugas_majemuk(&mut self, op: BinOp, target: Expr, nilai: Expr, sp: Span) -> Stmt {
        let span_bin = target.span.gabung(&nilai.span).gabung(&sp);
        let mut awal = Vec::new();
        let target = self.angkat_panggilan(target, &mut awal);
        let bin = Expr {
            id: self.id_baru(),
            span: span_bin,
            kind: ExprKind::Biner(op, Box::new(target.clone()), Box::new(nilai)),
        };
        let tugas = Stmt::Tugas {
            target,
            nilai: bin,
            span: sp,
        };
        if awal.is_empty() {
            return tugas;
        }
        awal.push(tugas);
        Stmt::Blok(Block {
            stmts: awal,
            span: sp,
        })
    }

    fn angkat_panggilan(&mut self, e: Expr, awal: &mut Vec<Stmt>) -> Expr {
        match e.kind {
            ExprKind::Indeks { dasar, indeks } => {
                let dasar = self.angkat_panggilan(*dasar, awal);
                let indeks = if mengandung_panggilan(&indeks) {
                    self.nomor_angkat += 1;
                    // `#` tidak sah dalam pengenal, jadi tidak bisa bentrok.
                    let nama = format!("#indeks{}", self.nomor_angkat);
                    let span = indeks.span;
                    awal.push(Stmt::Ikat {
                        tetap: true,
                        nama: nama.clone(),
                        ty: None,
                        nilai: *indeks,
                        span,
                    });
                    Expr {
                        id: self.id_baru(),
                        span,
                        kind: ExprKind::Var(nama),
                    }
                } else {
                    *indeks
                };
                Expr {
                    id: e.id,
                    span: e.span,
                    kind: ExprKind::Indeks {
                        dasar: Box::new(dasar),
                        indeks: Box::new(indeks),
                    },
                }
            }
            ExprKind::Medan { dasar, nama } => {
                let dasar = self.angkat_panggilan(*dasar, awal);
                Expr {
                    id: e.id,
                    span: e.span,
                    kind: ExprKind::Medan {
                        dasar: Box::new(dasar),
                        nama,
                    },
                }
            }
            kind => Expr { kind, ..e },
        }
    }

    fn eks_bil(&mut self, v: i64, sp: Span) -> Expr {
        Expr {
            id: self.id_baru(),
            span: sp,
            kind: ExprKind::Bil(v),
        }
    }

    fn kondisi(&mut self) -> Expr {
        self.larang_struk_lit += 1;
        let e = self.ekspresi();
        self.larang_struk_lit -= 1;
        e
    }

    // ---------- ekspresi ----------

    fn ekspresi(&mut self) -> Expr {
        let sp = self.intip_span();
        if self.kedalaman >= KEDALAMAN_MAKS {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                sp,
                format!("ekspresi terlalu dalam (batas {} tingkat)", KEDALAMAN_MAKS),
                "E0115",
            ));
            self.lompat_ke_batas();
            return self.eks_bil(0, sp);
        }
        self.kedalaman += 1;
        let e = self.atau();
        self.kedalaman -= 1;
        e
    }

    fn atau(&mut self) -> Expr {
        let mut kiri = self.dan();
        loop {
            if self.intip() == &Tok::Atau {
                let sp = self.maju().1;
                let kanan = self.dan();
                let span = kiri.span.gabung(&kanan.span).gabung(&sp);
                kiri = Expr {
                    id: self.id_baru(),
                    span,
                    kind: ExprKind::Biner(BinOp::Atau, Box::new(kiri), Box::new(kanan)),
                };
            } else {
                return kiri;
            }
        }
    }

    fn dan(&mut self) -> Expr {
        let mut kiri = self.banding();
        loop {
            if self.intip() == &Tok::Dan {
                let sp = self.maju().1;
                let kanan = self.banding();
                let span = kiri.span.gabung(&kanan.span).gabung(&sp);
                kiri = Expr {
                    id: self.id_baru(),
                    span,
                    kind: ExprKind::Biner(BinOp::Dan, Box::new(kiri), Box::new(kanan)),
                };
            } else {
                return kiri;
            }
        }
    }

    fn banding(&mut self) -> Expr {
        let mut kiri = self.geser();
        loop {
            if self.larang_compound > 0 && self.geser_tugas() {
                return kiri;
            }
            let op = match self.intip() {
                Tok::SamaSama => BinOp::Sama,
                Tok::TidakSama => BinOp::TidakSama,
                Tok::Kecil => BinOp::Kecil,
                Tok::KecilSama => BinOp::KecilSama,
                Tok::Besar => BinOp::Besar,
                Tok::BesarSama => BinOp::BesarSama,
                _ => return kiri,
            };
            let sp = self.maju().1;
            let kanan = self.geser();
            let span = kiri.span.gabung(&kanan.span).gabung(&sp);
            kiri = Expr {
                id: self.id_baru(),
                span,
                kind: ExprKind::Biner(op, Box::new(kiri), Box::new(kanan)),
            };
        }
    }

    fn dua_token(&self, a: &Tok, b: &Tok) -> bool {
        if self.intip() != a {
            return false;
        }
        match self.tok.get(self.pos + 1) {
            Some((t, sp2)) if t == b => {
                let sp1 = self.intip_span();
                sp1.baris == sp2.baris && sp1.kol + sp1.panjang == sp2.kol
            }
            _ => false,
        }
    }

    /// `<<=`/`>>=` di depan. Lexer membaca `<<=` sebagai `<` lalu `<=`.
    fn geser_tugas(&self) -> bool {
        self.dua_token(&Tok::Kecil, &Tok::KecilSama) || self.dua_token(&Tok::Besar, &Tok::BesarSama)
    }

    fn geser(&mut self) -> Expr {
        let mut kiri = self.tambah();
        loop {
            if self.larang_compound > 0 && (self.intip_n(2) == &Tok::Sama || self.geser_tugas()) {
                return kiri;
            }
            let op = if self.dua_token(&Tok::Kecil, &Tok::Kecil) {
                BinOp::GeserKiri
            } else if self.dua_token(&Tok::Besar, &Tok::Besar) {
                BinOp::GeserKanan
            } else {
                return kiri;
            };
            let sp = self.maju().1;
            self.maju();
            let kanan = self.tambah();
            let span = kiri.span.gabung(&kanan.span).gabung(&sp);
            kiri = Expr {
                id: self.id_baru(),
                span,
                kind: ExprKind::Biner(op, Box::new(kiri), Box::new(kanan)),
            };
        }
    }

    fn tambah(&mut self) -> Expr {
        let mut kiri = self.kali();
        loop {
            let op = match self.intip() {
                Tok::Plus => BinOp::Tambah,
                Tok::Minus => BinOp::Kurang,
                _ => return kiri,
            };
            if self.larang_compound > 0 && self.intip_n(1) == &Tok::Sama {
                return kiri;
            }
            let sp = self.maju().1;
            let kanan = self.kali();
            let span = kiri.span.gabung(&kanan.span).gabung(&sp);
            kiri = Expr {
                id: self.id_baru(),
                span,
                kind: ExprKind::Biner(op, Box::new(kiri), Box::new(kanan)),
            };
        }
    }

    fn kali(&mut self) -> Expr {
        let mut kiri = self.konversi();
        loop {
            let op = match self.intip() {
                Tok::Bintang => BinOp::Kali,
                Tok::GarisMiring => BinOp::Bagi,
                Tok::Persen => BinOp::Sisa,
                _ => return kiri,
            };
            if self.larang_compound > 0 && self.intip_n(1) == &Tok::Sama {
                return kiri;
            }
            let sp = self.maju().1;
            let kanan = self.konversi();
            let span = kiri.span.gabung(&kanan.span).gabung(&sp);
            kiri = Expr {
                id: self.id_baru(),
                span,
                kind: ExprKind::Biner(op, Box::new(kiri), Box::new(kanan)),
            };
        }
    }

    /// `x sebagai T`: lebih lemah dari operator uner, lebih kuat dari `*`,
    /// seperti `as` di Rust (`-1 sebagai pecah` = `(-1) sebagai pecah`).
    fn konversi(&mut self) -> Expr {
        let mut e = self.uner();
        while self.makan(&Tok::Sebagai) {
            let ty = self.tipe();
            e = Expr {
                id: self.id_baru(),
                span: e.span,
                kind: ExprKind::Sebagai {
                    nilai: Box::new(e),
                    ty,
                },
            };
        }
        e
    }

    fn uner(&mut self) -> Expr {
        let sp = self.intip_span();
        if self.kedalaman >= KEDALAMAN_MAKS {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                sp,
                format!("ekspresi terlalu dalam (batas {} tingkat)", KEDALAMAN_MAKS),
                "E0115",
            ));
            self.lompat_ke_batas();
            return self.eks_bil(0, sp);
        }
        self.kedalaman += 1;
        let e = self.uner_dalam();
        self.kedalaman -= 1;
        e
    }

    fn uner_dalam(&mut self) -> Expr {
        let sp = self.intip_span();
        match self.intip().clone() {
            Tok::Minus => {
                self.maju();
                if let Tok::Bil(v) = *self.intip() {
                    if v == 9_223_372_036_854_775_808 {
                        self.maju();
                        return Expr {
                            id: self.id_baru(),
                            span: sp,
                            kind: ExprKind::Bil(i64::MIN),
                        };
                    }
                }
                let dalam = self.uner();
                let span = sp.gabung(&dalam.span);
                Expr {
                    id: self.id_baru(),
                    span,
                    kind: ExprKind::Uner(UnOp::Neg, Box::new(dalam)),
                }
            }
            Tok::TandaSeru | Tok::Bukan => {
                self.maju();
                let dalam = self.uner();
                let span = sp.gabung(&dalam.span);
                Expr {
                    id: self.id_baru(),
                    span,
                    kind: ExprKind::Uner(UnOp::Bukan, Box::new(dalam)),
                }
            }
            Tok::Amp => {
                self.maju();
                let ubah = self.makan(&Tok::Ubah);
                let dalam = self.uner();
                let span = sp.gabung(&dalam.span);
                Expr {
                    id: self.id_baru(),
                    span,
                    kind: ExprKind::Alamat {
                        ubah,
                        dasar: Box::new(dalam),
                    },
                }
            }
            _ => self.postfix(),
        }
    }

    fn postfix(&mut self) -> Expr {
        let mut e = self.utama();
        loop {
            match self.intip().clone() {
                Tok::LPar => {
                    // panggilan hanya sah untuk nama fungsi
                    let sp = self.maju().1;
                    let mut args = self.argumen();
                    let (nama, span) = match &e.kind {
                        ExprKind::Var(n) => (n.clone(), e.span.gabung(&sp)),
                        _ => {
                            self.diag.push(Diagnostik::galat(
                                self.berkas,
                                e.span,
                                "hanya nama fungsi yang dapat dipanggil".into(),
                                "E0110",
                            ));
                            (String::new(), e.span.gabung(&sp))
                        }
                    };
                    if nama_cetak(&nama) {
                        args = self.perluas_interpolasi(args);
                    }
                    e = Expr {
                        id: self.id_baru(),
                        span,
                        kind: ExprKind::Panggil { nama, args },
                    };
                }
                Tok::LBracket => {
                    let sp = self.maju().1;
                    let idx = self.ekspresi_terkurung();
                    let akhir = self.harap(Tok::RBracket, "indeks").unwrap_or(sp);
                    let span = e.span.gabung(&akhir);
                    e = Expr {
                        id: self.id_baru(),
                        span,
                        kind: ExprKind::Indeks {
                            dasar: Box::new(e),
                            indeks: Box::new(idx),
                        },
                    };
                }
                Tok::Titik => {
                    self.maju();
                    let (nama, nsp) = match self.harap_ident("nama medan") {
                        Some(v) => v,
                        None => return e,
                    };
                    if let ExprKind::Var(enumerasi) = &e.kind {
                        if nama
                            .chars()
                            .next()
                            .map(|c| c.is_uppercase())
                            .unwrap_or(false)
                        {
                            let span = e.span.gabung(&nsp);
                            let muatan = self.muatan_varian();
                            e = Expr {
                                id: self.id_baru(),
                                span,
                                kind: ExprKind::Varian {
                                    enumerasi: enumerasi.clone(),
                                    varian: nama,
                                    muatan,
                                },
                            };
                            continue;
                        }
                    }
                    if self.intip() == &Tok::LPar {
                        self.maju();
                        let args = self.argumen();
                        let span = e.span.gabung(&nsp);
                        let dasar = e;
                        let panggil = Expr {
                            id: self.id_baru(),
                            span,
                            kind: ExprKind::Panggil {
                                nama: format!("__metode__{}", nama),
                                args: vec![dasar.clone()].into_iter().chain(args).collect(),
                            },
                        };
                        e = panggil;
                    } else {
                        let span = e.span.gabung(&nsp);
                        e = Expr {
                            id: self.id_baru(),
                            span,
                            kind: ExprKind::Medan {
                                dasar: Box::new(e),
                                nama,
                            },
                        };
                    }
                }
                _ => return e,
            }
        }
    }

    /// Ekspresi di dalam pembatas (`( )`, `[ ]`, argumen): literal struk
    /// boleh lagi walau sedang di kondisi `jika`/`selama`, seperti Rust.
    fn ekspresi_terkurung(&mut self) -> Expr {
        let larang = std::mem::take(&mut self.larang_struk_lit);
        let e = self.ekspresi();
        self.larang_struk_lit = larang;
        e
    }

    fn argumen(&mut self) -> Vec<Expr> {
        let mut args = Vec::new();
        if self.makan(&Tok::RPar) {
            return args;
        }
        loop {
            args.push(self.ekspresi_terkurung());
            if !self.makan(&Tok::Koma) {
                break;
            }
            if self.intip() == &Tok::RPar {
                break;
            }
        }
        self.harap(Tok::RPar, "akhir argumen");
        args
    }

    fn muatan_varian(&mut self) -> Option<Box<Expr>> {
        if self.intip() != &Tok::LPar {
            return None;
        }
        self.maju();
        let e = self.ekspresi_terkurung();
        self.harap(Tok::RPar, "akhir muatan varian");
        Some(Box::new(e))
    }

    /// Ganti argumen teks berisi `{...}` pada `cetak`/`tulis` menjadi beberapa
    /// argumen biasa. Murni gula sintaks: semantik, penjaga, dan keluaran
    /// kedua mesin tidak berubah.
    fn perluas_interpolasi(&mut self, args: Vec<Expr>) -> Vec<Expr> {
        let mut hasil = Vec::with_capacity(args.len());
        for a in args {
            let ganti = match &a.kind {
                ExprKind::Teks(s) if s.contains('{') || s.contains('}') => {
                    self.pecah_interpolasi(s, a.span)
                }
                _ => None,
            };
            match ganti {
                Some(v) => hasil.extend(v),
                None => hasil.push(a),
            }
        }
        hasil
    }

    fn pecah_interpolasi(&mut self, s: &str, span: Span) -> Option<Vec<Expr>> {
        let chars: Vec<char> = s.chars().collect();
        let mut hasil = Vec::new();
        let mut lit = String::new();
        let mut i = 0;
        while i < chars.len() {
            match chars[i] {
                '{' if i + 1 < chars.len() && chars[i + 1] == '{' => {
                    lit.push('{');
                    i += 2;
                }
                '}' if i + 1 < chars.len() && chars[i + 1] == '}' => {
                    lit.push('}');
                    i += 2;
                }
                '{' => {
                    if !lit.is_empty() {
                        hasil.push(self.teks_expr(std::mem::take(&mut lit), span));
                    }
                    let mut j = i + 1;
                    let mut depth = 1u32;
                    let mut dalam_teks = false;
                    let mut dalam_huruf = false;
                    while j < chars.len() {
                        let c = chars[j];
                        if dalam_teks {
                            if c == '\\' {
                                j += 2;
                                continue;
                            }
                            if c == '"' {
                                dalam_teks = false;
                            }
                            j += 1;
                            continue;
                        }
                        if dalam_huruf {
                            if c == '\\' {
                                j += 2;
                                continue;
                            }
                            if c == '\'' {
                                dalam_huruf = false;
                            }
                            j += 1;
                            continue;
                        }
                        match c {
                            '"' => dalam_teks = true,
                            '\'' => dalam_huruf = true,
                            '{' => depth += 1,
                            '}' => {
                                depth -= 1;
                                if depth == 0 {
                                    break;
                                }
                            }
                            _ => {}
                        }
                        j += 1;
                    }
                    if j >= chars.len() {
                        self.diag.push(Diagnostik::galat(
                            self.berkas,
                            span,
                            "interpolasi `{` tidak ditutup dengan `}`; tulis `{{` untuk kurung kurawal biasa".into(),
                            "E0118",
                        ));
                        return None;
                    }
                    let mentah: String = chars[i + 1..j].iter().collect();
                    let kiri = mentah.chars().count() - mentah.trim_start().chars().count();
                    let isi = mentah.trim();
                    let isp = Span::baru(
                        span.baris,
                        span.kol + i as u32 + 2 + kiri as u32,
                        isi.chars().count() as u32,
                    );
                    let e = self.ekspresi_interpolasi(isi, isp)?;
                    hasil.push(e);
                    i = j + 1;
                }
                '}' => {
                    self.diag.push(Diagnostik::galat(
                        self.berkas,
                        span,
                        "`}` tanpa pasangan di teks cetak; tulis `}}` untuk kurung kurawal biasa"
                            .into(),
                        "E0120",
                    ));
                    return None;
                }
                c => {
                    lit.push(c);
                    i += 1;
                }
            }
        }
        if !lit.is_empty() {
            hasil.push(self.teks_expr(lit, span));
        }
        Some(hasil)
    }

    fn ekspresi_interpolasi(&mut self, isi: &str, span: Span) -> Option<Expr> {
        if isi.is_empty() {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                span,
                "interpolasi kosong; tulis `{nama}`".into(),
                "E0119",
            ));
            return None;
        }
        if isi.contains('\n') || isi.contains('\r') {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                span,
                "interpolasi tidak boleh memuat baris baru".into(),
                "E0119",
            ));
            return None;
        }
        if isi
            .chars()
            .last()
            .map(|c| ".+-*/%,([=<>!&|".contains(c))
            .unwrap_or(false)
        {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                span,
                "interpolasi belum lengkap; tulis ekspresi Nusa yang utuh di dalam `{...}`".into(),
                "E0119",
            ));
            return None;
        }

        let mut h = crate::sintaks::lex::lentik(isi, self.berkas);
        for (_, sp) in &mut h.token {
            sp.baris = span.baris;
            sp.kol = span.kol + sp.kol.saturating_sub(1);
        }
        for d in &mut h.diag {
            d.span.baris = span.baris;
            d.span.kol = span.kol + d.span.kol.saturating_sub(1);
        }
        if h.diag.iter().any(|d| d.tingkat == Tingkat::Galat) {
            self.diag.extend(h.diag);
            return None;
        }

        let mut sub = Pengurai {
            tok: &h.token,
            pos: 0,
            berkas: self.berkas,
            diag: Vec::new(),
            id: self.id,
            larang_struk_lit: self.larang_struk_lit,
            larang_compound: self.larang_compound,
            nomor_angkat: self.nomor_angkat,
            kedalaman: self.kedalaman,
            rantai_jika: self.rantai_jika,
            abaikan_titik_koma: false,
        };
        let e = sub.ekspresi();
        self.id = sub.id;

        let mut diags = h.diag;
        diags.append(&mut sub.diag);
        let galat = diags.iter().any(|d| d.tingkat == Tingkat::Galat);
        self.diag.extend(diags);
        if galat {
            return None;
        }
        if let Some((_, sp)) = sub
            .tok
            .iter()
            .skip(sub.pos)
            .find(|(t, _)| !matches!(t, Tok::Selesai))
        {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                *sp,
                "interpolasi harus satu ekspresi".into(),
                "E0119",
            ));
            return None;
        }
        Some(e)
    }

    fn teks_expr(&mut self, s: String, span: Span) -> Expr {
        Expr {
            id: self.id_baru(),
            span,
            kind: ExprKind::Teks(s),
        }
    }

    fn utama(&mut self) -> Expr {
        let sp = self.intip_span();
        match self.intip().clone() {
            Tok::Bil(v) => {
                self.maju();
                if v > i64::MAX as i128 {
                    self.diag.push(Diagnostik::galat(
                        self.berkas,
                        sp,
                        format!("angka bulat `{}` di luar jangkauan bil (i64)", v),
                        "E0004",
                    ));
                    return self.eks_bil(0, sp);
                }
                Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::Bil(v as i64),
                }
            }
            Tok::Char(c) => {
                self.maju();
                Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::Huruf(c),
                }
            }
            Tok::Pecah(v) => {
                self.maju();
                Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::Pecah(v),
                }
            }
            Tok::Teks(s) => {
                self.maju();
                Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::Teks(s),
                }
            }
            Tok::Benar => {
                self.maju();
                Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::Log(true),
                }
            }
            Tok::Salah => {
                self.maju();
                Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::Log(false),
                }
            }
            Tok::LPar => {
                self.maju();
                let e = self.ekspresi_terkurung();
                self.harap(Tok::RPar, "kurung tutup");
                e
            }
            Tok::LBracket => {
                self.maju();
                let mut isi = Vec::new();
                if !self.makan(&Tok::RBracket) {
                    loop {
                        isi.push(self.ekspresi_terkurung());
                        if !self.makan(&Tok::Koma) {
                            break;
                        }
                        if self.intip() == &Tok::RBracket {
                            break;
                        }
                    }
                    let akhir = self.harap(Tok::RBracket, "akhir larik").unwrap_or(sp);
                    return Expr {
                        id: self.id_baru(),
                        span: sp.gabung(&akhir),
                        kind: ExprKind::ArrayLit(isi),
                    };
                }
                Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::ArrayLit(isi),
                }
            }
            Tok::Ident(nama) => {
                self.maju();
                if self.intip() == &Tok::DuaTitik2 {
                    self.maju();
                    let (varian, vsp) = match self.harap_ident("nama varian") {
                        Some(v) => v,
                        None => return self.eks_bil(0, sp),
                    };
                    let muatan = self.muatan_varian();
                    return Expr {
                        id: self.id_baru(),
                        span: sp.gabung(&vsp),
                        kind: ExprKind::Varian {
                            enumerasi: nama,
                            varian,
                            muatan,
                        },
                    };
                }
                if self.intip() == &Tok::LBrace && self.larang_struk_lit == 0 {
                    let awal = self.intip_span();
                    self.maju();
                    let mut medan = Vec::new();
                    if !self.makan(&Tok::RBrace) {
                        loop {
                            let Some((mn, _)) = self.harap_ident("nama medan") else {
                                self.lompat_ke_batas();
                                break;
                            };
                            let nilai = if self.makan(&Tok::TitikDua) || self.makan(&Tok::Sama) {
                                self.ekspresi()
                            } else {
                                let sp2 = self.intip_span();
                                self.diag.push(Diagnostik::galat(
                                    self.berkas,
                                    sp2,
                                    format!("medan `{}` memerlukan `: nilai`", mn),
                                    "E0111",
                                ));
                                self.eks_bil(0, sp2)
                            };
                            medan.push((mn, nilai));
                            if !self.makan(&Tok::Koma) {
                                break;
                            }
                            if self.intip() == &Tok::RBrace {
                                break;
                            }
                        }
                        self.harap(Tok::RBrace, "akhir literal struk");
                    }
                    return Expr {
                        id: self.id_baru(),
                        span: sp.gabung(&awal),
                        kind: ExprKind::StrukLit { nama, medan },
                    };
                }
                Expr {
                    id: self.id_baru(),
                    span: sp,
                    kind: ExprKind::Var(nama),
                }
            }
            lain => {
                self.diag.push(Diagnostik::galat(
                    self.berkas,
                    sp,
                    format!("mengharapkan ekspresi, tetapi menemukan {}", lain.sebutan()),
                    "E0112",
                ));
                self.maju();
                self.eks_bil(0, sp)
            }
        }
    }

    // ---------- tipe ----------

    fn tipe(&mut self) -> Ty {
        let sp = self.intip_span();
        if self.kedalaman >= KEDALAMAN_MAKS {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                sp,
                format!("tipe terlalu dalam (batas {} tingkat)", KEDALAMAN_MAKS),
                "E0115",
            ));
            self.maju();
            return Ty::Bil;
        }
        self.kedalaman += 1;
        let t = self.tipe_dalam();
        self.kedalaman -= 1;
        t
    }

    fn tipe_dalam(&mut self) -> Ty {
        let sp = self.intip_span();
        match self.intip().clone() {
            Tok::Amp => {
                self.maju();
                let ubah = self.makan(&Tok::Ubah);
                let dalam = self.tipe();
                Ty::Ref {
                    ubah,
                    dalam: Box::new(dalam),
                }
            }
            Tok::LBracket => {
                self.maju();
                let dalam = self.tipe();
                if self.makan(&Tok::TitikKoma) {
                    let n = match self.intip().clone() {
                        Tok::Bil(v) if v >= 0 => {
                            self.maju();
                            v as usize
                        }
                        _ => {
                            let s2 = self.intip_span();
                            self.diag.push(Diagnostik::galat(
                                self.berkas,
                                s2,
                                "panjang larik haruslah angka bulat positif".into(),
                                "E0113",
                            ));
                            self.maju();
                            1
                        }
                    };
                    self.harap(Tok::RBracket, "akhir tipe larik");
                    Ty::Array(Box::new(dalam), n)
                } else {
                    self.harap(Tok::RBracket, "akhir tipe irisan");
                    Ty::Irisan(Box::new(dalam))
                }
            }
            Tok::Ident(nama) => {
                self.maju();
                let dasar = match nama.as_str() {
                    "bil" | "bl" | "bulat" | "bulat64" | "bilangan" => Ty::Bil,
                    "bil32" | "bl32" | "bulat32" => Ty::Bil32,
                    "bil8" | "bl8" | "bulat8" => Ty::Bil8,
                    "nat" | "nt" | "cacah" | "cacah64" | "cacah32" => Ty::Nat,
                    "nat8" | "nt8" | "cacah8" => Ty::Nat8,
                    "pecah" | "pc" | "pecahan" | "des" | "desimal" | "f64" => Ty::Pecah,
                    "log" | "lg" | "logika" | "bool" => Ty::Log,
                    "huruf" | "hr" => Ty::Huruf,
                    "teks" | "tk" | "str" => Ty::Teks,
                    "kosong" | "ks" | "ksg" | "void" => Ty::Kosong,
                    "deret" | "Deret" => {
                        if self.makan(&Tok::Kecil) {
                            let dalam = self.tipe();
                            if self.harap(Tok::Koma, "panjang deret").is_none() {
                                return Ty::Bil;
                            }
                            let n = match self.intip().clone() {
                                Tok::Bil(v) if v >= 0 => {
                                    self.maju();
                                    v as usize
                                }
                                _ => {
                                    let s2 = self.intip_span();
                                    self.diag.push(Diagnostik::galat(
                                        self.berkas,
                                        s2,
                                        "panjang deret haruslah angka bulat positif".into(),
                                        "E0113",
                                    ));
                                    self.maju();
                                    1
                                }
                            };
                            self.harap(Tok::Besar, "akhir argumen tipe deret");
                            Ty::Array(Box::new(dalam), n)
                        } else {
                            Ty::Nama(nama.clone())
                        }
                    }
                    "irisan" | "Irisan" => {
                        if self.makan(&Tok::Kecil) {
                            let dalam = self.tipe();
                            self.harap(Tok::Besar, "akhir argumen tipe irisan");
                            Ty::Irisan(Box::new(dalam))
                        } else {
                            Ty::Nama(nama.clone())
                        }
                    }
                    "Daftar" | "Dft" | "daftar" | "dft" => {
                        if self.makan(&Tok::Kecil) {
                            let dalam = self.tipe();
                            self.harap(Tok::Besar, "akhir argumen tipe Daftar");
                            Ty::Daftar(Box::new(dalam))
                        } else {
                            Ty::Nama(nama.clone())
                        }
                    }
                    _ => Ty::Nama(nama.clone()),
                };
                dasar
            }
            lain => {
                self.diag.push(Diagnostik::galat(
                    self.berkas,
                    sp,
                    format!("mengharapkan tipe, tetapi menemukan {}", lain.sebutan()),
                    "E0114",
                ));
                self.maju();
                Ty::Bil
            }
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
            ExprKind::Uner(_, a) => eks(a, map),
            ExprKind::Panggil { args, .. } | ExprKind::ArrayLit(args) => {
                for a in args {
                    eks(a, map);
                }
            }
            ExprKind::Indeks { dasar, indeks } => {
                eks(dasar, map);
                eks(indeks, map);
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
            ExprKind::Varian {
                muatan: Some(m), ..
            } => eks(m, map),
            ExprKind::Varian { muatan: None, .. } => {}
            _ => {}
        }
    }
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
                Stmt::Tegas { kond, .. } => eks(kond, map),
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
                Stmt::Blok(b) => blok(b, map),
                _ => {}
            }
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
        blok(&mut f.badan, &map);
    }
    for s in &mut prog.struk {
        for m in &mut s.medan {
            m.ty = res(&m.ty, &map, 0);
        }
    }
    for e in &mut prog.enumerasi {
        for t in e.muatan.values_mut() {
            *t = res(t, &map, 0);
        }
    }
}
