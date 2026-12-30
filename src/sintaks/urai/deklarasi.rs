//! Deklarasi tingkat atas (fungsi, struk, enumerasi, alias, impor) dan tipe.

use super::*;

/// Kata kunci yang hanya ada di tingkat teratas.
fn awal_deklarasi(t: &Tok) -> bool {
    matches!(
        t,
        Tok::Impor | Tok::Dari | Tok::Jenis | Tok::Struk | Tok::Enumerasi | Tok::Luar | Tok::Fungsi
    )
}

/// Bukan kata kunci: di luar awal deklarasi dan tanda tangan fungsi, keduanya
/// tetap nama biasa.
const KATA_LEMMA: &str = "lemma";
const KATA_SUSUT: &str = "susut";

impl Pengurai<'_> {
    fn di_awal_deklarasi(&self) -> bool {
        awal_deklarasi(self.intip()) || self.di_awal_lemma()
    }

    /// `lemma nama`.
    fn di_awal_lemma(&self) -> bool {
        matches!(self.intip(), Tok::Ident(n) if n == KATA_LEMMA)
            && matches!(self.intip_n(1), Tok::Ident(_))
    }

    /// `invarian …` sebelum badan loop.
    pub(super) fn invarian(&mut self) -> Vec<Expr> {
        let mut invarian = Vec::new();
        while self.makan(&Tok::Invarian) {
            invarian.push(self.kondisi());
        }
        invarian
    }

    pub(super) fn program(&mut self) -> Prog {
        let mut prog = Prog::default();
        // Banyaknya galat sebelum deklarasi saat ini.
        let mut bersih = 0;
        loop {
            match self.intip() {
                Tok::Selesai => break,
                Tok::Impor => {
                    if let Some(i) = self.impor() {
                        prog.impor.push(i);
                    }
                    self.makan(&Tok::TitikKoma);
                }
                Tok::Dari => {
                    let mulai = self.intip_span();
                    let pesan = "`dari` ditulis setelah nama yang diimpor".to_string();
                    self.tolak_impor(mulai, pesan);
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
                _ if self.di_awal_lemma() => {
                    if let Some(f) = self.fungsi() {
                        prog.fungsi.push(f);
                    }
                }
                _ => {
                    // Sisa deklarasi yang sudah dilaporkan rusak dilewati saja.
                    if self.diag.len() == bersih {
                        let pesan = format!(
                            "hanya `fungsi`, `struk`, `enumerasi`, `lemma`, atau `impor` yang boleh di tingkat teratas, bukan {}",
                            self.intip().sebutan()
                        );
                        let sp = self.intip_span();
                        let galat = Diagnostik::galat(self.berkas, sp, pesan, "E0104");
                        self.diag.push(galat);
                    }
                    while !self.di_awal_deklarasi() && self.intip() != &Tok::Selesai {
                        self.maju();
                    }
                }
            }
            if self.di_awal_deklarasi() {
                bersih = self.diag.len();
            }
        }
        prog
    }

    /// `impor "a"`, `impor "a" sebagai b`, atau `impor x, y sebagai z dari "a"`.
    fn impor(&mut self) -> Option<Impor> {
        let mulai = self.maju().1;
        let mut pilihan = Vec::new();
        while let Tok::Ident(nama) = self.intip().clone() {
            let span = self.maju().1;
            let mut lokal = nama.clone();
            if self.makan(&Tok::Sebagai) {
                lokal = match self.harap_ident("nama baru") {
                    Some((n, _)) => n,
                    None => {
                        self.lewati_baris(mulai);
                        return None;
                    }
                };
            }
            pilihan.push(NamaImpor { nama, lokal, span });
            if !self.makan(&Tok::Koma) {
                break;
            }
        }
        if !pilihan.is_empty() && !self.makan(&Tok::Dari) {
            let pesan = match pilihan.as_slice() {
                [n] if self.intip_span().baris != mulai.baris => {
                    format!(
                        "nama berkas ditulis dalam tanda kutip: `impor \"{}\"`",
                        n.nama
                    )
                }
                _ => format!(
                    "daftar nama yang diimpor harus diikuti `dari`, bukan {}",
                    self.intip().sebutan()
                ),
            };
            return self.tolak_impor(mulai, pesan);
        }
        let Tok::Teks(nama) = self.intip().clone() else {
            let pesan = format!(
                "`impor` memerlukan nama berkas dalam tanda kutip, bukan {}",
                self.intip().sebutan()
            );
            return self.tolak_impor(mulai, pesan);
        };
        let span = self.maju().1;
        let bentuk = if !pilihan.is_empty() {
            BentukImpor::Pilih(pilihan)
        } else if self.makan(&Tok::Sebagai) {
            let Some((n, sp)) = self.harap_ident("nama modul") else {
                self.lewati_baris(mulai);
                return None;
            };
            BentukImpor::Sebagai(n, sp)
        } else {
            BentukImpor::Semua
        };
        Some(Impor { nama, span, bentuk })
    }

    /// `impor` yang tidak dikenali: laporkan sekali, lalu lewati barisnya.
    fn tolak_impor(&mut self, mulai: Span, pesan: String) -> Option<Impor> {
        let span = match self.intip_span() {
            s if s.baris == mulai.baris => s,
            _ => mulai,
        };
        self.diag.push(
            Diagnostik::galat(self.berkas, span, pesan, "E0103").saran(
                "tulis `impor \"geometri\"`, `impor \"geometri\" sebagai g`, atau `impor luas, Titik dari \"geometri\"`",
            ),
        );
        self.lewati_baris(mulai);
        None
    }

    fn lewati_baris(&mut self, mulai: Span) {
        while self.intip() != &Tok::Selesai && self.intip_span().baris == mulai.baris {
            self.maju();
        }
    }

    pub(super) fn alias(&mut self) -> Option<Alias> {
        let mulai = self.maju().1;
        let (nama, _) = self.harap_ident("nama jenis")?;
        if self.intip() == &Tok::Kecil {
            let pesan = format!("`jenis {nama}` tidak dapat menerima parameter tipe");
            let saran = "buat `struk` atau `enumerasi` generik, atau sebut isinya, mis. `jenis K = Kotak<bil>`";
            self.galat_param(self.intip_span(), pesan, saran);
            return None;
        }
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

    pub(super) fn struk(&mut self) -> Option<Struk> {
        let mulai = self.maju().1;
        let (nama, _) = self.harap_ident("`struk`")?;
        let generik = self.parameter_tipe()?;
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
            generik,
            medan,
            span: mulai,
        })
    }

    pub(super) fn enumerasi(&mut self) -> Option<Enumerasi> {
        let mulai = self.maju().1;
        let (nama, _) = self.harap_ident("`enumerasi`")?;
        let generik = self.parameter_tipe()?;
        self.harap(Tok::LBrace, "badan enumerasi")?;
        let mut varian = Vec::new();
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
            let mut muatan = Vec::new();
            if self.makan(&Tok::LPar) {
                while !self.makan(&Tok::RPar) {
                    muatan.push(self.tipe());
                    if !self.makan(&Tok::Koma) {
                        self.harap(Tok::RPar, "akhir muatan varian")?;
                        break;
                    }
                }
            }
            varian.push(Varian {
                nama: v,
                muatan,
                span: vsp,
            });
            if !self.makan(&Tok::Koma) {
                self.harap(Tok::RBrace, "akhir daftar varian")?;
                break;
            }
        }
        self.makan(&Tok::TitikKoma);
        Some(Enumerasi {
            berkas: self.berkas.to_string(),
            nama,
            generik,
            varian,
            span: mulai,
        })
    }

    pub(super) fn fungsi(&mut self) -> Option<Fungsi> {
        let mulai = self.intip_span();
        let lemma = self.di_awal_lemma();
        let luar = !lemma && self.makan(&Tok::Luar);
        if lemma {
            self.maju();
        } else {
            self.harap(Tok::Fungsi, "awal fungsi")?;
        }
        let (nama, _) = self.harap_ident("nama fungsi")?;
        let awal = self.id;
        let generik = self.parameter_tipe()?;
        if lemma && !generik.is_empty() {
            let pesan = format!("lemma `{nama}` tidak dapat menerima parameter tipe");
            let saran = "sebut tipe yang sebenarnya, mis. `n: bil`";
            self.galat_lemma(generik[0].span, pesan, saran);
        }
        if luar && !generik.is_empty() {
            let pesan = "`luar fungsi` tidak dapat menerima parameter tipe".to_string();
            self.galat_param(generik[0].span, pesan, "sebut tipe yang sebenarnya");
        }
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
                if !self.makan(&Tok::Koma) || self.intip() == &Tok::RPar {
                    break;
                }
            }
            self.harap(Tok::RPar, "akhir parameter")?;
        }
        let panah = self.intip_span();
        let mut hasil = if self.makan(&Tok::Panah) {
            self.tipe()
        } else {
            Ty::Kosong
        };
        if lemma && hasil != Ty::Kosong {
            let pesan = format!("lemma `{nama}` tidak mengembalikan nilai");
            let saran = "hapus tipe hasilnya, dan tulis yang dibuktikannya setelah `jamin`";
            self.galat_lemma(panah, pesan, saran);
            hasil = Ty::Kosong;
        }
        let mut perlu = Vec::new();
        let mut jamin = Vec::new();
        let mut susut = Vec::new();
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
                Tok::Ident(n) if n == KATA_SUSUT => {
                    self.maju();
                    susut.push(self.kondisi());
                    while self.makan(&Tok::Koma) {
                        susut.push(self.kondisi());
                    }
                }
                _ => break,
            }
        }
        if lemma && jamin.is_empty() {
            let pesan = format!("lemma `{nama}` tidak menyatakan apa pun");
            let saran = "tulis yang dibuktikannya, mis. `jamin n * n >= 0`";
            self.galat_lemma(mulai, pesan, saran);
        }
        let badan = if luar {
            if let Some(sp) = self.harap(Tok::TitikKoma, "akhir deklarasi `luar fungsi`") {
                Block {
                    span: sp,
                    ..Default::default()
                }
            } else {
                Block {
                    span: mulai,
                    ..Default::default()
                }
            }
        } else {
            self.blok()
        };
        Some(Fungsi {
            modul: 0,
            berkas: self.berkas.to_string(),
            nama,
            generik,
            nomor: (awal, self.id),
            params,
            hasil,
            perlu,
            jamin,
            susut,
            badan,
            span: mulai,
            luar,
            lemma,
        })
    }

    fn galat_lemma(&mut self, span: Span, pesan: String, saran: &str) {
        self.diag
            .push(Diagnostik::galat(self.berkas, span, pesan, "E0129").saran(saran));
    }

    pub(super) fn galat_param(&mut self, span: Span, pesan: String, saran: &str) {
        self.diag
            .push(Diagnostik::galat(self.berkas, span, pesan, "E0128").saran(saran));
    }

    /// `<T, U>` setelah nama deklarasi; kosong bila tidak ada.
    fn parameter_tipe(&mut self) -> Option<Vec<ParamTipe>> {
        let mut daftar: Vec<ParamTipe> = Vec::new();
        if !self.makan(&Tok::Kecil) {
            return Some(daftar);
        }
        loop {
            let (nama, span) = self.harap_ident("parameter tipe")?;
            if tipe_bawaan(&nama).is_some() {
                let pesan = format!("`{nama}` adalah tipe bawaan, bukan nama parameter tipe");
                self.galat_param(span, pesan, "pakai nama lain, mis. `T`");
            } else if daftar.iter().any(|p| p.nama == nama) {
                let pesan = format!("parameter tipe `{nama}` ganda");
                self.galat_param(span, pesan, "beri setiap parameter nama sendiri");
            } else if daftar.len() == PARAM_TIPE_MAKS {
                let pesan = format!("paling banyak {PARAM_TIPE_MAKS} parameter tipe");
                self.galat_param(span, pesan, "gabungkan beberapa tipe dalam satu `struk`");
                return None;
            }
            daftar.push(ParamTipe { nama, span });
            if self.intip() == &Tok::TitikDua {
                let pesan = "syarat parameter tipe tidak perlu ditulis".to_string();
                let saran = "cukup `<T>`: yang dilakukan badannya pada `T` diperiksa untuk setiap tipe yang dipakai";
                self.galat_param(self.intip_span(), pesan, saran);
                return None;
            }
            if !self.makan(&Tok::Koma) || self.intip() == &Tok::Besar {
                break;
            }
        }
        self.harap(Tok::Besar, "akhir parameter tipe")?;
        Some(daftar)
    }

    /// `<A, B>` setelah nama tipe.
    fn isian_tipe(&mut self) -> Vec<Ty> {
        let mut isi = Vec::new();
        while self.intip() != &Tok::Besar {
            // Nomor menandai panjangnya, lihat `Fungsi::nomor`.
            self.id_baru();
            isi.push(self.tipe());
            if !self.makan(&Tok::Koma) {
                break;
            }
        }
        self.harap(Tok::Besar, "akhir isi parameter tipe");
        isi
    }

    /// Tipe tujuan `sebagai`. `<` sesudah nama adalah perbandingan:
    /// `x sebagai Umur < 17`.
    pub(super) fn tipe_konversi(&mut self) -> Ty {
        match self.intip() {
            Tok::Ident(n) if self.intip_n(1) == &Tok::Kecil && !tipe_wadah(n) => {
                let n = n.clone();
                self.maju();
                tipe_bawaan(&n).unwrap_or(Ty::Nama(n))
            }
            _ => self.tipe(),
        }
    }

    pub(super) fn tipe(&mut self) -> Ty {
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

    pub(super) fn tipe_dalam(&mut self) -> Ty {
        let sp = self.intip_span();
        match self.intip().clone() {
            // `&&T` terbaca sebagai satu token `&&`.
            Tok::Amp | Tok::Dan => {
                let ganda = self.maju().0 == Tok::Dan;
                let ubah = self.makan(&Tok::Ubah);
                let kurung = self.intip() == &Tok::LPar;
                let dalam = self.tipe();
                let pinjaman = match &dalam {
                    Ty::Ref { .. } => true,
                    Ty::Fungsi(t) => t.pegang != Pegang::Milik,
                    _ => false,
                };
                if ganda || pinjaman {
                    self.diag.push(
                        Diagnostik::galat(
                            self.berkas,
                            sp,
                            "pinjaman atas pinjaman tidak ada: cukup satu `&`".into(),
                            "E0126",
                        )
                        .saran("`&` pada sebuah pinjaman meminjam ulang isinya."),
                    );
                }
                match dalam {
                    dalam @ Ty::Ref { .. } => dalam,
                    // `&fungsi(…)`; pinjaman ke tempat yang berisi fungsi
                    // ditulis `&(fungsi(…))`.
                    Ty::Fungsi(t) if !kurung && t.pegang == Pegang::Milik => {
                        let pegang = if ubah { Pegang::Ubah } else { Pegang::Baca };
                        Ty::Fungsi(Box::new(TipeFungsi { pegang, ..*t }))
                    }
                    dalam => Ty::Ref {
                        ubah,
                        dalam: Box::new(dalam),
                    },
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
            Tok::LPar => {
                self.maju();
                let t = self.tipe();
                self.harap(Tok::RPar, "akhir tipe");
                t
            }
            Tok::Fungsi => {
                self.maju();
                self.harap(Tok::LPar, "awal parameter tipe fungsi");
                let mut params = Vec::new();
                while !matches!(self.intip(), Tok::RPar | Tok::Selesai) {
                    params.push(self.tipe());
                    if !self.makan(&Tok::Koma) {
                        break;
                    }
                }
                self.harap(Tok::RPar, "akhir parameter tipe fungsi");
                let hasil = match self.makan(&Tok::Panah) {
                    true => self.tipe(),
                    false => Ty::Kosong,
                };
                Ty::Fungsi(Box::new(TipeFungsi {
                    pegang: Pegang::Milik,
                    params,
                    hasil,
                }))
            }
            Tok::Ident(nama) => {
                self.maju();
                let dasar = match nama.as_str() {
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
                    _ => match tipe_bawaan(&nama) {
                        Some(t) => t,
                        None => {
                            let mut nama = nama;
                            if self.makan(&Tok::DuaTitik2) {
                                if let Some((t, _)) = self.harap_ident("nama tipe") {
                                    nama = format!("{nama}::{t}");
                                }
                            }
                            if self.makan(&Tok::Kecil) {
                                let isi = self.isian_tipe();
                                Ty::Terap(nama, isi)
                            } else {
                                Ty::Nama(nama)
                            }
                        }
                    },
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

/// Tipe bawaan yang ditulis dengan isinya: `Daftar<T>`.
fn tipe_wadah(nama: &str) -> bool {
    matches!(
        nama,
        "Daftar" | "Dft" | "daftar" | "dft" | "irisan" | "Irisan" | "deret" | "Deret"
    )
}

/// Tipe dasar menurut namanya, termasuk singkatannya.
pub(crate) fn tipe_bawaan(nama: &str) -> Option<Ty> {
    Some(match nama {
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
        _ => return None,
    })
}
