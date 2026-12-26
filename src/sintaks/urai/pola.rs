//! Pola `kasus`: `A(x, _)`, `A(B(1), "ya")`, `E::A`, dan literal.

use super::interpolasi::berinterpolasi;
use super::*;

impl Pengurai<'_> {
    /// Pola sesudah `kasus`. Bila rusak, satu galat dilaporkan dan sisanya
    /// dilewati sampai isi kasusnya, supaya kasus lain tetap terurai.
    pub(super) fn pola_kasus(&mut self) -> Option<Pola> {
        let pola = if self.intip() == &Tok::Lainnya {
            let span = self.maju().1;
            self.tolak_pola(span, "`lainnya` ditulis tanpa `kasus`".into());
            None
        } else {
            self.pola().filter(|_| self.akhir_pola() && self.awal_isi())
        };
        if pola.is_none() {
            while !matches!(
                self.intip(),
                Tok::Panah | Tok::LBrace | Tok::RBrace | Tok::Kasus | Tok::Lainnya | Tok::Selesai
            ) {
                self.maju();
            }
        }
        pola
    }

    /// Isi kasus dimulai di sini.
    fn awal_isi(&mut self) -> bool {
        let ada = matches!(
            self.intip(),
            Tok::Panah | Tok::LBrace | Tok::TitikDua | Tok::Sama
        );
        if !ada {
            let pesan = format!(
                "isi kasus ditulis sesudah polanya, mis. `-> …` atau `{{ … }}`, tetapi di sini ada {}",
                self.intip().sebutan()
            );
            self.diag.push(Diagnostik::galat(
                self.berkas,
                self.intip_span(),
                pesan,
                "E0101",
            ));
        }
        ada
    }

    /// Bentuk yang lazim di bahasa lain, tetapi belum ada di sini, disebut
    /// namanya. `false` bila ada.
    fn akhir_pola(&mut self) -> bool {
        let pesan = match self.intip() {
            Tok::Titik2 | Tok::Titik2Sama => {
                "rentang tidak dapat menjadi pola; beri nama nilainya, lalu bandingkan dengan `jika`"
            }
            Tok::Atau | Tok::Pipa | Tok::PipaGanda => "satu `kasus` memuat satu pola; tulis `kasus` tersendiri untuk tiap pola",
            Tok::Jika => "`kasus` tidak punya syarat tambahan; taruh `jika` di dalam isinya",
            _ => return true,
        };
        self.tolak_pola(self.intip_span(), pesan.into());
        false
    }

    /// Lewati `{ … }` berikutnya beserta isinya.
    fn lewati_kurawal(&mut self) {
        let mut dalam = 0u32;
        loop {
            match self.intip() {
                Tok::LBrace => dalam += 1,
                Tok::RBrace => dalam -= 1,
                Tok::Selesai => return,
                _ => {}
            }
            self.maju();
            if dalam == 0 {
                return;
            }
        }
    }

    fn tolak_pola(&mut self, span: Span, pesan: String) {
        self.diag
            .push(Diagnostik::galat(self.berkas, span, pesan, "E0127"));
    }

    fn pola(&mut self) -> Option<Pola> {
        if self.kedalaman >= KEDALAMAN_MAKS {
            let pesan = format!("pola terlalu dalam (batas {} tingkat)", KEDALAMAN_MAKS);
            self.diag.push(Diagnostik::galat(
                self.berkas,
                self.intip_span(),
                pesan,
                "E0115",
            ));
            return None;
        }
        self.kedalaman += 1;
        let p = self.pola_dalam();
        self.kedalaman -= 1;
        p
    }

    fn pola_dalam(&mut self) -> Option<Pola> {
        let span = self.intip_span();
        let jenis = match self.intip().clone() {
            Tok::Bil(v) => {
                self.maju();
                self.pola_bulat(v, span)?
            }
            Tok::Minus => {
                self.maju();
                let Tok::Bil(v) = *self.intip() else {
                    let sebutan = self.intip().sebutan();
                    self.tolak_pola(
                        span,
                        format!(
                            "sesudah `-` sebuah pola harus berupa bilangan bulat, bukan {sebutan}"
                        ),
                    );
                    return None;
                };
                let akhir = self.maju().1;
                let jenis = self.pola_bulat(-v, span.gabung(&akhir))?;
                return Some(Pola {
                    jenis,
                    span: span.gabung(&akhir),
                });
            }
            Tok::Char(c) => {
                self.maju();
                JenisPola::Huruf(c)
            }
            Tok::Benar | Tok::Salah => JenisPola::Log(self.maju().0 == Tok::Benar),
            Tok::Teks(s) => {
                self.maju();
                JenisPola::Teks(self.pola_teks(s, span)?)
            }
            Tok::Pecah(_) => {
                self.tolak_pola(
                    span,
                    "bilangan pecahan tidak dapat menjadi pola, karena pembulatannya membuat kesamaan persis menyesatkan; beri nama nilainya, lalu bandingkan dengan `jika`".into(),
                );
                return None;
            }
            Tok::Lainnya => {
                self.maju();
                self.tolak_pola(
                    span,
                    "di dalam pola, nilai yang boleh apa saja ditulis `_`".into(),
                );
                return None;
            }
            _ => return self.pola_bernama(),
        };
        Some(Pola { jenis, span })
    }

    fn pola_bulat(&mut self, v: i128, span: Span) -> Option<JenisPola> {
        match i64::try_from(v) {
            Ok(v) => Some(JenisPola::Bulat(v)),
            Err(_) => {
                self.diag.push(Diagnostik::galat(
                    self.berkas,
                    span,
                    format!("angka bulat `{}` di luar jangkauan bil (i64)", v),
                    "E0004",
                ));
                None
            }
        }
    }

    /// Isi literal teks, dengan `{{` dan `}}` sebagai kurung kurawal biasa.
    fn pola_teks(&mut self, s: String, span: Span) -> Option<String> {
        if !berinterpolasi(&s) {
            return Some(s);
        }
        let mut bagian = self.pecah_interpolasi(&s, span)?;
        match (bagian.pop().map(|e| e.kind), bagian.is_empty()) {
            (None, _) => Some(String::new()),
            (Some(ExprKind::Teks(t)), true) => Some(t),
            _ => {
                self.tolak_pola(
                    span,
                    "pola teks harus tetap, tanpa interpolasi; tulis `{{` untuk kurung kurawal biasa"
                        .into(),
                );
                None
            }
        }
    }

    /// `_`, `x`, `A(p, …)`, `E::A`, atau `E::A(p, …)`; `E` boleh `modul::E`.
    fn pola_bernama(&mut self) -> Option<Pola> {
        let (mut nama, mut span) = self.harap_ident("pola")?;
        let mut enumerasi = None;
        if self.makan(&Tok::DuaTitik2) {
            let (varian, vsp) = self.harap_ident("nama varian")?;
            enumerasi = Some(std::mem::replace(&mut nama, varian));
            span = span.gabung(&vsp);
            if self.makan(&Tok::DuaTitik2) {
                let (varian, vsp) = self.harap_ident("nama varian")?;
                let e = std::mem::replace(&mut nama, varian);
                enumerasi = enumerasi.map(|m| format!("{m}::{e}"));
                span = span.gabung(&vsp);
            }
        }
        let berkurung = self.makan(&Tok::LPar);
        let mut isi = Vec::new();
        if berkurung {
            while !self.makan(&Tok::RPar) {
                let p = self.pola()?;
                let bernama = matches!(p.jenis, JenisPola::Nama(_));
                isi.push(p);
                if !self.akhir_pola() {
                    return None;
                }
                if bernama && self.intip() == &Tok::LBrace {
                    self.tolak_pola(
                        self.intip_span(),
                        "struk tidak dapat diuraikan di dalam pola; beri nama nilainya, lalu pakai medannya".into(),
                    );
                    self.lewati_kurawal();
                    return None;
                }
                if !self.makan(&Tok::Koma) {
                    self.harap(Tok::RPar, "akhir pola muatan")?;
                    break;
                }
            }
        }
        let jenis = match (nama.as_str(), berkurung || enumerasi.is_some()) {
            ("_", false) => JenisPola::Abai,
            (_, false) => JenisPola::Nama(nama),
            _ => JenisPola::Varian {
                enumerasi,
                nama,
                isi,
            },
        };
        Some(Pola { jenis, span })
    }
}
