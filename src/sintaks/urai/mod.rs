//! Pengurai (parser) bahasa NUSA.

use crate::diag::{Diagnostik, Tingkat};
use crate::sintaks::ast::*;
use crate::sintaks::lex::Tok;
use interpolasi::berinterpolasi;
use std::collections::{HashMap, HashSet};

mod deklarasi;
mod ekspresi;
mod interpolasi;
mod pernyataan;
mod pola;

pub(crate) use deklarasi::tipe_bawaan;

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
    /// Nama modul yang diimpor berkas ini: `m::f(x)` adalah panggilan bila
    /// `m` ada di sini, dan varian bermuatan bila tidak.
    modul: &'a HashSet<String>,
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
    let modul = modul_diimpor(tok);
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
        modul: &modul,
        tinggi: HashMap::new(),
    };
    let prog = p.program();
    // Galat berikutnya di baris yang sama hampir selalu akibat yang pertama,
    // kecuali kata kunci sebagai nama: setelahnya penguraian berjalan biasa.
    let nama = |d: &Diagnostik| d.kode == "E0102";
    p.diag
        .dedup_by(|d, lalu| d.span.baris == lalu.span.baris && !(nama(d) && nama(lalu)));
    HasilUrai {
        prog,
        diag: p.diag,
        id_berikut: p.id,
    }
}

/// Nama modul semua `impor` di berkas ini, juga yang ditulis sesudah
/// pemakaiannya.
fn modul_diimpor(tok: &[(Tok, Span)]) -> HashSet<String> {
    let mut hasil = HashSet::new();
    for (i, (t, _)) in tok.iter().enumerate() {
        let sesudah = |n: usize| tok.get(i + n).map(|(t, _)| t);
        let nama = match (t, sesudah(1), sesudah(2), sesudah(3)) {
            (Tok::Impor, Some(Tok::Teks(_)), Some(Tok::Sebagai), Some(Tok::Ident(n))) => Some(&**n),
            (Tok::Impor, Some(Tok::Teks(jalur)), _, _) => nama_modul(jalur),
            _ => None,
        };
        hasil.extend(nama.map(str::to_string));
    }
    hasil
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

    /// Token berikutnya yang pertama di barisnya.
    fn awal_baris(&self) -> bool {
        let baris = |i: usize| self.tok.get(i).map(|t| t.1.baris);
        self.pos == 0 || baris(self.pos - 1) != baris(self.pos)
    }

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
