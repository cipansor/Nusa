//! REPL interaktif Nusa: coba-coba pernyataan dan ekspresi tanpa membuat
//! berkas, tanpa `fungsi utama`, dan tanpa langkah kompilasi.
//!
//! Sesi menyimpan dua jenis masukan: deklarasi tingkat atas (`fungsi`,
//! `struk`, `enumerasi`, `jenis`, `impor`) dan riwayat pernyataan. Setiap masukan baru
//! dibangun ulang bersama riwayat menjadi satu program kecil dan diperiksa
//! tipe serta kepemilikannya, tetapi hanya masukan barunya yang dijalankan:
//! nilai variabel disimpan di antara dua masukan. Riwayat diputar ulang
//! (senyap) hanya untuk memulihkan nilai itu setelah masukan yang gagal.

use crate::diag::{self, Diagnostik};
use crate::kompilasi::{muat_repl, Gagal, PetaSumber, Program, Simpanan};
use crate::sintaks::ast::{ada_pernyataan, Prog, Stmt};
use crate::sintaks::lex::{self, Tok};
use crate::sintaks::urai as parse;
use crate::tafsir as interp;
use std::ffi::OsString;
use std::io::{BufRead, IsTerminal, Write};

const NAMA_BERKAS: &str = "<repl>";

/// Satu masukan berisi pernyataan.
struct Masukan {
    teks: String,
    /// Seluruhnya satu `jika`/`cocok` yang nilainya ditampilkan.
    nilai: bool,
}

struct Segmen {
    mulai: u32,
    n: u32,
    teks: String,
}

struct Sesi<'k> {
    keadaan: &'k mut interp::KeadaanSesi,
    deklarasi: Vec<String>,
    riwayat: Vec<Masukan>,
    stmts_riwayat: usize,
    /// Modul yang sudah dibaca, sampai `:bersih`.
    simpanan: Simpanan,
    /// Jumlah entri yang ditolak atau gagal saat dijalankan.
    gagal: usize,
}

enum Alur {
    Lanjut,
    Keluar,
}

/// Titik masuk `nusa repl`. Selalu keluar dengan kode 0: kesalahan di dalam
/// sesi dilaporkan, lalu sesi berlanjut.
pub fn jalankan() -> i32 {
    interp::dengan_sesi(&[], &|k| Sesi::baru(k).jalankan())
}

/// Jalankan teks seperti masukan REPL non-interaktif (`nusa -e`).
/// Kode keluar 1 bila ada entri yang gagal, selain itu 0.
pub fn jalankan_teks(teks: &str, argumen: &[OsString]) -> i32 {
    interp::dengan_sesi(argumen, &|k| Sesi::baru(k).jalankan_teks(teks))
}

impl<'k> Sesi<'k> {
    fn baru(keadaan: &'k mut interp::KeadaanSesi) -> Self {
        Sesi {
            keadaan,
            deklarasi: Vec::new(),
            riwayat: Vec::new(),
            stmts_riwayat: 0,
            simpanan: Simpanan::default(),
            gagal: 0,
        }
    }

    fn jalankan(&mut self) -> i32 {
        let interaktif = std::io::stdin().is_terminal() && std::io::stdout().is_terminal();
        if interaktif {
            self.sambutan();
        }
        let stdin = std::io::stdin();
        let baris = std::iter::from_fn(|| {
            let mut b = String::new();
            match stdin.lock().read_line(&mut b) {
                Ok(0) => None,
                Ok(_) => Some(Ok(b)),
                Err(e) => Some(Err(e)),
            }
        });
        self.putar(baris, interaktif);
        if interaktif {
            outln!("\nsampai jumpa!");
        }
        0
    }

    fn jalankan_teks(&mut self, teks: &str) -> i32 {
        let baris = teks.lines().map(|b| Ok(format!("{}\n", b)));
        self.putar(baris, false);
        if self.gagal > 0 {
            1
        } else {
            0
        }
    }

    fn prompt(interaktif: bool, tertunda: bool) {
        if interaktif {
            out!("{}", if tertunda { "  ...> " } else { "nusa> " });
            let _ = std::io::stdout().flush();
        }
    }

    fn putar(
        &mut self,
        mut sumber: impl Iterator<Item = std::io::Result<String>>,
        interaktif: bool,
    ) {
        let mut masukan = String::new();
        loop {
            Self::prompt(interaktif, !masukan.is_empty());
            let baris = match sumber.next() {
                None => {
                    // Masukan pipa yang berakhir tanpa penutup tetap diperiksa
                    // agar galatnya terlihat, bukan hilang diam-diam.
                    if !masukan.is_empty() {
                        let entri = std::mem::take(&mut masukan);
                        self.proses(&entri);
                    }
                    break;
                }
                Some(Ok(b)) => b,
                Some(Err(e)) => {
                    errln!("nusa: gagal membaca masukan: {}", e);
                    self.gagal += 1;
                    break;
                }
            };
            let potong = baris.trim_end_matches(['\r', '\n']);
            let t = potong.trim();
            let status_awal = if masukan.is_empty() {
                StatusKurung::Selesai
            } else {
                status_kurung(&masukan)
            };
            let dalam_komentar = matches!(status_awal, StatusKurung::LanjutKomentar);
            if let Some(cmd) = t.strip_prefix(':') {
                if masukan.is_empty() {
                    match self.perintah(cmd) {
                        Alur::Lanjut => {}
                        Alur::Keluar => break,
                    }
                    continue;
                }
                if dalam_komentar {
                    // Di dalam komentar blok, baris seperti `:bersih` atau
                    // `:keluar` adalah teks sumber, bukan perintah. Hanya
                    // pembatalan paksa yang sengaja menembus komentar.
                    if matches!(cmd.trim(), "paksa-batal" | "batal-paksa") {
                        masukan.clear();
                        outln!("entri dibatalkan.");
                        continue;
                    }
                } else {
                    match cmd.trim() {
                        "batal" | "batalkan" => {
                            masukan.clear();
                            outln!("entri dibatalkan.");
                        }
                        "bantuan" | "b" | "h" | "?" => self.bantuan(),
                        "bersih" | "reset" | "hapus" => {
                            masukan.clear();
                            let _ = self.perintah("bersih");
                        }
                        "keluar" | "k" | "q" | "quit" | "exit" => break,
                        _ => errln!(
                            "sedang menunggu penutup blok; ketik :batal untuk membatalkan entri."
                        ),
                    }
                    continue;
                }
            }
            if masukan.is_empty() {
                if t.is_empty() {
                    continue;
                }
                if t.starts_with('#') || t.starts_with("//") {
                    continue;
                }
            }
            masukan.push_str(potong);
            masukan.push('\n');
            match status_kurung(&masukan) {
                StatusKurung::Lanjut | StatusKurung::LanjutKomentar => continue,
                StatusKurung::Selesai | StatusKurung::TakSah => {
                    let entri = std::mem::take(&mut masukan);
                    self.proses(&entri);
                }
            }
        }
    }

    fn sambutan(&self) {
        outln!("Selamat datang di Nusa — mode coba-coba (REPL).");
        outln!("Tulis pernyataan atau ekspresi, lalu tekan Enter. Contoh:");
        outln!("    ubah nama = \"Nusantara\"");
        outln!("    cetak(\"Halo, \", nama)");
        outln!("    2 + 3");
        outln!("Ketik :bantuan untuk daftar perintah, :keluar untuk keluar.");
    }

    fn bantuan(&self) {
        outln!("Perintah:");
        outln!("  :bantuan      tampilkan bantuan ini");
        outln!("  :bersih       kosongkan sesi (variabel dan fungsi dihapus)");
        outln!("  :batal        batalkan entri yang sedang menunggu penutup blok");
        outln!("  :paksa-batal  batalkan entri walau sedang di dalam komentar blok");
        outln!("  :keluar       keluar dari REPL");
        outln!("Tips:");
        outln!("  - Tanpa titik koma; satu baris = satu pernyataan.");
        outln!("  - Tulis `2 + 3` untuk langsung melihat hasilnya.");
        outln!("  - `ubah x = 10` membuat variabel; `tetap` untuk nilai tetap.");
        outln!("  - Blok `{{ ... }}` boleh beberapa baris; REPL menunggu sampai kurung tutup.");
        outln!("  - Kesalahan tipe/kepemilikan ditolak sebelum dijalankan; sesi tetap aman.");
    }

    fn perintah(&mut self, cmd: &str) -> Alur {
        match cmd.trim() {
            "bantuan" | "b" | "h" | "?" => {
                self.bantuan();
                Alur::Lanjut
            }
            "keluar" | "k" | "q" | "quit" | "exit" => Alur::Keluar,
            "bersih" | "reset" | "hapus" => {
                self.deklarasi.clear();
                self.riwayat.clear();
                self.stmts_riwayat = 0;
                self.simpanan = Simpanan::default();
                self.keadaan.kosongkan();
                outln!("sesi dikosongkan.");
                Alur::Lanjut
            }
            "batal" | "batalkan" | "paksa-batal" | "batal-paksa" => {
                outln!("tidak ada entri tertunda.");
                Alur::Lanjut
            }
            lain => {
                errln!("perintah `:{}` tidak dikenal (coba :bantuan)", lain);
                Alur::Lanjut
            }
        }
    }

    fn proses(&mut self, entri: &str) {
        if !self.proses_entri(entri) {
            self.gagal += 1;
        }
    }

    /// Proses satu entri; `false` bila entri ditolak atau gagal dijalankan.
    fn proses_entri(&mut self, entri: &str) -> bool {
        let entri = entri.trim_end();
        if entri.trim().is_empty() {
            return true;
        }
        match coba_deklarasi(entri) {
            HasilCoba::Galat(diags) => {
                let n = 1 + entri.matches('\n').count() as u32;
                let seg = Segmen {
                    mulai: 1,
                    n,
                    teks: entri.to_string(),
                };
                cetak_diags(&diags, &[seg], entri);
                return false;
            }
            HasilCoba::Deklarasi(p) => {
                if p.fungsi.iter().any(|f| f.nama == "utama") {
                    errln!("catatan: di REPL tidak perlu `fungsi utama`; langsung tulis isinya.");
                    return false;
                }
                self.deklarasi.push(entri.to_string());
                let (teks, segs) = self.rakit(None);
                return match self.periksa(&teks) {
                    Ok(hasil) => {
                        cetak_semua(&hasil.peringatan, &hasil.sumber, &segs, &teks);
                        outln!("ok: {}", ringkas_deklarasi(&p));
                        true
                    }
                    Err(g) => {
                        self.deklarasi.pop();
                        cetak_gagal(&g, &segs, &teks);
                        false
                    }
                };
            }
            HasilCoba::Bukan => {}
        }
        self.jalankan_pernyataan(entri)
    }

    fn jalankan_pernyataan(&mut self, entri: &str) -> bool {
        // `jika a { 1 } lain { 2 }` menampilkan nilainya, seperti ekspresi
        // lain. Bila bukan nilai, jalankan sebagai pernyataan biasa.
        if diawali_kata(entri, "jika") || diawali_kata(entri, "cocok") {
            let m = Masukan {
                teks: entri.trim_end().trim_end_matches(';').to_string(),
                nilai: true,
            };
            let (teks, segs) = self.rakit(Some(&m));
            let hasil = self.periksa(&teks);
            let beda_tipe = |g: &Gagal| g.diagnostik().iter().any(|d| d.kode == "E0401");
            if hasil.as_ref().map_or_else(beda_tipe, |_| true) {
                return self.jalankan_terurai(m, &teks, &segs, hasil);
            }
        }
        let m = Masukan {
            teks: entri.to_string(),
            nilai: false,
        };
        let (teks, segs) = self.rakit(Some(&m));
        let hasil = self.periksa(&teks);
        self.jalankan_terurai(m, &teks, &segs, hasil)
    }

    fn jalankan_terurai(
        &mut self,
        masukan: Masukan,
        teks: &str,
        segs: &[Segmen],
        hasil: Result<Program, Gagal>,
    ) -> bool {
        match hasil {
            Err(g) => {
                cetak_gagal(&g, segs, teks);
                false
            }
            Ok(p) => {
                let badan = p
                    .ast
                    .fungsi
                    .iter()
                    .find(|f| f.nama == "utama")
                    .map(|f| &f.badan.stmts);
                let total = badan.map(|b| b.len()).unwrap_or(0);
                let riwayat = self.stmts_riwayat;
                let baru = badan.map(|b| &b[riwayat.min(b.len())..]).unwrap_or(&[]);
                if ada_kembali(baru) {
                    errln!("catatan: di REPL tidak perlu `kembali`; tulis nilainya saja.");
                    return false;
                }
                let cetak_terakhir = total > riwayat
                    && matches!(badan.and_then(|b| b.last()), Some(Stmt::Ekspresi(_)));
                let peta: Vec<(u32, u32)> = segs.iter().map(|s| (s.mulai, s.n)).collect();
                cetak_semua(&p.peringatan, &p.sumber, segs, teks);
                let _ = std::io::stdout().flush();
                let kode = self
                    .keadaan
                    .jalan(&p.ast, &p.sema, riwayat, cetak_terakhir, &peta);
                if kode == 0 && total > riwayat {
                    self.riwayat.push(masukan);
                    self.stmts_riwayat = total;
                }
                kode == 0
            }
        }
    }

    fn periksa(&mut self, teks: &str) -> Result<Program, Gagal> {
        muat_repl(NAMA_BERKAS, teks, &mut self.simpanan)
    }

    /// Rakit program kecil: deklarasi, lalu `utama` berisi riwayat dan
    /// (opsional) masukan baru. Setiap potongan dicatat sebagai segmen agar
    /// galat dapat ditampilkan dengan nomor baris lokal potongan itu.
    ///
    /// Potongan riwayat/masukan dipisahkan titik koma pada baris tersendiri.
    /// Tanpa batas ini, masukan baru seperti `-2` atau `selain` dapat menyambung
    /// ekspresi/kondisional milik masukan sebelumnya. Batas diletakkan *di
    /// antara* potongan, sehingga masukan terakhir tidak diikuti titik koma
    /// buatan yang bisa mengaburkan pesan galat.
    ///
    /// Masukan yang ditampilkan nilainya dikurung sebagai satu ekspresi.
    /// Kurungnya di baris sendiri supaya kolom galatnya tidak bergeser.
    fn rakit(&self, entri: Option<&Masukan>) -> (String, Vec<Segmen>) {
        let mut teks = String::new();
        let mut segs = Vec::new();
        let mut baris = 1u32;
        for d in &self.deklarasi {
            tambah_segmen(&mut teks, &mut segs, &mut baris, d);
        }
        teks.push_str("fungsi utama() {\n");
        baris += 1;
        for (i, m) in self.riwayat.iter().chain(entri).enumerate() {
            if i > 0 {
                tambah_batas(&mut teks, &mut baris);
            }
            if m.nilai {
                teks.push_str("(\n");
                baris += 1;
            }
            tambah_segmen(&mut teks, &mut segs, &mut baris, &m.teks);
            if m.nilai {
                teks.push_str(")\n");
                baris += 1;
            }
        }
        teks.push_str("}\n");
        (teks, segs)
    }
}

fn tambah_batas(teks: &mut String, baris: &mut u32) {
    teks.push_str(";\n");
    *baris += 1;
}

fn tambah_segmen(teks: &mut String, segs: &mut Vec<Segmen>, baris: &mut u32, s: &str) {
    let n = 1 + s.matches('\n').count() as u32;
    segs.push(Segmen {
        mulai: *baris,
        n,
        teks: s.to_string(),
    });
    teks.push_str(s);
    teks.push('\n');
    *baris += n;
}

enum HasilCoba {
    Bukan,
    Deklarasi(Prog),
    /// Masukan tampak seperti deklarasi tetapi gagal diurai. Galatnya
    /// dilaporkan apa adanya, bukan dibungkus ulang sebagai fungsi bersarang.
    Galat(Vec<Diagnostik>),
}

fn coba_deklarasi(entri: &str) -> HasilCoba {
    let h = lex::lentik(entri, NAMA_BERKAS);
    let tampak = matches!(
        h.token.first().map(|(t, _)| t),
        Some(Tok::Fungsi | Tok::Struk | Tok::Enumerasi | Tok::Jenis | Tok::Luar | Tok::Impor)
    ) || matches!(&h.token[..], [(Tok::Ident(l), _), (Tok::Ident(_), _), ..] if l == "lemma");
    if diag::ada_galat(&h.diag) {
        return if tampak {
            HasilCoba::Galat(h.diag)
        } else {
            HasilCoba::Bukan
        };
    }
    let u = parse::urai_mulai(&h.token, NAMA_BERKAS, 1);
    if diag::ada_galat(&u.diag) {
        return if tampak {
            HasilCoba::Galat(u.diag)
        } else {
            HasilCoba::Bukan
        };
    }
    let p = u.prog;
    let ada = !p.fungsi.is_empty()
        || !p.struk.is_empty()
        || !p.enumerasi.is_empty()
        || !p.alias.is_empty()
        || !p.impor.is_empty();
    if ada {
        HasilCoba::Deklarasi(p)
    } else {
        HasilCoba::Bukan
    }
}

fn cetak_gagal(g: &Gagal, segs: &[Segmen], teks: &str) {
    match g {
        Gagal::Diagnostik { diag, sumber } => cetak_semua(diag, sumber, segs, teks),
        g => g.laporkan(),
    }
}

/// Cetak diagnostik milik masukan maupun milik modul yang diimpor.
fn cetak_semua(diags: &[Diagnostik], sumber: &PetaSumber, segs: &[Segmen], teks: &str) {
    for d in diags {
        let d = std::slice::from_ref(d);
        if d[0].berkas == NAMA_BERKAS {
            cetak_diags(d, segs, teks);
        } else {
            sumber.cetak(d);
        }
    }
}

fn cetak_diags(diags: &[Diagnostik], segs: &[Segmen], teks: &str) {
    let berwarna = std::io::stderr().is_terminal();
    for d in diags {
        let mut salin = d.clone();
        let cocok = segs
            .iter()
            .find(|s| d.span.baris >= s.mulai && d.span.baris < s.mulai + s.n);
        if let Some(seg) = cocok {
            salin.span.baris = d.span.baris - seg.mulai + 1;
            salin.cetak(&seg.teks, berwarna);
        } else if let Some(seg) = segs.last() {
            // Galat pada pembungkus sintetis (mis. `}` penutup) ditempelkan ke
            // potongan terakhir agar penunjuk tetap berada di kode pengguna.
            let lokal = (d.span.baris as i64 - seg.mulai as i64 + 1).clamp(1, seg.n as i64) as u32;
            salin.span.baris = lokal;
            salin.cetak(&seg.teks, berwarna);
        } else {
            salin.cetak(teks, berwarna);
        }
    }
}

/// Benar bila `stmts` memuat `kembali` pada kedalaman mana pun. REPL
/// menjalankan pernyataan di dalam `utama` sintetis tanpa nilai hasil,
/// sehingga `kembali` bersarang akan menghentikan sesi secara senyap.
fn ada_kembali(stmts: &[Stmt]) -> bool {
    ada_pernyataan(stmts, &|s| matches!(s, Stmt::Kembali(..)))
}

/// Benar bila `s` dimulai dengan kata `kata` (bukan sekadar awalan huruf),
/// sehingga `impor_data` tidak dianggap sebagai perintah `impor`.
fn diawali_kata(s: &str, kata: &str) -> bool {
    s.trim_start()
        .strip_prefix(kata)
        .map(|sisa| {
            sisa.chars()
                .next()
                .map(|c| !(c.is_alphanumeric() || c == '_'))
                .unwrap_or(true)
        })
        .unwrap_or(false)
}

fn ringkas_deklarasi(p: &Prog) -> String {
    let mut bagian = Vec::new();
    for f in &p.fungsi {
        let jenis = if f.lemma { "lemma" } else { "fungsi" };
        bagian.push(format!("{jenis} `{}`", f.nama));
    }
    for s in &p.struk {
        bagian.push(format!("struk `{}`", s.nama));
    }
    for e in &p.enumerasi {
        bagian.push(format!("enumerasi `{}`", e.nama));
    }
    for a in &p.alias {
        bagian.push(format!("jenis `{}`", a.nama));
    }
    for i in &p.impor {
        bagian.push(format!("modul `{}`", i.nama));
    }
    bagian.join(", ")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StatusKurung {
    /// Kurung sudah seimbang; entri siap diproses.
    Selesai,
    /// Masih ada kurung terbuka; minta baris lanjutan.
    Lanjut,
    /// Masih di dalam komentar blok. Baris berikutnya adalah teks sumber,
    /// bukan perintah, sampai `*/` menutup komentar.
    LanjutKomentar,
    /// Teks atau huruf tidak ditutup sebelum akhir baris. Lexer akan
    /// melaporkannya; jangan menahan sesi menunggu penutup yang tak akan ada.
    TakSah,
}

/// Hitung `{ ( [` di luar teks, huruf, dan komentar. REPL meminta baris
/// lanjutan selama hasilnya `Lanjut` atau `LanjutKomentar`.
fn status_kurung(s: &str) -> StatusKurung {
    use crate::sintaks::lex::{lentik, Tok};
    let h = lentik(s, "");
    let ada = |kode: &[&str]| h.diag.iter().any(|d| kode.contains(&d.kode.as_str()));
    if ada(&["E0007", "E0008"]) {
        return StatusKurung::TakSah;
    }
    if ada(&["E0002"]) {
        return StatusKurung::LanjutKomentar;
    }
    let mut d = 0i64;
    for (t, _) in &h.token {
        match t {
            Tok::LBrace | Tok::LPar | Tok::LBracket => d += 1,
            Tok::RBrace | Tok::RPar | Tok::RBracket => d -= 1,
            _ => {}
        }
    }
    if d > 0 {
        StatusKurung::Lanjut
    } else {
        StatusKurung::Selesai
    }
}

#[cfg(test)]
mod tests {
    use super::{ada_kembali, diawali_kata, status_kurung, StatusKurung};

    #[test]
    fn kurung_dihitung_di_luar_teks_dan_komentar() {
        assert_eq!(status_kurung("jika x {"), StatusKurung::Lanjut);
        assert_eq!(status_kurung("jika x { }"), StatusKurung::Selesai);
        assert_eq!(status_kurung("cetak(\"{\")"), StatusKurung::Selesai);
        assert_eq!(status_kurung("cetak(\"a\") // {"), StatusKurung::Selesai);
        assert_eq!(status_kurung(r#"cetak("{f("(")}")"#), StatusKurung::Selesai);
        assert_eq!(status_kurung("cetak('#')"), StatusKurung::Selesai);
        assert_eq!(status_kurung("untuk i dalam 0..3 {"), StatusKurung::Lanjut);
        assert_eq!(status_kurung("/* { */ 1"), StatusKurung::Selesai);
        assert_eq!(status_kurung("/* { "), StatusKurung::LanjutKomentar);
        assert_eq!(status_kurung("jika x { /* "), StatusKurung::LanjutKomentar);
        assert_eq!(status_kurung("/* */ jika x {"), StatusKurung::Lanjut);
        assert_eq!(status_kurung("cetak(\"Halo)"), StatusKurung::TakSah);
        assert_eq!(status_kurung("cetak(\"Halo\n"), StatusKurung::TakSah);
        assert_eq!(status_kurung("cetak('a"), StatusKurung::TakSah);
    }

    #[test]
    fn kata_impor_dikenali_dengan_batas() {
        assert!(diawali_kata("impor \"x.ns\"", "impor"));
        assert!(diawali_kata("impor", "impor"));
        assert!(!diawali_kata("impor_data = 5", "impor"));
    }

    #[test]
    fn kembali_bersarang_terdeteksi() {
        let src = "fungsi utama() { jika benar { kembali } }";
        let h = crate::sintaks::lex::lentik(src, "<uji>");
        let u = crate::sintaks::urai::urai_mulai(&h.token, "<uji>", 1);
        assert!(ada_kembali(&u.prog.fungsi[0].badan.stmts));
    }
}
