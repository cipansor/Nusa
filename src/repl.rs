//! REPL interaktif Nusa: coba-coba pernyataan dan ekspresi tanpa membuat
//! berkas, tanpa `fungsi utama`, dan tanpa langkah kompilasi.
//!
//! Sesi menyimpan dua jenis masukan: deklarasi tingkat atas (`fungsi`,
//! `struk`, `enumerasi`, `jenis`) dan riwayat pernyataan. Setiap masukan baru
//! dibangun ulang bersama riwayat menjadi satu program kecil dan diperiksa
//! tipe serta kepemilikannya, tetapi hanya masukan barunya yang dijalankan:
//! nilai variabel disimpan di antara dua masukan. Riwayat diputar ulang
//! (senyap) hanya untuk memulihkan nilai itu setelah masukan yang gagal.

use crate::analisis as sema;
use crate::diag::{self, Diagnostik};
use crate::sintaks::ast::{Prog, Stmt};
use crate::sintaks::lex::{self, Tok};
use crate::sintaks::urai as parse;
use crate::tafsir as interp;
use std::io::{BufRead, IsTerminal, Write};

const NAMA_BERKAS: &str = "<repl>";

struct Segmen {
    mulai: u32,
    n: u32,
    teks: String,
}

struct Sesi<'k> {
    keadaan: &'k mut interp::KeadaanSesi,
    deklarasi: Vec<String>,
    riwayat: Vec<String>,
    stmts_riwayat: usize,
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
    interp::dengan_sesi(&|k| Sesi::baru(k).jalankan())
}

/// Jalankan teks seperti masukan REPL non-interaktif (`nusa -e`).
/// Kode keluar 1 bila ada entri yang gagal, selain itu 0.
pub fn jalankan_teks(teks: &str) -> i32 {
    interp::dengan_sesi(&|k| Sesi::baru(k).jalankan_teks(teks))
}

impl<'k> Sesi<'k> {
    fn baru(keadaan: &'k mut interp::KeadaanSesi) -> Self {
        Sesi {
            keadaan,
            deklarasi: Vec::new(),
            riwayat: Vec::new(),
            stmts_riwayat: 0,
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
        if diawali_kata(entri, "impor") {
            errln!("catatan: `impor` hanya berlaku di berkas .ns, bukan di REPL.");
            return false;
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
                return match urai_periksa(&teks) {
                    Ok((_, _, lunak)) => {
                        cetak_diags(&lunak, &segs, &teks);
                        outln!("ok: {}", ringkas_deklarasi(&p));
                        true
                    }
                    Err(diags) => {
                        self.deklarasi.pop();
                        cetak_diags(&diags, &segs, &teks);
                        false
                    }
                };
            }
            HasilCoba::Bukan => {}
        }
        self.jalankan_pernyataan(entri)
    }

    fn jalankan_pernyataan(&mut self, entri: &str) -> bool {
        let (teks, segs) = self.rakit(Some(entri));
        match urai_periksa(&teks) {
            Err(diags) => {
                cetak_diags(&diags, &segs, &teks);
                false
            }
            Ok((prog, sema, lunak)) => {
                let badan = prog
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
                cetak_diags(&lunak, &segs, &teks);
                let _ = std::io::stdout().flush();
                let kode = self
                    .keadaan
                    .jalan(&prog, &sema, riwayat, cetak_terakhir, &peta);
                if kode == 0 && total > riwayat {
                    self.riwayat.push(entri.to_string());
                    self.stmts_riwayat = total;
                }
                kode == 0
            }
        }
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
    fn rakit(&self, entri: Option<&str>) -> (String, Vec<Segmen>) {
        let mut teks = String::new();
        let mut segs = Vec::new();
        let mut baris = 1u32;
        for d in &self.deklarasi {
            tambah_segmen(&mut teks, &mut segs, &mut baris, d);
        }
        teks.push_str("fungsi utama() {\n");
        baris += 1;
        let mut badan_ada = false;
        for r in &self.riwayat {
            if badan_ada {
                tambah_batas(&mut teks, &mut baris);
            }
            tambah_segmen(&mut teks, &mut segs, &mut baris, r);
            badan_ada = true;
        }
        if let Some(e) = entri {
            if badan_ada {
                tambah_batas(&mut teks, &mut baris);
            }
            tambah_segmen(&mut teks, &mut segs, &mut baris, e);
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
        Some(Tok::Fungsi | Tok::Struk | Tok::Enumerasi | Tok::Jenis | Tok::Luar)
    );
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
        || !p.alias.is_empty();
    if ada {
        HasilCoba::Deklarasi(p)
    } else {
        HasilCoba::Bukan
    }
}

fn urai_periksa(teks: &str) -> Result<(Prog, sema::Sema, Vec<Diagnostik>), Vec<Diagnostik>> {
    let h = lex::lentik(teks, NAMA_BERKAS);
    if diag::ada_galat(&h.diag) {
        return Err(h.diag);
    }
    let u = parse::urai_mulai_repl(&h.token, NAMA_BERKAS, 1);
    if diag::ada_galat(&u.diag) {
        return Err(u.diag);
    }
    let mut s = sema::periksa(&u.prog, NAMA_BERKAS, false, true);
    let mut lunak = h.diag;
    lunak.extend(u.diag);
    if diag::ada_galat(&s.diag) {
        lunak.append(&mut s.diag);
        return Err(lunak);
    }
    lunak.append(&mut s.diag);
    Ok((u.prog, s, lunak))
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
    stmts.iter().any(|st| match st {
        Stmt::Kembali(..) => true,
        Stmt::Jika { maka, lain, .. } => {
            ada_kembali(&maka.stmts)
                || lain
                    .as_ref()
                    .map(|b| ada_kembali(&b.stmts))
                    .unwrap_or(false)
        }
        Stmt::Selama { badan, .. }
        | Stmt::UntukRentang { badan, .. }
        | Stmt::UntukIsi { badan, .. } => ada_kembali(&badan.stmts),
        Stmt::Cocok { kasus, lainnya, .. } => {
            kasus.iter().any(|k| ada_kembali(&k.badan.stmts))
                || lainnya
                    .as_ref()
                    .map(|b| ada_kembali(&b.stmts))
                    .unwrap_or(false)
        }
        Stmt::Blok(b) | Stmt::Takaman(b) => ada_kembali(&b.stmts),
        _ => false,
    })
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
        bagian.push(format!("fungsi `{}`", f.nama));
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

/// Pindai `{ ( [` di luar teks, huruf, dan komentar. REPL meminta baris
/// lanjutan selama hasilnya `Lanjut` atau `LanjutKomentar`.
fn status_kurung(s: &str) -> StatusKurung {
    let mut d = 0i32;
    let mut chars = s.chars().peekable();
    let mut dalam_teks = false;
    let mut dalam_huruf = false;
    let mut dalam_komentar = false;
    let mut kedalaman_komentar_blok = 0usize;
    while let Some(c) = chars.next() {
        if dalam_komentar {
            if c == '\n' {
                dalam_komentar = false;
            }
            continue;
        }
        if kedalaman_komentar_blok > 0 {
            if c == '/' && chars.peek() == Some(&'*') {
                chars.next();
                kedalaman_komentar_blok += 1;
            } else if c == '*' && chars.peek() == Some(&'/') {
                chars.next();
                kedalaman_komentar_blok -= 1;
            }
            continue;
        }
        if dalam_teks || dalam_huruf {
            if c == '\n' {
                return StatusKurung::TakSah;
            }
            if c == '\\' {
                match chars.next() {
                    None | Some('\n') => return StatusKurung::TakSah,
                    Some(_) => {}
                }
            } else if dalam_teks && c == '"' {
                dalam_teks = false;
            } else if dalam_huruf && c == '\'' {
                dalam_huruf = false;
            }
            continue;
        }
        match c {
            '"' => dalam_teks = true,
            '\'' => dalam_huruf = true,
            '#' => dalam_komentar = true,
            '/' if chars.peek() == Some(&'/') => {
                dalam_komentar = true;
                chars.next();
            }
            '/' if chars.peek() == Some(&'*') => {
                kedalaman_komentar_blok = 1;
                chars.next();
            }
            '{' | '(' | '[' => d += 1,
            '}' | ')' | ']' => d -= 1,
            _ => {}
        }
    }
    if dalam_teks || dalam_huruf {
        return StatusKurung::TakSah;
    }
    if kedalaman_komentar_blok > 0 {
        return StatusKurung::LanjutKomentar;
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
