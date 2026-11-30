//! REPL interaktif Nusa: coba-coba pernyataan dan ekspresi tanpa membuat
//! berkas, tanpa `fungsi utama`, dan tanpa langkah kompilasi.
//!
//! Sesi menyimpan dua jenis masukan: deklarasi tingkat atas (`fungsi`,
//! `struk`, `enumerasi`, `jenis`) dan riwayat pernyataan. Setiap masukan baru
//! dibangun ulang bersama riwayat menjadi satu program kecil, diperiksa tipe
//! dan kepemilikannya, lalu dijalankan oleh penafsir. Riwayat diputar ulang
//! dalam keadaan senyap sehingga keluarannya tidak berulang, tetapi nilai
//! variabel tetap berlanjut dari satu baris ke baris berikutnya.

use crate::ast::{Prog, Stmt};
use crate::diag::{self, Diagnostik};
use crate::interp;
use crate::lex;
use crate::parse;
use crate::sema;
use std::io::{BufRead, IsTerminal, Write};

const NAMA_BERKAS: &str = "<repl>";

struct Segmen {
    mulai: u32,
    n: u32,
    teks: String,
}

pub struct Sesi {
    deklarasi: Vec<String>,
    riwayat: Vec<String>,
    stmts_riwayat: usize,
}

enum Alur {
    Lanjut,
    Keluar,
}

impl Sesi {
    pub fn baru() -> Self {
        Sesi {
            deklarasi: Vec::new(),
            riwayat: Vec::new(),
            stmts_riwayat: 0,
        }
    }

    /// Titik masuk `nusa repl`.
    pub fn jalankan(&mut self) -> i32 {
        let interaktif = std::io::stdin().is_terminal() && std::io::stdout().is_terminal();
        if interaktif {
            self.sambutan();
        }
        let stdin = std::io::stdin();
        let mut masukan = String::new();
        loop {
            if interaktif {
                if masukan.is_empty() {
                    print!("nusa> ");
                } else {
                    print!("  ...> ");
                }
                let _ = std::io::stdout().flush();
            }
            let mut baris = String::new();
            match stdin.lock().read_line(&mut baris) {
                Ok(0) => {
                    if interaktif {
                        println!("\nsampai jumpa!");
                    }
                    break;
                }
                Ok(_) => {}
                Err(e) => {
                    eprintln!("nusa: gagal membaca masukan: {}", e);
                    break;
                }
            }
            let potong = baris.trim_end_matches(['\r', '\n']);
            if masukan.is_empty() {
                let t = potong.trim();
                if t.is_empty() {
                    continue;
                }
                if let Some(cmd) = t.strip_prefix(':') {
                    match self.perintah(cmd) {
                        Alur::Lanjut => continue,
                        Alur::Keluar => break,
                    }
                }
                if t.starts_with('#') || t.starts_with("//") {
                    continue;
                }
            }
            masukan.push_str(potong);
            masukan.push('\n');
            if kedalaman_kurung(&masukan) > 0 {
                continue;
            }
            let entri = std::mem::take(&mut masukan);
            self.proses(&entri);
        }
        0
    }

    fn sambutan(&self) {
        println!("Selamat datang di Nusa — mode coba-coba (REPL).");
        println!("Tulis pernyataan atau ekspresi, lalu tekan Enter. Contoh:");
        println!("    ubah nama = \"Nusantara\"");
        println!("    cetak(\"Halo, \", nama)");
        println!("    2 + 3");
        println!("Ketik :bantuan untuk daftar perintah, :keluar untuk keluar.");
    }

    fn bantuan(&self) {
        println!("Perintah:");
        println!("  :bantuan   tampilkan bantuan ini");
        println!("  :bersih    kosongkan sesi (variabel dan fungsi dihapus)");
        println!("  :keluar    keluar dari REPL");
        println!("Tips:");
        println!("  - Tanpa titik koma; satu baris = satu pernyataan.");
        println!("  - Tulis `2 + 3` untuk langsung melihat hasilnya.");
        println!("  - `ubah x = 10` membuat variabel; `tetap` untuk nilai tetap.");
        println!("  - Blok `{{ ... }}` boleh beberapa baris; REPL menunggu sampai kurung tutup.");
        println!("  - Kesalahan tipe/kepemilikan ditolak sebelum dijalankan; sesi tetap aman.");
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
                println!("sesi dikosongkan.");
                Alur::Lanjut
            }
            lain => {
                eprintln!("perintah `:{}` tidak dikenal (coba :bantuan)", lain);
                Alur::Lanjut
            }
        }
    }

    fn proses(&mut self, entri: &str) {
        let entri = entri.trim_end();
        if entri.trim().is_empty() {
            return;
        }
        if entri.trim_start().starts_with("impor") {
            eprintln!("catatan: `impor` hanya berlaku di berkas .ns, bukan di REPL.");
            return;
        }
        if let Some(p) = coba_deklarasi(entri) {
            if p.fungsi.iter().any(|f| f.nama == "utama") {
                eprintln!("catatan: di REPL tidak perlu `fungsi utama`; langsung tulis isinya.");
                return;
            }
            self.deklarasi.push(entri.to_string());
            let (teks, segs) = self.rakit(None);
            match urai_periksa(&teks) {
                Ok((_, _, lunak)) => {
                    cetak_diags(&lunak, &segs, &teks);
                    println!("ok: {}", ringkas_deklarasi(&p));
                }
                Err(diags) => {
                    self.deklarasi.pop();
                    cetak_diags(&diags, &segs, &teks);
                }
            }
            return;
        }
        self.jalankan_pernyataan(entri);
    }

    fn jalankan_pernyataan(&mut self, entri: &str) {
        let (teks, segs) = self.rakit(Some(entri));
        match urai_periksa(&teks) {
            Err(diags) => cetak_diags(&diags, &segs, &teks),
            Ok((prog, sema, lunak)) => {
                let badan = prog
                    .fungsi
                    .iter()
                    .find(|f| f.nama == "utama")
                    .map(|f| &f.badan.stmts);
                if badan
                    .map(|b| b.iter().any(|st| matches!(st, Stmt::Kembali(..))))
                    .unwrap_or(false)
                {
                    eprintln!("catatan: di REPL tidak perlu `kembali`; tulis nilainya saja.");
                    return;
                }
                let total = badan.map(|b| b.len()).unwrap_or(0);
                let riwayat = self.stmts_riwayat;
                let cetak_terakhir = total > riwayat
                    && matches!(badan.and_then(|b| b.last()), Some(Stmt::Ekspresi(_)));
                let offset = segs.last().map(|s| s.mulai - 1).unwrap_or(0);
                cetak_diags(&lunak, &segs, &teks);
                let _ = std::io::stdout().flush();
                let kode = interp::jalan_sesi(&prog, &sema, riwayat, cetak_terakhir, offset);
                if kode == 0 {
                    self.riwayat.push(entri.to_string());
                    self.stmts_riwayat = total;
                }
            }
        }
    }

    /// Rakit program kecil: deklarasi, lalu `utama` berisi riwayat dan
    /// (opsional) masukan baru. Setiap potongan dicatat sebagai segmen agar
    /// galat dapat ditampilkan dengan nomor baris lokal potongan itu.
    fn rakit(&self, entri: Option<&str>) -> (String, Vec<Segmen>) {
        let mut teks = String::new();
        let mut segs = Vec::new();
        let mut baris = 1u32;
        for d in &self.deklarasi {
            tambah_segmen(&mut teks, &mut segs, &mut baris, d);
        }
        teks.push_str("fungsi utama() {\n");
        baris += 1;
        for r in &self.riwayat {
            tambah_segmen(&mut teks, &mut segs, &mut baris, r);
        }
        if let Some(e) = entri {
            tambah_segmen(&mut teks, &mut segs, &mut baris, e);
        }
        teks.push_str("}\n");
        (teks, segs)
    }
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

fn coba_deklarasi(entri: &str) -> Option<Prog> {
    let h = lex::lentik(entri, NAMA_BERKAS);
    if diag::ada_galat(&h.diag) {
        return None;
    }
    let u = parse::urai_mulai(&h.token, NAMA_BERKAS, 1);
    if diag::ada_galat(&u.diag) {
        return None;
    }
    let p = u.prog;
    let ada = !p.fungsi.is_empty()
        || !p.struk.is_empty()
        || !p.enumerasi.is_empty()
        || !p.alias.is_empty();
    if ada {
        Some(p)
    } else {
        None
    }
}

fn urai_periksa(teks: &str) -> Result<(Prog, sema::Sema, Vec<Diagnostik>), Vec<Diagnostik>> {
    let h = lex::lentik(teks, NAMA_BERKAS);
    if diag::ada_galat(&h.diag) {
        return Err(h.diag);
    }
    let u = parse::urai_mulai(&h.token, NAMA_BERKAS, 1);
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

/// Kedalaman kurung `{ ( [` di luar teks dan komentar. REPL meminta baris
/// lanjutan selama hasilnya positif.
fn kedalaman_kurung(s: &str) -> i32 {
    let mut d = 0i32;
    let mut chars = s.chars().peekable();
    let mut dalam_teks = false;
    let mut dalam_huruf = false;
    let mut dalam_komentar = false;
    while let Some(c) = chars.next() {
        if dalam_komentar {
            if c == '\n' {
                dalam_komentar = false;
            }
            continue;
        }
        if dalam_teks || dalam_huruf {
            if c == '\\' {
                chars.next();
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
            '{' | '(' | '[' => d += 1,
            '}' | ')' | ']' => d -= 1,
            _ => {}
        }
    }
    d
}

#[cfg(test)]
mod tests {
    use super::kedalaman_kurung;

    #[test]
    fn kurung_dihitung_di_luar_teks_dan_komentar() {
        assert_eq!(kedalaman_kurung("jika x {"), 1);
        assert_eq!(kedalaman_kurung("jika x { }"), 0);
        assert_eq!(kedalaman_kurung("cetak(\"{\")"), 0);
        assert_eq!(kedalaman_kurung("cetak(\"a\") // {"), 0);
        assert_eq!(kedalaman_kurung("cetak('#')"), 0);
        assert_eq!(kedalaman_kurung("untuk i dalam 0..3 {"), 1);
    }
}
