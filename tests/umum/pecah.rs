//! Memecah program satu berkas menjadi beberapa berkas yang saling mengimpor.
//!
//! Setiap deklarasi dipindah ke berkas acak, dan setiap pemakaiannya ditulis
//! ulang menurut gaya impor yang dipilih acak: utuh, bernama, selektif, atau
//! berganti nama. Nama yang sama sengaja dideklarasikan lagi di berkas lain
//! dengan arti berbeda, jadi nama yang tertukar mengubah perilaku program atau
//! membuatnya ditolak.

use crate::umum::Acak;
use std::collections::{BTreeMap, BTreeSet};

struct Deklarasi {
    nama: String,
    fungsi: bool,
    teks: String,
    berkas: usize,
}

/// Cara satu berkas melihat berkas lain.
#[derive(Default, Clone)]
struct Gaya {
    utuh: bool,
    sebagai: Option<String>,
    selektif: bool,
}

fn huruf_nama(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// `f1`, `f2`, …: hanya fungsi yang bernama begitu, jadi tanpa kurung pun ia
/// fungsi, yaitu sebagai nilai.
fn nama_acak(kata: &str) -> bool {
    let nomor = kata.strip_prefix('f').unwrap_or("");
    !nomor.is_empty() && nomor.bytes().all(|b| b.is_ascii_digit())
}

/// Potong `src` per deklarasi tingkat atas.
fn deklarasi(src: &str) -> Vec<(String, bool, String)> {
    let mut hasil: Vec<(String, bool, String)> = Vec::new();
    for baris in src.lines() {
        let mut kata = baris.split(|c: char| !huruf_nama(c));
        let pertama = kata.next().unwrap_or("");
        let fungsi = matches!(pertama, "fungsi" | "lemma");
        if fungsi || matches!(pertama, "struk" | "enumerasi" | "jenis") {
            let nama = kata.next().unwrap().to_string();
            hasil.push((nama, fungsi, String::new()));
        }
        if let Some((_, _, teks)) = hasil.last_mut() {
            teks.push_str(baris);
            teks.push('\n');
        }
    }
    hasil
}

/// Ganti setiap pemakaian nama yang dideklarasikan program dengan hasil
/// `tulis(nama, fungsi)`.
fn tulis_ulang(
    teks: &str,
    fungsi: &BTreeSet<&str>,
    tipe: &BTreeSet<&str>,
    tulis: &mut dyn FnMut(&str, bool) -> String,
) -> String {
    let b = teks.as_bytes();
    let mut hasil = String::new();
    let mut kata_lalu = "";
    let mut dalam_pola = false;
    let mut i = 0;
    while i < b.len() {
        let c = b[i] as char;
        if !huruf_nama(c) {
            if c == '{' || teks[i..].starts_with("->") {
                dalam_pola = false;
            }
            let n = teks[i..].chars().next().unwrap().len_utf8();
            hasil.push_str(&teks[i..i + n]);
            if !c.is_whitespace() {
                kata_lalu = "";
            }
            i += n;
            continue;
        }
        let akhir = i + teks[i..].find(|c| !huruf_nama(c)).unwrap_or(b.len() - i);
        let kata = &teks[i..akhir];
        let sebelum = teks[..i].trim_end();
        let sesudah = teks[akhir..].trim_start();
        let milik = sebelum.ends_with("::") || (sebelum.ends_with('.') && !sebelum.ends_with(".."));
        let dideklarasikan = matches!(
            kata_lalu,
            "fungsi" | "lemma" | "struk" | "enumerasi" | "jenis"
        );
        let ganti = if milik || dideklarasikan {
            None
        } else if sesudah.starts_with('(') || nama_acak(kata) {
            fungsi.contains(kata).then_some(true)
        } else if tipe.contains(kata) && (!dalam_pola || sesudah.starts_with("::")) {
            Some(false)
        } else {
            None
        };
        match ganti {
            Some(f) => hasil.push_str(&tulis(kata, f)),
            None => hasil.push_str(kata),
        }
        if kata == "kasus" {
            dalam_pola = true;
        }
        kata_lalu = kata;
        i = akhir;
    }
    hasil
}

fn umpan(r: &mut Acak, nama: &str, fungsi: bool) -> String {
    if fungsi {
        return format!("fungsi {nama}() -> teks {{\n    kembali \"umpan\"\n}}\n");
    }
    match r.bawah(3) {
        0 => format!("struk {nama} {{ umpan: teks }}\n"),
        1 => format!("enumerasi {nama} {{ Umpan, Kosong }}\n"),
        _ => format!("jenis {nama} = Daftar<teks>;\n"),
    }
}

/// Berkas-berkas `(nama tanpa ekstensi, isi)`; berkas utama lebih dulu dan
/// bernama `utama`.
pub fn pecah(r: &mut Acak, src: &str) -> Vec<(String, String)> {
    let n = 2 + r.bawah(4);
    let nama_berkas: Vec<String> = (0..n)
        .map(|i| match i {
            0 => "utama".to_string(),
            i => format!("m{i}"),
        })
        .collect();
    let mut semua: Vec<Deklarasi> = Vec::new();
    for (nama, fungsi, teks) in deklarasi(src) {
        let berkas = if nama == "utama" { 0 } else { r.bawah(n) };
        semua.push(Deklarasi {
            nama,
            fungsi,
            teks,
            berkas,
        });
    }
    let pilih = |f: bool| -> BTreeSet<&str> {
        let d = semua.iter().filter(|d| d.fungsi == f);
        d.map(|d| d.nama.as_str()).collect()
    };
    let (fungsi, tipe) = (pilih(true), pilih(false));
    let asal: BTreeMap<(&str, bool), usize> = semua
        .iter()
        .map(|d| ((d.nama.as_str(), d.fungsi), d.berkas))
        .collect();
    // Nama yang sama dengan arti lain di berkas yang bukan pemiliknya.
    let mut tiruan: BTreeSet<(usize, &str, bool)> = BTreeSet::new();
    for d in semua.iter().filter(|d| d.nama != "utama") {
        for b in (0..n).filter(|b| *b != d.berkas) {
            if r.peluang(15) {
                tiruan.insert((b, &d.nama, d.fungsi));
            }
        }
    }
    // Modul boleh punya `utama` sendiri.
    let utama_modul: Vec<bool> = (0..n).map(|i| i > 0 && r.peluang(20)).collect();

    let mut hasil = Vec::new();
    for b in 0..n {
        let mut gaya: Vec<Gaya> = Vec::new();
        for (t, nama) in nama_berkas.iter().enumerate() {
            let pilihan = r.bawah(7) + 1;
            gaya.push(Gaya {
                utuh: pilihan & 1 != 0,
                sebagai: (pilihan & 2 != 0).then(|| match r.bawah(2) {
                    0 => format!("q{t}"),
                    _ => nama.clone(),
                }),
                selektif: pilihan & 4 != 0,
            });
        }
        // Nama yang dipilih satu per satu, dengan nama lokalnya. Satu baris
        // `impor` mengambil fungsi dan tipe yang bernama sama sekaligus.
        let mut dipilih: BTreeMap<(usize, String), String> = BTreeMap::new();
        let mut dipakai = BTreeSet::new();
        let mut isi = String::new();
        for d in semua.iter().filter(|d| d.berkas == b) {
            let mut tulis = |nama: &str, f: bool| -> String {
                let t = asal[&(nama, f)];
                if t == b {
                    return nama.to_string();
                }
                dipakai.insert(t);
                let g = &gaya[t];
                let mut cara = Vec::new();
                if g.utuh {
                    let pemilik = (0..n).filter(|m| {
                        (gaya[*m].utuh || *m == b)
                            && (asal[&(nama, f)] == *m || tiruan.contains(&(*m, nama, f)))
                    });
                    if pemilik.count() == 1 {
                        cara.push(nama.to_string());
                    }
                    if g.sebagai.is_none() {
                        cara.push(format!("{}::{nama}", nama_berkas[t]));
                    }
                }
                if let Some(q) = &g.sebagai {
                    cara.push(format!("{q}::{nama}"));
                }
                if g.selektif {
                    // Nama lokal baru selalu aman; nama asli hanya bila di
                    // berkas ini tidak ada deklarasi senama.
                    let bentrok = tiruan.contains(&(b, nama, f)) || tiruan.contains(&(b, nama, !f));
                    let kunci = (t, nama.to_string());
                    let lokal = dipilih.entry(kunci).or_insert_with(|| {
                        if bentrok || r.peluang(50) {
                            format!("{nama}_l{t}")
                        } else {
                            nama.to_string()
                        }
                    });
                    cara.push(lokal.clone());
                }
                r.pilih(&cara).clone()
            };
            isi.push_str(&tulis_ulang(&d.teks, &fungsi, &tipe, &mut tulis));
        }
        for (m, nama, f) in &tiruan {
            if *m == b {
                isi.push_str(&umpan(r, nama, *f));
            }
        }
        if utama_modul[b] {
            isi.push_str("fungsi utama() {\n    cetak(\"modul\")\n}\n");
        }
        let mut impor = String::new();
        for (t, g) in gaya.iter().enumerate() {
            // Impor utuh yang tidak dipakai tetap ditulis: ia ikut menentukan
            // nama mana yang rancu di atas.
            if t == b && !g.utuh {
                continue;
            }
            let berkas = &nama_berkas[t];
            if g.utuh {
                impor.push_str(&format!("impor \"{berkas}\"\n"));
            }
            if let Some(q) = g.sebagai.as_ref().filter(|_| dipakai.contains(&t)) {
                impor.push_str(&format!("impor \"{berkas}\" sebagai {q}\n"));
            }
            let nama: Vec<String> = dipilih
                .iter()
                .filter(|((m, _), _)| *m == t)
                .map(|((_, asli), lokal)| match asli == lokal {
                    true => asli.clone(),
                    false => format!("{asli} sebagai {lokal}"),
                })
                .collect();
            if !nama.is_empty() {
                impor.push_str(&format!("impor {} dari \"{berkas}\"\n", nama.join(", ")));
            }
        }
        // `impor` boleh di mana saja di tingkat atas.
        let isi = match r.bawah(3) {
            0 => format!("{isi}{impor}"),
            _ => format!("{impor}{isi}"),
        };
        hasil.push((nama_berkas[b].clone(), isi));
    }
    hasil
}
