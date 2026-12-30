//! Aturan pinjaman: siapa yang memegang pinjaman, atas jalur mana, dan sampai
//! kapan. Setiap baris tabel adalah badan `utama()`.
//!
//! Yang ditolak di sini pernah lolos dan membaca memori yang sudah dibebaskan
//! atau berubah: pinjaman di dalam larik, `Daftar<&T>`, irisan, dan loop
//! dulu tidak dilacak.

use std::path::PathBuf;
use std::process::{Command, Output};

fn tulis(nama: &str, isi: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("pinjaman");
    std::fs::create_dir_all(&d).unwrap();
    let f = d.join(format!("{nama}.ns"));
    std::fs::write(&f, isi).unwrap();
    f
}

fn nusa(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_nusa"))
        .args(args)
        .env("NO_COLOR", "1")
        .output()
        .expect("menjalankan nusa")
}

fn teks(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

fn ada_llc() -> bool {
    let coba = |alat: &[&str]| {
        alat.iter().any(|t| {
            Command::new(t)
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success())
        })
    };
    coba(&["llc-19", "llc-18", "llc"]) && coba(&["cc", "clang-19", "clang"])
}

type Kelompok<'a> = (&'a str, &'a [(&'a str, &'a str)]);

/// Setiap badan (dengan awalan kelompoknya) ditolak dengan kode itu.
fn semua_ditolak(nama: &str, alat: &str, kelompok: &[Kelompok]) {
    let mut salah = Vec::new();
    for (awal, kasus) in kelompok {
        for (i, (kode, badan)) in kasus.iter().enumerate() {
            let isi = format!("{alat}fungsi utama() {{ {awal}{badan} }}\n");
            let f = tulis(&format!("{nama}{i}"), &isi);
            let o = nusa(&["periksa", f.to_str().unwrap()]);
            let g = teks(&o.stderr);
            if o.status.success() || !g.contains(&format!("galat[{kode}]")) {
                salah.push(format!("{kode} {awal}{badan}\n{g}"));
            }
        }
    }
    assert!(
        salah.is_empty(),
        "{} salah:\n{}",
        salah.len(),
        salah.join("\n")
    );
}

/// Satu program utuh dengan keluaran yang sama di kedua mesin.
fn berjalan(nama: &str, isi: &str, harap: &str) {
    let f = tulis(nama, isi);
    let o = nusa(&["jalan", f.to_str().unwrap()]);
    assert_eq!(teks(&o.stdout), harap, "penafsir\n{}", teks(&o.stderr));
    assert!(o.status.success(), "{}", teks(&o.stderr));
    if ada_llc() {
        let biner = f.with_extension("biner");
        let b = nusa(&["bangun", f.to_str().unwrap(), "-o", biner.to_str().unwrap()]);
        assert!(b.status.success(), "{}", teks(&b.stderr));
        let o = Command::new(&biner).output().unwrap();
        assert_eq!(teks(&o.stdout), harap, "biner\n{}", teks(&o.stderr));
        assert!(o.status.success());
    }
}

/// Setiap badan sah dan mencetak keluaran itu, di penafsir maupun di biner.
fn semua_berjalan(nama: &str, alat: &str, kasus: &[(&str, &str)]) {
    let mut isi = String::from(alat);
    let (mut utama, mut harap) = (String::new(), String::new());
    for (i, (badan, keluar)) in kasus.iter().enumerate() {
        isi += &format!("fungsi kasus{i}() {{ {badan} }}\n");
        utama += &format!("    cetak(\"#{i}\"); kasus{i}();\n");
        harap += &format!("#{i}\n{keluar}");
    }
    isi += &format!("fungsi utama() {{\n{utama}}}\n");
    berjalan(nama, &isi, &harap);
}

const PEMEGANG: &str = r#"
struk P { x: bil }
struk S { d: Daftar<bil>, n: bil, p: P }
fungsi habis(d: Daftar<bil>) { cetak(panjang(d)) }
fungsi id(x: [bil]) -> [bil] { kembali x }
fungsi pil(x: [bil], y: [bil]) -> [bil] { jika panjang(x) > 0 { kembali x } kembali y }
fungsi idp(x: [&P]) -> [&P] { kembali x }
fungsi f(x: [&P]) { cetak(x[0].x) }
"#;

const DUA_P: &str = "ubah p = P { x: 1 }; ubah p2 = P { x: 5 }; ";
const DAFTAR: &str = "ubah d: Daftar<bil> = daftar(); d.tambah(1); ";

#[test]
fn pinjaman_dalam_larik_daftar_irisan_dan_loop_dilacak() {
    semua_ditolak(
        "pemegang",
        PEMEGANG,
        &[
        (DUA_P, &[
            ("E0307", "tetap a = [&p, &p]; p.x = 2; cetak(a[0].x)"),
            ("E0307", "tetap a = [&p, &p2]; p.x = 2; cetak(a[0].x)"),
            ("E0307", "tetap a = [&p; 9]; p = P { x: 2 }; cetak(a[0].x)"),
            ("E0370", "ubah a = [&p, &p]; jika benar { tetap q = P { x: 2 }; a = [&q, &q]; } cetak(a[0].x)"),
            ("E0370", "ubah l: Daftar<&P> = daftar(); jika benar { tetap q = P { x: 2 }; l.tambah(&q); } cetak(l[0].x)"),
            ("E0307", "ubah l: Daftar<&P> = daftar(); l.tambah(&p); p.x = 7; cetak(l[0].x)"),
            ("E0307", "ubah l: Daftar<&P> = daftar(); sisip(&ubah l, 0, &p); p.x = 7; cetak(l[0].x)"),
            ("E0307", "ubah l: Daftar<[&P; 1]> = daftar(); l.tambah([&p]); p.x = 7; cetak(l[0][0].x)"),
            ("E0307", "tetap a = [&ubah p, &ubah p2]; p.x = 3; a[0].x = 4; cetak(p.x)"),
            ("E0336", "tetap a = [&ubah p]; a[0].x = 4; cetak(p.x)"),
            ("E0333", "tetap a = [&ubah p, &ubah p]; a[0].x = 4; cetak(a[1].x)"),
            ("E0334", "tetap r = &ubah p; tetap a = [&p]; r.x = 4; cetak(a[0].x)"),
            ("E0370", "ubah l: Daftar<&P> = daftar(); jika benar { tetap q = P { x: 2 }; tetap r = &q; l.tambah(r); } cetak(l[0].x)"),
            ("E0370", "ubah l: Daftar<&P> = daftar(); untuk r dalam [&p, &p2] { l.tambah(r) } cetak(l[0].x)"),
        ]),
        (DAFTAR, &[
            ("E0331", "tetap a = [&d, &d]; habis(d); cetak(panjang(a[0]))"),
            ("E0331", "tetap a = [[&d; 2]; 2]; habis(d); cetak(panjang(a[0][0]))"),
            ("E0336", "tetap a = [&d; 2]; d.tambah(3); cetak(panjang(a[0]))"),
            ("E0355", "tetap s = id(&d); d.tambah(3); cetak(s[0])"),
            ("E0355", "tetap s = id(&d); habis(d); cetak(s[0])"),
            ("E0303", "tetap s: [bil] = &d; d.tambah(3); cetak(s[0])"),
            ("E0355", "ubah s = id(&d); jika benar { ubah e: Daftar<bil> = daftar(); e.tambah(5); s = id(&e); } cetak(s[0])"),
            ("E0308", "ubah s = id([1, 2]); s = &d; d.tambah(1); cetak(s[0])"),
            ("E0355", "tetap a: [[bil]; 1] = [id(&d)]; d.tambah(3); cetak(a[0][0])"),
            ("E0355", "tetap s = pil(&d, [1, 2]); d.tambah(3); cetak(s[0])"),
            ("E0355", "tetap r = &d; tetap s = id(r); cetak(s[0])"),
            ("E0370", "ubah s = id([1]); jika benar { tetap e = [7, 8]; s = id(&e); } cetak(s[0])"),
            ("E0331", "ubah l: Daftar<&Daftar<bil>> = daftar(); l.tambah(&d); habis(d); cetak(panjang(l[0]))"),
            ("E0331", "tetap s = S { d: d, n: 1, p: P { x: 1 } }; tetap r = &s.d; habis(s.d); cetak(panjang(r))"),
            ("E0307", "ubah s = S { d: d, n: 1, p: P { x: 1 } }; tetap r = &s.d; s.d = daftar(); cetak(panjang(r))"),
            ("E0303", "ubah s = S { d: d, n: 1, p: P { x: 1 } }; tetap r: [bil] = &s.d; tambah(&ubah s.d, 5); cetak(r[0])"),
            ("E0355", "cetak(id(&d)[0]); d.tambah(1); cetak(panjang(id(&d)))"),
            ("E0336", "untuk x dalam &d { d.tambah(x) }"),
            ("E0331", "untuk x dalam [&d, &d] { habis(d); cetak(panjang(x)) }"),
            ("E0307", "ubah s = S { d: d, n: 1, p: P { x: 1 } }; untuk x dalam &s.d { s.d = daftar(); cetak(x) }"),
            ("E0336", "untuk x dalam [[&d]; 2] { d.tambah(1); cetak(panjang(x[0])) }"),
            ("E0336", "ubah s = S { d: d, n: 1, p: P { x: 1 } }; untuk x dalam s.d { s.d.tambah(x) } cetak(s.n)"),
            ("E0331", "ubah l: Daftar<&Daftar<bil>> = daftar(); tetap r = &d; l.tambah(r); habis(d); cetak(panjang(l[0]))"),
        ]),
        ("", &[
            ("E0307", "ubah a = [1, 2, 3]; untuk x dalam id(&a) { a[2] = 9; cetak(x) }"),
        ]),
        ],
    );
}

#[test]
fn pemegang_pinjaman_yang_sah_tetap_diterima() {
    semua_berjalan(
        "pemegang_sah",
        PEMEGANG,
        &[
        ("ubah d: Daftar<bil> = daftar(); d.tambah(1); untuk i dalam 0..2 { tetap a = [&d; 2]; cetak(panjang(a[1])) } d.tambah(1); cetak(panjang(d))", "1\n1\n2\n"),
        ("ubah p = P { x: 1 }; ubah p2 = P { x: 5 }; f([&p, &p2]); p.x = 3; cetak(p.x)", "1\n3\n"),
        ("ubah p = P { x: 1 }; ubah p2 = P { x: 5 }; tetap a = [&p, &p2]; cetak(a[0].x + a[1].x)", "6\n"),
        ("ubah p = P { x: 1 }; ubah p2 = P { x: 5 }; jika benar { tetap a = [&p, &p2]; cetak(a[0].x) } p.x = 9; cetak(p.x)", "1\n9\n"),
        ("ubah d: Daftar<bil> = daftar(); d.tambah(1); untuk x dalam [&d, &d] { cetak(panjang(x)) } d.tambah(3); cetak(panjang(d))", "1\n1\n2\n"),
        ("ubah d: Daftar<bil> = daftar(); d.tambah(1); ubah s = S { d: d, n: 1, p: P { x: 1 } }; untuk x dalam &s.d { s.n = s.n + x } cetak(s.n)", "2\n"),
        ("ubah p = P { x: 1 }; ubah p2 = P { x: 5 }; ubah l: Daftar<&P> = daftar(); tetap r = &p; untuk i dalam 0..3 { l.tambah(r) } cetak(l[2].x)", "1\n"),
        ("ubah p = P { x: 1 }; ubah p2 = P { x: 5 }; ubah l: Daftar<&P> = daftar(); l.tambah(&p); l.tambah(&p2); cetak(l[0].x + l[1].x)", "6\n"),
        ("ubah p = P { x: 1 }; ubah p2 = P { x: 5 }; ubah l: Daftar<&P> = daftar(); l.tambah(&p); l = daftar(); cetak(panjang(l))", "0\n"),
        ("ubah p = P { x: 1 }; ubah p2 = P { x: 5 }; ubah l: Daftar<&P> = daftar(); tetap rs = [&p, &p2]; untuk i dalam 0..2 { l.tambah(rs[i]) } cetak(l[1].x)", "5\n"),
        ],
    );
}

const MEDAN: &str = r#"
struk T { x: bil, y: bil }
struk S { d: Daftar<bil>, e: Daftar<bil>, t: T, a: [T; 3], n: bil, data: bil }
fungsi habis(d: Daftar<bil>) { cetak(panjang(d)) }
fungsi hs(d: S) { cetak(panjang(d.d)) }
fungsi tb(d: &ubah Daftar<bil>) -> bil { d.tambah(1); kembali 1 }
fungsi du(a: &ubah Daftar<bil>, b: &ubah Daftar<bil>) { a.tambah(1); b.tambah(2) }
fungsi ir(a: &ubah Daftar<bil>, b: [bil]) { a.tambah(1); cetak(b[0]) }
fungsi ss(s: &ubah S) -> bil { s.d.tambah(1); kembali 0 }
fungsi gt(a: &ubah T, b: &T) { a.x = b.y }
fungsi gs(s: &S) -> bil { kembali s.n }
fungsi baru() -> S { kembali S { d: daftar(), e: daftar(), t: T { x: 1, y: 2 }, a: [T { x: 0, y: 0 }; 3], n: 0, data: 0 } }
"#;

const GUDANG: &str = "ubah s = baru(); s.d.tambah(5); ";

#[test]
fn pinjaman_medan_bertabrakan_hanya_bila_jalurnya_bertumpuk() {
    semua_ditolak(
        "medan",
        MEDAN,
        &[
        (GUDANG, &[
            ("E0336", "tetap r = &ubah s.d; s.d.tambah(1); r.tambah(2)"),
            ("E0336", "tetap r = &ubah s.d; cetak(panjang(s.d)); r.tambah(2)"),
            ("E0321", "tetap r = &ubah s.d; hs(s)"),
            ("E0307", "tetap r = &ubah s.d; s = baru(); r.tambah(2)"),
            ("E0307", "tetap r = &ubah s.d; s.d = daftar(); r.tambah(2)"),
            ("E0336", "tetap r = &ubah s.d; habis(s.d)"),
            ("E0334", "tetap r = &ubah s.d; cetak(gs(&s)); r.tambah(2)"),
            ("E0333", "tetap r = &ubah s.d; cetak(ss(&ubah s)); r.tambah(2)"),
            ("E0333", "du(&ubah s.d, &ubah s.d)"),
            ("E0333", "ir(&ubah s.d, &s.d)"),
            ("E0333", "s.d.tambah(ss(&ubah s))"),
            ("E0333", "s.d.tambah(tb(&ubah s.d))"),
            ("E0333", "gt(&ubah s.a[0], &s.a[1])"),
            ("E0336", "untuk x dalam s.d { s.d.tambah(x) }"),
            ("E0336", "untuk x dalam &s.d { s.d.tambah(x) }"),
            ("E0307", "untuk x dalam s.d { s.d = daftar() }"),
            ("E0333", "untuk x dalam s.d { cetak(ss(&ubah s)) }"),
            ("E0307", "untuk x dalam s.d { s = baru() }"),
            ("E0383", "tetap r = &s; r.d.tambah(1)"),
            ("E0332", "tetap r = &s; gt(&ubah r.t, &r.a[0])"),
            ("E0320", "habis(s.d); s.d.tambah(1)"),
            ("E0331", "habis(s.d); tetap r = &ubah s.d; r.tambah(1)"),
            ("E0336", "tetap r = &ubah s; tetap q = &ubah r.d; r.d.tambah(1); q.tambah(1)"),
            ("E0321", "tetap r = &ubah s; tetap q = &ubah r.d; cetak(ss(r)); q.tambah(1)"),
            ("E0336", "tetap r = &ubah s; s.d.tambah(1); r.d.tambah(1)"),
            ("E0336", "tetap r = &ubah s.t; cetak(s.t.x); r.x = 2"),
            ("E0336", "tetap r = &ubah s.t; cetak([s.t][0].x); r.x = 2"),
            ("E0334", "tetap r = &ubah s.d; cetak([gs(&s)][0]); r.tambah(2)"),
            ("E0334", "ubah a = [1, 2]; tetap r = &ubah s.d; cetak(a[gs(&s)]); r.tambah(2)"),
            ("E0336", "tetap r = &ubah s.a; cetak(s.a[0].x); r[0].x = 2"),
            ("E0336", "tetap r = &ubah s.a[0]; cetak(s.a[1].x); r.x = 2"),
            ("E0307", "tetap r = &ubah s.a[0].x; s.a[1] = s.t; cetak(r + 0)"),
            ("E0307", "tetap r = &ubah s.d; jika benar { s.d = daftar() } r.tambah(1)"),
            ("E0333", "s.d.tambah(panjang(s.d) + tb(&ubah s.d))"),
            ("E0336", "tetap k = [&ubah s.d]; s.d.tambah(1); k[0].tambah(1)"),
            ("E0320", "tetap z = s; s.d.tambah(1)"),
        ]),
        ("", &[
            ("E0383", "tetap s = baru(); s.d.tambah(1)"),
            ("E0332", "tetap s = baru(); gt(&ubah s.t, &s.a[0])"),
            ("E0336", "ubah d: Daftar<T> = daftar(); d.tambah(T{x:1,y:1}); tetap r = &ubah d[0]; d.tambah(T{x:1,y:1}); r.x = 2"),
            ("E0336", "ubah d: Daftar<T> = daftar(); d.tambah(T{x:1,y:1}); tetap r = &ubah d[0]; cetak(d[0].x); r.x = 2"),
            ("E0333", "ubah d: Daftar<T> = daftar(); d.tambah(T{x:1,y:1}); gt(&ubah d[0], &d[0])"),
            ("E0301", "baru().d.tambah(1)"),
            ("E0383", "ubah d: Daftar<bil> = daftar(); tetap r = &d; r.tambah(1)"),
        ]),
        ],
    );
}

#[test]
fn medan_berbeda_boleh_dipinjam_bersamaan() {
    semua_berjalan(
        "medan_sah",
        MEDAN,
        &[
        ("ubah s = baru(); s.d.tambah(5); tetap r = &ubah s.d; s.e.tambah(1); s.n = 4; r.tambah(s.n); cetak(s.data)", "0\n"),
        ("ubah s = baru(); s.d.tambah(5); du(&ubah s.d, &ubah s.e); cetak(s.d[1], s.e[0])", "12\n"),
        ("ubah s = baru(); s.d.tambah(5); s.e.tambah(8); ir(&ubah s.d, &s.e)", "8\n"),
        ("ubah s = baru(); s.d.tambah(5); s.d.tambah(tb(&ubah s.e) + panjang(s.d) + s.n); cetak(s.d[1], panjang(s.e))", "21\n"),
        ("ubah s = baru(); s.d.tambah(5); untuk x dalam s.d { s.e.tambah(x); s.n += x } cetak(s.n, panjang(s.e))", "51\n"),
        ("ubah s = baru(); s.d.tambah(5); tetap r = &ubah s; tetap q = &ubah r.d; r.e.tambah(1); q.tambah(1); r.n = 1; cetak(r.data)", "0\n"),
        ("ubah s = baru(); s.d.tambah(5); gt(&ubah s.t, &s.a[1]); gt(&ubah s.a[1], &s.t); cetak(s.t.x, s.a[1].x)", "02\n"),
        ("ubah s = baru(); s.d.tambah(5); habis(s.d); s.d = daftar(); s.d.tambah(1); cetak(panjang(s.d))", "1\n1\n"),
        ("ubah s = baru(); s.d.tambah(5); habis(s.d); s.e.tambah(1); tetap r = &ubah s.e; r.tambah(1); cetak(panjang(r))", "1\n2\n"),
        ("ubah s = baru(); s.d.tambah(5); tetap r = &ubah s.n; s.data = 5; cetak(s.data)", "5\n"),
        ("ubah s = baru(); s.d.tambah(5); s.a[1].x = 5; s.a[s.a[1].y].x = 6; gt(&ubah s.a[s.n], &s.t); cetak(s.a[0].x)", "2\n"),
        ("ubah d: Daftar<bil> = daftar(); tetap r = &ubah d; r.tambah(1); r.sisip(0, 4); r.hapus(1); cetak(r[0], panjang(r))", "41\n"),
        ],
    );
}

#[test]
fn pinjaman_medan_menulis_ke_tempat_aslinya() {
    // Medan, elemen larik, dan elemen `Daftar`, termasuk yang besar (lewat
    // alamat di biner), lewat variabel maupun lewat parameter `&ubah`.
    berjalan(
        "medan_besar",
        r#"
struk Titik { x: bil, y: bil }
struk Dunia { nama: teks, titik: Daftar<Titik>, skor: Daftar<bil>, pusat: Titik, papan: [[bil; 4]; 6], n: bil }
struk Luar { d: Dunia, versi: bil }
fungsi geser(t: &ubah Titik, dx: bil) { t.x += dx; t.y -= dx }
fungsi isi_baris(b: &ubah [bil; 4], v: bil) { untuk i dalam 0..4 { b[i] = v + i } }
fungsi isi_papan(p: &ubah [[bil; 4]; 6]) { untuk i dalam 0..6 { isi_baris(&ubah p[i], i * 10) } }
fungsi catat(d: &ubah Daftar<bil>, v: bil) -> bil { d.tambah(v); kembali panjang(d) }
fungsi langkah(w: &ubah Dunia) -> bil {
    w.skor.tambah(w.n);
    w.n += 1;
    geser(&ubah w.pusat, w.n);
    w.titik.tambah(w.pusat);
    geser(&ubah w.titik[0], 100);
    isi_papan(&ubah w.papan);
    kembali catat(&ubah w.skor, w.n)
}
fungsi dua(a: &ubah Titik, b: &ubah Daftar<bil>, c: &teks) -> bil { a.x = panjang(b); b.tambah(a.x); kembali panjang(c) }
fungsi tukar(a: &ubah Titik, v: Titik) { a.y = v.x; a.x = v.y }
fungsi besar_dua(p: &ubah [[bil; 4]; 6], q: [[bil; 4]; 6]) -> bil { p[0][0] = 999; kembali q[0][0] }
fungsi ubah_t(t: &ubah Titik, w: Luar) -> bil { t.x = 5; kembali 1 }
fungsi baca_t(t: &ubah Titik, w: Titik) -> bil { t.x = 77; kembali w.x }
fungsi utama() {
    ubah w = Dunia { nama: "bumi", titik: daftar(), skor: daftar(), pusat: Titik { x: 1, y: 2 }, papan: [[0; 4]; 6], n: 7 };
    cetak(langkah(&ubah w), langkah(&ubah w));
    w.skor.tambah(panjang(w.skor));
    w.skor.sisip(0, w.skor[1] + 1000);
    w.skor.hapus(1);
    tambah(&ubah w.skor, w.n);
    untuk s dalam w.skor { w.n += s; tulis(s, " ") }
    cetak(w.n);
    untuk t dalam &w.titik { cetak(t.x, ",", t.y) }
    cetak(w.papan[5][3], " ", w.papan[0][0]);
    cetak(dua(&ubah w.pusat, &ubah w.skor, &w.nama), " ", w.pusat.x, " ", panjang(w.skor));
    {
    tetap r = &ubah w.pusat;
    r.x = 42;
    w.n = 3;
    w.skor.tambah(w.n);
    r.y = w.n;
    cetak(r.x, " ", r.y, " ", w.skor[panjang(w.skor) - 1]);
    tetap p = &ubah w.papan[2];
    p[1] = 555;
    cetak(p[1]);
    }
    ubah l = Luar { d: w, versi: 1 };
    l.d.skor.tambah(l.versi);
    geser(&ubah l.d.pusat, l.versi);
    l.versi = langkah(&ubah l.d);
    cetak(l.versi, " ", l.d.pusat.x, " ", l.d.papan[2][1]);
    ubah ts = [Titik { x: 0, y: 0 }; 20];
    untuk i dalam 0..20 { geser(&ubah ts[i], i) }
    cetak(ts[19].x, " ", ts[3].y);
    tukar(&ubah ts[1], ts[19]); cetak(ts[1].x, " ", ts[1].y);
    tukar(&ubah ts[1], ts[1]); cetak(ts[1].x, " ", ts[1].y);
    cetak(besar_dua(&ubah l.d.papan, l.d.papan), " ", l.d.papan[0][0]);
    ubah ds: Daftar<Titik> = daftar(); ds.tambah(ts[2]); ds.tambah(ts[3]);
    geser(&ubah ds[1], 9);
    { tetap e = &ubah ds[0]; e.x = 1234; cetak(e.x); }
    cetak(baca_t(&ubah l.d.pusat, l.d.pusat));
    cetak(ds[0].x, " ", ds[1].x);
}
"#,
        r#"24
1008 8 8 9 4 9 1055
209,-206
18,-15
53 0
4 6 7
42 3 3
555
11 47 21
19 -3
-19 19
19 -19
0 999
1234
47
1234 12
"#,
    );
}

#[test]
fn pinjaman_elemen_dan_penerima_pinjaman() {
    berjalan(
        "elemen",
        r#"
struk T { x: bil, y: bil }
fungsi g(t: &ubah T) { t.x = 1234 }
fungsi idx(n: &ubah bil) -> bil { kembali 1 }
fungsi tumbuh(d: &ubah Daftar<bil>) -> bil { d.tambah(panjang(d)); kembali panjang(d) - 1 }
struk K { a: Daftar<bil>, b: Daftar<bil>, t: [T; 3] }
fungsi kerja(k: &ubah K) -> bil {
    k.a.tambah(tumbuh(&ubah k.b));
    k.a.tambah(tumbuh(&ubah k.b));
    k.b[tumbuh(&ubah k.b)] = 50;
    g(&ubah k.t[k.a[1]]);
    kembali k.t[1].x + k.b[2] + panjang(k.b)
}
fungsi utama() {
    ubah ds: Daftar<T> = daftar(); ds.tambah(T { x: 1, y: 2 }); ds.tambah(T { x: 3, y: 4 });
    { tetap e = &ubah ds[0]; e.x = 9; }
    g(&ubah ds[1]);
    cetak(ds[0].x, " ", ds[1].x);
    ubah k = K { a: daftar(), b: daftar(), t: [T { x: 0, y: 0 }; 3] };
    cetak(kerja(&ubah k));
    untuk i dalam 0..1000 { k.a.tambah(i); k.b.tambah(k.a[i]) }
    ubah s = 0; untuk v dalam k.b { s += v } cetak(s, " ", panjang(k.a));
    tetap rs = [&ubah k.a, &ubah k.b];
    rs[0].tambah(1); rs[1].tambah(2); cetak(panjang(rs[0]), " ", panjang(rs[1]));
}
"#,
        r#"9 1234
1287
497555 1002
1003 1004
"#,
    );
}

#[test]
fn irisan_yang_ditugaskan_ulang() {
    // Literal berisi konstanta boleh disimpan dari blok lebih dalam; yang
    // isinya berubah tiap putaran ditolak (uji berikutnya).
    berjalan(
        "irisan",
        r#"
fungsi id(x: [bil]) -> [bil] { kembali x }
fungsi utama() {
    ubah s: [bil] = [0]; ubah a: [bil] = [9, 7];
    untuk i dalam 0..5 {
        s = a;
        jika i % 2 == 0 { a = [1, -2, 3] } lain { a = id([4; 12]) }
        tetap t: [bil] = [i * 10; 12];
        tulis(s[1], ",", a[2], ",", t[11], " ");
    }
    tetap n = 5;
    a = [n, n + 1]; s = id(a); a = [n * 2];
    cetak(s[1], " ", a[0]);
}
"#,
        r#"7,3,0 -2,4,10 4,3,20 -2,4,30 4,3,40 6 10
"#,
    );
}

#[test]
fn literal_yang_berubah_tidak_disimpan_dari_dalam_loop() {
    // Tempat sementara literalnya satu per letak kode: di biner, putaran
    // berikutnya menulis ulang isi yang masih dipegang `s`. Dulu lolos dan
    // penafsir serta biner mencetak hasil berbeda.
    const AWAL: &str = "ubah s: [bil] = [0]; ubah a: [bil] = [9]; ";
    semua_ditolak(
        "irisan_loop",
        "fungsi id(x: [bil]) -> [bil] { kembali x }\n",
        &[(
            AWAL,
            &[
                (
                    "E0370",
                    "untuk i dalam 0..5 { s = a; a = [i]; cetak(s[0]) }",
                ),
                (
                    "E0370",
                    "untuk i dalam 0..5 { s = a; a = [i; 12]; cetak(s[0]) }",
                ),
                (
                    "E0370",
                    "untuk i dalam 0..5 { s = a; a = id([1, i]); cetak(s[0]) }",
                ),
                (
                    "E0370",
                    "jika benar { tetap t = [1, 2]; a = t; } cetak(a[0])",
                ),
                (
                    "E0370",
                    "jika benar { tetap t: [bil] = [s[0]]; a = t; } cetak(a[0])",
                ),
            ],
        )],
    );
}
