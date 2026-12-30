//! Ruang nama per modul dan impor selektif.
//!
//! Uji acaknya memecah program satu berkas menjadi beberapa berkas dengan gaya
//! impor acak (lihat `umum/pecah.rs`): perilakunya harus tetap sama persis.
//!
//! Sesi panjang:
//!
//! ```text
//! NUSA_MODUL_ITER=500 NUSA_MODUL_BENIH=3 cargo test --release --test modul acak -- --nocapture
//! ```

#[path = "umum/mesin.rs"]
mod mesin;
#[path = "umum/mod.rs"]
mod umum;

use mesin::{jalankan, nusa, semua_mesin, teks};
use std::path::PathBuf;
use std::process::Output;

/// Tulis semua berkas ke direktori kosong; hasilnya jalur berkas pertama.
fn tulis(nama: &str, berkas: &[(&str, &str)]) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("modul")
        .join(nama);
    let _ = std::fs::remove_dir_all(&d);
    for (b, isi) in berkas {
        let f = d.join(format!("{b}.ns"));
        std::fs::create_dir_all(f.parent().unwrap()).unwrap();
        std::fs::write(f, isi).unwrap();
    }
    d.join(format!("{}.ns", berkas[0].0))
}

fn berjalan(nama: &str, berkas: &[(&str, &str)], harap: &str) {
    let f = tulis(nama, berkas);
    for m in semua_mesin(&f) {
        let o = m.jalan(b"");
        let galat = teks(&o.stderr);
        assert_eq!(teks(&o.stdout), harap, "{}\n{galat}", m.nama);
        assert!(o.status.success(), "{}: {galat}", m.nama);
    }
}

/// Tepat satu galat berkode `kode` yang memuat semua `memuat`.
fn ditolak(nama: &str, berkas: &[(&str, &str)], kode: &str, memuat: &[&str]) {
    let f = tulis(nama, berkas);
    let o = nusa(&["periksa", f.to_str().unwrap()]);
    let galat = teks(&o.stderr);
    assert_eq!(o.status.code(), Some(1), "{nama}: {galat}");
    let banyak = galat.lines().filter(|l| l.starts_with("galat[")).count();
    assert_eq!(banyak, 1, "{nama}: {galat}");
    for m in memuat
        .iter()
        .copied()
        .chain([format!("galat[{kode}]").as_str()])
    {
        assert!(galat.contains(m), "{nama}: `{m}` tidak ada di:\n{galat}");
    }
}

const GEOMETRI: &str = "\
jenis Panjang = pecah;
struk Titik { x: Panjang, y: Panjang }
enumerasi Bentuk { Lingkaran(Titik, Panjang), Kotak(Titik, Titik), Hampa }
fungsi luas(b: &Bentuk) -> Panjang {
    cocok b {
        kasus Bentuk::Lingkaran(_, r) { kembali 3.0 * r * r }
        kasus Kotak(a, c) { kembali (c.x - a.x) * (c.y - a.y) }
        kasus Hampa { kembali 0.0 }
    }
}
fungsi asal() -> Titik { kembali Titik { x: 0.0, y: 0.0 } }
fungsi utama() { cetak(\"geometri sendiri\") }
";

const WARNA: &str = "\
enumerasi Warna { Merah, Campuran(bil, teks) }
struk Titik { nama: teks, warna: Warna }
fungsi luas(n: bil) -> bil { kembali n * 100 }
fungsi asal() -> Titik { kembali Titik { nama: \"asal\", warna: Warna::Merah } }
";

#[test]
fn nama_sama_di_banyak_berkas_tidak_tertukar() {
    let utama = r#"
impor "geometri"
impor Warna, luas sebagai luas_warna dari "dasar/warna"
impor "dasar/warna" sebagai w

struk Titik { n: bil }
jenis T = geometri::Titik;
enumerasi Bentuk { A, B }
fungsi luas(n: bil) -> bil { kembali n + 1 }

fungsi sebut(b: geometri::Bentuk) -> teks {
    kembali cocok b {
        kasus geometri::Bentuk::Lingkaran(p, r) { "lingkaran {p.x} {r}" }
        kasus Kotak(_, _) { "kotak" }
        lainnya { "hampa" }
    }
}

fungsi utama() -> bil {
    tetap p = T { x: 1.0, y: 2.0 };
    tetap q = geometri::Titik { x: 4.0, y: 6.5 };
    tetap k = geometri::Bentuk::Kotak(p, q);
    cetak(luas(1), " ", luas_warna(2), " ", w::luas(3), " {geometri::luas(&k)}")
    cetak(sebut(k), " ", sebut(geometri::Bentuk::Lingkaran(q, 0.5)), " ", Bentuk::B)
    ubah t = w::Titik { nama: "t", warna: Warna::Campuran(7, "hijau") };
    cetak(t.warna, " ", t == w::asal(), " ", t.warna == w::Warna::Campuran(7, "hijau"))
    t = w::asal();
    cetak(t.nama, " ", Titik { n: 5 }.n, " ", asal().x)
    ubah d: Daftar<w::Titik> = daftar();
    d.tambah(t);
    d.tambah(w::Titik { nama: "akhir", warna: w::Warna::Merah });
    cetak(d[1].nama, " ", d.panjang(), " ", d[0] == t)
    geometri::utama()
    kembali 0
}
"#;
    berjalan(
        "campur",
        &[
            ("utama", utama),
            ("geometri", GEOMETRI),
            ("dasar/warna", WARNA),
        ],
        "2 200 300 13.5\nkotak lingkaran 4 0.5 B\nCampuran salah benar\nasal 5 0\nakhir 2 benar\ngeometri sendiri\n",
    );
}

/// Nama modul boleh membentuk nama yang mirip nama buatan kompiler.
#[test]
fn nama_modul_tidak_bertabrakan_dengan_nama_buatan() {
    let urut = "struk n_tk { a: Daftar<teks> }\nstruk a2_n_tk { b: Daftar<teks> }\nenumerasi E0 { K(teks), L }\n\
        fungsi baru(t: teks) -> n_tk { ubah a: Daftar<teks> = daftar(); a.tambah(t + \"!\"); kembali n_tk { a: a } }\n";
    let teks_ = "struk lepas { t: teks }\nstruk tahan { t: teks, u: teks }\nfungsi gabung(l: lepas) -> tahan { kembali tahan { t: l.t + \"1\", u: l.t + \"2\" } }\n";
    let sama = "struk urut { t: teks }\nenumerasi teks_ { K(teks) }\n";
    let utama = r#"
impor "urut"
impor "teks_"
impor "sama"
struk urut { n: bil }
struk n_tk { t: [teks; 2] }
enumerasi E { K(n_tk), L(urut::n_tk), M(sama::urut) }
fungsi utama() {
    tetap a = urut::baru("a" + "b");
    tetap b = n_tk { t: ["x" + "y", "z"] };
    tetap c = gabung(lepas { t: "t" + "u" });
    cetak(a.a[0], b.t[0], c.t, c.u, urut { n: 3 }.n)
    ubah e: Daftar<teks> = daftar();
    untuk i dalam 0..3 {
        ubah x = E::K(b);
        jika i == 1 { x = E::L(urut::baru("{i}")) }
        jika i == 2 { x = E::M(sama::urut { t: "m{i}" }) }
        cocok x {
            kasus K(p) { e.tambah(p.t[1] + "k") }
            kasus L(p) { e.tambah(p.a[0]) }
            kasus M(p) { e.tambah(p.t) }
        }
    }
    cetak(e[0], e[1], e[2], sama::teks_::K("q") == sama::teks_::K("q"), urut::E0::K("a") == urut::E0::L)
}
"#;
    berjalan(
        "mirip",
        &[
            ("utama", utama),
            ("urut", urut),
            ("teks_", teks_),
            ("sama", sama),
        ],
        "ab!xytu1tu23\nzk1!m2benarsalah\n",
    );
}

#[test]
fn impor_melingkar_dan_berlian() {
    let genap = "impor \"ganjil\"\nimpor \"dasar\"\nfungsi genap(n: bil) -> log { jika n == nol() { kembali benar } kembali ganjil(n - 1) }\n";
    let ganjil = "impor \"genap\" sebagai g\nimpor nol dari \"dasar\"\nimpor \"ganjil\" sebagai diri\nfungsi ganjil(n: bil) -> log { jika n == nol() { kembali salah } kembali g::genap(n - 1) }\nfungsi dua() -> log { kembali diri::ganjil(2) }\n";
    let dasar = "impor judul dari \"utama\"\nfungsi nol() -> bil { kembali 0 }\nfungsi sebut() -> teks { kembali judul() }\n";
    berjalan(
        "melingkar",
        &[
            (
                "utama",
                "impor \"genap\"\nimpor \"ganjil\"\nimpor sebut dari \"dasar\"\nfungsi judul() -> teks { kembali \"judul\" }\nfungsi utama() { cetak(genap(10), ganjil(10), dua(), sebut()) }\n",
            ),
            ("genap", genap),
            ("ganjil", ganjil),
            ("dasar", dasar),
        ],
        "benarsalahsalahjudul\n",
    );
}

#[test]
fn alias_lintas_modul() {
    berjalan(
        "alias",
        &[
            (
                "utama",
                "impor \"tipe\"\njenis B = tipe::Baris;\njenis W = Arah;\nfungsi jumlah(b: B, p: tipe::Pinjam) -> bil { kembali b[0] + b[1] + p.v }\n\
                 fungsi utama() { tetap k = Kotak { v: 5 }; tetap l = K2 { v: 1 }; cetak(jumlah([1, 2], &k), l.v, W::Timur, tipe::A3::Barat) }\n",
            ),
            (
                "tipe",
                "jenis Baris = [Isi; 2];\njenis Isi = bil;\nstruk Kotak { v: Isi }\njenis K2 = K1;\njenis K1 = Kotak;\njenis Pinjam = &K2;\nenumerasi Arah { Timur, Barat }\njenis A3 = Arah;\n",
            ),
        ],
        "81TimurBarat\n",
    );
}

#[test]
fn galat_modul_jelas_dan_tunggal() {
    let a = "impor \"b\"\nstruk Titik { x: bil }\nenumerasi Arah { Utara, Selatan }\njenis Angka = bil;\nfungsi luas(t: Titik) -> bil { kembali t.x }\nfungsi sama() -> bil { kembali 1 }\n";
    let b = "fungsi sama() -> bil { kembali 2 }\nfungsi khusus() -> bil { kembali 3 }\nstruk Rahasia { r: bil }\n";
    let kasus: &[(&str, &str, &[&str])] = &[
        // Rancu hanya bila dipakai, dan dilaporkan sekali per nama.
        (
            "impor \"a\"\nimpor \"b\"\nfungsi utama() { cetak(sama(), sama()) }",
            "E0215",
            &["fungsi `sama` ada di modul `a` dan `b`", "`a::sama`"],
        ),
        (
            "impor \"b\"\nimpor \"lib/b\"\nfungsi utama() { cetak(b::sama()) }",
            "E0215",
            &["lebih dari satu modul bernama `b`", "sebagai nama"],
        ),
        (
            "impor \"a\"\nfungsi utama() { cetak(a::luass(1)) }",
            "E0216",
            &["modul `a` tidak punya fungsi `luass`", "`a::luas`"],
        ),
        (
            "impor \"a\"\nfungsi utama() { cetak(a::sama) }",
            "E0356",
            &["tipe `fungsi() -> bil`", "panggil dengan `(…)`"],
        ),
        (
            "impor \"a\"\nfungsi utama() { cetak(a::Titik(1)) }",
            "E0216",
            &["`a::Titik` adalah struk", "`a::Titik { … }`"],
        ),
        (
            "impor \"a\"\nfungsi utama() { cetak(a::Arah) }",
            "E0216",
            &["`a::Arah` adalah enumerasi", "`a::Arah::Varian`"],
        ),
        (
            "impor \"a\"\nfungsi f(x: a::sama) {}\nfungsi utama() {}",
            "E0216",
            &["`a::sama` adalah fungsi"],
        ),
        (
            "impor zzz dari \"a\"\nfungsi utama() {}",
            "E0216",
            &[
                "modul `a` tidak punya `zzz`",
                "isinya: luas, sama, Titik, Arah, Angka",
            ],
        ),
        (
            "impor luaz dari \"a\"\nfungsi utama() {}",
            "E0216",
            &["mungkin maksud Anda `luas`?"],
        ),
        (
            "impor khusus dari \"a\"\nfungsi utama() {}",
            "E0216",
            &["`khusus` ada di modul `b`; tulis `impor \"b\"`"],
        ),
        (
            "impor \"a\"\nfungsi utama() { cetak(b::khusus()) }",
            "E0217",
            &["modul `b` belum diimpor", "tulis `impor \"b\"`"],
        ),
        (
            "impor \"a\"\nfungsi utama() { cetak(b::Rahasia) }",
            "E0217",
            &["modul `b` belum diimpor"],
        ),
        (
            "impor \"a\" sebagai z\nfungsi utama() { cetak(a::sama()) }",
            "E0217",
            &["di berkas ini modul itu bernama `z`"],
        ),
        (
            "fungsi f(x: jauh::Titik) {}\nfungsi utama() {}",
            "E0217",
            &["modul `jauh` belum diimpor", "`impor \"jauh\"`"],
        ),
        (
            "impor sama dari \"a\"\nimpor sama dari \"b\"\nfungsi utama() {}",
            "E0218",
            &["`sama` sudah diimpor dari modul `a`", "`sama sebagai …`"],
        ),
        (
            "impor sama dari \"a\"\nfungsi sama() {}\nfungsi utama() {}",
            "E0218",
            &["fungsi `sama` sudah dideklarasikan di berkas ini"],
        ),
        (
            "impor \"a\" sebagai z\nimpor \"b\" sebagai z\nfungsi utama() {}",
            "E0218",
            &["`z` sudah menjadi nama modul `a`"],
        ),
        (
            "impor \"a\" sebagai Z\nstruk Z { x: bil }\nfungsi utama() {}",
            "E0218",
            &["`Z` sudah menjadi nama tipe"],
        ),
        // Impor tidak menular: nama milik `b` tidak ikut lewat `a`.
        (
            "impor \"a\"\nfungsi utama() { cetak(khusus()) }",
            "E0219",
            &["fungsi `khusus` belum diimpor", "tulis `impor \"b\"`"],
        ),
        (
            "impor \"a\" sebagai z\nfungsi f(x: Titik) {}\nfungsi utama() {}",
            "E0219",
            &["tipe `Titik` milik modul `a`", "tulis `z::Titik`"],
        ),
        (
            "impor sama sebagai cetak dari \"a\"\nfungsi utama() {}",
            "E0209",
            &["`cetak` adalah fungsi bawaan"],
        ),
        (
            "impor Titik sebagai bil dari \"a\"\nfungsi utama() {}",
            "E0209",
            &["`bil` adalah tipe bawaan"],
        ),
        (
            "impor \"a\"\nfungsi utama() { cetak(a.sama()) }",
            "E0323",
            &["`a` adalah modul, bukan nilai", "tulis `sama(…)`"],
        ),
        // Pesan pemeriksa memakai nama seperti yang ditulis berkas ini.
        (
            "impor \"a\" sebagai z\nfungsi utama() { cetak(z::luas(1)) }",
            "E0355",
            &["`z::luas` bertipe `bil`, diharapkan `z::Titik`"],
        ),
        (
            "impor luas sebagai l, Titik sebagai T dari \"a\"\nfungsi utama() { cetak(l(1)) }",
            "E0355",
            &["`l` bertipe `bil`, diharapkan `T`"],
        ),
        (
            "impor \"a\"\nfungsi utama() { cetak(luas(1)) }",
            "E0355",
            &["`luas` bertipe `bil`, diharapkan `Titik`"],
        ),
        (
            "impor \"a\"\nstruk Titik { q: bil }\nfungsi utama() { cetak(luas(Titik { q: 1 })) }",
            "E0355",
            &["`luas` bertipe `Titik`, diharapkan `a::Titik`"],
        ),
        (
            "impor a\nfungsi utama() {}",
            "E0103",
            &["tanda kutip: `impor \"a\"`"],
        ),
        (
            "impor { luas } dari \"a\"\nfungsi utama() {}",
            "E0103",
            &["impor luas, Titik dari"],
        ),
        (
            "dari \"a\" impor luas\nfungsi utama() {}",
            "E0103",
            &["`dari` ditulis setelah nama"],
        ),
        (
            "impor \"a\" sebagai struk\nfungsi utama() {}",
            "E0102",
            &["`struk` adalah kata kunci"],
        ),
        (
            "jenis A = Daftar<B>;\njenis B = A;\nfungsi utama() {}",
            "E0204",
            &["`jenis A` merujuk dirinya sendiri"],
        ),
        (
            "jenis A = Takada;\nfungsi utama() {}",
            "E0203",
            &["`jenis A` merujuk tipe `Takada`"],
        ),
        (
            "jenis A = bil;\nstruk A { x: bil }\nfungsi utama() {}",
            "E0201",
            &["tipe `A` dideklarasikan dua kali"],
        ),
        (
            "struk teks { x: bil }\nfungsi utama() {}",
            "E0209",
            &["`teks` adalah tipe bawaan"],
        ),
    ];
    for (i, (isi, kode, memuat)) in kasus.iter().enumerate() {
        let berkas = [("u", *isi), ("a", a), ("b", b), ("lib/b", b)];
        ditolak(&format!("galat{i}"), &berkas, kode, memuat);
    }
}

/// Modul tanpa `utama` dapat diperiksa sendirian, tetapi tidak dijalankan.
#[test]
fn modul_diperiksa_sendirian() {
    let a = "fungsi dua(x: bil) -> bil { kembali x * 2 }\n";
    let f = tulis("sendiri", &[("a", a)]);
    let jalur = f.to_str().unwrap();
    let o = nusa(&["periksa", jalur]);
    assert!(o.status.success(), "{}", teks(&o.stderr));
    assert!(teks(&o.stdout).contains("modul tanpa `utama`"));
    for perintah in ["jalan", "ir"] {
        let o = nusa(&[perintah, jalur]);
        assert_eq!(o.status.code(), Some(1));
        assert!(teks(&o.stderr).contains("E0212"), "{}", teks(&o.stderr));
    }
}

/// Galat di dalam modul memakai nama tanpa awalan, dan menunjuk berkasnya.
#[test]
fn galat_di_dalam_modul() {
    let a =
        "struk Titik { x: bil }\nfungsi cetak() {}\n\nfungsi luas(t: Titik) -> bil { kembali t }\n";
    let f = tulis(
        "dalam",
        &[("u", "impor \"a\"\nfungsi utama() {}\n"), ("a", a)],
    );
    let galat = teks(&nusa(&["periksa", f.to_str().unwrap()]).stderr);
    assert!(galat.contains("`cetak` adalah fungsi bawaan"), "{galat}");
    assert!(galat.contains("a.ns:4:"), "{galat}");
    assert!(galat.contains("`Titik`"), "{galat}");
    assert!(!galat.contains("a::"), "{galat}");
}

#[test]
fn galat_runtime_menyebut_berkas_modul() {
    let utama = r#"
impor "sub/bahaya"
fungsi utama() {
    ubah d: Daftar<bil> = daftar();
    d.tambah(4);
    cocok argumen()[0] {
        kasus "bagi" { cetak(bagi(3, 0)) }
        kasus "cek" { cek(-2) }
        kasus "baca" { cetak(baca("/tidak/ada")) }
        kasus "isi" { cetak(isi(&d, 7)) }
        lainnya { cetak(d[3]) }
    }
}
"#;
    let bahaya = "fungsi bagi(a: bil, b: bil) -> bil {\n    kembali a / b\n}\n\
        fungsi cek(a: bil) { tegas a > 0, \"a = {a}\" }\n\
        fungsi baca(j: teks) -> teks { kembali baca_berkas(j) }\n\
        fungsi isi(d: &Daftar<bil>, i: bil) -> bil { kembali d[i] }\n";
    let f = tulis("runtime", &[("utama", utama), ("sub/bahaya", bahaya)]);
    let kasus = [
        ("bagi", "pembagian dengan nol pada baris 2 (sub/bahaya.ns)"),
        ("cek", "`tegas` gagal pada baris 4 (sub/bahaya.ns): a = -2"),
        (
            "baca",
            "berkas `/tidak/ada` tidak bisa dibaca (tidak ditemukan) pada baris 5 (sub/bahaya.ns)",
        ),
        ("isi", "indeks di luar batas pada baris 6 (sub/bahaya.ns)"),
        ("lain", "indeks di luar batas pada baris 11"),
    ];
    for m in semua_mesin(&f) {
        for (arg, harap) in kasus {
            let o = m.jalan_argumen(&[arg], b"");
            // ASan ikut melaporkan memori yang belum dilepas saat berhenti.
            let galat = teks(&o.stderr);
            let baris = galat.lines().next().unwrap_or("");
            assert_eq!(baris, format!("Nusa: {harap}"), "{}", m.nama);
            assert!(!o.status.success(), "{}", m.nama);
        }
    }
}

#[test]
fn repl_mengimpor_modul() {
    let f = tulis("repl", &[("geometri", GEOMETRI)]);
    let masukan = "impor \"geometri\"\ntetap k = Bentuk::Kotak(asal(), Titik { x: 2.0, y: 3.0 })\n\
        luas(&k)\nimpor tidak_ada dari \"geometri\"\nimpor luas sebagai l dari \"geometri\"\nl(&k)\ngeometri::luas(&k)\nluas(3)\n";
    let program = PathBuf::from(env!("CARGO_BIN_EXE_nusa"));
    let o: Output = std::process::Command::new("sh")
        .arg("-c")
        .arg("cd \"$1\" && printf '%s' \"$2\" | \"$3\" repl")
        .arg("sh")
        .args([f.parent().unwrap().as_os_str(), masukan.as_ref()])
        .arg(&program)
        .env("NO_COLOR", "1")
        .output()
        .unwrap();
    let keluar = teks(&o.stdout);
    let galat = teks(&o.stderr);
    assert_eq!(
        keluar, "ok: modul `geometri`\n6.0\nok: modul `geometri`\n6.0\n6.0\n",
        "{galat}"
    );
    assert_eq!(galat.matches("galat[").count(), 2, "{galat}");
    assert!(
        galat.contains("E0216") && galat.contains("E0355"),
        "{galat}"
    );
}

#[test]
fn verifikasi_melihat_kontrak_modul() {
    if !nusa(&["alat"]).status.success() || !ada_z3() {
        eprintln!("dilewati: z3 tidak tersedia");
        return;
    }
    let a = "fungsi batas(n: bil) -> bil perlu n > 0 jamin hasil >= 1 { kembali n }\n";
    let u = "impor \"a\"\nimpor batas sebagai b dari \"a\"\nfungsi batas(n: bil) -> bil { kembali n }\n\
        fungsi pakai() -> bil jamin hasil >= 1 { kembali a::batas(5) }\nfungsi salah_(n: bil) -> bil { kembali b(n) }\nfungsi utama() { cetak(pakai()) }\n";
    let f = tulis("bukti", &[("u", u), ("a", a)]);
    let o = nusa(&["bukti", f.to_str().unwrap()]);
    let keluar = teks(&o.stdout);
    for harap in ["[ok] a::batas", "[ok] pakai", "[!!] salah_"] {
        assert!(keluar.contains(harap), "{harap}: {keluar}");
    }
}

fn ada_z3() -> bool {
    let o = std::process::Command::new("z3").arg("--version").output();
    o.is_ok_and(|o| o.status.success())
}

#[path = "umum/pecah.rs"]
mod pecah;

/// Galat runtime tanpa letaknya: nomor baris berubah saat program dipecah.
fn perilaku(o: &Output, letak: bool) -> (Option<i32>, String, Vec<String>) {
    let galat = teks(&o.stderr);
    let galat = galat.lines().filter(|l| l.starts_with("Nusa:"));
    let bersih = |l: &str| {
        let Some((awal, sisa)) = l.split_once(" pada baris ").filter(|_| !letak) else {
            return l.to_string();
        };
        let sisa = sisa.trim_start_matches(|c: char| c.is_ascii_digit());
        let sisa = match sisa.strip_prefix(" (") {
            Some(s) => s.split_once(')').map_or("", |s| s.1),
            None => sisa,
        };
        format!("{awal}{sisa}")
    };
    (
        o.status.code(),
        teks(&o.stdout),
        galat.map(bersih).collect(),
    )
}

#[test]
fn program_acak_yang_dipecah_tetap_sama() {
    let angka = |nama: &str, bawaan: u64| {
        let v = std::env::var(nama).ok();
        v.and_then(|v| v.parse().ok()).unwrap_or(bawaan)
    };
    let iterasi = angka("NUSA_MODUL_ITER", 12);
    let benih = angka("NUSA_MODUL_BENIH", 7);
    let mut r = umum::Acak::baru(benih);
    let program = PathBuf::from(env!("CARGO_BIN_EXE_nusa"));
    let (mut sah, mut biner) = (0, 0);
    for k in 0..iterasi {
        let src = umum::program(&mut r);
        let masukan = umum::masukan(&mut r);
        let berkas = pecah::pecah(&mut r, &src);
        let mut semua = vec![("satu", src.as_str())];
        semua.extend(berkas.iter().map(|(n, i)| (n.as_str(), i.as_str())));
        let satu = tulis(&format!("acak{benih}-{k}"), &semua);
        let banyak = satu.with_file_name("utama.ns");
        let tujuan = satu.with_file_name("tujuan");
        let tujuan = tujuan.to_str().unwrap();
        let jalan = |f: &PathBuf| {
            let _ = std::fs::remove_file(tujuan);
            let f = f.to_str().unwrap();
            let mut args = vec!["jalan", "--boleh-takaman", f, "--", tujuan];
            args.extend(umum::ARGUMEN);
            let o = jalankan(&program, &args, &masukan);
            (o, std::fs::read(tujuan).ok())
        };
        let periksa = |f: &PathBuf| nusa(&["periksa", "--boleh-takaman", f.to_str().unwrap()]);
        let (a, b) = (periksa(&satu), periksa(&banyak));
        assert_eq!(
            a.status.code(),
            b.status.code(),
            "{}\n{}{}",
            banyak.display(),
            teks(&a.stderr),
            teks(&b.stderr)
        );
        if !a.status.success() {
            continue;
        }
        sah += 1;
        let (a, tertulis_a) = jalan(&satu);
        let (b, tertulis_b) = jalan(&banyak);
        let di = banyak.display();
        assert_eq!(perilaku(&a, false), perilaku(&b, false), "{di}");
        assert_eq!(tertulis_a, tertulis_b, "{di}");
        // Binernya cukup sebagian: tahap sesudah penggabungan sama saja.
        if k % 3 == 0 {
            let f = banyak.with_extension("biner");
            let args = ["bangun", "--boleh-takaman", banyak.to_str().unwrap(), "-o"];
            let o = nusa(&[&args[..], &[f.to_str().unwrap()]].concat());
            if teks(&o.stderr).contains("tidak ditemukan") {
                continue; // tanpa perakit
            }
            assert!(o.status.success(), "{di}: {}", teks(&o.stderr));
            let _ = std::fs::remove_file(tujuan);
            let args: Vec<&str> = std::iter::once(tujuan).chain(umum::ARGUMEN).collect();
            let c = jalankan(&f, &args, &masukan);
            assert_eq!(perilaku(&b, true), perilaku(&c, true), "{di}");
            assert_eq!(tertulis_b, std::fs::read(tujuan).ok(), "{di}");
            biner += 1;
        }
    }
    eprintln!("modul: {iterasi} program, {sah} sah, {biner} juga lewat biner");
    assert!(
        sah * 10 >= iterasi * 9,
        "generator menghasilkan {sah}/{iterasi} program sah"
    );
}
