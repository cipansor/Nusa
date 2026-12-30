//! Menulis berkas (`tulis_berkas`, `tambah_berkas`, `bisa_tulis`) dan argumen
//! baris perintah (`argumen`). Penafsir, biner, dan biner ASan harus sama,
//! termasuk isi berkas yang ditinggalkannya.

#[path = "umum/mesin.rs"]
mod mesin;

use mesin::{jalankan, nusa, semua_mesin, teks, tulis};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

const NUSA: &str = env!("CARGO_BIN_EXE_nusa");

/// Direktori kosong khusus satu uji.
fn direktori(nama: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("berkas")
        .join(format!("d_{nama}"));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn isi_direktori(d: &Path) -> Vec<String> {
    let mut semua: Vec<String> = std::fs::read_dir(d)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    semua.sort();
    semua
}

#[test]
fn argumen_sama_di_semua_mesin() {
    let f = tulis(
        "berkas",
        "argumen",
        "fungsi utama() { tetap a = argumen(); cetak(panjang(a)); untuk x dalam a { cetak(panjang(x), \":\", x) } jika panjang(a) > 1 { tetap b = a[1]; cetak(b + b, argumen()[0] == a[0]) } }\n",
    );
    let kasus: [&[&str]; 5] = [
        &[],
        &[""],
        &["satu", "dua tiga", "", "-5", "-x", "--senyap", "--", "--"],
        &["é\n", "*", "$HOME", "a\"b'c\\"],
        &["--bantuan", "x.ns"],
    ];
    for args in kasus {
        let mut harap = format!("{}\n", args.len());
        for a in args {
            harap += &format!("{}:{a}\n", a.len());
        }
        if let [_, b, ..] = args {
            harap += &format!("{b}{b}benar\n");
        }
        for m in semua_mesin(&f) {
            let o = m.jalan_argumen(args, b"");
            assert_eq!(teks(&o.stdout), harap, "{}: {}", m.nama, teks(&o.stderr));
            assert!(o.status.success(), "{}: {}", m.nama, teks(&o.stderr));
        }
    }
    // Byte yang bukan UTF-8 sampai apa adanya.
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::ffi::OsStrExt;
        let aneh = [std::ffi::OsStr::from_bytes(b"\xff\xfeA")];
        for m in semua_mesin(&f) {
            let o = m.jalan_argumen(&aneh, b"");
            assert_eq!(o.stdout, b"1\n3:\xff\xfeA\n", "{}", m.nama);
        }
    }
    // Cara lain menjalankan program meneruskan argumennya juga.
    let jalur = f.to_str().unwrap();
    for (args, harap) in [
        (vec![jalur, "a", "-5"], "2\n1:a\n2:-5\n-5-5benar\n"),
        (vec!["--senyap", jalur, "--", "--senyap"], "1\n8:--senyap\n"),
        (
            vec!["-e", "cetak(argumen().gabung(\"+\"))", "a", "b"],
            "a+b\n",
        ),
        (vec!["-e", "panjang(argumen())"], "0\n"),
    ] {
        let o = nusa(&args);
        assert_eq!(teks(&o.stdout), harap, "{args:?}: {}", teks(&o.stderr));
    }
    if semua_mesin(&f).len() > 1 {
        let o = nusa(&["jalankan", jalur, "p", "--", "-q"]);
        assert_eq!(
            teks(&o.stdout),
            "2\n1:p\n2:-q\n-q-qbenar\n",
            "{}",
            teks(&o.stderr)
        );
    }
    // Opsi yang salah ketik tidak diam-diam menjadi argumen program.
    let o = nusa(&[jalur, "--boleh-takamn"]);
    assert!(!o.status.success() && teks(&o.stderr).contains("--boleh-takaman"));
}

/// Isi berkas akhirnya persis seperti yang ditulis, berapa pun ukurannya.
#[test]
fn isi_yang_ditulis_utuh() {
    let d = direktori("utuh");
    let f = tulis(
        "berkas",
        "utuh",
        r#"
fungsi simpan(jalur: teks, isi: teks) -> bil {
    tulis_berkas(jalur, isi)
    kembali panjang(baca_berkas(jalur))
}
fungsi utama() {
    tetap a = argumen();
    tetap asal = baca_berkas(a[0]);
    tetap j = a[1];
    cetak(bisa_baca(j), bisa_tulis(j), bisa_baca(j))
    cetak(simpan(j, asal), simpan(j, asal + asal), simpan(j, ""), bisa_baca(j))
    tambah_berkas(j, asal)
    tambah_berkas(j, '\0')
    untuk i dalam 0..3 { tambah_berkas(j, "{i};") }
    cetak(baca_berkas(j) == asal + '\0' + "0;1;2;", bisa_tulis(j))
    // Membaca berkas yang sama di dalam argumennya sudah selesai lebih dulu.
    tulis_berkas(j, baca_berkas(j)[1..])
}
"#,
    );
    let asal = d.join("asal");
    let semua: Vec<u8> = (0..300_000u32).map(|i| (i * 7 + i / 256) as u8).collect();
    for n in [1usize, 2, 4095, 4096, 4097, 65536, 300_000] {
        let isi = &semua[..n];
        std::fs::write(&asal, isi).unwrap();
        let mut harap = isi.to_vec();
        harap.extend_from_slice(b"\x000;1;2;");
        for (k, m) in semua_mesin(&f).iter().enumerate() {
            let j = d.join(format!("hasil{n}-{k}"));
            let o = m.jalan_argumen(&[&asal, &j], b"");
            assert_eq!(
                teks(&o.stdout),
                format!("salahbenarsalah\n{n}{}0benar\nbenarbenar\n", 2 * n),
                "{}: {}",
                m.nama,
                teks(&o.stderr)
            );
            assert!(o.status.success(), "{}: {}", m.nama, teks(&o.stderr));
            assert!(std::fs::read(&j).unwrap() == harap[1..], "{} {n}", m.nama);
        }
    }
}

#[test]
fn kegagalan_menulis_sama_di_semua_mesin() {
    let d = direktori("gagal");
    std::fs::write(d.join("ada"), "isi").unwrap();
    let dir = d.display();
    let panjang = "p".repeat(300);
    let mut kasus = vec![
        (
            format!("{dir}/x/y"),
            "direktorinya tidak ditemukan".to_string(),
        ),
        (
            format!("{dir}/ada/y"),
            "direktorinya tidak ditemukan".into(),
        ),
        (format!("{dir}"), "itu direktori".into()),
        (format!("{dir}/x/"), "itu direktori".into()),
        (String::new(), "nama tidak sah".into()),
        (format!("{dir}/a\\0b"), "nama tidak sah".into()),
        (format!("{dir}/{panjang}"), "nama terlalu panjang".into()),
        (panjang.repeat(20), "nama terlalu panjang".into()),
    ];
    if cfg!(not(target_os = "linux")) {
        // `x/` yang belum ada dilaporkan berbeda oleh sistem lain.
        kasus.remove(3);
    }
    for (i, (jalur, sebab)) in kasus.iter().enumerate() {
        for fungsi in ["tulis_berkas", "tambah_berkas"] {
            let f = tulis(
                "berkas",
                &format!("gagal{i}_{fungsi}"),
                &format!("fungsi utama() {{\n  cetak(\"mulai\", bisa_tulis(\"{jalur}\"))\n  {fungsi}(\"{jalur}\", \"baru\")\n  cetak(\"lolos\")\n}}\n"),
            );
            for m in semua_mesin(&f) {
                let o = m.jalan(b"");
                let galat = teks(&o.stderr);
                assert_eq!(teks(&o.stdout), "mulaisalah\n", "{}: {jalur}", m.nama);
                assert!(!o.status.success(), "{}: {jalur}", m.nama);
                let baris = galat.lines().next().unwrap_or("");
                assert!(
                    baris.starts_with("Nusa: berkas `")
                        && baris.ends_with(&format!("` tidak bisa ditulis ({sebab}) pada baris 3")),
                    "{}: {jalur}: {galat}",
                    m.nama
                );
            }
        }
    }
    assert_eq!(isi_direktori(&d), ["ada"]);
    assert_eq!(std::fs::read(d.join("ada")).unwrap(), b"isi");
}

/// Penyimpanan penuh dan izin yang kurang, sejauh sistem uji mengizinkannya.
#[cfg(target_os = "linux")]
#[test]
fn penyimpanan_penuh_dan_akses_ditolak() {
    use std::os::unix::fs::PermissionsExt;
    let f = tulis(
        "berkas",
        "sebab",
        "fungsi utama() { tetap j = argumen()[0]; cetak(bisa_tulis(j)); tambah_berkas(j, \"x\") }\n",
    );
    let d = direktori("izin");
    std::fs::write(d.join("kunci"), "isi").unwrap();
    std::fs::set_permissions(d.join("kunci"), PermissionsExt::from_mode(0o444)).unwrap();
    std::fs::set_permissions(&d, PermissionsExt::from_mode(0o555)).unwrap();
    // Untuk root semua izin terbuka, jadi tidak ada yang bisa diuji.
    let root = std::fs::write(d.join("coba"), "").is_ok();
    let mut kasus = vec![(PathBuf::from("/dev/full"), "ruang penyimpanan habis")];
    if !root {
        kasus.push((d.join("kunci"), "akses ditolak"));
        kasus.push((d.join("baru"), "akses ditolak"));
    }
    for (jalur, sebab) in &kasus {
        for m in semua_mesin(&f) {
            let o = m.jalan_argumen(&[jalur], b"");
            assert_eq!(
                teks(&o.stdout),
                "salah\n",
                "{}: {}",
                m.nama,
                jalur.display()
            );
            assert!(
                teks(&o.stderr).contains(&format!("tidak bisa ditulis ({sebab})")),
                "{}: {}",
                m.nama,
                teks(&o.stderr)
            );
        }
    }
    std::fs::set_permissions(&d, PermissionsExt::from_mode(0o755)).unwrap();
}

/// Bertanya tidak meninggalkan jejak: tidak ada berkas baru, dan berkas yang
/// ada tidak berubah.
#[test]
fn bisa_tulis_tidak_mengubah_apa_pun() {
    let d = direktori("tanya");
    let ada = d.join("ada");
    std::fs::write(&ada, "isi lama").unwrap();
    let waktu = std::fs::metadata(&ada).unwrap().modified().unwrap();
    std::thread::sleep(Duration::from_millis(20));
    let f = tulis(
        "berkas",
        "tanya",
        "fungsi utama() { untuk j dalam argumen() { untuk i dalam 0..20 { tegas bisa_tulis(j) } } cetak(bisa_tulis(\"/\"), bisa_tulis(\"nusa.uji.tidak.dibuat\")) }\n",
    );
    for m in semua_mesin(&f) {
        let o = m.jalan_argumen(&[&ada, &d.join("baru"), &d.join(".x")], b"");
        assert_eq!(teks(&o.stdout), "salahbenar\n", "{}", teks(&o.stderr));
        assert!(o.status.success(), "{}: {}", m.nama, teks(&o.stderr));
    }
    assert_eq!(isi_direktori(&d), ["ada"]);
    assert_eq!(std::fs::read(&ada).unwrap(), b"isi lama");
    assert_eq!(std::fs::metadata(&ada).unwrap().modified().unwrap(), waktu);
    assert!(!Path::new("nusa.uji.tidak.dibuat").exists());
}

#[test]
fn pemakaian_yang_salah_ditolak() {
    let mut salah = Vec::new();
    for (i, (kode, isi)) in [
        ("E0354", "fungsi f() { tulis_berkas(\"x\") }"),
        ("E0354", "fungsi f() { tambah_berkas(\"x\", \"y\", \"z\") }"),
        ("E0354", "fungsi f() { cetak(panjang(argumen(0))) }"),
        ("E0354", "fungsi f() { cetak(bisa_tulis()) }"),
        (
            "sisipkan di dalam teks",
            "fungsi f(n: bil) { tulis_berkas(\"x\", n) }",
        ),
        (
            "gabungkan dulu",
            "fungsi f(d: Daftar<teks>) { tulis_berkas(\"x\", d) }",
        ),
        (
            "E0355",
            "fungsi f(d: Daftar<bil>) { tulis_berkas(\"x\", d) }",
        ),
        ("E0355", "fungsi f() { cetak(bisa_tulis(benar)) }"),
        ("E0209", "fungsi tulis_berkas() { }"),
        ("E0209", "fungsi argumen() { }"),
        ("E0317", "fungsi f() { argumen() }"),
        ("E0317", "fungsi f() { bisa_tulis(\"x\") }"),
        (
            "E0304",
            "fungsi f() { tetap a = tulis_berkas(\"x\", \"y\"); }",
        ),
        ("E0399", "fungsi f() perlu panjang(argumen()) > 0 { }"),
        (
            "E0399",
            "fungsi f() -> bil jamin bisa_tulis(\"x\") { kembali 1 }",
        ),
        (
            "mungkin maksud Anda `tulis_berkas`",
            "fungsi f() { tuls_berkas(\"x\", \"y\") }",
        ),
    ]
    .iter()
    .enumerate()
    {
        let f = tulis(
            "berkas",
            &format!("tolak{i}"),
            &format!("{isi}\nfungsi utama() {{ }}\n"),
        );
        let o = nusa(&["periksa", f.to_str().unwrap()]);
        let g = teks(&o.stderr);
        if o.status.success() || !g.contains(kode) || g.matches("galat[").count() != 1 {
            salah.push(format!("{isi}: harap {kode}, dapat {g}"));
        }
    }
    assert!(salah.is_empty(), "{}", salah.join("\n"));
    // Nama variabel tetap bebas.
    let o = nusa(&["-e", "ubah argumen = 5\nargumen + 1"]);
    assert_eq!(teks(&o.stdout), "6\n", "{}", teks(&o.stderr));
}

/// Riwayat yang diputar ulang setelah galat tidak menulis dua kali. Yang
/// ditulis masukan yang gagal tetap ada, tetapi tidak diulang.
#[test]
fn repl_tidak_menulis_dua_kali() {
    let d = direktori("repl");
    let log = d.join("log");
    let j = log.display();
    let sesi = format!(
        "tetap lama = bisa_baca(\"{j}\")
tambah_berkas(\"{j}\", \"a\")
ubah n = 0
selama n < 3 {{ tambah_berkas(\"{j}\", \"{{n}}\"); n += 1 }}
{{ tambah_berkas(\"{j}\", \"!\"); cetak(1 / 0) }}
cetak(n, lama, bisa_tulis(\"{j}\"))
cetak(1 / 0)
baca_berkas(\"{j}\")
tulis_berkas(\"{j}\", \"z\")
cetak(1 / 0)
cetak(n)
"
    );
    let o = jalankan(NUSA.as_ref(), &["repl"], sesi.as_bytes());
    let g = teks(&o.stderr);
    assert_eq!(teks(&o.stdout), "3salahbenar\n\"a012!\"\n3\n", "{g}");
    assert_eq!(g.matches("pembagian dengan nol").count(), 3, "{g}");
    assert_eq!(std::fs::read(&log).unwrap(), b"z");
    assert_eq!(isi_direktori(&d), ["log"]);
}

#[test]
fn tulis_banyak_linear() {
    let d = direktori("besar");
    let banyak: Vec<String> = (0..30_000).map(|i| i.to_string()).collect();
    let jumlah = 30_000 * 29_999 / 2;
    for (nama, badan, args, harap, ukuran) in [
        (
            "sekaligus",
            "ubah s = \"\"; untuk i dalam 0..4000000 { s += \"12345678\" } tulis_berkas(argumen()[0], s)",
            &[][..],
            String::new(),
            32_000_000,
        ),
        (
            "sedikit",
            "tetap j = argumen()[0]; untuk i dalam 0..100000 { tambah_berkas(j, \"abc\\n\") } cetak(panjang(baca_berkas(j).baris()))",
            &[],
            "100000\n".into(),
            400_000,
        ),
        (
            "argumen",
            "tetap a = argumen(); ubah t = 0; ubah s = \"\"; untuk i dalam 1..panjang(a) { t += a[i] sebagai bil; s += a[i] } tulis_berkas(a[0], s); cetak(t)",
            &banyak[..],
            format!("{jumlah}\n"),
            banyak.iter().map(String::len).sum(),
        ),
    ] {
        let f = tulis(
            "berkas",
            &format!("besar_{nama}"),
            &format!("fungsi utama() {{ {badan} }}\n"),
        );
        for (k, m) in semua_mesin(&f).iter().enumerate() {
            let j = d.join(format!("{nama}{k}")).display().to_string();
            let args: Vec<&String> = std::iter::once(&j).chain(args).collect();
            let t = Instant::now();
            let o = m.jalan_argumen(&args, b"");
            assert_eq!(teks(&o.stdout), harap, "{nama} {}: {}", m.nama, teks(&o.stderr));
            assert!(t.elapsed() < Duration::from_secs(30), "{nama} {}", m.nama);
            assert_eq!(std::fs::metadata(&j).unwrap().len() as usize, ukuran, "{nama} {}", m.nama);
        }
    }
}
