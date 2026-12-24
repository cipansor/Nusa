//! `teks` dinamis: sambungan, potongan, konversi, interpolasi, pustaka
//! (`cari`, `pisah`, `ganti`, ..), dan `Daftar<teks>`.
//!
//! Setiap program sah dijalankan oleh penafsir, biner biasa, dan (bila clang
//! ada) biner ber-AddressSanitizer + LeakSanitizer; ketiganya harus mencetak
//! hal yang sama tanpa bocor dan tanpa menyentuh memori yang sudah bebas.

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

fn tulis(nama: &str, isi: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("teks");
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

fn ada(alat: &[&str]) -> Option<String> {
    alat.iter()
        .find(|t| {
            Command::new(t)
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success())
        })
        .map(|t| t.to_string())
}

/// Biner biasa dan, bila clang ada, biner ASan untuk program ini.
fn biner(f: &std::path::Path) -> Vec<PathBuf> {
    let jalur = f.to_str().unwrap();
    let mut semua = Vec::new();
    if ada(&["llc-19", "llc-18", "llc"]).is_some() && ada(&["cc", "clang-19", "clang"]).is_some() {
        let b = f.with_extension("biner");
        let o = nusa(&[
            "bangun",
            "--boleh-takaman",
            jalur,
            "-o",
            b.to_str().unwrap(),
        ]);
        assert!(o.status.success(), "{}", teks(&o.stderr));
        semua.push(b);
    }
    if let Some(clang) = ada(&["clang-19", "clang"]) {
        let ir = nusa(&["ir", "--boleh-takaman", jalur]);
        assert!(ir.status.success(), "{}", teks(&ir.stderr));
        let ll = f.with_extension("ll");
        std::fs::write(&ll, &ir.stdout).unwrap();
        let b = f.with_extension("asan");
        let rt = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("runtime/nusa_rt.c");
        let c = Command::new(clang)
            .args(["-fsanitize=address", "-w", "-g", "-o"])
            .args([&b, &ll, &rt])
            .arg("-lm")
            .output()
            .unwrap();
        assert!(c.status.success(), "{}", teks(&c.stderr));
        semua.push(b);
    }
    semua
}

fn jalankan_biner(b: &std::path::Path) -> Output {
    let mut c = Command::new(b);
    // LeakSanitizer tidak tersedia di macOS; ASan tetap memeriksa memori.
    if cfg!(target_os = "linux") {
        c.env("ASAN_OPTIONS", "detect_leaks=1");
    }
    c.output().unwrap()
}

fn berjalan(nama: &str, isi: &str, harap: &str) {
    let f = tulis(nama, isi);
    let o = nusa(&["jalan", "--boleh-takaman", f.to_str().unwrap()]);
    assert_eq!(teks(&o.stdout), harap, "penafsir\n{}", teks(&o.stderr));
    assert!(o.status.success(), "{}", teks(&o.stderr));
    for b in biner(&f) {
        let o = jalankan_biner(&b);
        assert_eq!(
            teks(&o.stdout),
            harap,
            "{}\n{}",
            b.display(),
            teks(&o.stderr)
        );
        assert!(o.status.success(), "{}: {}", b.display(), teks(&o.stderr));
    }
}

/// Setiap badan sah dan mencetak keluaran itu di semua mesin.
fn semua_berjalan(nama: &str, kasus: &[(&str, &str)]) {
    let mut isi = String::from(ALAT);
    let (mut utama, mut harap) = (String::new(), String::new());
    for (i, (badan, keluar)) in kasus.iter().enumerate() {
        isi += &format!("fungsi kasus{i}() {{ {badan} }}\n");
        utama += &format!("    cetak(\"#{i}\"); kasus{i}();\n");
        harap += &format!("#{i}\n{keluar}\n");
    }
    isi += &format!("fungsi utama() {{\n{utama}}}\n");
    berjalan(nama, &isi, &harap);
}

const ALAT: &str = r#"
struk Orang { nama: teks, umur: bil }
struk Tim { nama: teks, anggota: Daftar<teks>, pasangan: [teks; 2] }
enumerasi Warna { Merah, Biru }
enumerasi Hasil { Ada(teks), Angka(bil), Kosongan }
fungsi salam(n: teks) -> teks { kembali "Halo, " + n + '!' }
fungsi tim(n: teks) -> Tim {
    ubah d: Daftar<teks> = daftar();
    d.tambah(n + "1"); d.tambah(n + "2");
    kembali Tim { nama: n + "T", anggota: d, pasangan: [n + "a", n + "b"] }
}
// Buang isi lama seluruhnya; yang masih dipakai pemanggil harus selamat.
fungsi ganti(t: &ubah Tim, s: teks) -> teks {
    t.nama = "baru" + s;
    t.pasangan = [s + "x", s + "y"];
    t.anggota = daftar();
    t.anggota.tambah("m" + s);
    kembali s + "."
}
fungsi habis(d: Daftar<teks>) -> bil { kembali panjang(d) }
fungsi tempel(s: teks, d: Daftar<teks>) -> teks { kembali s + panjang(d) sebagai teks }
fungsi gabung(r: [teks]) -> teks {
    ubah h = "";
    untuk x dalam r { jika panjang(h) > 0 { h += ", " } h += x }
    kembali h
}
fungsi cari(r: [teks], s: teks) -> bil {
    untuk i dalam 0..panjang(r) { tetap x = r[i] + ""; jika x == s { kembali i } }
    kembali -1
}
fungsi sebut(h: Hasil) -> teks {
    cocok h {
        kasus Ada(s) { kembali s + "?" }
        kasus Angka(n) { kembali n sebagai teks }
        lainnya { kembali "-" }
    }
}
fungsi gabung_irisan(r: [teks]) -> teks { kembali r.gabung("/") }
fungsi ganti_isi(d: &ubah Daftar<teks>) -> teks { d.tambah("z"); kembali "{panjang(d)}." }
"#;

#[test]
fn sambungan_potongan_dan_konversi() {
    semua_berjalan(
        "nilai",
        &[
            (
                r#"cetak("ab" + "cd" + 'e', 'x' + "y", panjang("ab" + "c"))"#,
                "abcdexy3",
            ),
            (
                r#"ubah s = "a"; s += "b"; s += 'c'; s = s + s; cetak(s)"#,
                "abcabc",
            ),
            // Hasil sambungan lama tidak ikut berubah saat bufernya diperluas.
            (
                r#"ubah s = "ab"; s += "c"; tetap a = s + "1"; tetap b = s + "2"; tetap c = "<" + s; tetap d = ">" + s; cetak(a, b, c, d, s)"#,
                "abc1abc2<abc>abcabc",
            ),
            (
                r#"tetap s = "abcdef"; cetak(s[1..3], "|", s[..2], "|", s[4..], "|", s[2..=2], "|", s[..], "|", s[..=1], "|", s[6..], s[3..3], "|")"#,
                "bc|ab|ef|c|abcdef|ab||",
            ),
            (
                r#"cetak(("ab" + "cd")[1..3][1..], salam("Ani")[6..9], "xyz"[1])"#,
                "cAniy",
            ),
            (
                r#"ubah s = "abc"; s = s[1..] + s[..1]; s = s[1..]; cetak(s, panjang(s))"#,
                "ca2",
            ),
            (
                r#"cetak(12 sebagai teks + "|" + (0 - 7) sebagai teks + "|" + 1.5 sebagai teks + "|" + benar sebagai teks + "|" + 'k' sebagai teks + "|" + Warna.Biru sebagai teks + "|" + (255 sebagai nat8) sebagai teks)"#,
                "12|-7|1.5|benar|k|Biru|255",
            ),
            // `sebagai teks` sama persis dengan yang dicetak `cetak`.
            (
                r#"tetap b = 9223372036854775807; tetap m = -b - 1; tetap p = 0.1 + 0.2; cetak(m sebagai teks); cetak(m); cetak(p sebagai teks); cetak(p)"#,
                "-9223372036854775808\n-9223372036854775808\n0.3\n0.3",
            ),
            (
                r#"tetap s = "ab" + "c"; cetak(s == "abc", s != "abc", s < "abd", "ab" + "" == s[..2], s[1..] > s)"#,
                "benarsalahbenarbenarbenar",
            ),
            (
                r#"untuk c dalam "ab" + "cd" { tulis(c, ".") } cetak("")"#,
                "a.b.c.d.",
            ),
        ],
    );
}

#[test]
fn teks_di_daftar_struk_enumerasi_dan_irisan() {
    semua_berjalan(
        "wadah",
        &[
            (
                r#"ubah d: Daftar<teks> = daftar(); d.tambah("a" + "1"); d.tambah(d[0] + "2"); d.sisip(1, d[1][1..]); d[0] = d[1] + d[2]; d[0] += "!"; d.hapus(1); cetak(gabung(&d), panjang(d))"#,
                "12a12!, a122",
            ),
            (
                r#"ubah d: Daftar<teks> = daftar(); d.tambah("a" + "b"); d[0] = d[0]; d.tambah(d[0]); d.hapus(0); cetak(d[0])"#,
                "ab",
            ),
            (
                r#"tetap t = tim("q"); tetap u = t.anggota; cetak(t.nama, u[1], gabung(t.pasangan), habis(u))"#,
                "qTq2qa, qb2",
            ),
            (
                r#"cetak(tim("a").nama, panjang(tim("b").anggota), tim("c").pasangan[1], tim("d").anggota[0])"#,
                "aT2cbd1",
            ),
            (
                r#"untuk x dalam tim("z").anggota { jika x == "z1" { lanjut } tulis(x) } cetak("")"#,
                "z2",
            ),
            (
                r#"ubah o = Orang { nama: "x" + "y", umur: 1 }; tetap p = o; o.nama += "z"; o = Orang { nama: o.nama + p.nama, umur: 2 }; cetak(o.nama, p.nama)"#,
                "xyzxyxy",
            ),
            (
                r#"ubah a: [teks; 2] = ["a" + "b", "c"]; tetap b = a; a[1] = a[0] + b[1]; a = [a[1], a[0]]; cetak(gabung(a), "/", gabung(b), a == b, b == b)"#,
                "abc, ab/ab, csalahbenar",
            ),
            (
                r#"tetap e = ["p" + "q"; 3]; cetak(gabung(e))"#,
                "pq, pq, pq",
            ),
            (
                r#"ubah h = Hasil.Ada("s" + "t"); cetak(sebut(Hasil.Ada("a" + "b")), sebut(Hasil.Angka(4)), sebut(Hasil.Kosongan)); cocok h { kasus Ada(x) { h = Hasil.Kosongan; cetak(x) } lainnya {} }"#,
                "ab?4-\nst",
            ),
            // Larik sementara yang ditunjuk irisan hidup selama irisannya.
            (
                r#"ubah r: [teks] = ["a" + "1", "b"]; { r = ["c", "d"] } r = ["e" + "1", "f"]; cetak(gabung(r), gabung(["g" + "1", "h"]))"#,
                "e1, fg1, h",
            ),
        ],
    );
}

#[test]
fn teks_yang_dibuang_di_tengah_pernyataan_tetap_terbaca() {
    semua_berjalan(
        "bahaya",
        &[
            (
                r#"ubah t = tim("a"); cetak(t.nama + ganti(&ubah t, "1") + t.nama)"#,
                "aT1.baru1",
            ),
            (
                r#"ubah t = tim("a"); cetak(t.nama, ganti(&ubah t, t.nama), t.nama)"#,
                "aTaT.baruaT",
            ),
            (
                r#"ubah t = tim("a"); cetak(t.pasangan[0] == ganti(&ubah t, "1"), gabung(t.pasangan))"#,
                "salah1x, 1y",
            ),
            (
                r#"ubah t = tim("a"); cetak(gabung([t.nama, ganti(&ubah t, "1"), t.nama]))"#,
                "aT, 1., baru1",
            ),
            (
                r#"ubah t = tim("a"); t.nama = t.nama + ganti(&ubah t, t.pasangan[1]) + t.pasangan[1]; cetak(t.nama)"#,
                "aTab.aby",
            ),
            (
                r#"ubah t = tim("a"); tetap o = Orang { nama: t.nama, umur: panjang(ganti(&ubah t, "12")) }; cetak(o.nama, o.umur)"#,
                "aT3",
            ),
            (
                r#"ubah t = tim("a"); t = tim(t.nama + ganti(&ubah t, "1")); cetak(t.nama)"#,
                "aT1.T",
            ),
            // Nilai yang dipinjam tetap ada saat pemiliknya dipindahkan.
            (
                r#"ubah d: Daftar<teks> = daftar(); d.tambah("a" + "b"); cetak(tempel(d[0], d))"#,
                "ab1",
            ),
            (
                r#"tetap t = tim("a"); cetak(t.anggota[1] + tempel(t.anggota[0], t.anggota))"#,
                "a2a12",
            ),
        ],
    );
}

#[test]
fn keluar_lebih_awal_tidak_bocor() {
    semua_berjalan(
        "keluar",
        &[
            (
                r#"ubah n = 0; untuk i dalam 0..5 { tetap z = "k" + i sebagai teks; jika i == 1 { lanjut } jika i == 3 { henti } untuk c dalam z + "ab" { jika c == 'a' { henti } n += 1 } } cetak(n)"#,
                "4",
            ),
            (
                r#"ubah s = ""; selama panjang(s + "x") < 5 { s += "y" } cetak(s)"#,
                "yyyy",
            ),
            (
                r#"cetak(cari(["a" + "1", "b", "c" + "1"], "c1"), cari(["a"], "z"))"#,
                "2-1",
            ),
        ],
    );
}

#[test]
fn takaman_dan_repl() {
    berjalan(
        "takaman",
        "fungsi utama() { takaman { tetap s = \"ab\" + \"cd\"; cetak(s[1..3] + s[..1]) } }\n",
        "bca\n",
    );
    let mut p = Command::new(env!("CARGO_BIN_EXE_nusa"))
        .arg("repl")
        .env("NO_COLOR", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    p.stdin
        .take()
        .unwrap()
        .write_all(
            b"ubah s = \"ab\"\ns += \"cd\"\nubah d: Daftar<teks> = daftar()\nd.tambah(s[1..])\nd[0] + s + 1 sebagai teks\n",
        )
        .unwrap();
    let o = p.wait_with_output().unwrap();
    let keluar = teks(&o.stdout);
    assert!(keluar.contains("bcdabcd1"), "{keluar}{}", teks(&o.stderr));
}

/// Potongan selalu diperiksa, juga di `takaman` dan dengan `--bebas-jaga`:
/// tanpa itu hasilnya teks yang menunjuk memori orang lain.
#[test]
fn potongan_di_luar_batas_berhenti_dengan_pesan() {
    let kasus = [
        "s[2..5]",
        "s[a..1]",
        "s[a - 3..]",
        "s[..a + 5]",
        "s[..=4]",
        "s[a..=besar]",
        "s[5..]",
        "(s + \"x\")[6..]",
        "s[besar..]",
    ];
    for (i, k) in kasus.iter().enumerate() {
        for (j, badan) in [format!("cetak({k});"), format!("takaman {{ cetak({k}) }}")]
            .iter()
            .enumerate()
        {
            let isi = format!(
                "fungsi utama() {{ tetap besar = 9223372036854775807; ubah a = 1; a += 1; ubah s = \"ab\"; s += \"cd\"; cetak(\"mulai\"); {badan} }}\n"
            );
            let f = tulis(&format!("luar{i}_{j}"), &isi);
            let o = nusa(&["jalan", "--boleh-takaman", f.to_str().unwrap()]);
            assert!(!o.status.success(), "{k} lolos di penafsir");
            let g = teks(&o.stderr);
            assert!(g.contains("potongan teks di luar batas"), "{k}: {g}");
            assert_eq!(teks(&o.stdout), "mulai\n", "{k}");
            for b in biner(&f) {
                let o = jalankan_biner(&b);
                assert!(!o.status.success(), "{k} lolos di {}", b.display());
                let g = teks(&o.stderr);
                assert!(g.contains("potongan teks di luar batas"), "{k}: {g}");
                assert!(!g.contains("AddressSanitizer: heap"), "{k}: {g}");
                assert_eq!(teks(&o.stdout), "mulai\n", "{k}");
            }
        }
    }
}

#[test]
fn interpolasi_di_semua_literal() {
    semua_berjalan(
        "interpolasi",
        &[
            (
                r#"tetap n = 3; tetap s = "n={n}, {n + 1}"; cetak(s, panjang(s))"#,
                "n=3, 46",
            ),
            (
                r#"tetap s = "a" + "{1.5}{benar}{'x'}" + "b"; cetak(s)"#,
                "a1.5benarxb",
            ),
            (
                r#"tetap o = Orang { nama: "Ani", umur: 7 }; cetak(salam("{o.nama} ({o.umur})"))"#,
                "Halo, Ani (7)!",
            ),
            (
                r#"ubah d: Daftar<teks> = daftar(); untuk i dalam 0..3 { d.tambah("<{i * i}>") } tetap s = "{d.gabung(", ")}."; cetak(s, d[1])"#,
                "<0>, <1>, <4>.<1>",
            ),
            (r#"tetap s = "{{}}{{{1}}}"; cetak(s)"#, "{}{1}"),
            (
                r#"tetap w = Warna::Biru; cetak(gabung(["{1}", "{2}"]), "{w}" == "Biru")"#,
                "1, 2benar",
            ),
            (
                r#"ubah s = "a"; s += "{s}{s}"; s = "{s}-{s}"; cetak(s)"#,
                "aaa-aaa",
            ),
            // Urutan evaluasi `cetak` tidak berubah bila literalnya sendirian.
            (
                r#"ubah d: Daftar<teks> = daftar(); cetak("{ganti_isi(&ubah d)}{panjang(d)}")"#,
                "1.1",
            ),
        ],
    );
}

#[test]
fn pesan_tegas_boleh_ekspresi_teks() {
    semua_berjalan(
        "tegas_lulus",
        &[(
            r#"ubah d: Daftar<teks> = daftar(); d.tambah("a"); tegas panjang(d) == 1, "isi {d.gabung(",")}"; tegas benar; cetak(d[0])"#,
            "a",
        )],
    );
    for (i, (tegas, pesan)) in [
        (
            r#"tegas x == 1, "x = {x}, harap {0 + 1}""#,
            Some("x = 4, harap 1"),
        ),
        (r#"tegas x == 1, salam("a" + "b")"#, Some("Halo, ab!")),
        (r#"tegas x == 1, "tetap""#, Some("tetap")),
        (r#"tegas x == 1"#, None),
    ]
    .iter()
    .enumerate()
    {
        let f = tulis(
            &format!("tegas{i}"),
            &format!("{ALAT}fungsi utama() {{ ubah x = 3; x += 1; cetak(\"mulai\"); {tegas}; cetak(\"lolos\") }}\n"),
        );
        let mut hasil = vec![nusa(&["jalan", f.to_str().unwrap()])];
        hasil.extend(biner(&f).iter().map(|b| jalankan_biner(b)));
        for o in hasil {
            let g = teks(&o.stderr);
            assert!(!o.status.success(), "{tegas}");
            assert_eq!(teks(&o.stdout), "mulai\n", "{tegas}: {g}");
            assert!(g.contains("`tegas` gagal pada baris"), "{tegas}: {g}");
            // Sisa stderr milik LeakSanitizer: program berhenti di tengah.
            let ekor = g.lines().next().unwrap().rsplit_once("pada baris ");
            let ekor = ekor.unwrap().1;
            assert_eq!(ekor.split_once(": ").map(|e| e.1), *pesan, "{tegas}: {g}");
        }
    }
}

#[test]
fn huruf_dapat_dibandingkan() {
    semua_berjalan(
        "huruf",
        &[
            (
                r#"untuk c dalam "aZ5é " { tulis(c >= 'a' dan c <= 'z', c >= '0' dan c <= '9', " ") } cetak("")"#,
                "benarsalah salahsalah salahbenar salahsalah salahsalah salahsalah ",
            ),
            (
                r#"cetak('a' < 'b', 'b' <= 'a', 'z' > 'a', 'a' >= 'a')"#,
                "benarsalahbenarbenar",
            ),
            (
                r#"tetap s = "banding"; ubah m = s[0]; untuk c dalam s { jika c > m { m = c } } cetak(m)"#,
                "n",
            ),
        ],
    );
}

#[test]
fn pustaka_teks() {
    semua_berjalan(
        "pustaka",
        &[
            (
                r#"tetap s = "satu,dua,,tiga"; untuk i dalam [s.cari("dua"), s.cari("empat"), s.cari(""), s.cari(','), "".cari("a"), "".cari(""), s.cari(s), "a".cari(s)] { tulis(i, " ") } cetak("")"#,
                "5 -1 0 4 -1 0 0 -1 ",
            ),
            (
                r#"tetap d = "satu,dua,,tiga".pisah(","); cetak(panjang(d), " ", d.gabung("|"), " ", d.gabung(""), " ", d[3])"#,
                "4 satu|dua||tiga satuduatiga tiga",
            ),
            (
                r#"cetak(panjang("".pisah(",")), panjang("".pisah("")), panjang("abc".pisah("")), "abc".pisah('b')[1], panjang(",".pisah(",")))"#,
                "103c2",
            ),
            (
                r#"cetak("aaaa".ganti("aa", "b"), " ", "aaa".ganti("aa", "b"), " ", "abc".ganti("", "x"), " ", "abc".ganti("abc", ""), "|", "a-b".ganti('-', '+'))"#,
                "bb ba abc |a+b",
            ),
            (
                r#"tetap a = ["x", "y" + "z", "w"]; cetak(a.gabung(", "), gabung_irisan(&a))"#,
                "x, yz, wx/yz/w",
            ),
            (
                r#"tetap t = tim("a"); cetak(t.anggota.gabung(t.nama), t.pasangan.gabung("-"), tim("b").anggota.gabung("+"))"#,
                "a1aTa2aa-abb1+b2",
            ),
            (
                r#"ubah k: Daftar<teks> = daftar(); cetak(k.gabung(",") == "", panjang(k)); k.tambah("s"); cetak(k.gabung(","))"#,
                "benar0\ns",
            ),
            (
                r#"ubah u = ""; untuk i dalam 0..5 { u = u + "{i}," } u = u.pisah(",").gabung(";").ganti(";", u); cetak(u)"#,
                "00,1,2,3,4,10,1,2,3,4,20,1,2,3,4,30,1,2,3,4,40,1,2,3,4,",
            ),
            (
                r#"ubah n = 0; untuk x dalam "1,2,x,-4,+10,,9999999999999999999".pisah(",") { jika x.bisa_bil() { n += x sebagai bil } } cetak(n)"#,
                "9",
            ),
            (
                r#"cetak("255" sebagai nat8, " ", "18446744073709551615" sebagai nat, " ", "-128" sebagai bil8, " ", "-9223372036854775808" sebagai bil, " ", "007" sebagai bil32, " ", "-0" sebagai nat)"#,
                "255 18446744073709551615 -128 -9223372036854775808 7 0",
            ),
            (
                r#"cetak("-12.5e1" sebagai pecah, " ", "3" sebagai pecah, " ", "1e999" sebagai pecah, " ", "0.1" sebagai pecah == 0.1, " ", "2.5E-1" sebagai pecah)"#,
                "-125 3 inf benar 0.25",
            ),
            (
                r#"untuk x dalam ["1.5", "1.", ".5", "1", "+1", "1e", "1e5", "inf", "nan", "0x1", " 1", ""] { tulis(x.bisa_pecah(), x.bisa_bil(), " ") } cetak("")"#,
                "benarsalah salahsalah salahsalah benarbenar benarbenar salahsalah benarsalah salahsalah salahsalah salahsalah salahsalah salahsalah ",
            ),
            (
                r#"cetak("9223372036854775807".bisa_bil(), "9223372036854775808".bisa_bil(), "-9223372036854775808".bisa_bil(), "-9223372036854775809".bisa_bil())"#,
                "benarsalahbenarsalah",
            ),
        ],
    );
}

/// Konversi teks ke angka selalu diperiksa, juga di `takaman`.
#[test]
fn teks_yang_bukan_bilangan_berhenti_dengan_pesan() {
    const BUKAN: &str = "teks bukan bilangan";
    const LUBER: &str = "luber bilangan";
    let kasus = [
        ("12x", "bil", BUKAN),
        ("", "bil", BUKAN),
        ("1 2", "bil32", BUKAN),
        ("1.0", "bil", BUKAN),
        ("--1", "bil", BUKAN),
        ("", "pecah", BUKAN),
        ("1.", "pecah", BUKAN),
        ("inf", "pecah", BUKAN),
        ("300", "nat8", LUBER),
        ("-129", "bil8", LUBER),
        ("-1", "nat", LUBER),
        (
            "99999999999999999999999999999999999999999999999",
            "bil",
            LUBER,
        ),
    ];
    for (i, (isi, ty, pesan)) in kasus.iter().enumerate() {
        let f = tulis(
            &format!("bukan{i}"),
            &format!(
                "fungsi utama() {{ ubah s = \"\"; s += \"{isi}\"; cetak(\"mulai\"); takaman {{ cetak(s sebagai {ty}) }} }}\n"
            ),
        );
        let mut hasil = vec![nusa(&["jalan", "--boleh-takaman", f.to_str().unwrap()])];
        hasil.extend(biner(&f).iter().map(|b| jalankan_biner(b)));
        for o in hasil {
            let g = teks(&o.stderr);
            assert!(!o.status.success(), "{isi:?} {ty}");
            assert_eq!(teks(&o.stdout), "mulai\n", "{isi:?} {ty}: {g}");
            assert!(g.contains(pesan), "{isi:?} {ty}: {g}");
        }
    }
}

#[test]
fn pemakaian_teks_yang_salah_ditolak() {
    let mut salah = Vec::new();
    for (i, (kode, badan)) in [
        ("E0327", "cetak(\"a\" + 1)"),
        ("E0327", "cetak(1 + \"a\")"),
        ("E0327", "cetak(\"a\" + 1.5)"),
        ("E0327", "cetak(\"a\" + benar)"),
        ("sebagai teks", "cetak(\"n: \" + 5)"),
        ("E0123", "cetak(\"abc\"[1..=])"),
        ("E0335", "cetak(\"abc\"[\"a\"..])"),
        ("E0335", "cetak(\"abc\"[..1.5])"),
        ("E0394", "tetap a = [1, 2, 3]; cetak(panjang(a[1..]))"),
        (
            "E0394",
            "ubah d: Daftar<bil> = daftar(); cetak(panjang(d[..1]))",
        ),
        // Isi teks tidak berubah di tempat; buat teks baru.
        ("galat", "ubah s = \"abc\"; s[0] = 'x'"),
        ("galat", "ubah s = \"abc\"; s[0..1] = \"x\""),
        ("galat", "tetap s = \"a\"; s += \"b\""),
        ("galat", "cetak(\"a\" - \"b\")"),
        ("galat", "ubah n = 1; n += \"a\""),
        // Ruas kanan perbandingan tidak boleh mengubah ruas kirinya.
        (
            "E0333",
            "ubah d: Daftar<teks> = daftar(); cetak(d == isi(&ubah d))",
        ),
        (
            "E0333",
            "ubah d: Daftar<teks> = daftar(); cetak(d.gabung(ekor(&ubah d)))",
        ),
        (
            "E0333",
            "ubah d: Daftar<teks> = daftar(); cetak(\"{panjang(d)}\" + d.gabung(ekor(&ubah d)))",
        ),
        // Interpolasi berlaku di setiap literal.
        ("E0323", "tetap s = \"{tidak_ada}\""),
        ("E0118", "tetap s = \"{1\""),
        ("E0118", "ubah x = \"a\"; x = \"{\" + x + \"}\""),
        ("E0119", "tetap s = \"{}\""),
        ("E0119", "tetap s = \"{1 + }\""),
        ("E0120", "tetap s = \"}\""),
        ("E0395", "tegas benar, 5"),
        ("E0396", "cetak(5.pisah(\",\"))"),
        ("E0396", "cetak([1, 2].gabung(\",\"))"),
        ("E0397", "cetak(\"a\".cari())"),
        ("E0397", "cetak(\"a\".ganti(\"b\"))"),
        ("E0398", "cetak(\"a\".cari(1))"),
        ("E0352", "cetak(\"a\".car(\"a\"))"),
        ("metode", "cetak(cari(\"a\", \"b\"))"),
        ("galat", "cetak(\"a\" sebagai log)"),
        ("galat", "tetap n = 97; cetak('a' < n)"),
        ("galat", "cetak('a' < \"b\")"),
        (
            "E0320",
            "tetap d: Daftar<teks> = daftar(); tetap e = d; cetak(panjang(d))",
        ),
    ]
    .iter()
    .enumerate()
    {
        let f = tulis(
            &format!("tolak{i}"),
            &format!(
                "fungsi isi(d: &ubah Daftar<teks>) -> Daftar<teks> {{ d.tambah(\"a\"); kembali daftar() }}\nfungsi ekor(d: &ubah Daftar<teks>) -> teks {{ d.tambah(\"a\"); kembali \",\" }}\nfungsi utama() {{ {badan} }}\n"
            ),
        );
        let o = nusa(&["periksa", f.to_str().unwrap()]);
        let g = teks(&o.stderr);
        if o.status.success() || !g.contains(kode) {
            salah.push(format!("{badan}: harap {kode}, dapat {g}"));
        }
    }
    assert!(salah.is_empty(), "{}", salah.join("\n"));
}

#[test]
fn perbandingan_tidak_memindahkan() {
    semua_berjalan(
        "banding",
        &[(
            r#"ubah d: Daftar<teks> = daftar(); ubah e: Daftar<teks> = daftar(); d.tambah("a" + "b"); e.tambah("ab"); jika d == e { cetak("sama") } e[0] += "c"; cetak(d == e, d != e, panjang(d), e[0], tim("a").anggota == tim("a").anggota)"#,
            "sama\nsalahbenar1abcbenar",
        )],
    );
}

/// Teks yang dibangun sedikit demi sedikit harus linear di kedua mesin, dari
/// ujung mana pun ia tumbuh, dan bufernya tidak menumpuk.
#[test]
fn teks_besar_tumbuh_linear() {
    let n = 1_000_000;
    let pola = [
        (
            "ekor",
            r#"ubah s = ""; untuk i dalam 0..N { s += "x" } cetak(panjang(s))"#,
            1,
        ),
        (
            "depan",
            r#"ubah s = ""; untuk i dalam 0..N { s = "x" + s } cetak(panjang(s))"#,
            1,
        ),
        (
            "dua",
            r#"ubah s = ""; untuk i dalam 0..N { s = "(" + s + ")" } cetak(panjang(s))"#,
            2,
        ),
        (
            "geser",
            r#"ubah s = ""; untuk i dalam 0..N { s += 'a' } untuk i dalam 0..N { tetap t = s[i..]; s = s[1..] + "b"; tegas panjang(t) + i == N, "p" } cetak(panjang(s))"#,
            1,
        ),
        (
            "wadah",
            r#"ubah t = tim(""); t.nama = ""; t.anggota[0] = ""; untuk i dalam 0..N { t.nama += "y"; t.anggota[0] += t.nama[i..i + 1]; t.pasangan[1] = t.nama } cetak(panjang(t.anggota[0]))"#,
            1,
        ),
    ];
    for (nama, badan, kali) in pola {
        let isi = format!(
            "{ALAT}fungsi utama() {{ {} }}\n",
            badan.replace('N', &n.to_string())
        );
        let f = tulis(&format!("skala_{nama}"), &isi);
        let harap = format!("{}\n", n * kali);
        let t = Instant::now();
        let o = nusa(&["jalan", f.to_str().unwrap()]);
        assert_eq!(teks(&o.stdout), harap, "{nama}: {}", teks(&o.stderr));
        assert!(t.elapsed() < Duration::from_secs(30), "{nama}: penafsir");
        for b in biner(&f) {
            let t = Instant::now();
            let o = jalankan_biner(&b);
            assert_eq!(teks(&o.stdout), harap, "{nama}: {}", teks(&o.stderr));
            assert!(t.elapsed() < Duration::from_secs(30), "{nama}: biner");
        }
    }
}
