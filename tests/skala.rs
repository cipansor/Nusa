//! Ketahanan terhadap masukan jahat yang memicu kerja superlinear.
//!
//! Setiap tahap (urai, analisis, IR, verifikasi, penafsir) harus bekerja
//! sebanding dengan ukuran program. Uji di sini membangun program besar
//! dengan pola yang dulu kuadratik atau eksponensial lalu memastikan
//! waktunya tetap jauh di bawah batas, serta bahwa batas sumber daya
//! (pinjaman serentak, medan terpindah) dilaporkan sebagai galat biasa.

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

fn nusa() -> &'static str {
    env!("CARGO_BIN_EXE_nusa")
}

fn tulis(nama: &str, isi: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("nusa-skala-{}", std::process::id()));
    fs::create_dir_all(&d).unwrap();
    let p = d.join(nama);
    fs::write(&p, isi).unwrap();
    p
}

fn jalankan(args: &[&str]) -> Output {
    Command::new(nusa()).args(args).output().unwrap()
}

fn galat(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

#[test]
fn pinjaman_serentak_dibatasi() {
    let mut s = String::from("fungsi utama() {\n    tetap a: bil = 1;\n");
    for i in 0..300 {
        s += &format!("    tetap r{i} = &a;\n");
    }
    s += "    cetak(a);\n}\n";
    let f = tulis("pinjaman_serentak.ns", &s);
    let o = jalankan(&["periksa", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let g = galat(&o);
    assert!(g.contains("E0392"), "{g}");
    assert!(g.contains("batas 256"), "{g}");
}

#[test]
fn medan_terpindah_dibatasi() {
    let n = 300;
    let medan: Vec<String> = (0..n).map(|i| format!("m{i}: Daftar<bil>")).collect();
    let isi: Vec<String> = (0..n).map(|i| format!("m{i}: daftar()")).collect();
    let mut s = format!(
        "struk S {{ {} }}\nfungsi utama() {{\n    tetap s = S {{ {} }};\n",
        medan.join(", "),
        isi.join(", ")
    );
    for i in 0..n {
        s += &format!("    tetap a{i} = s.m{i};\n");
    }
    s += "}\n";
    let f = tulis("medan_terpindah.ns", &s);
    let o = jalankan(&["periksa", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let g = galat(&o);
    assert!(g.contains("E0393"), "{g}");
}

#[test]
fn memindah_banyak_medan_di_bawah_batas_tetap_sah() {
    let n = 200;
    let medan: Vec<String> = (0..n).map(|i| format!("m{i}: Daftar<bil>")).collect();
    let isi: Vec<String> = (0..n).map(|i| format!("m{i}: daftar()")).collect();
    let mut s = format!(
        "struk S {{ {} }}\nfungsi utama() {{\n    tetap s = S {{ {} }};\n",
        medan.join(", "),
        isi.join(", ")
    );
    for i in 0..n {
        s += &format!("    tetap a{i} = s.m{i};\n");
    }
    s += "    cetak(panjang(a7));\n}\n";
    let f = tulis("medan_sah.ns", &s);
    let o = jalankan(&["jalan", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", galat(&o));
    assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), "0");
}

/// Jalankan dan ukur waktunya.
fn jalankan_terukur(args: &[&str]) -> (Output, std::time::Duration) {
    let mulai = std::time::Instant::now();
    let o = jalankan(args);
    (o, mulai.elapsed())
}

/// Batas waktu longgar: uji juga berjalan pada biner debug dan mesin CI
/// yang lambat. Pola yang dulu kuadratik/eksponensial jauh melampauinya.
const BATAS: std::time::Duration = std::time::Duration::from_secs(20);

#[test]
fn rantai_operator_sangat_panjang_ditolak_tanpa_crash() {
    // Dulu rantai `.x` sepanjang 200 ribu menghabiskan tumpukan (crash) dan
    // rantai pendek pun kuadratik di pemeriksa.
    let kasus = [
        (
            "rantai_medan.ns",
            format!(
                "struk T {{ x: bil }}\nfungsi utama() {{\n    tetap t = T {{ x: 1 }};\n    cetak(t{});\n}}\n",
                ".x".repeat(200_000)
            ),
            "E0122",
        ),
        (
            "rantai_indeks.ns",
            format!(
                "fungsi utama() {{\n    tetap a = [1];\n    cetak(a{});\n}}\n",
                "[0]".repeat(200_000)
            ),
            "E0122",
        ),
        (
            "rantai_tambah.ns",
            format!(
                "fungsi utama() -> bil {{\n    kembali {}1\n}}\n",
                "1 + ".repeat(200_000)
            ),
            "E0121",
        ),
        (
            "rantai_sebagai.ns",
            format!(
                "fungsi utama() -> bil {{\n    kembali 1{}\n}}\n",
                " sebagai bil".repeat(50_000)
            ),
            "E0121",
        ),
    ];
    for (nama, isi, kode) in kasus {
        let f = tulis(nama, &isi);
        let (o, lama) = jalankan_terukur(&["periksa", f.to_str().unwrap()]);
        assert_eq!(o.status.code(), Some(1), "{nama}: {}", galat(&o));
        assert!(galat(&o).contains(kode), "{nama}: {}", galat(&o));
        assert!(lama < BATAS, "{nama}: {lama:?}");
    }
}

#[test]
fn ekspresi_panjang_di_bawah_batas_tetap_sah() {
    let isi = format!(
        "fungsi utama() {{\n    tetap x: bil = {}1;\n    cetak(x);\n}}\n",
        "1 + ".repeat(900)
    );
    let f = tulis("rantai_sah.ns", &isi);
    let o = jalankan(&["jalan", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", galat(&o));
    assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), "901");
}

#[test]
fn struk_bersarang_dag_linear_di_pemeriksa_dan_ir() {
    // `A0 { a: A1, b: A1 }`, ...: menelusuri medan tanpa memo dulu
    // eksponensial di pemeriksa (boleh_salin) dan di IR (kode pembebas dan
    // kesetaraan yang di-inline per medan).
    let dag = |n: usize| {
        let mut s = String::new();
        for i in 0..n {
            s += &format!("struk A{i} {{ a: A{}, b: A{} }}\n", i + 1, i + 1);
        }
        s += &format!("struk A{n} {{ x: Daftar<bil> }}\n");
        s += "fungsi sama(p: A0, q: A0) -> log { kembali p == q }\n";
        s += "fungsi buang(p: A0) -> bil { tetap q = p; kembali 1 }\n";
        s + "fungsi utama() { cetak(1) }\n"
    };
    // Ukuran A0 sungguh 2^40 daftar: harus ditolak, dan cepat.
    let f = tulis("dag_raksasa.ns", &dag(40));
    let (o, lama) = jalankan_terukur(&["periksa", f.to_str().unwrap()]);
    assert!(!o.status.success());
    assert!(galat(&o).contains("melebihi batas"), "{}", galat(&o));
    assert!(lama < BATAS, "tolak: {lama:?}");
    // Yang terdalam yang masih muat (6 MiB, 262.144 daun).
    let f = tulis("dag.ns", &dag(18));
    let (o, lama) = jalankan_terukur(&["periksa", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", galat(&o));
    assert!(lama < BATAS, "periksa: {lama:?}");
    let (o, lama) = jalankan_terukur(&["ir", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", galat(&o));
    assert!(lama < BATAS, "ir: {lama:?}");
    let ir = String::from_utf8_lossy(&o.stdout);
    assert!(ir.len() < 200_000, "IR {} byte", ir.len());
    assert!(ir.contains("@nusa.lepas.A0"), "pembebas per struk");
    assert!(ir.contains("@nusa.sama.A0"), "kesetaraan per struk");
}

#[test]
fn banyak_salah_ketik_linear_dan_keluaran_dibatasi() {
    // Saran "mungkin maksud Anda" dulu dihitung untuk setiap galat terhadap
    // semua nama (kuadratik), dan setiap diagnostik memindai berkas untuk
    // mencari barisnya.
    let n = 20_000;
    let mut s = String::from("fungsi utama() {\n");
    for i in 0..n {
        s += &format!("    ubah nilai{i}: bil = {i};\n");
    }
    for i in 0..n {
        s += &format!("    cetak(nlai{i});\n");
    }
    s += "}\n";
    let f = tulis("salah_ketik.ns", &s);
    let (o, lama) = jalankan_terukur(&["periksa", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let g = galat(&o);
    assert!(g.contains("E0323"), "{g}");
    assert!(
        g.contains("mungkin maksud Anda `nilai0`"),
        "saran tetap ada untuk galat awal"
    );
    assert!(
        g.contains("diagnostik lain tidak ditampilkan"),
        "keluaran dibatasi"
    );
    assert!(lama < BATAS, "{lama:?}");
}

#[test]
fn struk_dan_enumerasi_besar_linear() {
    let n = 8000;
    let medan: Vec<String> = (0..n).map(|i| format!("m{i}: bil")).collect();
    let isi: Vec<String> = (0..n).map(|i| format!("m{i}: 1")).collect();
    let mut s = format!(
        "struk S {{ {} }}\nfungsi utama() {{\n    tetap s = S {{ {} }};\n    ubah j: bil = 0;\n",
        medan.join(", "),
        isi.join(", ")
    );
    for i in 0..n {
        s += &format!("    j = j + s.m{i};\n");
    }
    s += "    cetak(j);\n}\n";
    let f = tulis("struk_besar.ns", &s);
    let (o, lama) = jalankan_terukur(&["jalan", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", galat(&o));
    assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), n.to_string());
    assert!(lama < BATAS, "struk: {lama:?}");

    let varian: Vec<String> = (0..n).map(|i| format!("V{i}")).collect();
    let mut s = format!(
        "enumerasi E {{ {} }}\nfungsi f(e: E) -> bil {{\n    cocok e {{\n",
        varian.join(", ")
    );
    for i in 0..n {
        s += &format!("        kasus V{i} {{ kembali {} }}\n", i % 7);
    }
    s += "    }\n    kembali 0\n}\nfungsi utama() {\n";
    for i in (0..n).step_by(97) {
        s += &format!("    cetak(f(E::V{i}));\n");
    }
    s += "}\n";
    let f = tulis("enum_besar.ns", &s);
    let (o, lama) = jalankan_terukur(&["jalan", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", galat(&o));
    assert!(lama < BATAS, "enumerasi: {lama:?}");
}

#[test]
#[cfg(unix)]
fn verifier_jika_berurutan_dibuktikan_interval_tanpa_z3() {
    // 400 `jika` berurutan: suku ite dulu eksponensial, lalu waktu Z3
    // tumbuh berpangkat. Kini analisis interval membuktikan semua tugas
    // luber tanpa memanggil Z3 sama sekali.
    let mut s = String::from(
        "fungsi uji(c: log, a: bil) -> bil\n    perlu a >= 0\n    perlu a <= 1000\n{\n    ubah x: bil = a;\n",
    );
    for _ in 0..400 {
        s += "    jika c { x = x + 1 } selain { x = x + 2 }\n";
    }
    s += "    tegas x >= 0\n    kembali x\n}\nfungsi utama() { cetak(uji(benar, 3)) }\n";
    let f = tulis("jika_berurutan.ns", &s);
    let mulai = std::time::Instant::now();
    // `false` sebagai "Z3": tugas apa pun yang sampai ke Z3 akan menjadi
    // "tidak diketahui", jadi semua terbukti berarti Z3 tidak dipakai.
    let o = Command::new(nusa())
        .args(["bukti", f.to_str().unwrap()])
        .env("NUSA_Z3", "false")
        .output()
        .unwrap();
    let lama = mulai.elapsed();
    let keluar = String::from_utf8_lossy(&o.stdout);
    assert!(o.status.success(), "{keluar}{}", galat(&o));
    assert!(keluar.contains("803 terbukti"), "{keluar}");
    assert!(lama < BATAS, "{lama:?}");
}

#[test]
fn anggaran_waktu_verifier_dihormati() {
    // Anggaran nol: tugas yang butuh Z3 langsung "tidak diketahui" dengan
    // alasan yang jelas, tanpa menjalankan Z3.
    let f = tulis(
        "anggaran.ns",
        "fungsi f(a: bil, b: bil) -> bil {\n    kembali a * b\n}\nfungsi utama() { cetak(f(2, 3)) }\n",
    );
    let o = Command::new(nusa())
        .args(["bukti", f.to_str().unwrap()])
        .env("NUSA_BUKTI_DETIK", "0")
        .output()
        .unwrap();
    assert!(!o.status.success());
    let keluar = String::from_utf8_lossy(&o.stdout);
    assert!(
        keluar.contains("anggaran waktu verifikasi habis"),
        "{keluar}"
    );
    assert!(keluar.contains("1 tidak diketahui"), "{keluar}");
}

/// Bangun biner `nama`; `None` bila perakit LLVM tidak ada.
fn bangun_terukur(nama: &str, isi: &str) -> Option<(PathBuf, std::time::Duration)> {
    let f = tulis(nama, isi);
    let biner = f.with_extension("biner");
    let (o, lama) =
        jalankan_terukur(&["bangun", f.to_str().unwrap(), "-o", biner.to_str().unwrap()]);
    if galat(&o).contains("butuh `llc` atau `clang`") {
        return None;
    }
    assert!(o.status.success(), "{nama}: {}", galat(&o));
    Some((biner, lama))
}

#[test]
fn bangun_program_besar_linear() {
    // Literal larik panjang dulu menjadi rantai nilai agregat di LLVM
    // (20.000 elemen: 15 detik), dan ribuan `jika` dalam satu fungsi membuat
    // `llc` kuadratik (4.000 `jika`: di atas satu menit).
    let larik: Vec<String> = (0..20_000).map(|i| (i % 1000).to_string()).collect();
    let literal = format!(
        "fungsi utama() {{\n    ubah a = [{}];\n    a[3] = 5;\n    cetak(a[3] + a[19999]);\n}}\n",
        larik.join(", ")
    );
    let mut jika = String::from("fungsi utama() {\n    ubah t = 0;\n");
    for i in 0..4000 {
        jika += &format!("    jika t % {} == 0 {{ t = (t + {i}) % 1000 }}\n", i + 2);
    }
    jika += "    cetak(t >= 0);\n}\n";
    let n = 3000;
    let varian: Vec<String> = (0..n).map(|i| format!("V{i}")).collect();
    let kasus: Vec<String> = (0..n)
        .map(|i| format!("        kasus V{i} {{ kembali {i} }}"))
        .collect();
    let cocok = format!(
        "enumerasi E {{ {} }}\nfungsi f(e: E) -> bil {{\n    cocok e {{\n{}\n    }}\n}}\nfungsi utama() {{ cetak(f(E::V{})) }}\n",
        varian.join(", "),
        kasus.join("\n"),
        n - 1
    );
    // Satu blok lurus yang ribuan kali memakai alamat struk yang sama:
    // alokasi register `llc` kuadratik (60 detik).
    let mut lurus = String::from(
        "struk P { a: teks, b: teks, c: teks }\nfungsi f(p: &ubah P) -> P { p.a += \"z\"; kembali P { a: p.a, b: p.b + \"q\", c: p.a[..1] } }\nfungsi utama() {\n    ubah p = P { a: \"a\", b: \"b\", c: \"c\" };\n    ubah sama = salah;\n",
    );
    for _ in 0..2000 {
        lurus += "    p = f(&ubah p);\n    sama = p.a + f(&ubah p).b == p.c;\n";
    }
    lurus += "    cetak(sama, panjang(p.a));\n}\n";
    for (nama, isi, harap) in [
        ("literal_larik.ns", literal, "1004\n"),
        ("blok_lurus.ns", lurus, "salah4001\n"),
        ("banyak_jika.ns", jika, "benar\n"),
        ("banyak_kasus.ns", cocok, "2999\n"),
    ] {
        let Some((biner, lama)) = bangun_terukur(nama, &isi) else {
            return;
        };
        assert!(lama < BATAS, "{nama}: {lama:?}");
        let o = Command::new(&biner).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&o.stdout), harap, "{nama}");
    }
}

#[test]
fn penafsir_tidak_menyalin_struk_saat_menyentuh_satu_medan() {
    // 5.000 medan × 20.000 penulisan dan pembacaan: dulu setiap akses
    // menyalin seluruh struk (200 juta salinan nilai).
    let n = 5000;
    let medan: Vec<String> = (0..n).map(|i| format!("m{i}: bil")).collect();
    let isi: Vec<String> = (0..n).map(|i| format!("m{i}: 0")).collect();
    let s = format!(
        "struk S {{ {} }}\nfungsi utama() {{\n    ubah s = S {{ {} }};\n    ubah d: Daftar<S> = daftar();\n    d.tambah(s);\n    untuk i dalam 0..20000 {{ s.m1 = s.m2 + i; d[0].m3 = d[0].m3 + 1; }}\n    cetak(s.m1, \" \", d[0].m3);\n}}\n",
        medan.join(", "),
        isi.join(", ")
    );
    let f = tulis("struk_lebar.ns", &s);
    let (o, lama) = jalankan_terukur(&["jalan", f.to_str().unwrap()]);
    assert_eq!(String::from_utf8_lossy(&o.stdout), "19999 20000\n");
    assert!(lama < BATAS, "{lama:?}");
}

#[test]
fn sesi_repl_tidak_memutar_ulang_riwayat() {
    // Satu masukan mahal diikuti 200 masukan murah: dulu yang mahal
    // dijalankan ulang di setiap baris.
    let mut s = String::from(
        "fungsi berat() -> bil { ubah s = 0; untuk i dalam 0..1000000 { s = s + i % 7 } kembali s }\nubah a = berat()\n",
    );
    for _ in 0..200 {
        s += "a = a + 1\n";
    }
    s += "a\n";
    let (o, lama) = jalankan_terukur(&["-e", &s]);
    let keluar = String::from_utf8_lossy(&o.stdout);
    assert!(keluar.ends_with("3000197\n"), "{keluar}{}", galat(&o));
    assert!(lama < BATAS, "{lama:?}");
}

#[test]
fn larik_ulang_besar_murah_di_semua_tahap() {
    // Ukuran IR dan waktu bangun tidak boleh sebanding dengan N; saringan
    // sejuta elemen juga menguji penafsir (tanpa salinan larik per langkah).
    let saring = "fungsi utama() {\n    ubah saring = [benar; 1000001]; ubah n = 0;\n    untuk i dalam 2..=1000000 {\n        jika saring[i] { n += 1; ubah j = i * i; selama j <= 1000000 { saring[j] = salah; j += i } }\n    }\n    cetak(n);\n}\n";
    let f = tulis("saring.ns", saring);
    let (o, lama) = jalankan_terukur(&["ir", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", galat(&o));
    assert!(o.stdout.len() < 50_000, "IR {} byte", o.stdout.len());
    assert!(lama < BATAS, "ir: {lama:?}");
    let (o, lama) = jalankan_terukur(&["jalan", f.to_str().unwrap()]);
    assert_eq!(String::from_utf8_lossy(&o.stdout), "78498\n");
    assert!(lama < BATAS, "jalan: {lama:?}");
    if let Some((biner, lama)) = bangun_terukur("saring_bangun.ns", saring) {
        assert!(lama < BATAS, "bangun: {lama:?}");
        let o = Command::new(&biner).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&o.stdout), "78498\n");
    }
}

#[test]
fn rantai_dan_atau_linear_di_verifier() {
    // Sisi kanan `dan`/`atau` diverifikasi sebagai cabang bersyarat; keadaan
    // kedua cabang digabung, dan penggabungannya tidak boleh berlipat.
    let mut s = String::from("fungsi f(x: bil, a: [bil; 4]) -> log {\n    kembali benar");
    for i in 0..400 {
        s += &format!(
            " {} (x == {i} dan a[{}] > {i})",
            ["dan", "atau"][i % 2],
            i % 4
        );
    }
    s += "\n}\nfungsi utama() { cetak(f(1, [0; 4])) }\n";
    let f = tulis("rantai_dan_atau.ns", &s);
    let (o, lama) = jalankan_terukur(&["bukti", f.to_str().unwrap()]);
    let keluar = String::from_utf8_lossy(&o.stdout);
    if galat(&o).contains("z3") && !keluar.contains("ringkasan") {
        return;
    }
    assert!(keluar.contains("0 tak terbukti"), "{keluar}{}", galat(&o));
    assert!(lama < BATAS, "{lama:?}");
}

#[test]
fn banyak_pinjaman_medan_linear() {
    // Setiap pinjaman dibandingkan hanya dengan pinjaman variabel yang sama.
    let n = 3000;
    let mut s = String::from("struk S { ");
    for i in 0..n {
        s += &format!("m{i}: bil, ");
    }
    s += "d: Daftar<bil> }\nfungsi g(x: &ubah bil) -> bil { kembali 1 }\nfungsi utama() {\n    ubah s = S { ";
    for i in 0..n {
        s += &format!("m{i}: {i}, ");
    }
    s += "d: daftar() };\n";
    for i in 0..n {
        s += &format!("    s.m{i} = g(&ubah s.m{i}); s.d.tambah(s.m{i});\n");
    }
    // Batasnya 256 pinjaman hidup per variabel.
    for i in 0..250 {
        s += &format!("    tetap r{i} = &ubah s.m{i};\n");
    }
    s += "    cetak(panjang(s.d));\n}\n";
    let f = tulis("pinjam_medan.ns", &s);
    let (o, lama) = jalankan_terukur(&["periksa", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", galat(&o));
    assert!(lama < BATAS, "{lama:?}");
}

/// Pustaka teks linear untuk isi terburuknya: pencarian yang hampir cocok di
/// setiap posisi, teks yang terpecah di setiap byte, dan angka sejuta digit.
#[test]
fn pustaka_teks_linear() {
    let besar =
        r#"ubah s = "a"; selama panjang(s) < 4000000 { s = s + s } tetap n = panjang(s) / 2;"#;
    let kasus = [
        (
            r#"cetak(s.cari(s[..n] + "b"), s.cari("b" + s[..n]), s.cari(s[n..] + s[..n]))"#,
            "-1-10",
        ),
        (
            r#"tetap p = s.ganti("a", "ab"); cetak(p.cari(p[..n] + "bb"), p.cari(p[..n] + "c" + p[..n]))"#,
            "-1-1",
        ),
        (
            r#"cetak(panjang(s.ganti(s[..n] + "b", "x")) == panjang(s))"#,
            "benar",
        ),
        (
            r#"cetak(panjang(s.ganti("a", "bcd")) == 6 * n, s.ganti("a", "") == "")"#,
            "benarbenar",
        ),
        (
            r#"tetap d = s.pisah("a"); cetak(panjang(d) == 2 * n + 1, panjang(d.gabung("xy")) == 4 * n)"#,
            "benarbenar",
        ),
        (r#"cetak(s.pisah("").gabung("") == s)"#, "benar"),
        (
            r#"s = s.ganti("a", "9"); cetak(s.bisa_bil(), s sebagai pecah, "0.{s}" sebagai pecah)"#,
            "salahinf1",
        ),
        (
            r#"s = s.ganti("a", "0"); cetak("{s}7" sebagai bil, "0.{s}1e{panjang(s)}" sebagai pecah)"#,
            "70.1",
        ),
    ];
    for (i, (badan, harap)) in kasus.iter().enumerate() {
        let nama = format!("pustaka{i}");
        let isi = format!("fungsi utama() {{ {besar} {badan} }}\n");
        let f = tulis(&nama, &isi);
        let (o, t) = jalankan_terukur(&["jalan", f.to_str().unwrap()]);
        assert_eq!(
            String::from_utf8_lossy(&o.stdout).trim_end(),
            *harap,
            "{badan}: {}",
            galat(&o)
        );
        assert!(t.as_secs() < 20, "{badan}: penafsir {t:?}");
        if let Some((b, _)) = bangun_terukur(&nama, &isi) {
            let t = std::time::Instant::now();
            let o = Command::new(b).output().unwrap();
            assert_eq!(
                String::from_utf8_lossy(&o.stdout).trim_end(),
                *harap,
                "{badan}: {}",
                galat(&o)
            );
            assert!(
                t.elapsed().as_secs() < 20,
                "{badan}: biner {:?}",
                t.elapsed()
            );
        }
    }
}

/// Literal penuh `{` yang tidak ditutup, dan interpolasi yang bersarang.
#[test]
fn literal_penuh_kurung_kurawal_linear() {
    let n = 200_000;
    let sarang = (0..200).fold("1".to_string(), |s, _| format!("{{(\"{s}\")}}"));
    for (i, (isi, sah)) in [
        ("{".repeat(n), true),
        ("{{ ".repeat(n / 3), true),
        ("{x".repeat(n / 2), false),
        ("{\\\"".repeat(n / 3), false),
        ("{'".repeat(n / 2), false),
        ("}".repeat(n + 1), false),
        (sarang, false),
    ]
    .iter()
    .enumerate()
    {
        let baris = format!("tetap s = \"{isi}\"; ");
        let f = tulis(
            &format!("kurung{i}"),
            &format!("fungsi utama() {{ {baris} }}\n"),
        );
        let (o, t) = jalankan_terukur(&["periksa", f.to_str().unwrap()]);
        assert_eq!(
            o.status.success(),
            *sah,
            "kasus {i}: {}",
            galat(&o).chars().take(400).collect::<String>()
        );
        assert!(t.as_secs() < 10, "kasus {i}: {t:?}");
    }
}

#[test]
fn percabangan_bernilai_linear_di_semua_tahap() {
    // Rantai `selain jika` 900 cabang di dalam ekspresi, cabang bersarang
    // berisi pernyataan, dan ribuan cabang yang memindahkan `Daftar`.
    let rantai = |akhir: &str| {
        let cabang: Vec<String> = (0..900)
            .map(|i| format!("jika n == {i} {{ {i} }}"))
            .collect();
        format!("{} lain {{ {akhir} }}", cabang.join(" selain "))
    };
    let mut isi = String::new();
    for k in 0..10 {
        isi += &format!(
            "fungsi r{k}(n: bil) -> bil {{ kembali 1 + ({}) * 2 }}\n",
            rantai("-1")
        );
    }
    let mut sarang = String::from("1");
    for i in 0..12 {
        sarang = format!(
            "jika n > {i} {{ tetap a{i} = n + {i}; a{i} % 7 + ({sarang}) }} lain {{ {i} }}"
        );
    }
    for k in 0..150 {
        isi += &format!("fungsi s{k}(n: bil) -> bil {{ ubah z = 0; z = {sarang}; kembali z }}\n");
    }
    isi += "fungsi p(n: bil) -> bil {\n    ubah d: Daftar<teks> = daftar();\n";
    for i in 0..1000 {
        isi += &format!(
            "    d = jika n > {i} {{ d.tambah(\"a{{n}}\"); d }} selain jika n < 0 {{ daftar() }} lain {{ kembali d.panjang() }};\n"
        );
    }
    isi += "    kembali d.panjang()\n}\nfungsi utama() { cetak(r0(899), \" \", r9(5000), \" \", s0(100), \" \", p(3), \" \", p(5000), \" \", p(-1)) }\n";
    let harap = "1799 -1 42 3 1000 0\n";
    let f = tulis("percabangan.ns", &isi);
    let f = f.to_str().unwrap();
    for perintah in ["periksa", "ir", "jalan"] {
        let (o, lama) = jalankan_terukur(&[perintah, f]);
        assert!(o.status.success(), "{perintah}: {}", galat(&o));
        assert!(lama < BATAS, "{perintah}: {lama:?}");
        if perintah == "jalan" {
            assert_eq!(String::from_utf8_lossy(&o.stdout), harap);
        }
    }
    if let Some((biner, lama)) = bangun_terukur("percabangan.ns", &isi) {
        assert!(lama < BATAS, "bangun: {lama:?}");
        let o = Command::new(&biner).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&o.stdout), harap);
    }

    // Di atas batasnya: galat biasa, bukan tumpukan habis.
    for (nama, isi, kode) in [
        (
            "rantai_jika_nilai.ns",
            format!(
                "fungsi utama() {{ tetap n = 1; tetap x = {} lain {{ 0 }}; }}",
                vec!["jika n == 1 { 1 }"; 100_000].join(" selain ")
            ),
            "E0115",
        ),
        (
            "sarang_jika_nilai.ns",
            format!(
                "fungsi utama() {{ tetap x = {} }}",
                "jika benar { ".repeat(100_000)
            ),
            "E0115",
        ),
    ] {
        let f = tulis(nama, &isi);
        let (o, lama) = jalankan_terukur(&["periksa", f.to_str().unwrap()]);
        assert_eq!(o.status.code(), Some(1), "{nama}: {}", galat(&o));
        assert!(galat(&o).contains(kode), "{nama}: {}", galat(&o));
        assert!(lama < BATAS, "{nama}: {lama:?}");
    }
}

#[test]
fn cabang_yang_mengembalikan_variabelnya_sendiri_tidak_menyalin() {
    // `a = jika .. { a[i] = v; a } lain { a }` menyalin seluruh larik dua
    // kali per putaran bila tidak dikenali: 8 miliar elemen di sini.
    let isi = "struk P { a: [bil; 5000], t: teks, d: Daftar<bil> }
fungsi utama() {
    ubah a = [0; 20000];
    ubah p = P { a: [0; 5000], t: \"\", d: daftar() };
    untuk i dalam 0..200000 {
        a = jika i % 2 == 0 { a[i % 20000] = i; a } selain jika i % 3 == 0 { a } lain { a };
        p = jika i % 2 == 0 { p.d.tambah(i); p } lain { p };
        p.t = jika i % 5000 == 0 { p.t + \"x\" } lain { p.t };
    }
    a = a;
    cetak(a[8], \" \", p.d.panjang(), \" \", p.t.panjang());
}
";
    let harap = "180008 100000 40\n";
    let f = tulis("cabang_sendiri.ns", isi);
    let (o, lama) = jalankan_terukur(&["jalan", f.to_str().unwrap()]);
    assert_eq!(String::from_utf8_lossy(&o.stdout), harap, "{}", galat(&o));
    assert!(lama < BATAS, "{lama:?}");
    if let Some((biner, _)) = bangun_terukur("cabang_sendiri.ns", isi) {
        let mulai = std::time::Instant::now();
        let o = Command::new(&biner).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&o.stdout), harap);
        assert!(mulai.elapsed() < BATAS);
    }
}

/// Program dengan `n` satuan dari satu pola enumerasi bermuatan.
fn program_muatan(pola: &str, n: usize) -> String {
    let semua = |f: &dyn Fn(usize) -> String, s: &str| (0..n).map(f).collect::<Vec<_>>().join(s);
    match pola {
        // Banyak varian, masing-masing beberapa muatan.
        "varian" => format!(
            "enumerasi E {{ {} }}\nfungsi f(e: E) -> bil {{ cocok e {{ {} }} }}\nfungsi utama() {{ ubah t = 0;\n{}\ncetak(t > 0); }}",
            semua(&|i| format!("V{i}(bil, teks, bil8)"), ", "),
            semua(&|i| format!("kasus V{i}(a, s, _) {{ kembali a + panjang(s) }}"), "\n"),
            semua(&|i| format!("t += f(E::V{i}({i}, \"s\", 1));"), "\n"),
        ),
        // Satu varian dengan sangat banyak muatan.
        "lebar" => format!(
            "enumerasi E {{ N, A({}) }}\nfungsi f(e: &E) -> bil {{ cocok e {{ kasus A({}) {{ kembali p1 }} lainnya {{ kembali 0 }} }} }}\nfungsi utama() {{ ubah e = E::A({}); cetak(e == e dan f(&e) == 1); }}",
            semua(&|_| "bil".into(), ", "),
            semua(&|i| format!("p{i}"), ", "),
            semua(&|i| i.to_string(), ", "),
        ),
        // Enumerasi di dalam enumerasi di dalam enumerasi.
        "rantai" => format!(
            "enumerasi E0 {{ N, A(bil) }}\n{}\nfungsi utama() {{ ubah e = E{n}::N; cetak(e == E{n}::N); }}",
            semua(&|i| format!("enumerasi E{} {{ N, A(E{i}) }}", i + 1), "\n"),
        ),
        // Berulang kali dibangun, dicocokkan, dan ditimpa di satu fungsi.
        _ => format!(
            "enumerasi E {{ N, A(teks, [bil; 12]), D(Daftar<bil>, teks) }}\nfungsi utama() {{ ubah e = E::N;\n{}\ncetak(benar); }}",
            semua(
                &|i| format!("cocok &ubah e {{ kasus A(s, a) {{ a[1] += panjang(s) }} kasus D(d, _) {{ d.tambah({i}) }} lainnya {{ e = E::A(\"{i}\", [{i}; 12]) }} }}"),
                "\n",
            ),
        ),
    }
}

#[test]
fn enumerasi_bermuatan_besar_linear() {
    for (pola, n) in [
        ("varian", 2000),
        ("lebar", 2000),
        ("rantai", 5000),
        ("deret", 1500),
    ] {
        let isi = program_muatan(pola, n);
        let f = tulis(&format!("muatan_{pola}.ns"), &isi);
        let j = f.to_str().unwrap();
        let (o, lama) = jalankan_terukur(&["jalan", j]);
        assert_eq!(
            String::from_utf8_lossy(&o.stdout),
            "benar\n",
            "{pola}: {}",
            galat(&o)
        );
        assert!(lama < BATAS, "{pola}: {lama:?}");
        let (o, lama) = jalankan_terukur(&["ir", j]);
        assert!(o.status.success(), "{pola}: {}", galat(&o));
        assert!(lama < BATAS, "{pola}: {lama:?}");
        // Sebanding dengan programnya, bukan varian × varian.
        assert!(
            o.stdout.len() < 200 * isi.len(),
            "{pola}: {} byte",
            o.stdout.len()
        );
    }
}

#[test]
fn mencocokkan_muatan_besar_tidak_menyalinnya() {
    // Bila tiap `cocok` menyalin muatannya: 60 miliar elemen.
    let isi = "struk K { a: [bil; 100000], d: Daftar<bil> }
enumerasi E { N, P([bil; 100000], teks), K(K, bil) }
struk S { e: E, n: bil }
fungsi baca(e: &E) -> bil {
    cocok e { kasus P(a, t) { kembali a[3] + panjang(t) } kasus K(k, n) { kembali k.a[2] + n } lainnya { kembali 0 } }
}
fungsi tulisi(e: &ubah E, i: bil) {
    cocok e { kasus P(a, _) { a[i % 7] = i } kasus K(k, _) { k.a[i % 7] = i; k.d.tambah(i) } lainnya { } }
}
fungsi utama() {
    ubah e = E::P([1; 100000], \"ab\");
    ubah s = S { e: E::K(K { a: [1; 100000], d: daftar() }, 4), n: 0 };
    ubah t = 0;
    untuk i dalam 0..100000 {
        cocok e { kasus P(a, _) { t += a[i % 5] } lainnya { } }
        cocok s.e { kasus K(_, n) { t += n } lainnya { } }
        tulisi(&ubah e, i);
        tulisi(&ubah s.e, i);
        t += baca(&e) + baca(&s.e);
        t %= 1000003;
    }
    cetak(t);
}
";
    let f = tulis("muatan_disalin.ns", isi);
    let (o, lama) = jalankan_terukur(&["jalan", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", galat(&o));
    assert!(lama < BATAS, "{lama:?}");
    if let Some((biner, _)) = bangun_terukur("muatan_disalin.ns", isi) {
        let mulai = std::time::Instant::now();
        let b = Command::new(&biner).output().unwrap();
        assert_eq!(b.stdout, o.stdout);
        assert!(mulai.elapsed() < BATAS);
    }
}

#[test]
fn mengganti_nilai_utuh_lewat_pinjaman_tidak_menyalinnya() {
    // Tiap putaran memindahkan isi pinjamannya keluar dan kembali, atau
    // menyambungnya. Bila disalin setiap kali: 400000² elemen.
    const ALAT: &str = r#"struk K { d: Daftar<bil>, t: teks, a: [bil; 64] }
struk L { k: K, n: bil }
enumerasi E { N, A(bil, teks), D(Daftar<bil>) }
fungsi t1(x: &ubah teks) { x += "ab" }
fungsi t2(x: &ubah teks) { x = x + "ab" }
fungsi t3(x: &ubah teks) { x = "{x}ab" }
fungsi tt(x: teks) -> teks { ubah y = x; y += "ab"; kembali y }
fungsi t4(x: &ubah teks) { x = tt(x) }
fungsi d1(x: &ubah Daftar<bil>, i: bil) { ubah y = x; y.tambah(i); x = y }
fungsi dd(x: Daftar<bil>, i: bil) -> Daftar<bil> { ubah y = x; y.tambah(i); kembali y }
fungsi d2(x: &ubah Daftar<bil>, i: bil) { x = dd(x, i) }
fungsi k1(k: &ubah K, i: bil) { ubah y = k; y.d.tambah(i); y.t += "ab"; k = y }
fungsi k2(k: &ubah K, i: bil) { k.d = dd(k.d, i); k.t += "z" }
fungsi l1(l: &ubah L, i: bil) { tetap r = &ubah l.k; k2(r, i); l.n = l.n + 1 }
fungsi e1(e: &ubah E, i: bil) { tetap l = e; e = cocok l { kasus D(d) -> E::D(dd(d, i)), lainnya -> E::D(daftar()) } }
fungsi e2(e: &ubah E) { cocok e { kasus A(n, s) { n += 1; s += "ab" } lainnya { e = E::A(0, "") } } }
fungsi j1(x: &ubah Daftar<bil>, i: bil) { x = jika i % 2 == 0 { x.tambah(i); x } lain { x } }
fungsi b1(a: &[bil; 100000], i: &bil) -> bil { kembali a[i] + a[0] }
fungsi b2(a: &ubah [bil; 100000], i: &bil) { a[i] = a[i] + i; a[0] = i }"#;
    const KASUS: &[(&str, &str)] = &[
        (
            r#"ubah x = ""; untuk i dalam 0..400000 { t1(&ubah x) } cetak(panjang(x))"#,
            "800000",
        ),
        (
            r#"ubah x = ""; untuk i dalam 0..400000 { t2(&ubah x) } cetak(panjang(x))"#,
            "800000",
        ),
        (
            r#"ubah x = ""; { tetap r = &ubah x; untuk i dalam 0..400000 { r = r + "ab" } } cetak(panjang(x))"#,
            "800000",
        ),
        (
            r#"ubah x = ""; untuk i dalam 0..400000 { t3(&ubah x) } cetak(panjang(x))"#,
            "800000",
        ),
        (
            r#"ubah x = ""; untuk i dalam 0..400000 { t4(&ubah x) } cetak(panjang(x))"#,
            "800000",
        ),
        (
            r#"ubah x: Daftar<bil> = daftar(); untuk i dalam 0..400000 { d1(&ubah x, i) } cetak(panjang(x))"#,
            "400000",
        ),
        (
            r#"ubah x: Daftar<bil> = daftar(); untuk i dalam 0..400000 { d2(&ubah x, i) } cetak(panjang(x))"#,
            "400000",
        ),
        (
            r#"ubah k = K { d: daftar(), t: "", a: [0; 64] }; untuk i dalam 0..400000 { k1(&ubah k, i) } cetak(panjang(k.d))"#,
            "400000",
        ),
        (
            r#"ubah k = K { d: daftar(), t: "", a: [0; 64] }; untuk i dalam 0..400000 { k2(&ubah k, i) } cetak(panjang(k.d))"#,
            "400000",
        ),
        (
            r#"ubah l = L { k: K { d: daftar(), t: "", a: [0; 64] }, n: 0 }; untuk i dalam 0..400000 { l1(&ubah l, i) } cetak(panjang(l.k.d))"#,
            "400000",
        ),
        (
            r#"ubah e = E::N; untuk i dalam 0..400000 { e1(&ubah e, i) } cocok e { kasus D(d) { cetak(panjang(d)) } lainnya { } }"#,
            "399999",
        ),
        (
            r#"ubah e = E::N; untuk i dalam 0..400000 { e2(&ubah e) } cocok e { kasus A(n, s) { cetak(n, panjang(s)) } lainnya { } }"#,
            "399999799998",
        ),
        (
            r#"ubah x: Daftar<bil> = daftar(); untuk i dalam 0..400000 { j1(&ubah x, i) } cetak(panjang(x))"#,
            "200000",
        ),
        (
            r#"ubah a = [1; 100000]; ubah s = 0; untuk i dalam 0..400000 { tetap k = i % 100000; b2(&ubah a, &k); s = (s + b1(&a, &k)) % 1000003 } cetak(s)"#,
            "489999",
        ),
    ];
    let (mut isi, mut utama, mut harap) = (ALAT.to_string(), String::new(), String::new());
    for (i, (badan, keluar)) in KASUS.iter().enumerate() {
        isi += &format!("\nfungsi kasus{i}() {{ {badan} }}");
        utama += &format!(" kasus{i}();");
        harap += &format!("{keluar}\n");
    }
    isi += &format!("\nfungsi utama() {{{utama} }}\n");
    let f = tulis("pinjaman_utuh.ns", &isi);
    let (o, lama) = jalankan_terukur(&["jalan", f.to_str().unwrap()]);
    assert_eq!(String::from_utf8_lossy(&o.stdout), harap, "{}", galat(&o));
    assert!(lama < BATAS, "{lama:?}");
    if let Some((biner, _)) = bangun_terukur("pinjaman_utuh.ns", &isi) {
        let mulai = std::time::Instant::now();
        let b = Command::new(&biner).output().unwrap();
        assert_eq!(b.stdout, o.stdout);
        assert!(mulai.elapsed() < BATAS);
    }
}

#[test]
fn memeriksa_isi_pinjaman_yang_dipindahkan_tetap_linear() {
    let n = 200;
    let ulang = |n: usize, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let medan = ulang(n, &|i| format!("m{i}: Daftar<bil>, "));
    // Setiap jalan keluar memeriksa semua pinjaman yang pernah dikosongkan.
    let keluar = format!(
        "struk S {{ {medan} }}\nfungsi f(s: &ubah S, a: log) {{\n{}{}}}\nfungsi utama() {{ }}\n",
        ulang(n, &|i| format!(
            "tetap r{i} = &ubah s.m{i}; tetap y{i} = r{i}; r{i} = y{i};\n"
        )),
        ulang(20000, &|_| "jika a { kembali }\n".into())
    );
    let blok = format!(
        "struk S {{ d: Daftar<bil> }}\nfungsi f(s: &ubah S, a: log) {{\n{}}}\nfungsi utama() {{ }}\n",
        ulang(20000, &|_| {
            "{ tetap y = s.d; jika a { s.d = y; kembali } s.d = y; }\n".into()
        })
    );
    // Tiap `kasus` dipindai untuk mencari ikatan yang ditulisnya.
    let kasus = format!(
        "enumerasi E {{ N, A(bil, teks) }}\nfungsi f(e: &ubah E) {{\n{} ubah q = 0; {} {}}}\nfungsi utama() {{ }}\n",
        "cocok e { kasus A(n, s) { ".repeat(60),
        "q = q + 1;\n".repeat(20000),
        "} lainnya { } }".repeat(60)
    );
    let ikatan = format!(
        "enumerasi E {{ N, A({}) }}\nfungsi f(e: &ubah E) {{ cocok e {{ kasus A({}) {{ {} }} lainnya {{ }} }} }}\nfungsi utama() {{ }}\n",
        "bil, ".repeat(2000),
        ulang(2000, &|i| format!("n{i}, ")),
        ulang(2000, &|i| format!("n{i} = n{i} + 1; {{ ubah n{i} = 2; n{i} = 3; }}\n"))
    );
    for (nama, isi) in [
        ("keluar", keluar),
        ("blok", blok),
        ("kasus", kasus),
        ("ikatan", ikatan),
    ] {
        let f = tulis(&format!("pinjaman_{nama}.ns"), &isi);
        let (o, lama) = jalankan_terukur(&["ir", f.to_str().unwrap()]);
        assert!(o.status.success(), "{nama}: {}", galat(&o));
        assert!(lama < BATAS, "{nama}: {lama:?}");
    }
}

#[test]
fn isi_pinjaman_yang_dipindahkan_serentak_dibatasi() {
    let n = 300;
    let mut s = String::from("struk S { d: Daftar<bil> }\nfungsi f(");
    for i in 0..n {
        s += &format!("s{i}: &ubah S, ");
    }
    s += ") {\n";
    for i in 0..n {
        s += &format!("    tetap y{i} = s{i}.d;\n");
    }
    for i in 0..n {
        s += &format!("    s{i}.d = y{i};\n");
    }
    s += "}\nfungsi utama() { }\n";
    let f = tulis("pinjaman_kosong.ns", &s);
    let o = jalankan(&["periksa", f.to_str().unwrap()]);
    assert!(galat(&o).contains("E0393"), "{}", galat(&o));
    assert!(galat(&o).contains("batas 256"), "{}", galat(&o));
}

/// Fungsi `f(e: &<tipe>) -> bil` yang isinya satu `cocok` atas `kasus`.
fn program_pola(deklarasi: &str, tipe: &str, kasus: &str, utama: &str) -> String {
    format!(
        "{deklarasi}\nfungsi f(e: &{tipe}) -> bil {{\n    kembali cocok e {{\n{kasus}        lainnya -> -1,\n    }}\n}}\nfungsi utama() {{ {utama} }}\n"
    )
}

#[test]
fn ribuan_pola_linear_di_semua_tahap() {
    let ulang = |n: usize, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let kolom =
        |n: usize, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>().join(", ");
    let n = 20_000;
    let varian = kolom(4000, &|i| format!("V{i}(bil, teks)"));
    let sarang: String = std::iter::once("enumerasi E0 { K, A(bil) }\n".to_string())
        .chain((1..60).map(|i| format!("enumerasi E{i} {{ K, A(E{}) }}\n", i - 1)))
        .collect();
    let kasus = [
        (
            "angka",
            program_pola(
                "",
                "bil",
                &ulang(n, &|i| format!("        kasus {} -> {i},\n", 3 * i)),
                "tetap a = 59997; tetap b = 59998; cetak(f(&a), \" \", f(&b))",
            ),
            "19999 -1",
        ),
        (
            "kata",
            program_pola(
                "",
                "teks",
                &ulang(n, &|i| format!("        kasus \"kata{i}\" -> {i},\n")),
                "tetap a = \"kata\" + \"777\"; tetap b = \"kata\"; cetak(f(&a), \" \", f(&b))",
            ),
            "777 -1",
        ),
        (
            "varian",
            program_pola(
                &format!("enumerasi E {{ {varian} }}"),
                "E",
                &ulang(4000, &|i| {
                    format!("        kasus V{i}({}, \"a\") -> {i},\n        kasus V{i}(_, \"b\") -> -2,\n", i % 7)
                }),
                "tetap a = E::V3999(2, \"a\"); tetap b = E::V9(1, \"b\"); tetap c = E::V9(1, \"a\"); cetak(f(&a), \" \", f(&b), \" \", f(&c))",
            ),
            "3999 -2 -1",
        ),
        (
            "sarang",
            program_pola(
                &sarang,
                "E59",
                &ulang(60, &|i| format!("        kasus {}K{} -> {i},\n", "A(".repeat(i), ")".repeat(i))),
                "tetap a = E59::A(E58::A(E57::K)); tetap b = E59::A(E58::A(E57::A(E56::K))); cetak(f(&a), \" \", f(&b))",
            ),
            "2 3",
        ),
        (
            "lebar",
            program_pola(
                &format!("enumerasi E {{ V({}), K }}", kolom(4000, &|_| "bil".into())),
                "E",
                &format!(
                    "        kasus V({}) -> 1,\n        kasus V({}) -> x3999,\n",
                    kolom(4000, &|i| i.to_string()),
                    kolom(4000, &|i| format!("x{i}")),
                ),
                "tetap a = E::K; cetak(f(&a))",
            ),
            "-1",
        ),
    ];
    for (nama, isi, harap) in kasus {
        let f = tulis(&format!("pola_{nama}.ns"), &isi);
        let f = f.to_str().unwrap();
        let (o, t) = jalankan_terukur(&["jalan", f]);
        assert_eq!(
            String::from_utf8_lossy(&o.stdout).trim(),
            harap,
            "{nama}\n{}",
            galat(&o)
        );
        assert!(t < BATAS, "{nama}: penafsir {t:?}");
        let (o, t) = jalankan_terukur(&["ir", "--boleh-takaman", f]);
        assert!(o.status.success(), "{nama}\n{}", galat(&o));
        assert!(t < BATAS, "{nama}: IR {t:?}");
        if let Some((b, t)) = bangun_terukur(&format!("pola_{nama}"), &isi) {
            assert!(t < BATAS, "{nama}: bangun {t:?}");
            let o = Command::new(b).output().unwrap();
            assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), harap, "{nama}");
        }
    }
}

/// Memeriksa kelengkapan pola secara umum eksponensial. Pola yang saling
/// tumpang tindih di banyak kolom harus ditolak dengan cepat, dan yang masih
/// wajar diterima.
#[test]
fn pola_yang_meledak_ditolak_dengan_cepat() {
    let program = |n: usize| {
        let kasus: String = (0..n)
            .map(|i| {
                let j = (7 * i + 3) % n;
                let isi: Vec<&str> = (0..n)
                    .map(|k| match k {
                        _ if k == i => "benar",
                        _ if k == j => "salah",
                        _ => "_",
                    })
                    .collect();
                format!("        kasus V({}) -> {i},\n", isi.join(", "))
            })
            .collect();
        let enumerasi = format!("enumerasi E {{ V({}) }}", vec!["log"; n].join(", "));
        program_pola(&enumerasi, "E", &kasus, "")
    };
    for (n, lolos) in [(12, true), (60, false), (400, false)] {
        let f = tulis(&format!("pola_meledak{n}.ns"), &program(n));
        let (o, t) = jalankan_terukur(&["ir", "--boleh-takaman", f.to_str().unwrap()]);
        let g = galat(&o);
        assert_eq!(o.status.success(), lolos, "{n}\n{g}");
        assert_eq!(g.contains("E0406"), !lolos, "{n}\n{g}");
        assert!(o.stdout.len() < 40_000_000, "{n}: IR {}", o.stdout.len());
        assert!(t < BATAS, "{n}: {t:?}");
    }
}

/// Ribuan `cocok` yang masing-masing masih wajar tidak boleh bersama-sama
/// menghasilkan kode yang ratusan kali lipat sumbernya.
#[test]
fn banyak_cocok_yang_rumit_berbagi_anggaran() {
    let program = |n: usize| {
        let mut isi = format!("enumerasi E {{ V({}) }}\n", vec!["log"; n].join(", "));
        for f in 0..400 {
            isi += &format!("fungsi f{f}(e: &E) -> bil {{\n    kembali cocok e {{\n");
            for i in 0..n {
                let mut pola = vec!["_"; n];
                pola[(i + 3) % n] = "salah";
                pola[i] = "benar";
                isi += &format!("        kasus V({}) -> {i},\n", pola.join(", "));
            }
            isi += "        lainnya -> 0,\n    }\n}\n";
        }
        isi + "fungsi utama() { }\n"
    };
    for (n, lolos) in [(10, true), (22, false)] {
        let isi = program(n);
        let f = tulis("pola_banyak.ns", &isi);
        let (o, t) = jalankan_terukur(&["ir", f.to_str().unwrap()]);
        let g = galat(&o);
        assert_eq!(o.status.success(), lolos, "{n}\n{g}");
        assert_eq!(g.contains("E0406"), !lolos, "{n}\n{g}");
        assert!(o.stdout.len() < 100 * isi.len(), "{n}: {}", o.stdout.len());
        assert!(t < BATAS, "{n}: {t:?}");
    }
}

/// Pesan tentang nilai yang belum ditangani tetap pendek, sekalipun jumlahnya
/// jutaan.
#[test]
fn contoh_nilai_yang_kurang_dibatasi() {
    let n = 3000;
    let varian: Vec<String> = (0..n).map(|i| format!("V{i}")).collect();
    let kasus: String = varian
        .iter()
        .map(|v| format!("        kasus A({v}, {v}) {{ }}\n"))
        .collect();
    let isi = format!(
        "enumerasi W {{ {} }}\nenumerasi E {{ A(W, W), B }}\nfungsi f(e: &E) {{\n    cocok e {{\n{kasus}    }}\n}}\nfungsi utama() {{ }}\n",
        varian.join(", ")
    );
    let f = tulis("pola_kurang.ns", &isi);
    let (o, t) = jalankan_terukur(&["periksa", f.to_str().unwrap()]);
    let g = galat(&o);
    assert!(g.contains("`A(V0, V8)`, … (8996993 lagi)"), "{g}");
    assert!(g.len() < 1000, "{g}");
    assert!(t < BATAS, "{t:?}");
}

/// Tulis program beberapa berkas ke direktori sendiri; hasilnya jalur berkas
/// `utama`.
fn tulis_modul(nama: &str, berkas: &[(String, String)]) -> PathBuf {
    let d = std::env::temp_dir().join(format!("nusa-skala-{}/{nama}", std::process::id()));
    fs::create_dir_all(&d).unwrap();
    for (b, isi) in berkas {
        fs::write(d.join(format!("{b}.ns")), isi).unwrap();
    }
    d.join("utama.ns")
}

/// Ratusan modul yang saling mengimpor, puluhan ribu nama yang sama di setiap
/// modul, dan puluhan ribu nama yang diimpor satu per satu: mencari sebuah nama
/// tidak boleh memindai semua modul atau semua nama.
#[test]
fn banyak_modul_dan_nama_tetap_linear() {
    let n = 400;
    let mut semua: Vec<(String, String)> = Vec::new();
    for m in 0..n {
        let mut s: String = (0..n).map(|x| format!("impor \"m{x}\"\n")).collect();
        for i in 0..50 {
            let t = (m * 7 + i) % n;
            s += &format!(
                "struk S{i} {{ a: bil }}\nfungsi f{i}(x: m{t}::S{i}) -> bil {{ kembali m{t}::g{t}_{i}(x) }}\nfungsi g{m}_{i}(x: S{i}) -> bil {{ kembali x.a }}\n"
            );
        }
        semua.push((format!("m{m}"), s));
    }
    let utama = "impor \"m0\"\nfungsi utama() { cetak(g0_1(m0::S1 { a: 7 })) }\n";
    semua.push(("utama".into(), utama.into()));
    let f = tulis_modul("modul", &semua);
    let (o, t) = jalankan_terukur(&["jalan", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", galat(&o));
    assert_eq!(String::from_utf8_lossy(&o.stdout), "7\n");
    assert!(t < BATAS, "{t:?}");

    // Nama rancu dari ratusan modul, dan nama yang tidak ada di mana pun.
    let mut utama: String = (0..n).map(|m| format!("impor \"m{m}\"\n")).collect();
    utama += "fungsi utama() {\n";
    for i in 0..20_000 {
        utama += &format!("    f{}();\n    zz{i}();\n    m1::zz{i}();\n", i % 50);
    }
    utama += "}\n";
    let f = tulis_modul("modul", &[("utama".into(), utama)]);
    let (o, t) = jalankan_terukur(&["periksa", f.to_str().unwrap()]);
    let g = galat(&o);
    assert!(g.contains("fungsi `f0` ada di modul `m0` dan `m1`"), "{g}");
    assert!(g.contains("modul `m1` tidak punya fungsi `zz0`"), "{g}");
    assert!(t < BATAS, "{t:?}");
}

#[test]
fn banyak_impor_selektif_dan_rantai_alias_tetap_linear() {
    let n = 20_000;
    let mut a = String::from("jenis A0 = bil;\n");
    let mut pilihan = Vec::new();
    let mut badan = String::new();
    for i in 0..n {
        a += &format!(
            "fungsi f{i}() -> A{i} {{ kembali {i} }}\njenis A{} = A{i};\n",
            i + 1
        );
        pilihan.push(format!("f{i} sebagai g{i}"));
        badan += &format!("    s += g{i}();\n");
    }
    let utama = format!(
        "impor {} dari \"a\"\nfungsi utama() {{\n    ubah s = 0;\n{badan}    cetak(s)\n}}\n",
        pilihan.join(", ")
    );
    let f = tulis_modul("pilih", &[("a".into(), a), ("utama".into(), utama)]);
    let (o, t) = jalankan_terukur(&["jalan", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", galat(&o));
    assert_eq!(
        String::from_utf8_lossy(&o.stdout),
        format!("{}\n", n * (n - 1) / 2)
    );
    assert!(t < BATAS, "{t:?}");

    // Alias yang tiap tingkatnya membungkus tidak boleh tumbuh tanpa batas.
    let mut s = String::from("jenis A0 = bil;\n");
    for i in 0..n {
        s += &format!("jenis A{} = Daftar<A{i}>;\n", i + 1);
    }
    let f = tulis("alias_dalam.ns", &(s + "fungsi utama() { }\n"));
    let (o, t) = jalankan_terukur(&["periksa", f.to_str().unwrap()]);
    assert!(galat(&o).contains("E0115"), "{}", galat(&o));
    assert!(t < BATAS, "{t:?}");
}

/// Setiap susunan tipe mendapat salinannya sendiri. Banyaknya salinan boleh
/// sebanding dengan programnya, dan tahap sesudahnya tetap linear.
#[test]
fn ribuan_salinan_generik_tetap_linear() {
    let n = 5_000;
    let mut s = String::from(
        "struk Kotak<T> { isi: T }\nfungsi id<T>(x: T) -> T { kembali x }\n\
         fungsi bungkus<T>(x: T) -> Kotak<T> { kembali Kotak { isi: id(x) } }\n",
    );
    let mut badan = String::new();
    for i in 0..n {
        // Rantai fungsi generik, dan satu tipe baru untuk setiap baris.
        s += &format!(
            "fungsi f{i}<T>(x: T) -> T {{ kembali f{}(x) }}\nstruk S{i} {{ x: bil }}\n",
            i + 1
        );
        badan += &format!("    s += bungkus(S{i} {{ x: {i} }}).isi.x;\n");
        badan += "    s += id(1);\n";
    }
    s += &format!("fungsi f{n}<T>(x: T) -> T {{ kembali x }}\n");
    s += &format!("fungsi utama() {{\n    ubah s = f0(0);\n{badan}    cetak(s)\n}}\n");
    let f = tulis("salinan.ns", &s);
    let f = f.to_str().unwrap();
    for perintah in ["periksa", "ir"] {
        let (o, t) = jalankan_terukur(&[perintah, f]);
        assert!(o.status.success(), "{}", galat(&o));
        assert!(t < BATAS, "{perintah}: {t:?}");
    }
    let (o, t) = jalankan_terukur(&["jalan", f]);
    assert!(o.status.success(), "{}", galat(&o));
    let harap = format!("{}\n", n * (n - 1) / 2 + n);
    assert_eq!(String::from_utf8_lossy(&o.stdout), harap);
    assert!(t < BATAS, "{t:?}");
}

/// Program pendek dapat meminta salinan yang berlipat ganda atau tidak
/// berujung. Semuanya ditolak dengan satu galat sebelum sempat membesar.
#[test]
fn salinan_generik_yang_meledak_ditolak_dengan_cepat() {
    let awal = "struk K<T> { isi: T }\nstruk P<A, B> { a: A, b: B }\n";
    let ujung = "fungsi utama() { }\n";
    let rantai: String = (0..60)
        .map(|i| {
            format!(
                "struk S{i}<T> {{ a: S{0}<K<T>>, b: S{0}<P<T, bil>> }}\n",
                i + 1
            )
        })
        .collect();
    let alias: String = (0..60)
        .map(|i| format!("jenis A{i} = P<A{0}, A{0}>\n", i + 1))
        .collect();
    let besar: String = (0..2_000)
        .map(|i| format!("    tetap v{i} = x;\n"))
        .collect();
    let banyak: String = (0..2_000)
        .map(|i| format!("struk S{i} {{ x: bil }}\nfungsi g{i}() {{ b(S{i} {{ x: {i} }}) }}\n"))
        .collect();
    let kasus = [
        (
            "berlipat",
            "fungsi f<T>(x: T, n: bil) {\n    jika n > 0 { f(P { a: x, b: 1 }, n - 1); f(P { a: 1, b: x }, n - 1) }\n}\nfungsi g() { f(1, 3) }\n".to_string(),
            "E0409",
        ),
        (
            "membesar",
            "fungsi f<T>(x: T, n: bil) {\n    jika n > 0 { f(P { a: x, b: x }, n - 1) }\n}\nfungsi g() { f(1, 3) }\n".to_string(),
            "E0412",
        ),
        (
            "struk",
            format!("{rantai}struk S60<T> {{ a: T }}\nfungsi f(x: S0<bil>) {{ }}\n"),
            "E0409",
        ),
        (
            "alias",
            format!("{alias}jenis A60 = bil\nfungsi f(x: A0) {{ }}\n"),
            "E0408",
        ),
        // Badan panjang kali banyak tipe: kuadratik terhadap programnya.
        (
            "hasil_kali",
            format!("fungsi b<T>(x: T) {{\n{besar}}}\n{banyak}"),
            "E0409",
        ),
    ];
    for (nama, isi, kode) in kasus {
        let f = tulis(&format!("ledak_{nama}.ns"), &format!("{awal}{isi}{ujung}"));
        let (o, t) = jalankan_terukur(&["periksa", f.to_str().unwrap()]);
        let g = galat(&o);
        assert!(g.contains(kode), "{nama}: {g}");
        assert_eq!(g.matches("galat[").count(), 1, "{nama}: {g}");
        assert!(t < BATAS, "{nama}: {t:?}");
    }
}

/// Rantai struk generik: alasan penolakannya tidak boleh menyebut seluruh
/// jalurnya, dan `f(f(f(…)))` tidak menyimpulkan ulang isinya.
#[test]
fn rantai_generik_panjang_tetap_linear() {
    let n = 30_000;
    let rantai: String = (0..n)
        .map(|i| format!("struk S{i}<T> {{ a: S{}<T> }}\n", i + 1))
        .collect();
    let s = format!(
        "{rantai}struk S{n}<T> {{ a: T, b: [T; 700000] }}\nfungsi f(x: S0<teks>) {{ }}\nfungsi utama() {{ }}\n"
    );
    let f = tulis("rantai_generik.ns", &s);
    let (o, t) = jalankan_terukur(&["periksa", f.to_str().unwrap()]);
    let g = galat(&o);
    assert!(
        g.contains(&format!("medan `b` di `S{n}`")) && g.len() < 2_000,
        "{g}"
    );
    assert!(t < BATAS, "{t:?}");

    let sarang = format!("{}x{}", "id(".repeat(30), ")".repeat(30));
    let baris = format!("    s += {sarang} % 7;\n").repeat(2_000);
    let s = format!(
        "fungsi id<T>(x: T) -> T {{ kembali x }}\nfungsi utama() {{\n    ubah s = 0; tetap x = 9;\n{baris}    cetak(s)\n}}\n"
    );
    let f = tulis("sarang_generik.ns", &s);
    let (o, t) = jalankan_terukur(&["jalan", f.to_str().unwrap()]);
    assert_eq!(
        String::from_utf8_lossy(&o.stdout),
        "4000\n",
        "{}",
        galat(&o)
    );
    assert!(t < BATAS, "{t:?}");
}

/// Ribuan tipe yang saling memuat dalam satu lingkaran, dan satu enumerasi
/// yang memuat dirinya di setiap variannya.
#[test]
fn tipe_rekursif_besar_linear() {
    let n = 15_000;
    let mut s: String = (0..n)
        .map(|i| {
            let (a, b) = ((i + 1) % n, (i + 7) % n);
            format!("enumerasi E{i} {{ N{i}, A{i}(E{a}, bil), B{i}(S{i}) }}\nstruk S{i} {{ e: E{b}, d: Daftar<S{i}> }}\n")
        })
        .collect();
    s += "fungsi utama() { tetap e = E0::A0(E1::N1, 1); cetak(e == E0::N0) }\n";
    let lingkaran = tulis("tipe_lingkaran.ns", &s);

    let varian: Vec<String> = (0..n).map(|i| format!("V{i}(E, bil)")).collect();
    let bangun: Vec<String> = (0..n / 4)
        .map(|i| format!("e = E::V{i}(e, {i});\n"))
        .collect();
    let s = format!(
        "enumerasi E {{ N, {} }}\nfungsi utama() {{ ubah e = E::N;\n{}cetak(e == E::N) }}\n",
        varian.join(", "),
        bangun.concat()
    );
    let varian = tulis("tipe_varian_rekursif.ns", &s);
    for f in [&lingkaran, &varian] {
        for perintah in ["periksa", "ir", "jalan"] {
            let (o, t) = jalankan_terukur(&[perintah, f.to_str().unwrap()]);
            assert!(o.status.success(), "{perintah}: {}", galat(&o));
            assert!(t < BATAS, "{perintah} {}: {t:?}", f.display());
        }
    }

    // Tanpa varian penutup: satu galat untuk seluruh lingkaran.
    let s: String = (0..n)
        .map(|i| format!("enumerasi E{i} {{ A{i}(E{}) }}\n", (i + 1) % n))
        .collect();
    let f = tulis("tipe_buntu.ns", &format!("{s}fungsi utama() {{ }}\n"));
    let (o, t) = jalankan_terukur(&["periksa", f.to_str().unwrap()]);
    let g = galat(&o);
    assert_eq!(g.matches("galat[").count(), 1, "{g}");
    assert!(t < BATAS, "{t:?}");
}

/// Membuat, membalik, membandingkan, dan membuang struktur dalam sebanding
/// dengan jumlah simpulnya; menyentuh simpul yang dalam tidak menelusuri
/// ulang jalurnya dari akar.
#[test]
fn struktur_dalam_linear_saat_jalan() {
    let isi = r#"
enumerasi S { K, X(bil, S) }
struk R { d: Daftar<R>, n: bil }
fungsi balik(s: S) -> S {
    ubah s = s
    ubah h = S::K
    selama s != S::K { cocok s { kasus X(v, e) { h = S::X(v, h); s = e } kasus K { } } }
    kembali h
}
fungsi naik(s: &ubah S) {
    cocok s { kasus K { } kasus X(v, e) { v += 1; naik(e); v += 1 } }
}
fungsi turun(r: &ubah R, k: bil) {
    r.n += 1
    jika k > 0 {
        jika r.d.panjang() == 0 { r.d.tambah(R { d: daftar(), n: 0 }) }
        r.d[0].n += 1
        turun(&ubah r.d[0], k - 1)
        r.d[0].n -= 1
    }
}
fungsi utama() {
    ubah a = S::K
    ubah b = S::K
    untuk i dalam 0..200000 { a = S::X(i, a); b = S::X(199999 - i, b) }
    a = balik(a)
    cetak(a == b)
    untuk i dalam 0..1000 { ubah c = S::K; untuk j dalam 0..100 { c = S::X(j, c) } a = S::X(i, a) }
    ubah p = S::K
    untuk i dalam 0..2000 { p = S::X(0, p) }
    untuk i dalam 0..40 { naik(&ubah p) }
    cocok p { kasus X(v, _) { cetak(v) } kasus K { } }
    ubah r = R { d: daftar(), n: 0 }
    untuk i dalam 0..40 { turun(&ubah r, 2000) }
    cetak(r.n, r.d[0].n)
    ubah d: Daftar<S> = daftar()
    d.tambah(b)
    untuk i dalam 0..100000 { d.tambah(S::K); d.tukar(0, d.panjang() - 1); tetap x = d.keluarkan(); d.tambah(x); d.tukar(0, d.panjang() - 1) }
    cetak(d.panjang())
}
"#;
    let f = tulis("struktur_dalam.ns", isi);
    for perintah in ["jalan", "jalankan"] {
        let (o, t) = jalankan_terukur(&[perintah, f.to_str().unwrap()]);
        if perintah == "jalankan" && galat(&o).contains("butuh `llc` atau `clang`") {
            eprintln!("biner dilewati: {}", galat(&o));
            continue;
        }
        let keluar = String::from_utf8_lossy(&o.stdout);
        assert_eq!(keluar, "benar\n80\n4040\n100001\n", "{}", galat(&o));
        assert!(t < BATAS, "{perintah}: {t:?}");
    }
}

/// Program berisi ribuan closure, closure yang menangkap ribuan variabel, dan
/// ribuan pinjaman yang silih berganti: setiap tahap sebanding ukurannya.
#[test]
fn ribuan_closure_dan_tangkapan_linear() {
    let n = 12_000;
    let deret = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let jumlah = n * (n - 1) / 2;
    let kasus = [
        (
            "pinjam",
            format!(
                "fungsi t(f: &ubah fungsi()) {{ f() }}\nfungsi utama() {{\n{}t(|| {{\n{}}})\nubah s = 0\n{}cetak(s) }}\n",
                deret(&|i| format!("ubah v{i} = {i}\n")),
                deret(&|i| format!("v{i} += 1\n")),
                deret(&|i| format!("s += v{i}\n")),
            ),
            jumlah + n,
        ),
        (
            "milik",
            format!(
                "fungsi utama() {{\n{}tetap f: fungsi() -> bil = || {{ ubah s = 0\n{}s }}\ncetak(f()) }}\n",
                deret(&|i| format!("tetap v{i} = \"a\" + \"b\"\n")),
                deret(&|i| format!("s += v{i}.panjang()\n")),
            ),
            2 * n,
        ),
        (
            "banyak",
            format!(
                "fungsi t(f: &fungsi(bil) -> bil) -> bil {{ kembali f(1) }}\nfungsi utama() {{ ubah d: Daftar<fungsi(bil) -> bil> = daftar(); ubah s = 0; tetap k = 1\n{}untuk f dalam d {{ s += f(0) }}\ncetak(s) }}\n",
                deret(&|i| format!("d.tambah(|x| x + {i} + k); s += t(|x| x - k)\n")),
            ),
            jumlah + n,
        ),
        (
            "gantian",
            format!(
                "fungsi t(f: &ubah fungsi()) {{ f() }}\nfungsi utama() {{\nubah d: Daftar<bil> = daftar()\nuntuk j dalam 0..2 {{\n{}}}\ncetak(d.panjang()) }}\n",
                deret(&|i| format!("t(|| d.tambah({i} + j))\n")),
            ),
            2 * n,
        ),
        (
            "generik",
            format!(
                "fungsi g<T, U>(x: T, f: &fungsi(T) -> U) -> U {{ kembali f(x) }}\nfungsi utama() {{ ubah s = 0\n{}cetak(s) }}\n",
                deret(&|i| format!("s += g({i}, |x| g(x, |y| y + x))\n")),
            ),
            2 * jumlah,
        ),
    ];
    for (nama, isi, harap) in kasus {
        let f = tulis(&format!("closure_{nama}.ns"), &isi);
        for perintah in ["periksa", "ir", "jalan"] {
            let (o, t) = jalankan_terukur(&[perintah, f.to_str().unwrap()]);
            assert!(o.status.success(), "{nama}: {}", galat(&o));
            assert!(t < BATAS, "{nama} {perintah}: {t:?}");
            if perintah == "jalan" {
                let k = String::from_utf8_lossy(&o.stdout);
                assert_eq!(k, format!("{harap}\n"), "{nama}");
            }
        }
    }
    // Setiap closure yang salah dilaporkan tanpa menelusuri ulang yang lain.
    let salah = format!(
        "fungsi utama() {{\n{}}}\n",
        deret(&|i| format!("tetap f{i} = |x, y| x + y\n"))
    );
    let f = tulis("closure_salah.ns", &salah);
    let (o, t) = jalankan_terukur(&["periksa", f.to_str().unwrap()]);
    assert!(galat(&o).contains("E0414"), "{}", galat(&o));
    assert!(t < BATAS, "{t:?}");
}

/// `urutkan` memanggil pembandingnya paling banyak n·(⌈log₂ n⌉ + 1) kali untuk segala
/// susunan, juga bila pembandingnya tidak masuk akal.
#[test]
fn urutkan_tidak_pernah_kuadratik() {
    let program = |n: usize| {
        format!(
            r#"
fungsi hitung(d: Daftar<bil>, f: &fungsi(bil, bil) -> log) -> bil {{
    ubah d = d
    ubah c = 0
    d.urutkan(|a, b| {{ c += 1; f(a, b) }})
    kembali c
}}
fungsi isi(f: &fungsi(bil) -> bil) -> Daftar<bil> {{
    ubah d: Daftar<bil> = daftar()
    untuk i dalam 0..{n} {{ d.tambah(f(i)) }}
    kembali d
}}
fungsi utama() {{
    cetak(hitung(isi(|i| i), |a, b| a < b))
    cetak(hitung(isi(|i| -i), |a, b| a < b))
    cetak(hitung(isi(|i| 7), |a, b| a < b))
    cetak(hitung(isi(|i| i % 1000 * (i % 7)), |a, b| a < b))
    cetak(hitung(isi(|i| i), |a, b| benar))
    cetak(hitung(isi(|i| i), |a, b| (a * 31 + b) % 3 == 0))
    untuk k dalam 0..4 {{
        ubah d = isi(|i| cocok k {{ kasus 0 -> i, kasus 1 -> -i, kasus 2 -> 7, lainnya -> i * 7919 % 10007 }})
        d.urutkan()
        ubah urut = benar
        untuk i dalam 1..d.panjang() {{ jika d[i] < d[i - 1] {{ urut = salah }} }}
        tulis(jika urut {{ "u" }} lain {{ "x" }})
    }}
    cetak("")
}}
"#
        )
    };
    for (perintah, n) in [("jalan", 50_000usize), ("jalankan", 1_000_000)] {
        let f = tulis(&format!("urut_{perintah}.ns"), &program(n));
        let (o, t) = jalankan_terukur(&[perintah, f.to_str().unwrap()]);
        if perintah == "jalankan" && galat(&o).contains("butuh `llc` atau `clang`") {
            eprintln!("biner dilewati: {}", galat(&o));
            continue;
        }
        let k = String::from_utf8_lossy(&o.stdout).into_owned();
        let mut baris: Vec<&str> = k.lines().collect();
        assert_eq!(baris.pop(), Some("uuuu"), "{k}{}", galat(&o));
        assert_eq!(baris.len(), 6, "{k}");
        let batas = n * (n.next_power_of_two().trailing_zeros() as usize + 1);
        for b in baris {
            assert!(b.parse::<usize>().unwrap() <= batas, "{perintah}: {k}");
        }
        assert!(t < BATAS, "{perintah}: {t:?}");
    }
}

/// Definisi, lemma, dan kontrak yang saling menyebut. Isi definisi dibuka
/// seperlunya dengan jatah, jadi rantai panjang, definisi yang bercabang dua
/// di setiap lapis, dan argumen angka yang besar tidak meledak.
#[test]
fn definisi_dan_lemma_linear() {
    let deret = |n: usize, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    // Tidak ada `tak terbukti` bila `true`; selalu selesai bila `false`.
    let kasus = [
        (
            "rantai",
            true,
            format!(
                "fungsi f0(x: bil) -> bil {{ kembali x }}\n{}",
                deret(200, &|i| format!(
                    "fungsi f{}(x: bil) -> bil jamin hasil == f{i}(x) {{ kembali f{i}(x) }}\n",
                    i + 1
                )),
            ),
        ),
        (
            "bercabang_dua",
            true,
            format!(
                "fungsi f0(x: bil) -> bil {{ kembali x % 7 }}\n{}lemma l(x: bil) jamin f40(x) == f40(x) {{ }}\n",
                deret(40, &|i| format!(
                    "fungsi f{}(x: bil) -> bil {{ kembali f{i}(x % 9) % 7 + f{i}(x % 9 + 1) % 7 }}\n",
                    i + 1
                )),
            ),
        ),
        (
            "cincin",
            true,
            deret(200, &|i| format!(
                "fungsi f{i}(n: bil) -> bil perlu n >= 0 jamin hasil == 0 {{ jika n == 0 {{ kembali 0 }} kembali f{}(n - 1) }}\n",
                (i + 1) % 200
            )),
        ),
        (
            "lemma",
            true,
            format!(
                "lemma l(n: bil) perlu n >= 0 jamin n * n >= n {{ }}\nfungsi g(x: bil) perlu x >= 0 {{\n{}}}\n",
                deret(5_000, &|i| format!("l({i})\n")),
            ),
        ),
        (
            "invarian",
            true,
            format!(
                "fungsi g(x: bil) perlu x >= 0 {{ ubah s = 0\n{}}}\n",
                deret(2_000, &|_| "untuk i dalam 0..x invarian s >= 0 dan s <= 1000 { jika s < 900 { s += 1 } }\n".into()),
            ),
        ),
        (
            "klausa",
            true,
            format!(
                "fungsi f(n: bil) -> bil\n{}susut {}n {{ jika n <= 0 {{ kembali 0 }} kembali f(n - 1) }}\n",
                deret(3_000, &|i| format!("perlu n >= -{i}\njamin hasil >= -{i}\n")),
                "0, ".repeat(3_000),
            ),
        ),
        (
            // Terlalu panjang untuk dipakai sebagai definisi.
            "badan",
            false,
            format!(
                "fungsi f(n: bil) -> bil perlu n >= 0 dan n < 10 {{\n{}kembali a3000 }}\nlemma l(n: bil) perlu n >= 0 dan n < 10 jamin f(n) >= 0 {{ }}\n",
                deret(3_001, &|i| match i {
                    0 => "tetap a0 = n\n".into(),
                    _ => format!("tetap a{i} = a{} % 10\n", i - 1),
                }),
            ),
        ),
        (
            "angka",
            false,
            "fungsi f(n: bil) -> bil perlu n >= 0 { jika n <= 0 { kembali 0 } kembali f(n - 1) }
lemma l() jamin f(4000000000000000000) == 0 { }
fungsi fib(n: bil) -> bil perlu n >= 0 { jika n < 2 { kembali n } kembali fib(n - 1) + fib(n - 2) }
lemma m() jamin fib(90) == 2880067194370816120 { }
fungsi ack(m: bil, n: bil) -> bil perlu m >= 0 dan n >= 0 susut m, n {
    jika m == 0 { kembali n + 1 } jika n == 0 { kembali ack(m - 1, 1) }
    kembali ack(m - 1, ack(m, n - 1))
}
lemma a() jamin ack(4, 4) == 0 { }
"
            .into(),
        ),
    ];
    for (nama, terbukti, isi) in kasus {
        let f = tulis(
            &format!("definisi_{nama}.ns"),
            &format!("{isi}fungsi utama() {{ }}\n"),
        );
        let (o, lama) = jalankan_terukur(&["bukti", f.to_str().unwrap()]);
        let keluar = String::from_utf8_lossy(&o.stdout);
        if !keluar.contains("ringkasan") {
            assert!(galat(&o).contains("z3"), "{nama}: {}", galat(&o));
            return;
        }
        let akhir = keluar.lines().last().unwrap_or_default();
        assert_eq!(o.status.success(), terbukti, "{nama}: {akhir}");
        assert!(lama < BATAS, "{nama}: {lama:?}");
        eprintln!("{nama}: {lama:?} {akhir}");
    }
}

/// Struk dan enumerasi besar, `cocok` yang panjang, dan banyak `kembali` di
/// verifier: hanya bagian yang disentuh yang dibayar.
#[test]
fn struk_dan_enumerasi_linear_di_verifier() {
    let deret = |n: usize, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let struk = format!(
        "struk S {{ {} }}\n",
        deret(1_000, &|i| format!("m{i}: bil, "))
    );
    let utuh = format!("S {{ {} }}", deret(1_000, &|i| format!("m{i}: {i}, ")));
    let varian = format!(
        "enumerasi V {{ {} }}\n",
        deret(1_000, &|i| format!("V{i}(bil), "))
    );
    let pohon = "enumerasi P { Daun, Cabang(P, bil, P) }\n";
    let kasus = [
        (
            "medan",
            format!(
                "{struk}fungsi f(s: S) -> S jamin hasil.m0 == 1 dan hasil == hasil {{ ubah t = s\n{}kembali t }}\n",
                deret(1_000, &|i| format!("t.m{i} = {}\n", i + 1)),
            ),
        ),
        (
            "utuh",
            format!("{struk}fungsi f() -> S jamin hasil == {utuh} {{ kembali {utuh} }}\n"),
        ),
        (
            "salinan",
            format!(
                "{struk}fungsi f(s: S) {{\n{}}}\n",
                deret(100, &|i| format!("ubah a{i} = s\na{i}.m{i} = 1\ntegas a{i} == a{i}\n")),
            ),
        ),
        (
            "varian",
            format!(
                "{varian}fungsi f(v: V) -> bil jamin hasil >= 0 {{ kembali cocok v {{ {} }} }}\n",
                deret(1_000, &|i| format!("kasus V{i}(_) {{ {i} }} ")),
            ),
        ),
        (
            "kembali",
            format!(
                "{varian}fungsi f(v: V) -> V jamin hasil == v {{ cocok v {{ {} }} }}\n",
                deret(1_000, &|i| format!("kasus V{i}(a) {{ kembali V::V{i}(a) }} ")),
            ),
        ),
        (
            "tulis",
            format!(
                "{varian}fungsi f(v: V) {{ ubah x = v; cocok &ubah x {{ {} }} tegas x == x }}\n",
                deret(1_000, &|i| format!("kasus V{i}(a) {{ a = {i} }} ")),
            ),
        ),
        (
            "berurutan",
            format!(
                "enumerasi E {{ Kosong, Satu(bil) }}\nfungsi f(e: E) -> bil jamin hasil >= 0 {{ ubah c = e; ubah x = 0\n{}kembali x }}\n",
                deret(1_000, &|i| format!(
                    "cocok &ubah c {{ kasus Satu(n) {{ n = {i}; x = n }} lainnya {{ x = 1 }} }}\n"
                )),
            ),
        ),
        (
            "bilangan",
            format!(
                "fungsi f(n: bil) -> bil jamin hasil >= 0 {{ kembali cocok n {{ {} lainnya {{ 0 }} }} }}\n",
                deret(3_000, &|i| format!("kasus {i} {{ n }} ")),
            ),
        ),
        (
            "tipe",
            format!(
                "struk S0 {{ x: bil }}\n{}fungsi f(s: S300, t: S300) {{ ubah u = s; u = t; tegas u == t }}\n",
                deret(300, &|i| format!("struk S{} {{ s: S{i} }}\n", i + 1)),
            ),
        ),
        (
            // Tiap lapis memuat lapis sebelumnya dua kali: 2^14 bilangan.
            "tipe_bercabang",
            format!(
                "struk S0 {{ x: bil }}\n{}fungsi f(s: S14, t: S14) {{ ubah u = s; u = t; tegas u == t }}\n",
                deret(14, &|i| format!("struk S{} {{ a: S{i}, b: S{i} }}\n", i + 1)),
            ),
        ),
        (
            "induksi",
            format!(
                "{pohon}fungsi c(p: &P) -> P {{ kembali cocok p {{ kasus Daun {{ P::Daun }} kasus Cabang(a, m, b) {{ P::Cabang(c(b), m, c(a)) }} }} }}
lemma l(p: &P) jamin c(&c(p)) == p {{ cocok p {{ kasus Cabang(a, _, b) {{\n{}}} lainnya {{ }} }} }}\n",
                deret(200, &|_| "l(a); l(b)\n".into()),
            ),
        ),
        (
            "larik",
            format!(
                "struk T {{ x: bil, y: bil }}\nfungsi f(a: [T; 400]) {{ ubah b = a\n{}tegas b[0].x >= 0 }}\n",
                deret(1_000, &|i| format!("b[{}].x = {i}\n", i % 400)),
            ),
        ),
    ];
    for (nama, isi) in kasus {
        let f = tulis(
            &format!("bentuk_{nama}.ns"),
            &format!("{isi}fungsi utama() {{ }}\n"),
        );
        let (o, lama) = jalankan_terukur(&["bukti", f.to_str().unwrap()]);
        let keluar = String::from_utf8_lossy(&o.stdout);
        if !keluar.contains("ringkasan") {
            assert!(galat(&o).contains("z3"), "{nama}: {}", galat(&o));
            return;
        }
        let akhir = keluar.lines().last().unwrap_or_default();
        assert!(o.status.success(), "{nama}: {akhir}");
        assert!(akhir.contains(" 0 fungsi dilewati"), "{nama}: {akhir}");
        assert!(lama < BATAS, "{nama}: {lama:?}");
        eprintln!("{nama}: {lama:?} {akhir}");
    }
}

/// Pinjaman adalah nama lain untuk tempat asalnya, jadi menulis lewatnya hanya
/// membayar bagian yang ditulis: tidak ada salinan yang ditulis balik di akhir
/// setiap lingkup, dan pinjaman dari pinjaman tidak menumpuk.
#[test]
fn pinjaman_linear_di_verifier() {
    let deret = |n: usize, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let set = "fungsi set(x: &ubah bil, n: bil) -> bil jamin x == n jamin hasil == lama(x) { tetap h = x; x = n; kembali h }\n";
    let medan = deret(1_000, &|i| format!("m{i}: bil, "));
    let kasus = [
        (
            "lokal",
            format!(
                "fungsi f(x: &ubah bil) jamin x == 5999 {{\n{}}}\n",
                deret(6_000, &|i| format!("{{ tetap r = &ubah x; r = {i} }}\n"))
            ),
        ),
        (
            "rantai",
            format!(
                "fungsi f(x: &ubah bil) jamin x == 1 {{ tetap r0 = &ubah x\n{}r5000 = 1 }}\n",
                deret(5_000, &|i| format!("tetap r{} = &ubah r{i}\n", i + 1))
            ),
        ),
        (
            // Lebih dalam dari yang dilacak: dilupakan, bukan ditelusuri.
            "dalam",
            format!(
                "struk S0 {{ x: bil }}\n{}fungsi f(s: &ubah S900) jamin s.b == lama(s).b {{ tetap r900 = &ubah s\n{}r0.x = 1 }}\n",
                deret(900, &|i| format!("struk S{} {{ s: S{i}, b: bil }}\n", i + 1)),
                deret(900, &|i| format!("tetap r{} = &ubah r{}.s\n", 899 - i, 900 - i))
            ),
        ),
        (
            "medan",
            format!(
                "struk S {{ {medan} }}\nfungsi f(s: &ubah S, k: bil) jamin s.m0 == lama(s).m0 atau k > 0 {{\n{}}}\n",
                deret(1_000, &|i| format!("jika k > {i} {{ tetap r = &ubah s.m{i}; r = {i} }}\n"))
            ),
        ),
        (
            "muatan",
            format!(
                "enumerasi V {{ N, B({}) }}\nfungsi f(v: &ubah V) jamin v == V::N atau lama(v) != V::N {{ cocok v {{ kasus B({}) {{\n{}}} lainnya {{ }} }} }}\n",
                deret(1_000, &|_| "bil, ".into()),
                deret(1_000, &|i| format!("m{i}, ")),
                deret(1_000, &|i| format!("m{i} = {i}\n")),
            ),
        ),
        (
            "panggilan",
            format!(
                "{set}fungsi f(a: &ubah [bil; 9]) jamin a[1] == 991 {{\n{}}}\n",
                deret(1_000, &|i| format!("tetap h{i} = set(&ubah a[{}], {i})\n", i % 9 % 8)),
            ),
        ),
        (
            "parameter",
            format!(
                "fungsi f({}) perlu x0 == 0 {} {{\n{}}}\nfungsi g() {{\n{}f({})\ntegas x7 == 4 }}\n",
                deret(1_000, &|i| format!("x{i}: &ubah bil, ")),
                deret(1_000, &|i| format!("jamin x{i} == lama(x{i}) / 2 + 1 ")),
                deret(1_000, &|i| format!("x{i} = x{i} / 2 + 1\n")),
                deret(1_000, &|i| format!("ubah x{i} = {i}\n")),
                deret(1_000, &|i| format!("&ubah x{i}, ")),
            ),
        ),
        (
            "bayangan",
            format!(
                "fungsi f(x: &ubah bil) jamin x == lama(x) {{\n{}}}\n",
                deret(5_000, &|i| format!("{{ tetap x = {i}; {{ tetap x = x + 1; cetak(x) }} }}\n")),
            ),
        ),
        (
            "keluar",
            format!(
                "fungsi f(x: &ubah bil) jamin x >= lama(x) {{\n{}}}\n",
                deret(1_000, &|i| format!("jika x == {i} {{ tetap r = &ubah x; r += 1; kembali }}\n")),
            ),
        ),
        (
            "loop",
            format!(
                "struk T {{ a: bil, b: bil }}\nfungsi f(t: &ubah T, k: bil) jamin t.b == lama(t).b {{ tetap r = &ubah t.a\n{}}}\n",
                deret(1_500, &|_| "untuk i dalam 0..k { r = i }\n".into()),
            ),
        ),
    ];
    for (nama, isi) in kasus {
        let f = tulis(
            &format!("pinjaman_{nama}.ns"),
            &format!("{isi}fungsi utama() {{ }}\n"),
        );
        let (o, lama) = jalankan_terukur(&["bukti", f.to_str().unwrap()]);
        let keluar = String::from_utf8_lossy(&o.stdout);
        if !keluar.contains("ringkasan") {
            assert!(galat(&o).contains("z3"), "{nama}: {}", galat(&o));
            return;
        }
        let akhir = keluar.lines().last().unwrap_or_default();
        assert!(o.status.success(), "{nama}: {akhir}");
        assert!(akhir.contains(" 0 fungsi dilewati"), "{nama}: {akhir}");
        assert!(lama < BATAS, "{nama}: {lama:?}");
        eprintln!("{nama}: {lama:?} {akhir}");
    }
}

/// Setiap operasi `Peta` dan `Himpunan` rata-rata tetap biayanya: juga bila
/// isinya selalu diambil dari depan, dari belakang, atau hampir kosong, dan
/// bila kuncinya berpola.
#[test]
fn peta_linear_saat_jalan() {
    let isi = r#"
struk Berat { nama: teks, isi: [bil; 200] }
fungsi jumlah(p: &Peta<bil, bil>) -> bil { ubah n = 0; untuk k, v dalam p { n += k + v } kembali n }
fungsi utama() {
    tetap n = 200000
    ubah p: Peta<bil, bil> = peta()
    // Kunci berpola: deretan, kelipatan 2^40, dan negatif.
    untuk i dalam 0..n { p[i] = i; p[(i + 1) << 40] = i; p[-i - 1] = i }
    cetak(panjang(p))
    untuk i dalam 0..n { p.hapus((i + 1) << 40); p.hapus(-i - 1) }
    // Ambil dan buang isi pertama, lalu tambahkan lagi di belakang.
    untuk i dalam 0..n { untuk k, v dalam p { tegas k == i dan v == i; henti } p.hapus(i); p[i] = i }
    // Buang dari belakang sambil melihat isi pertama.
    untuk i dalam 1..n { p.hapus(n - i); untuk k dalam p { tegas k == 0; henti } }
    // Hampir kosong, di dalam tabel yang besar.
    untuk i dalam 0..n { tegas jumlah(&p) == 0 }
    cetak(panjang(p), p == p)
    // Antrean yang panjangnya tetap.
    ubah h: Himpunan<teks> = himpunan()
    untuk i dalam 0..n { h.tambah("kunci yang awalannya sama panjang {i}"); jika i >= 8 { h.hapus("kunci yang awalannya sama panjang {i - 8}") } }
    cetak(panjang(h))
    // Nilai besar dipinjam dan dibaca satu medan, tidak disalin.
    ubah b: Peta<bil, Berat> = peta()
    untuk i dalam 0..100 { b[i] = Berat { nama: "b{i}", isi: [i; 200] } }
    ubah m = 0
    untuk i dalam 0..n { m += b[i % 100].isi[i % 200]; b[i % 100].isi[0] += 1; untuk _, x dalam b { m += x.isi[1]; henti } }
    cetak(m)
    // Peta di dalam peta, dipindahkan keluar masuk utuh.
    ubah g: Peta<bil, Peta<bil, bil>> = peta()
    untuk i dalam 0..n { p[i] = 1 }
    g[0] = p
    untuk i dalam 0..n { tetap x = g.keluarkan(i); g[i + 1] = x; g[i + 1][i] += 1 }
    cetak(panjang(g), panjang(g[n]), jumlah(&g[n]) - n * (n - 1) / 2)
}
"#;
    let f = tulis("peta.ns", isi);
    for perintah in ["jalan", "jalankan"] {
        let (o, t) = jalankan_terukur(&[perintah, f.to_str().unwrap()]);
        if perintah == "jalankan" && galat(&o).contains("butuh `llc` atau `clang`") {
            eprintln!("biner dilewati: {}", galat(&o));
            continue;
        }
        let keluar = String::from_utf8_lossy(&o.stdout);
        let harap = "600000\n1benar\n8\n10899000\n1200000400000\n";
        assert_eq!(keluar, harap, "{perintah}: {}", galat(&o));
        assert!(t < BATAS, "{perintah}: {t:?}");
        eprintln!("{perintah}: {t:?}");
    }
}

/// Ribuan peta, tipe kunci yang bertingkat, dan ribuan kesalahan: setiap
/// tahap sebanding dengan ukuran program.
#[test]
fn peta_linear_di_semua_tahap() {
    let deret = |n: usize, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    // Tiap lapis memuat lapis sebelumnya dua kali; hanya muatan paling dalam
    // yang menentukan boleh tidaknya menjadi kunci.
    let lapis = |dasar: &str| {
        format!(
            "enumerasi E0 {{ A, B({dasar}) }}\n{}",
            deret(300, &|i| format!(
                "enumerasi E{} {{ A, B(E{i}), C(E{i}, bil) }}\n",
                i + 1
            )),
        )
    };
    let kasus = [
        (
            "banyak",
            format!(
                "fungsi utama() {{ ubah p: Peta<bil, bil> = peta()\n{}cetak(panjang(p), p[7]) }}\n",
                deret(5_000, &|i| format!("p[{i}] = {i}; p[{i}] += 1\n")),
            ),
            "50008\n",
        ),
        (
            "banyak_tipe",
            format!(
                "{}fungsi utama() {{ ubah n = 0\n{}cetak(n) }}\n",
                deret(800, &|i| format!("struk K{i} {{ x: bil, s: teks }}\n")),
                deret(800, &|i| format!(
                    "jika benar {{ ubah p: Peta<K{i}, K{i}> = peta(); tetap k = K{i} {{ x: {i}, s: \"a\" }}; p[k] = k; untuk a, b dalam p {{ n += a.x + b.x }} }}\n"
                )),
            ),
            "639200\n",
        ),
        (
            "pinjam",
            format!(
                "fungsi utama() {{ ubah p: Peta<bil, Daftar<bil>> = peta(); p[1] = daftar()\n{}cetak(panjang(p[1])) }}\n",
                deret(3_000, &|i| format!(
                    "p[1].tambah({i}); untuk k, v dalam p {{ jika k > panjang(v) {{ cetak(k) }} }}\n"
                )),
            ),
            "3000\n",
        ),
        (
            "bersarang",
            format!(
                "fungsi utama() {{ ubah n = 0; ubah h: Himpunan<bil> = himpunan(); h.tambah(1)\n{}n += 1\n{}cetak(n) }}\n",
                deret(60, &|i| format!("untuk k{i} dalam h {{ n += k{i}\n")),
                deret(60, &|_| "}\n".into()),
            ),
            "61\n",
        ),
    ];
    for (nama, isi, harap) in kasus {
        let f = tulis(&format!("peta_{nama}.ns"), &isi);
        for perintah in ["periksa", "ir", "jalan", "jalankan"] {
            let (o, t) = jalankan_terukur(&[perintah, f.to_str().unwrap()]);
            if perintah == "jalankan" && galat(&o).contains("butuh `llc` atau `clang`") {
                continue;
            }
            assert!(o.status.success(), "{nama}: {}", galat(&o));
            assert!(t < BATAS, "{nama} {perintah}: {t:?}");
            eprintln!("{nama} {perintah}: {t:?}");
            if perintah.starts_with("jalan") {
                assert_eq!(String::from_utf8_lossy(&o.stdout), harap, "{nama}");
            }
        }
    }
    for (nama, isi, kode) in [
        (
            "kunci_bertingkat",
            format!(
                "{}fungsi utama() {{\n{}}}\n",
                lapis("pecah"),
                deret(300, &|i| format!(
                    "ubah p{i}: Himpunan<E{i}> = himpunan()\n"
                )),
            ),
            "E0203",
        ),
        (
            "kunci_salah",
            format!(
                "fungsi utama() {{ ubah p: Peta<teks, bil> = peta()\n{}}}\n",
                deret(20_000, &|i| format!("p[{i}] = 1\n")),
            ),
            "E0420",
        ),
    ] {
        let f = tulis(&format!("peta_{nama}.ns"), &isi);
        let (o, t) = jalankan_terukur(&["periksa", f.to_str().unwrap()]);
        assert!(galat(&o).contains(kode), "{nama}: {}", galat(&o));
        assert!(t < BATAS, "{nama}: {t:?}");
        eprintln!("{nama}: {t:?}");
    }
}
