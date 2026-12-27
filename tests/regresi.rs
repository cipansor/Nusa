use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

fn nusa() -> &'static str {
    env!("CARGO_BIN_EXE_nusa")
}

fn dir(nama: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("nusa-regresi-{}-{}", std::process::id(), nama));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn tulis(d: &Path, nama: &str, isi: &str) -> PathBuf {
    let p = d.join(nama);
    fs::write(&p, isi).unwrap();
    p
}

fn jalankan(args: &[&str]) -> Output {
    Command::new(nusa()).args(args).output().unwrap()
}

fn ada_llc() -> bool {
    ["llc-19", "llc-18", "llc", "clang-19", "clang"]
        .iter()
        .any(|t| {
            Command::new(t)
                .arg("--version")
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false)
        })
}

fn clang() -> Option<&'static str> {
    ["clang-19", "clang"].into_iter().find(|t| {
        Command::new(t)
            .arg("--version")
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false)
    })
}

fn jalankan_asan(nama: &str, isi: &str) -> Option<String> {
    let clang = clang()?;
    let d = dir(nama);
    let f = tulis(&d, "program.ns", isi);
    let ir = jalankan(&["ir", f.to_str().unwrap()]);
    assert!(ir.status.success(), "{}", teks_galat(&ir));
    let ll = d.join("program.ll");
    fs::write(&ll, &ir.stdout).unwrap();
    let biner = d.join("program-asan");
    let rt = Path::new(env!("CARGO_MANIFEST_DIR")).join("runtime/nusa_rt.c");
    let c = Command::new(clang)
        .args(["-fsanitize=address", "-g", "-o"])
        .arg(&biner)
        .arg(&ll)
        .arg(&rt)
        .output()
        .unwrap();
    assert!(c.status.success(), "{}", String::from_utf8_lossy(&c.stderr));
    let mut cmd = Command::new(&biner);
    // LeakSanitizer tidak tersedia di macOS; ASan tetap memeriksa memori.
    if cfg!(target_os = "linux") {
        cmd.env("ASAN_OPTIONS", "detect_leaks=1");
    }
    let run = cmd.output().unwrap();
    assert!(
        run.status.success(),
        "biner ASAN gagal: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    let galat = String::from_utf8_lossy(&run.stderr);
    assert!(!galat.contains("LeakSanitizer"), "{galat}");
    assert!(!galat.contains("AddressSanitizer"), "{galat}");
    Some(teks_keluar(&run))
}

fn teks_keluar(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

fn teks_galat(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

fn periksa(nama: &str, isi: &str, kode: &str) {
    let d = dir(nama);
    let f = tulis(&d, "program.ns", isi);
    let o = jalankan(&["periksa", f.to_str().unwrap()]);
    assert!(!o.status.success(), "{nama}: seharusnya ditolak");
    assert!(
        teks_galat(&o).contains(kode),
        "{nama}: kode {kode} tidak muncul:\n{}",
        teks_galat(&o)
    );
}

/// Jalankan penafsir; bila LLVM tersedia, bandingkan dengan biner native.
fn sama_di_dua_mesin(nama: &str, isi: &str) -> String {
    let d = dir(nama);
    let f = tulis(&d, "program.ns", isi);
    let i = jalankan(&["jalan", f.to_str().unwrap()]);
    assert!(
        i.status.success(),
        "{nama}: penafsir gagal:\n{}",
        teks_galat(&i)
    );
    let keluaran = teks_keluar(&i);
    if ada_llc() {
        let biner = d.join("program");
        let b = jalankan(&["bangun", f.to_str().unwrap(), "-o", biner.to_str().unwrap()]);
        assert!(
            b.status.success(),
            "{nama}: bangun gagal:\n{}",
            teks_galat(&b)
        );
        let run = Command::new(&biner).output().unwrap();
        assert!(
            run.status.success(),
            "{nama}: biner gagal:\n{}",
            teks_galat(&run)
        );
        assert_eq!(keluaran, teks_keluar(&run), "{nama}: penafsir != biner");
    }
    keluaran
}

#[test]
fn min_i64_dapat_ditulis_dan_dibaca() {
    let k = sama_di_dua_mesin(
        "min-i64",
        r#"
fungsi utama() -> bil {
    ub x: bil = -9223372036854775808;
    cetak("x=", x)
    kembali 0
}
"#,
    );
    assert!(k.contains("x=-9223372036854775808"), "{k}");
}

#[test]
fn min_i64_positif_tetap_ditolak() {
    periksa(
        "min-positif",
        r#"
fungsi utama() -> bil {
    cetak(9223372036854775808)
    kembali 0
}
"#,
        "E0004",
    );
}

#[test]
fn overflow_min_tetap_ditangkap_sebagai_kesalahan_runtime() {
    let d = dir("min-overflow");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ub x: bil = -9223372036854775808;
    kembali -x
}
"#,
    );
    let i = jalankan(&["jalan", f.to_str().unwrap()]);
    assert_eq!(i.status.code(), Some(1));
    assert!(teks_galat(&i).contains("luber bilangan"));
}

#[test]
fn min_dibagi_atau_disisa_minus_satu_ditangkap() {
    for (nama, op) in [("bagi", "/"), ("sisa", "%")] {
        let d = dir(nama);
        let f = tulis(
            &d,
            "program.ns",
            &format!(
                "fungsi utama() -> bil {{\n    tetap x: bil = -9223372036854775808;\n    cetak(x {op} -1)\n    kembali 0\n}}\n"
            ),
        );
        let i = jalankan(&["jalan", f.to_str().unwrap()]);
        assert_eq!(
            i.status.code(),
            Some(1),
            "{nama}: penafsir: {}",
            teks_galat(&i)
        );
        assert!(
            teks_galat(&i).contains("luber bilangan"),
            "{nama}: {}",
            teks_galat(&i)
        );
        if ada_llc() {
            let b = d.join("program");
            assert!(
                jalankan(&["bangun", f.to_str().unwrap(), "-o", b.to_str().unwrap()])
                    .status
                    .success()
            );
            let r = Command::new(&b).output().unwrap();
            assert_eq!(r.status.code(), Some(1), "{nama}: biner");
            assert!(
                teks_galat(&r).contains("luber bilangan"),
                "{nama}: {}",
                teks_galat(&r)
            );
        }
    }
}

#[test]
fn konversi_pecah_ke_bulat_dan_sebaliknya() {
    let k = sama_di_dua_mesin(
        "konversi-pecah",
        r#"
fungsi utama() -> bil {
    cetak("a=", 3.99 sebagai bulat, " b=", -3.99 sbg bulat, " c=", 7 sebagai pecahan / 2.0)
    kembali 0
}
"#,
    );
    assert_eq!(k, "a=3 b=-3 c=3.5\n");
}

#[test]
fn konversi_pecah_di_luar_rentang_ditangkap_di_kedua_mesin() {
    let d = dir("pecah-luar");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    cetak(1.0e30 sebagai bil)
    kembali 0
}
"#,
    );
    let i = jalankan(&["jalan", f.to_str().unwrap()]);
    assert_eq!(i.status.code(), Some(1));
    assert!(teks_galat(&i).contains("luber bilangan"));
    if ada_llc() {
        let b = d.join("program");
        assert!(
            jalankan(&["bangun", f.to_str().unwrap(), "-o", b.to_str().unwrap()])
                .status
                .success()
        );
        let r = Command::new(&b).output().unwrap();
        assert_eq!(r.status.code(), Some(1));
        assert!(teks_galat(&r).contains("luber bilangan"));
    }
}

#[test]
fn geser_di_luar_lebar_ditolak() {
    let d = dir("geser");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ub x: bil = 1;
    cetak(x << 64)
    kembali 0
}
"#,
    );
    let i = jalankan(&["jalan", f.to_str().unwrap()]);
    assert_eq!(i.status.code(), Some(1));
    assert!(teks_galat(&i).contains("geser tidak sah"));
}

#[test]
fn takaman_mematikan_penjaga_dan_wajib_opt_in() {
    let src = r#"
fungsi utama() -> bil {
    ub x: bil = 9223372036854775807;
    takaman { x = x + 1 }
    cetak("x=", x)
    kembali 0
}
"#;
    periksa("takaman-tanpa-izin", src, "E0385");
    let d = dir("takaman");
    let f = tulis(&d, "program.ns", src);
    let i = jalankan(&["jalan", f.to_str().unwrap(), "--boleh-takaman"]);
    assert!(i.status.success(), "{}", teks_galat(&i));
    assert_eq!(teks_keluar(&i), "x=-9223372036854775808\n");
    if ada_llc() {
        let b = d.join("program");
        let c = jalankan(&[
            "bangun",
            f.to_str().unwrap(),
            "--boleh-takaman",
            "-o",
            b.to_str().unwrap(),
        ]);
        assert!(c.status.success(), "{}", teks_galat(&c));
        let r = Command::new(&b).output().unwrap();
        assert!(r.status.success());
        assert_eq!(teks_keluar(&r), "x=-9223372036854775808\n");
    }
}

#[test]
fn cocok_harus_lengkap_dan_varian_harus_ada() {
    periksa(
        "cocok-lengkap",
        r#"
pilihan A { X, Y }
fungsi f(a: A) -> bil {
    cocok a { kasus X { kembali 1 } }
}
fungsi utama() -> bil { kembali 0 }
"#,
        "E0382",
    );
    periksa(
        "cocok-varian",
        r#"
pilihan A { X, Y }
fungsi f(a: A) -> bil {
    cocok a { kasus X { kembali 1 } kasus Z { kembali 2 } }
}
fungsi utama() -> bil { kembali 0 }
"#,
        "E0380",
    );
}

#[test]
fn muatan_varian_dibawa_dan_dicocokkan_di_dua_mesin() {
    let k = sama_di_dua_mesin(
        "muatan-varian",
        r#"
enumerasi Bentuk { Lingkaran(pecah), Kotak(pecah), Titik }
struk Gambar { wujud: Bentuk, nama: teks }
enumerasi Pesan { Angka(bil), Teks(teks), Tanda(log), Huruf(huruf), Kecil(bil8), Kosong }

fungsi luas(b: Bentuk) -> pecah {
    cocok b {
        kasus Lingkaran(r) { kembali 3.0 * r * r }
        kasus Kotak(s) { kembali s * s }
        kasus Titik { kembali 0.0 }
    }
}

fungsi tampil(p: Pesan) {
    cocok p {
        kasus Angka(n) { cetak("angka=", n) }
        kasus Teks(s) { cetak("teks=", s) }
        kasus Tanda(b) { cetak("tanda=", b) }
        kasus Huruf(c) { cetak("huruf=", c) }
        kasus Kecil(n) { cetak("kecil=", n) }
        kasus Kosong { cetak("kosong") }
    }
}

fungsi utama() -> bil {
    cetak(luas(Bentuk::Lingkaran(2.0)), " ", luas(Bentuk::Kotak(3.0)), " ", luas(Bentuk::Titik))
    tampil(Pesan::Angka(7))
    tampil(Pesan::Teks("halo"))
    tampil(Pesan::Tanda(benar))
    tampil(Pesan::Huruf('a'))
    tampil(Pesan::Kecil(9))
    tampil(Pesan::Kosong)
    ubah g: Gambar = Gambar { wujud: Bentuk::Kotak(4.0), nama: "k" };
    cetak(g.nama, " ", luas(g.wujud))
    kembali 0
}
"#,
    );
    assert_eq!(
        k,
        "12 9 0\nangka=7\nteks=halo\ntanda=benar\nhuruf=a\nkecil=9\nkosong\nk 16\n"
    );
}

#[test]
fn muatan_varian_yang_salah_ditolak() {
    periksa(
        "muatan-hilang",
        r#"
enumerasi E { A(bil), B }
fungsi utama() -> bil { ubah e: E = E::A; kembali 0 }
"#,
        "E0387",
    );
    periksa(
        "muatan-berlebih",
        r#"
enumerasi E { A(bil), B }
fungsi utama() -> bil { ubah e: E = E::B(1); kembali 0 }
"#,
        "E0388",
    );
    periksa(
        "muatan-ikat-salah",
        r#"
enumerasi E { A(bil), B }
fungsi utama() -> bil {
    ubah e: E = E::B;
    cocok e { kasus A { cetak(1) } kasus B(n) { cetak(n) } }
    kembali 0
}
"#,
        "E0390",
    );
    periksa(
        "muatan-pinjaman",
        r#"
enumerasi E { A(&bil), B }
fungsi utama() -> bil { kembali 0 }
"#,
        "E0386",
    );
    periksa(
        "muatan-pinjaman-alias",
        r#"
jenis R = &bil;
enumerasi E { A(R), B }
fungsi utama() -> bil { kembali 0 }
"#,
        "E0386",
    );
}

#[test]
fn enum_pemilik_heap_tidak_menyalin() {
    periksa(
        "muatan-tidak-salin",
        r#"
enumerasi E { A(Daftar<bil>), B }
fungsi pakai(e: E) -> bil { kembali 1 }
fungsi utama() -> bil {
    ubah e: E = E::A(daftar());
    cetak(pakai(e));
    cetak(pakai(e));
    kembali 0
}
"#,
        "E0320",
    );
}

#[test]
fn alias_dipakai_di_muatan_enum_dan_konstruktor() {
    let k = sama_di_dua_mesin(
        "muatan-alias",
        r#"
jenis Angka = bil;
enumerasi E { A(Angka), B }
fungsi utama() -> bil {
    ubah e: E = E::A(1 sebagai Angka);
    cocok e {
        kasus A(n) { cetak(n) }
        kasus B { cetak(0) }
    }
    kembali 0
}
"#,
    );
    assert_eq!(k, "1\n");
}

#[test]
fn cetak_tidak_memindahkan_enum_bermuatan() {
    let k = sama_di_dua_mesin(
        "cetak-muatan",
        r#"
enumerasi E { A(bil), B }
fungsi utama() -> bil {
    ub e: E = E::A(7);
    cetak(e);
    cetak("nilai={e}");
    cocok e {
        kasus A(n) { cetak(n) }
        kasus B { cetak(0) }
    }
    kembali 0
}
"#,
    );
    assert_eq!(k, "A\nnilai=A\n7\n");
}

#[test]
fn cabang_cocok_eksklusif_boleh_memindahkan_nilai_yang_sama() {
    let k = sama_di_dua_mesin(
        "cocok-eksklusif",
        r#"
enumerasi Rute { Kiri, Kanan }
enumerasi Pesan { A(Daftar<bil>), B }
fungsi pakai(p: Pesan) -> bil { kembali 1 }
fungsi utama() -> bil {
    ub pesan: Pesan = Pesan::A(daftar());
    ub r: Rute = Rute::Kiri;
    cocok r {
        kasus Kiri { cetak(pakai(pesan)) }
        kasus Kanan { cetak(pakai(pesan)) }
    }
    kembali 0
}
"#,
    );
    assert_eq!(k, "1\n");
    periksa(
        "cocok-eksklusif-pakai-lagi",
        r#"
enumerasi Rute { Kiri, Kanan }
enumerasi Pesan { A(Daftar<bil>), B }
fungsi pakai(p: Pesan) -> bil { kembali 1 }
fungsi utama() -> bil {
    ub pesan: Pesan = Pesan::A(daftar());
    ub r: Rute = Rute::Kiri;
    cocok r {
        kasus Kiri { cetak(pakai(pesan)) }
        kasus Kanan { cetak(pakai(pesan)) }
    }
    cetak(pakai(pesan));
    kembali 0
}
"#,
        "E0320",
    );
}

#[test]
fn cocok_di_loop_tidak_boleh_memindahkan_nilai_luar() {
    periksa(
        "cocok-loop-pindah",
        r#"
enumerasi E { A(Daftar<bil>), B }
struk S { p: E }
fungsi utama() -> bil {
    ubah s: S = S { p: E::A(daftar()) };
    untuk i dalam 0..2 {
        cocok s.p {
            kasus A(d) { cetak(panjang(d)) }
            kasus B { cetak(0) }
        }
    }
    kembali 0
}
"#,
        "E0320",
    );
}

#[test]
fn cocok_di_loop_boleh_setelah_inisialisasi_ulang() {
    let k = sama_di_dua_mesin(
        "cocok-loop-inisialisasi",
        r#"
enumerasi E { A(bil), B }
struk S { p: E }
fungsi utama() -> bil {
    ubah s: S = S { p: E::A(7) };
    untuk i dalam 0..2 {
        s.p = E::A(7);
        cocok s.p {
            kasus A(n) { cetak(n) }
            kasus B { cetak(0) }
        }
    }
    kembali 0
}
"#,
    );
    assert_eq!(k, "7\n7\n");
}

#[test]
fn cocok_di_loop_boleh_jika_loop_langsung_henti() {
    let k = sama_di_dua_mesin(
        "cocok-loop-henti",
        r#"
enumerasi E { A(bil), B }
struk S { p: E }
fungsi utama() -> bil {
    ubah s: S = S { p: E::A(7) };
    untuk i dalam 0..2 {
        cocok s.p {
            kasus A(n) { cetak(n) }
            kasus B { cetak(0) }
        }
        henti
    }
    kembali 0
}
"#,
    );
    assert_eq!(k, "7\n");
}

#[test]
fn literal_enum_tanpa_muatan_tidak_memblokir_verifikasi() {
    let d = dir("enum-tanpa-muatan-bukti");
    let f = tulis(
        &d,
        "program.ns",
        r#"
enumerasi Status { Aktif, Nonaktif }
fungsi utama() -> bil {
    tegas Status::Aktif != Status::Nonaktif, "tag varian harus berbeda"
    cetak(Status::Aktif);
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("0 fungsi dilewati"), "{gabung}");
    assert!(!gabung.contains("[lewat]"), "{gabung}");
    assert!(gabung.contains("terbukti"), "{gabung}");
    if ada_llc() {
        let biner = d.join("program");
        let b = jalankan(&[
            "bangun",
            f.to_str().unwrap(),
            "-o",
            biner.to_str().unwrap(),
            "--bebas-jaga",
        ]);
        assert!(b.status.success(), "{}", teks_galat(&b));
    }
}

#[test]
fn interpolasi_mempertahankan_urutan_keluaran_di_dua_mesin() {
    let k = sama_di_dua_mesin(
        "interpolasi-urutan",
        r#"
fungsi hitung() -> bil {
    cetak("Menghitung")
    kembali 5
}
fungsi utama() -> bil {
    cetak("Total: {hitung()}")
    kembali 0
}
"#,
    );
    assert_eq!(k, "Total: Menghitung\n5\n");
}

#[test]
fn kata_kunci_di_posisi_nama_ditolak_tanpa_berputar() {
    periksa(
        "kata-kunci-medan",
        r#"
struk S { bentuk: bil }
fungsi utama() -> bil { kembali 0 }
"#,
        "E0102",
    );
    periksa(
        "kata-kunci-varian",
        r#"
enumerasi E { pilihan }
fungsi utama() -> bil { kembali 0 }
"#,
        "E0102",
    );
}

#[test]
fn rujukan_maju_struk_bekerja_dan_siklus_ditolak() {
    let k = sama_di_dua_mesin(
        "rujukan-maju",
        r#"
struk A { b: B }
struk B { x: bil }
fungsi utama() -> bil {
    ubah a: A = A { b: B { x: 3 } };
    cetak(a.b.x)
    kembali 0
}
"#,
    );
    assert_eq!(k, "3\n");
    periksa(
        "siklus-struk",
        r#"
struk A { b: B }
struk B { a: A }
fungsi utama() -> bil { kembali 0 }
"#,
        "E0204",
    );
}

#[test]
fn metode_pada_nilai_tetap_ditolak() {
    periksa(
        "statik",
        r#"
fungsi utama() -> bil {
    tetap d: Daftar<bil> = daftar();
    d.tambah(1)
    kembali d.panjang()
}
"#,
        "E0383",
    );
}

#[test]
fn kedalaman_ekspresi_dibatasi_tanpa_crash() {
    let dalam = format!("{}benar", "!".repeat(20000));
    periksa(
        "kedalaman",
        &format!("fungsi utama() -> bil {{ cetak({dalam}) kembali 0 }}\n"),
        "E0115",
    );
}

#[test]
fn rekursi_penafsir_dibatasi_tanpa_stack_overflow() {
    // Rekursi tak berujung harus berakhir dengan galat rapi (bukan SIGSEGV),
    // berapa pun ukuran bingkai mesin pada profil build ini.
    let d = dir("rekursi");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi naik(n: bil) -> bil {
    jika n < 0 { kembali 0 }
    kembali 1 + naik(n + 1)
}
fungsi utama() -> bil { kembali naik(0) }
"#,
    );
    let i = jalankan(&["jalan", f.to_str().unwrap()]);
    assert_eq!(i.status.code(), Some(1), "{}", teks_galat(&i));
    assert!(teks_galat(&i).contains("rekursi terlalu dalam"));
}

#[test]
fn rekursi_penafsir_dalam_tetap_berjalan() {
    // Penafsir lama berhenti di kedalaman 2000; kini dibatasi oleh anggaran
    // tumpukan utas penafsir, jauh lebih dalam.
    let d = dir("rekursi-dalam");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi turun(n: bil) -> bil {
    jika n == 0 { kembali 0 }
    kembali 1 + turun(n - 1)
}
fungsi utama() -> bil {
    cetak(turun(20000))
    kembali 0
}
"#,
    );
    let i = jalankan(&["jalan", f.to_str().unwrap()]);
    assert_eq!(i.status.code(), Some(0), "{}", teks_galat(&i));
    assert_eq!(String::from_utf8_lossy(&i.stdout), "20000\n");
}

#[test]
fn impor_modul_dan_duplikasi_deklarasi() {
    let d = dir("impor");
    tulis(
        &d,
        "ilmu.ns",
        "fungsi tambah_dua(x: bil) -> bil { kembali x + 2 }\n",
    );
    let utama = tulis(
        &d,
        "utama.ns",
        r#"
impor "ilmu"
fungsi utama() -> bil {
    cetak("hasil=", tambah_dua(5))
    kembali 0
}
"#,
    );
    let i = jalankan(&["jalan", utama.to_str().unwrap()]);
    assert!(i.status.success(), "{}", teks_galat(&i));
    assert_eq!(teks_keluar(&i), "hasil=7\n");
    if ada_llc() {
        let b = d.join("utama");
        let c = jalankan(&["bangun", utama.to_str().unwrap(), "-o", b.to_str().unwrap()]);
        assert!(c.status.success(), "{}", teks_galat(&c));
        let r = Command::new(&b).output().unwrap();
        assert!(r.status.success(), "{}", teks_galat(&r));
        assert_eq!(teks_keluar(&r), "hasil=7\n");
    }

    let d2 = dir("impor-duplikat");
    tulis(&d2, "a.ns", "fungsi sama() -> bil { kembali 1 }\n");
    tulis(&d2, "b.ns", "fungsi sama() -> bil { kembali 2 }\n");
    let m = tulis(
        &d2,
        "utama.ns",
        "impor \"a\"\nimpor \"b\"\nfungsi utama() -> bil { kembali sama() }\n",
    );
    let o = jalankan(&["periksa", m.to_str().unwrap()]);
    assert!(!o.status.success());
    assert!(teks_galat(&o).contains("E0215"), "{}", teks_galat(&o));
}

/// Satu salah tulis menghasilkan satu galat: pemakaian lain yang ikut rusak
/// karenanya tidak dilaporkan lagi.
#[test]
fn satu_salah_tulis_satu_galat() {
    let awal = "\
struk T { x: bil, isi: Daftar<bil> }
enumerasi E { A(bil, T), B(Daftar<bil>), C }
fungsi f(t: &T) -> bil { kembali t.x }
fungsi milik(t: T, d: Daftar<bil>) -> bil { kembali t.x + d.panjang() }
fungsi buat() -> T { kembali T { x: 1, isi: daftar() } }
";
    let kasus = [
        // (badan, kode, letak dalam badan)
        ("cetak(zz(1))", "E0353"),
        ("tetap a = zz(2); cetak(a + 1, -a, a > 2, a == 3, bukan a, a dan benar)", "E0353"),
        ("tetap a: bil = zz(2); cetak(a + 1)", "E0353"),
        ("jika zz(3) { } selama yy { }", "E0353 E0323"),
        ("tetap a = zz; cetak(a[1], a.x, a.panjang(), \"{a}\", a[1..2], [a, 2][0])", "E0323"),
        ("tetap a = zz; untuk i dalam a { cetak(i + 1) } cetak(f(a), f(&a))", "E0323"),
        ("ubah a = zz; a.tambah(1); a.hapus(0); tambah(&ubah a, 2); a = 3; a.x += 2", "E0323"),
        ("zz = 3", "E0323"),
        ("zz += 3", "E0323"),
        ("zz[1].x = 3", "E0323"),
        ("zz.tambah(3)", "E0323"),
        // Sintaks: sisa baris dan sisa deklarasinya tidak dilaporkan lagi.
        ("cetak(1, *0, [2 3], (4, ) + )", "E0112"),
        ("tetap t = T { x 1, isi: daftar() }; cetak(t.x)", "E0111"),
        ("cetak([1, 2 3, 4, 5, 6][0]) cetak(7)", "E0101"),
        ("cetak(1) } cetak(2)\n    jika benar { cetak(3) }\n    cetak(4)\n", "E0104"),
        ("cetak(1)) \n    cetak(2)\n    cetak(3)", "E0112"),
        ("tetap r = &zz; cetak(r.x)", "E0323"),
        ("ubah t = buat(); t.zz = daftar(); t.zz.tambah(3); cetak(t.x)", "E0338 E0338"),
        ("tetap t = buat(); zz(t); cetak(t.x)", "E0353"),
        ("tetap d: Daftar<bil> = daftar(); tetap t = buat(); d.zz(t); cetak(milik(t, d))", "E0352"),
        ("tetap t = T { x: 1, issi: daftar() }; cetak(t.isi.panjang())", "E0345"),
        ("tetap t = T { }; cetak(t.isi.panjang())", "E0346"),
        ("tetap t = TT { x: 1 }; cetak(t.x, f(&t))", "E0342"),
        ("tetap e = E::Z(1, 2); cetak(e == E::C)", "E0347"),
        ("tetap e = EE::A(1); cocok e { kasus A(n) -> cetak(n), lainnya { } }", "E0348"),
        (
            "tetap e = E::C; cocok e { kasus Z(n, t) { cetak(n + 1, t.isi[0], n == \"a\") n.tambah(3) } lainnya { } }",
            "E0380",
        ),
        (
            "ubah e = E::C; cocok &ubah e { kasus A(n) { n += 1; n.x = 2 } lainnya { } }",
            "E0390",
        ),
        ("tetap n = cocok zz { kasus 1 -> 2, lainnya -> 3 }; cetak(n + 1)", "E0323"),
        ("tetap n = jika benar { zz } lain { 3 }; cetak(n + 1)", "E0323"),
        ("tetap n = jika benar { zz(1) } lain { yy(2) }; cetak(n + 1, n.x)", "E0353 E0353"),
        ("tetap s = \"{zz} {zz + 1}\" + zz; cetak(s)", "E0323 E0323 E0323"),
        ("tetap n = zz sebagai bil8; cetak(n + 1, zz(1) sebagai teks)", "E0323 E0353"),
        ("tetap d: Daftar<bil> = daftar(); cetak(d.zz + 1, d[zz] + 1)", "E0339 E0323"),
    ];
    for (i, (badan, kode)) in kasus.iter().enumerate() {
        let src = format!("{awal}fungsi utama() {{\n    {badan}\n}}\n");
        let f = tulis(&dir("salah-tulis"), &format!("s{i}.ns"), &src);
        let o = jalankan(&["periksa", f.to_str().unwrap()]);
        let galat = teks_galat(&o);
        let ada: Vec<&str> = galat
            .lines()
            .filter_map(|l| l.strip_prefix("galat[")?.split(']').next())
            .collect();
        assert_eq!(ada.join(" "), *kode, "{badan}\n{galat}");
    }
}

#[test]
fn pindah_medan_non_salin_dilacak() {
    periksa(
        "pindah-medan-terlarang",
        r#"
struk S { a: Daftar<bil>, b: bil }
fungsi pakai(d: Daftar<bil>) -> bil { kembali d.panjang() }
fungsi utama() -> bil {
    ub s: S = S { a: daftar(), b: 2 };
    cetak(pakai(s.a))
    cetak(s.a.panjang())
    kembali 0
}
"#,
        "E0320",
    );
    let k = sama_di_dua_mesin(
        "pindah-medan-sah",
        r#"
struk S { a: Daftar<bil>, b: bil }
fungsi pakai(d: Daftar<bil>) -> bil { kembali d.panjang() }
fungsi utama() -> bil {
    ub s: S = S { a: daftar(), b: 42 };
    cetak("a=", pakai(s.a), " b=", s.b)
    kembali 0
}
"#,
    );
    assert_eq!(k, "a=0 b=42\n");
}

#[test]
fn pinjaman_medan_tak_berubah_dan_pindah_medan_bekerja() {
    let k = sama_di_dua_mesin(
        "medan",
        r#"
struk S { a: Daftar<bil>, b: bil }
fungsi isi(d: &Daftar<bil>) -> bil { kembali d.panjang() }
fungsi utama() -> bil {
    ub d: Daftar<bil> = daftar();
    d.tambah(1); d.tambah(2);
    ub s: S = S { a: d, b: 3 };
    cetak("panjang=", isi(&s.a), " b=", s.b)
    kembali 0
}
"#,
    );
    assert_eq!(k, "panjang=2 b=3\n");
}

#[test]
fn contoh_fitur_lengkap_sama_di_dua_mesin() {
    let src = r#"
bentuk Titik { x: bulat, y: bulat }
pilihan Arah { Utara, Selatan, Timur, Barat }
jenis Sisi = cacah32;

fungsi geser(t: Titik, dx: bulat, dy: bulat) -> Titik {
    kembali Titik { x: t.x + dx, y: t.y + dy };
}

fungsi nama_arah(a: Arah) -> teks {
    cocok a {
        kasus Utara { kembali "utara"; }
        kasus Selatan { kembali "selatan"; }
        kasus Timur { kembali "timur"; }
        kasus Barat { kembali "barat"; }
    }
}

fungsi utama() {
    tp asal: Titik = Titik { x: 1, y: 2 };
    tp tujuan: Titik = geser(asal, 10, 20);
    cetak("tujuan:", tujuan.x, tujuan.y);
    ub n: Sisi = 7;
    n += 1;
    cetak("sisi:", n);
    cetak("arah:", nama_arah(Arah.Timur));
}
"#;
    let k = sama_di_dua_mesin("fitur", src);
    assert_eq!(k, "tujuan:1122\nsisi:8\narah:timur\n");
}

#[test]
fn tulis_ke_elemen_larik_tetap_tidak_hilang() {
    let k = sama_di_dua_mesin(
        "larik-tulis",
        r#"
fungsi utama() -> bil {
    ub a: [bil; 3] = [1, 2, 3];
    a[1] = 9;
    cetak(a[0], ",", a[1], ",", a[2]);
    ub b: [pecah; 2] = [1.5, 2.5];
    b[1] = 4.5;
    cetak(b[0], ",", b[1]);
    kembali 0
}
"#,
    );
    assert_eq!(k, "1,9,3\n1.5,4.5\n");
}

#[test]
fn lingkup_blok_dan_variabel_iterasi_tidak_bocor() {
    let k = sama_di_dua_mesin(
        "lingkup",
        r#"
fungsi utama() -> bil {
    ub i: bil = 7;
    {
        ub i: bil = 10;
        cetak("dalam=", i);
    }
    cetak("luar=", i);
    untuk i dalam 0..2 { cetak("iterasi=", i); }
    cetak("setelah=", i);
    kembali 0
}
"#,
    );
    assert_eq!(k, "dalam=10\nluar=7\niterasi=0\niterasi=1\nsetelah=7\n");
}

#[test]
fn iterasi_daftar_memimjam_wadah_selama_badan() {
    periksa(
        "iterasi-ubah-metode",
        r#"
fungsi utama() -> bil {
    ub d: Daftar<bil> = daftar();
    d.tambah(1); d.tambah(2);
    untuk x dalam d { d.tambah(x) }
    kembali d.panjang()
}
"#,
        "E0336",
    );
    periksa(
        "iterasi-ubah-pinjam",
        r#"
fungsi isi(d: &ubah Daftar<bil>, x: bil) { tambah(d, x) }
fungsi utama() -> bil {
    ub d: Daftar<bil> = daftar();
    d.tambah(1); d.tambah(2);
    untuk x dalam d { isi(&ubah d, x) }
    kembali d.panjang()
}
"#,
        "E0333",
    );
}

#[test]
fn impor_modul_dengan_posisi_sama_tidak_tumpang_tindih() {
    let d = dir("impor-id");
    tulis(
        &d,
        "a.ns",
        r#"
fungsi jum_a() -> bil {
    ub s: bil = 0;
    untuk x dalam [1, 2, 3] { s = s + x }
    kembali s
}
"#,
    );
    tulis(
        &d,
        "b.ns",
        r#"
fungsi jum_b() -> pecah {
    ub s: pecah = 0.0;
    untuk y dalam [1.5, 2.5, 3.5] { s = s + y }
    kembali s
}
"#,
    );
    let f = tulis(
        &d,
        "utama.ns",
        r#"
impor "a"
impor "b"
fungsi utama() -> bil {
    cetak("a=", jum_a(), " b=", jum_b());
    kembali 0
}
"#,
    );
    let i = jalankan(&["jalan", f.to_str().unwrap()]);
    assert!(i.status.success(), "{}", teks_galat(&i));
    assert_eq!(teks_keluar(&i), "a=6 b=7.5\n");
    if ada_llc() {
        let biner = d.join("utama");
        let b = jalankan(&["bangun", f.to_str().unwrap(), "-o", biner.to_str().unwrap()]);
        assert!(b.status.success(), "{}", teks_galat(&b));
        let run = Command::new(&biner).output().unwrap();
        assert!(run.status.success(), "{}", teks_galat(&run));
        assert_eq!(teks_keluar(&run), "a=6 b=7.5\n");
    }
}

#[test]
fn bebas_jaga_menolak_fungsi_yang_dilewati() {
    let d = dir("bebas-jaga-lewat");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi pakai(d: Daftar<bil>) -> bil { kembali d.panjang() }
fungsi utama() -> bil {
    ub d: Daftar<bil> = daftar();
    d.tambah(1);
    kembali pakai(d)
}
"#,
    );
    let biner = d.join("program");
    let o = jalankan(&[
        "bangun",
        f.to_str().unwrap(),
        "-o",
        biner.to_str().unwrap(),
        "--bebas-jaga",
    ]);
    assert!(!o.status.success());
    assert!(
        teks_galat(&o).contains("fungsi yang dilewati"),
        "{}",
        teks_galat(&o)
    );
}

#[test]
fn bebas_jaga_menolak_isi_daftar_yang_belum_dimodelkan() {
    let d = dir("bebas-jaga-muatan");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ub angka: Daftar<bil> = daftar();
    angka.tambah(0);
    cetak(10 / angka[0])
    kembali 0
}
"#,
    );
    let biner = d.join("program");
    let o = jalankan(&[
        "bangun",
        f.to_str().unwrap(),
        "-o",
        biner.to_str().unwrap(),
        "--bebas-jaga",
    ]);
    assert!(!o.status.success());
    assert!(
        teks_galat(&o).contains("fungsi yang dilewati"),
        "{}",
        teks_galat(&o)
    );
    let b = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!b.status.success());
    let gabung = format!("{}{}", teks_keluar(&b), teks_galat(&b));
    assert!(gabung.contains("belum dimodelkan"), "{gabung}");
    assert!(
        gabung.contains("dilewati") || gabung.contains("[lewat]"),
        "{gabung}"
    );
}

fn ada_z3() -> bool {
    Command::new("z3").arg("--version").output().is_ok()
}

#[test]
fn keluar_loop_tidak_vakum_di_verifikator() {
    if !ada_z3() {
        return;
    }
    let d = dir("loop-vakum");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    untuk i dalam 0..3 { cetak(i) }
    tegas salah
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("`tegas` harus selalu benar"), "{gabung}");
}

#[test]
fn daftar_dibebaskan_pada_kembali_dan_lanjut() {
    let Some(keluaran) = jalankan_asan(
        "bebas-daftar",
        r#"
fungsi pakai(d: Daftar<bil>) -> bil { kembali d.panjang() }
fungsi utama() -> bil {
    ub i: bil = 0;
    selama i < 3 {
        ub d: Daftar<bil> = daftar();
        d.tambah(i);
        cetak(pakai(d));
        i = i + 1;
        lanjut;
    }
    ub e: Daftar<bil> = daftar();
    e.tambah(5);
    cetak(pakai(e));
    kembali 0
}
"#,
    ) else {
        return;
    };
    assert_eq!(keluaran, "1\n1\n1\n1\n");
}

#[test]
fn panggilan_di_kepala_loop_memindahkan_argumen_daftar() {
    let program = r#"
fungsi ukuran(d: Daftar<bil>) -> [bil; 1] {
    kembali [d.panjang()]
}
fungsi utama() -> bil {
    ub d: Daftar<bil> = daftar();
    d.tambah(7);
    untuk x dalam ukuran(d) { cetak(x); }
    kembali 0
}
"#;
    let k = sama_di_dua_mesin("kepala-loop", program);
    assert_eq!(k, "1\n");
    if let Some(k) = jalankan_asan("kepala-loop-asan", program) {
        assert_eq!(k, "1\n");
    }
}

#[test]
fn elemen_larik_berisi_daftar_tidak_disalin() {
    periksa(
        "larik-tersimpul-daftar",
        r#"
fungsi utama() -> bil {
    ub d: Daftar<bil> = daftar();
    d.tambah(1);
    ub a = [d];
    ub e = a[0];
    kembali e.panjang()
}
"#,
        "E0377",
    );
}

#[test]
fn indeks_panggilan_pada_penugasan_larik_tetap() {
    let k = sama_di_dua_mesin(
        "indeks-panggilan-tulis",
        r#"
fungsi pilih() -> bil { kembali 1 }
fungsi utama() -> bil {
    ub a: [bil; 2] = [1, 2];
    a[pilih()] = 9;
    cetak(a[0], ",", a[1]);
    kembali 0
}
"#,
    );
    assert_eq!(k, "1,9\n");
}

#[test]
fn indeks_yang_memindahkan_tempat_tujuan_ditolak() {
    periksa(
        "indeks-memindahkan-tujuan",
        r#"
fungsi indeks(d: Daftar<bil>) -> bil { kembali 0 }
fungsi utama() -> bil {
    ub a: Daftar<bil> = daftar();
    a.tambah(1);
    a[indeks(a)] = 9;
    kembali a[0]
}
"#,
        "E0320",
    );
}

#[test]
fn indeks_daftar_boleh_memindahkan_wadah_lain() {
    let program = r#"
fungsi indeks(d: Daftar<bil>) -> bil { kembali d.panjang() }
fungsi utama() -> bil {
    ub a: Daftar<bil> = daftar();
    a.tambah(1); a.tambah(2);
    ub d: Daftar<bil> = daftar();
    d.tambah(3);
    a[indeks(d)] = d.panjang();
    cetak(a[1]);
    kembali 0
}
"#;
    let k = sama_di_dua_mesin("indeks-daftar-lain", program);
    assert_eq!(k, "1\n");
    if let Some(k) = jalankan_asan("indeks-daftar-lain-asan", program) {
        assert_eq!(k, "1\n");
    }
}

#[test]
fn nilai_tugas_dievaluasi_sebelum_indeks_tujuan() {
    let program = r#"
fungsi indeks(d: Daftar<bil>) -> bil { kembali d.panjang() }
fungsi utama() -> bil {
    ub a: [bil; 2] = [1, 2];
    ub d: Daftar<bil> = daftar();
    d.tambah(3);
    a[indeks(d)] = d.panjang();
    cetak(a[1]);
    kembali 0
}
"#;
    let k = sama_di_dua_mesin("nilai-sebelum-indeks", program);
    assert_eq!(k, "1\n");
    if let Some(k) = jalankan_asan("nilai-sebelum-indeks-asan", program) {
        assert_eq!(k, "1\n");
    }
}

#[test]
fn ir_menandai_fungsi_untuk_address_sanitizer() {
    let d = dir("ir-asan");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ub d: Daftar<bil> = daftar();
    d.tambah(7);
    kembali d[0]
}
"#,
    );
    let ir = jalankan(&["ir", f.to_str().unwrap()]);
    assert!(ir.status.success(), "{}", teks_galat(&ir));
    let teks = teks_keluar(&ir);
    assert!(teks.contains("sanitize_address"), "{teks}");

    let Some(clang) = clang() else {
        return;
    };
    let ll = d.join("program.ll");
    fs::write(&ll, &ir.stdout).unwrap();
    let hasil = d.join("asan.ll");
    let c = Command::new(clang)
        .args(["-fsanitize=address", "-O0", "-S", "-emit-llvm", "-o"])
        .arg(&hasil)
        .arg(&ll)
        .output()
        .unwrap();
    assert!(c.status.success(), "{}", String::from_utf8_lossy(&c.stderr));
    let instrumentasi = fs::read_to_string(&hasil).unwrap();
    assert!(
        instrumentasi.contains("call void @__asan_report_load")
            || instrumentasi.contains("call void @__asan_load"),
        "akses heap tidak diinstrumentasi: {}",
        instrumentasi
    );
}

#[test]
fn bukti_irisan_yang_memendek_tidak_lolos() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-irisan-memendek");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ub a: [bil] = [10, 20];
    ub jalan: log = benar;
    selama jalan {
        a = [10];
        jalan = salah;
    }
    kembali a[1]
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("indeks dalam batas"), "{gabung}");

    let biner = d.join("program");
    let o = jalankan(&[
        "bangun",
        f.to_str().unwrap(),
        "-o",
        biner.to_str().unwrap(),
        "--bebas-jaga",
    ]);
    assert!(!o.status.success());
    assert!(
        teks_galat(&o).contains("--bebas-jaga"),
        "{}",
        teks_galat(&o)
    );
}

#[test]
fn pinjaman_tempat_dengan_indeks_yang_memindahkan_ditolak() {
    periksa(
        "pinjam-indeks-memindahkan",
        r#"
fungsi indeks(d: Daftar<bil>) -> bil { kembali 0 }
fungsi pakai(x: &bil) { cetak("ok") }
fungsi utama() -> bil {
    ub a: Daftar<bil> = daftar();
    a.tambah(1);
    pakai(&a[indeks(a)]);
    kembali 0
}
"#,
        "E0320",
    );
}

#[test]
fn bukti_penulisan_elemen_mempertahankan_panjang_irisan() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-elemen-panjang");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ub a: [bil] = [10, 20];
    untuk i dalam 0..1 { a[0] = 5 }
    tegas a[1] == a[1]
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

#[test]
fn bukti_bayang_lokal_memulihkan_irisan_luar() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-bayang-irisan");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ub a: [bil] = [10, 20];
    {
        a = [1, 2];
        ub a: [bil; 1] = [0];
        a[0] = 3;
    }
    tegas a[0] == 1
    tegas a[1] == 2
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

#[test]
fn bukti_gabung_panjang_irisan_mengikuti_cabang() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-gabung-panjang");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi uji(c: log) -> bil {
    ub a: [bil] = [10, 20];
    jika c {
        ub a: [bil; 1] = [0];
    } selain {
        a = [1];
    }
    kembali a[1]
}
fungsi utama() -> bil { kembali uji(benar) }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");
    assert!(gabung.contains("(ite c_1 2 1)"), "{gabung}");

    let biner = d.join("program");
    let o = jalankan(&[
        "bangun",
        f.to_str().unwrap(),
        "-o",
        biner.to_str().unwrap(),
        "--bebas-jaga",
    ]);
    assert!(!o.status.success());
    assert!(
        teks_galat(&o).contains("--bebas-jaga"),
        "{}",
        teks_galat(&o)
    );
}

#[test]
fn bukti_jamin_hasil_koleksi_yang_salah_ditolak() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-jamin-koleksi");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi satu(x: bil) -> [bil; 1]
    jamin panjang(hasil) == 0
{
    kembali [x]
}
fungsi utama() -> bil {
    ub a: [bil; 1] = satu(7);
    tegas benar
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("jamin (postcondition)"), "{gabung}");
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn bukti_bayang_parameter_tidak_dipakai_di_jamin() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-bayang-parameter");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi uji(x: bil) -> [bil; 1]
    jamin hasil[0] == x
{
    tetap x: bil = 0;
    kembali [x]
}
fungsi utama() -> bil { kembali 0 }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("jamin (postcondition)"), "{gabung}");
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn bukti_pjg_palsu_ditolak_dan_pjg_benar_diterima() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-pjg");
    let f = tulis(
        &d,
        "palsu.ns",
        r#"
fungsi uji() -> [bil; 1]
    jamin pjg(hasil) == 0
{
    kembali [7]
}
fungsi utama() -> bil { kembali 0 }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("jamin (postcondition)"), "{gabung}");
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");

    let f = tulis(
        &d,
        "benar.ns",
        r#"
fungsi uji() -> [bil; 1]
    jamin pjg(hasil) == 1
{
    kembali [7]
}
fungsi utama() -> bil { kembali 0 }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

/// Kontrak boleh menyebut fungsinya sendiri. Isi larik dari fungsi belum
/// dimodelkan, jadi yang bergantung padanya jujur tak terbukti; panjangnya
/// diketahui dari tipenya.
#[test]
fn bukti_kontrak_yang_menyebut_diri_sendiri() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-kontrak-rekursif");
    for (i, (jamin, benar)) in [
        ("panjang(satu(x)) == panjang(hasil)", true),
        ("satu(x)[0] == x", true),
        ("satu(x)[0] == x + 1", false),
        ("satu(x)[0] == satu(x + 1)[0]", false),
    ]
    .into_iter()
    .enumerate()
    {
        let f = tulis(
            &d,
            &format!("program{i}.ns"),
            &format!(
                "fungsi satu(x: bil) -> [bil; 1] jamin {jamin} {{ kembali [x] }}\nfungsi utama() -> bil {{ kembali 0 }}\n"
            ),
        );
        let o = jalankan(&["bukti", f.to_str().unwrap()]);
        let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
        assert!(o.status.code().is_some(), "verifier crashed: {gabung}");
        assert_eq!(o.status.success(), benar, "{jamin}: {gabung}");
    }
}

#[test]
fn bukti_jamin_larik_log_dapat_dibuktikan() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-larik-log");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi uji(a: [log; 1]) -> [log; 1]
    perlu a[0]
    jamin hasil[0]
{
    kembali a
}
fungsi utama() -> bil { kembali 0 }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

#[test]
fn bukti_parameter_hasil_tidak_dipakai_untuk_nilai_kembali() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-parameter-hasil");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi uji(hasil: nat) -> bil
    jamin hasil >= 0
{
    kembali -1
}
fungsi utama() -> bil {
    ub a: bil = uji(0);
    tegas a >= 0
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("`tegas` harus selalu benar"), "{gabung}");
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn bukti_loop_binder_tidak_mengganti_parameter() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-loop-binder");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi uji(x: bil) -> bil
    jamin hasil == x
{
    untuk x dalam 0..1 {
        {
            tetap x: bil = 1;
            kembali 0
        }
    }
    kembali x
}
fungsi utama() -> bil { kembali 0 }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("jamin (postcondition)"), "{gabung}");
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn bukti_kesamaan_larik_log_memakai_batas_panjang() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-kesamaan-larik-log");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi uji(a: [log; 1], b: [log; 1], c: [log; 1]) -> bil
    jamin a == b || a == c || b == c
{
    kembali 0
}
fungsi utama() -> bil { kembali 0 }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

#[test]
fn bukti_kesamaan_pecah_dan_irisan_bersarang_tidak_terbukti() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-kesamaan-tak-didukung");
    let f = tulis(
        &d,
        "pecah.ns",
        r#"
fungsi uji() -> bil
    jamin [1.0] == [2.0]
{
    kembali 0
}
fungsi utama() -> bil { kembali 0 }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");

    let f = tulis(
        &d,
        "bersarang.ns",
        r#"
fungsi uji(a: [[bil]]) -> bil
    perlu panjang(a) >= 2
    jamin a[0] == a[1]
{
    kembali 0
}
fungsi utama() -> bil { kembali 0 }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn bukti_kesamaan_larik_besar_memakai_forall() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-kesamaan-larik-besar");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi uji(a: [bil; 300]) -> bil
    jamin a == a
{
    kembali 0
}
fungsi utama() -> bil { kembali 0 }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("[ok] uji"), "{gabung}");
    assert!(gabung.contains("jamin (postcondition)"), "{gabung}");
    assert!(gabung.contains("terbukti"), "{gabung}");

    let f = tulis(
        &d,
        "berbeda.ns",
        r#"
fungsi uji(a: [bil; 300], b: [bil; 300]) -> bil
    jamin a == b
{
    kembali 0
}
fungsi utama() -> bil { kembali 0 }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("[!!] uji"), "{gabung}");
    assert!(!gabung.contains("[lewat]"), "{gabung}");
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn bukti_jamin_koleksi_berlaku_di_pemanggil() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-batas-jamin-koleksi");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi f() -> [bil; 1]
    jamin hasil[0] == 7
{
    kembali [7]
}
fungsi utama() -> bil {
    ub a: [bil; 1] = f();
    tegas a[0] == 7
    tegas a[0] == 8
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("[ok] f"), "{gabung}");
    assert!(gabung.contains(" terbukti  baris 9    `tegas`"), "{gabung}");
    assert!(gabung.contains("TAK TERBUKTI baris 10"), "{gabung}");
}

#[test]
fn bukti_panggilan_irisan_log_tidak_merusak_proof() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-irisan-log");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi pakai(b: [log]) -> [log] { kembali b }
fungsi uji(b: [log]) -> bil {
    ub c: [log] = pakai(b);
    tegas benar
    kembali 0
}
fungsi utama() -> bil { kembali 0 }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

#[test]
fn bukti_gabung_panjang_panggilan_tidak_jadi_nol() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-gabung-panggilan");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi terus(d: [bil]) -> [bil] { kembali d }
fungsi utama() -> bil {
    ub a: [bil] = [10, 20];
    jika benar {
        a = terus(a);
    } selain {
        tegas benar
    }
    tegas panjang(a) == 0
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn bukti_gabung_panjang_tak_diketahui_tidak_jadi_nol() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-gabung-tak-diketahui");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi terus(d: [bil]) -> [bil] { kembali d }
fungsi uji(c: log) -> bil {
    ub a: [bil] = [10, 20];
    jika c {
        a = terus(a);
    } selain {
        tegas benar
    }
    tegas panjang(a) == 0
    kembali 0
}
fungsi utama() -> bil { kembali uji(benar) }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn bukti_gabung_panjang_diketahui_tetap_dua() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-gabung-diketahui");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi terus(d: [bil]) -> [bil] { kembali d }
fungsi utama() -> bil {
    ub a: [bil] = [10, 20];
    jika benar {
        tegas benar
    } selain {
        a = terus(a);
    }
    tegas panjang(a) == 2
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

#[test]
fn bukti_parameter_larik_tetap_memakai_panjang_tetap() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-parameter-larik");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi uji(p: [bil; 2]) -> bil {
    ub a = p;
    untuk i dalam 0..panjang(p) { a[i] = i }
    kembali a[1]
}
fungsi utama() -> bil { kembali uji([4, 5]) }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

#[test]
fn takaman_dengan_lompat_dilewati_verifier() {
    let d = dir("takaman-lompat");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    untuk i dalam 0..2 {
        takaman { henti }
    }
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap(), "--boleh-takaman"]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("fungsi dilewati"), "{gabung}");
}

#[test]
fn bukti_larik_tetap_tidak_kehilangan_panjang_setelah_loop() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-larik-panjang");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ub a: [bil; 1] = [0];
    selama a[0] == 0 { a[0] = 1 }
    tegas a[0] == a[0]
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

#[test]
fn bukti_loop_rentang_mempertahankan_binding_luar() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-bayang-rentang");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ub i: bil = 7;
    untuk i dalam 0..2 { cetak(i) }
    tegas i == 7
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

#[test]
fn variabel_bayangan_di_badan_iterasi_boleh_ditulis() {
    let k = sama_di_dua_mesin(
        "bayang-iterasi",
        r#"
fungsi utama() -> bil {
    ub d: Daftar<bil> = daftar();
    d.tambah(5);
    untuk x dalam d {
        ub d: bil = 0;
        d = x;
        cetak(d);
    }
    kembali 0
}
"#,
    );
    assert_eq!(k, "5\n");
}

// ---- REPL -----------------------------------------------------------------

fn repl(masukan: &str) -> Output {
    let mut anak = Command::new(nusa())
        .arg("repl")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("gagal menjalankan repl");
    anak.stdin
        .as_mut()
        .unwrap()
        .write_all(masukan.as_bytes())
        .unwrap();
    anak.wait_with_output().unwrap()
}

#[test]
fn repl_mengevaluasi_ekspresi_dan_menyimpan_variabel() {
    let o = repl(
        "1 + 2\n\
         ubah x = 10\n\
         x * 3\n\
         fungsi kuadrat(n: bil) -> bil {\n\
             kembali n * n\n\
         }\n\
         kuadrat(x)\n",
    );
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert_eq!(teks_keluar(&o), "3\n30\nok: fungsi `kuadrat`\n100\n");
}

#[test]
fn repl_memutar_riwayat_tanpa_mengulang_keluaran() {
    let o = repl("cetak(\"satu\")\ncetak(\"dua\")\n1 + 1\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert_eq!(teks_keluar(&o), "satu\ndua\n2\n");
}

#[test]
fn repl_galat_tidak_menghentikan_sesi() {
    let o = repl("cetak(y)\nubah z = 7\nz + 1\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    let galat = teks_galat(&o);
    assert!(galat.contains("E0323"), "{}", galat);
    assert_eq!(teks_keluar(&o), "8\n");
}

#[test]
fn repl_menyarankan_nama_terdekat() {
    let o = repl("ubah hitungan = 5\ncetak(hitungn)\n");
    let galat = teks_galat(&o);
    assert!(
        galat.contains("mungkin maksud Anda `hitungan`"),
        "{}",
        galat
    );
}

#[test]
fn repl_galat_runtime_tidak_masuk_riwayat() {
    let o = repl("tetap a: [bil; 2] = [1, 2]\na[9]\na[1]\n");
    let galat = teks_galat(&o);
    assert!(
        galat.contains("indeks di luar batas pada baris 1"),
        "{}",
        galat
    );
    assert_eq!(teks_keluar(&o), "2\n");
}

#[test]
fn repl_entri_baru_tidak_menyambung_ekspresi_lama() {
    let o = repl("ubah x = 10\n-2\nx\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert_eq!(teks_keluar(&o), "-2\n10\n");
}

#[test]
fn repl_larik_setelah_nilai_tidak_menjadi_indeks() {
    let o = repl("ubah x = 1\n[1, 2]\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert_eq!(teks_keluar(&o), "[1, 2]\n");
}

#[test]
fn repl_selain_tidak_menempel_pada_jika_sebelumnya() {
    let o = repl("jika salah { cetak(\"a\") }\nselain { cetak(\"b\") }\n1 + 1\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert!(teks_galat(&o).contains("E0112"), "{}", teks_galat(&o));
    assert_eq!(teks_keluar(&o), "2\n");
}

#[test]
fn repl_kembali_bersarang_ditolak_dan_sesi_lanjut() {
    let o = repl("jika benar { kembali }\n2 + 3\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert!(
        teks_galat(&o).contains("tidak perlu `kembali`"),
        "{}",
        teks_galat(&o)
    );
    assert_eq!(teks_keluar(&o), "5\n");
}

#[test]
fn repl_kutip_tak_ditutup_tidak_menahan_sesi() {
    let o = repl("ubah x = 5\ncetak(\"Halo)\nx\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert!(teks_galat(&o).contains("E0007"), "{}", teks_galat(&o));
    assert_eq!(teks_keluar(&o), "5\n");
}

#[test]
fn repl_batal_membatalkan_entri_tertunda() {
    let o = repl("ubah x = 5\njika benar {\n:batal\nx\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert!(
        teks_keluar(&o).contains("entri dibatalkan."),
        "{}",
        teks_keluar(&o)
    );
    assert!(teks_keluar(&o).ends_with("5\n"), "{}", teks_keluar(&o));
}

#[test]
fn repl_menampilkan_struk_dengan_medan_terpindah_ditolak() {
    let o = repl(
        "struk Kotak { isi: Daftar<bil> }\n\
         ubah k = Kotak { isi: daftar() }\n\
         ubah d = k.isi\n\
         tambah(&ubah d, 5)\n\
         k\n\
         d\n",
    );
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert!(teks_galat(&o).contains("E0320"), "{}", teks_galat(&o));
    assert!(teks_keluar(&o).ends_with("[5]\n"), "{}", teks_keluar(&o));
}

#[test]
fn repl_medan_saudara_yang_belum_dipindah_tetap_bisa_dibaca() {
    let o = repl(
        "struk Pasangan { a: Daftar<bil>, b: bil }\n\
         ubah p = Pasangan { a: daftar(), b: 7 }\n\
         ubah q = p.a\n\
         p.b\n",
    );
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert!(teks_keluar(&o).ends_with("7\n"), "{}", teks_keluar(&o));
}

#[test]
fn repl_galat_fungsi_memakai_baris_deklarasi() {
    let o = repl("fungsi bagi(n: bil) -> bil {\n    kembali n / 0\n}\nbagi(5)\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    let galat = teks_galat(&o);
    assert!(
        galat.contains("pembagian dengan nol pada baris 2"),
        "{}",
        galat
    );
    assert!(!galat.contains("baris 0"), "{}", galat);
}

#[test]
fn repl_nama_berawalan_impor_bukan_perintah_impor() {
    let o = repl("ubah impor_data = 5\nimpor_data\nimpor_data = 8\nimpor_data\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert!(
        !teks_galat(&o).contains("impor hanya berlaku"),
        "{}",
        teks_galat(&o)
    );
    assert_eq!(teks_keluar(&o), "5\n8\n");
}

#[test]
fn repl_komentar_blok_tidak_menjalankan_perintah() {
    let o = repl("ubah x = 5\n/*\n:bersih\n:keluar\n:batal\n*/\nx\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert_eq!(teks_keluar(&o), "5\n");
}

#[test]
fn repl_paksa_batal_keluar_dari_komentar() {
    let o = repl("ubah x = 5\n/*\n:paksa-batal\nx\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert!(
        teks_keluar(&o).contains("entri dibatalkan."),
        "{}",
        teks_keluar(&o)
    );
    assert!(teks_keluar(&o).ends_with("5\n"), "{}", teks_keluar(&o));
}

#[test]
fn berkas_menolak_pernyataan_kosong() {
    let d = dir("pernyataan-kosong");
    let f = tulis(&d, "kosong.ns", "fungsi utama() {\n    ;\n}\n");
    let o = jalankan(&["periksa", f.to_str().unwrap()]);
    assert!(!o.status.success(), "{}", teks_keluar(&o));
    assert!(teks_galat(&o).contains("E0112"), "{}", teks_galat(&o));
}

#[test]
fn repl_pernyataan_kosong_di_kondisional_ditolak() {
    let o = repl("ubah x = 1\njika benar {\n    ;\n}\nx\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert!(teks_galat(&o).contains("E0112"), "{}", teks_galat(&o));
    assert_eq!(teks_keluar(&o), "1\n");
}

#[test]
fn repl_pernyataan_kosong_di_fungsi_melaporkan_galat_urai() {
    let o = repl("fungsi f() {\n    ;\n}\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert!(teks_galat(&o).contains("E0112"), "{}", teks_galat(&o));
    assert!(!teks_galat(&o).contains("E0109"), "{}", teks_galat(&o));
}

#[test]
fn repl_deklarasi_dengan_teks_tak_tertutup_melaporkan_galat_lex() {
    let o = repl("fungsi f() -> bil {\n    cetak(\"Halo)\n}\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert!(teks_galat(&o).contains("E0007"), "{}", teks_galat(&o));
    assert!(!teks_galat(&o).contains("E0109"), "{}", teks_galat(&o));
}

#[test]
fn interpolasi_teks_di_cetak_setara_di_dua_mesin() {
    let isi = r#"
struk Titik { x: bil, y: bil }
fungsi kuadrat(n: bil) -> bil { kembali n * n }
fungsi utama() -> bil {
    tetap nama: teks = "Nusantara"
    tetap t: Titik = Titik { x: 3, y: 4 }
    tetap a: [bil; 3] = [10, 20, 30]
    cetak("Halo, {nama}!")
    cetak("titik = {t.x},{t.y}")
    cetak("larik = {a[1]}")
    cetak("hitung = {a[1] + t.x}, {kuadrat(t.y)}")
    cetak("literal {{kurung}} dan {nama}")
    cetak("{nama}")
    kembali 0
}
"#;
    let keluaran = sama_di_dua_mesin("interpolasi", isi);
    assert_eq!(
        keluaran,
        "Halo, Nusantara!\ntitik = 3,4\nlarik = 20\nhitung = 23, 16\nliteral {kurung} dan Nusantara\nNusantara\n"
    );
}

#[test]
fn interpolasi_di_luar_cetak_dan_kurung_ganda() {
    let isi = r#"
fungsi utama() -> bil {
    tetap nama = "Nusa"
    tetap s: teks = "{{nama}} = {nama}"
    cetak(s)
    cetak("{s}")
    kembali 0
}
"#;
    let keluaran = sama_di_dua_mesin("interpolasi-literal", isi);
    assert_eq!(keluaran, "{nama} = Nusa\n{nama} = Nusa\n");
}

#[test]
fn interpolasi_tak_tertutup_ditolak() {
    periksa(
        "interpolasi-tak-tertutup",
        "fungsi utama() -> bil { cetak(\"{nama\") kembali 0 }\n",
        "E0118",
    );
}

#[test]
fn interpolasi_kurung_tak_berpasangan_ditolak() {
    periksa(
        "interpolasi-kurung",
        "fungsi utama() -> bil { cetak(\"}\") kembali 0 }\n",
        "E0120",
    );
}

#[test]
fn interpolasi_kosong_ditolak() {
    periksa(
        "interpolasi-kosong",
        "fungsi utama() -> bil { cetak(\"{}\") kembali 0 }\n",
        "E0119",
    );
}

#[test]
fn repl_interpolasi_teks() {
    let o = repl("ubah nama = \"Nusantara\"\ncetak(\"Halo, {nama}!\")\n");
    assert!(o.status.success(), "{}", teks_galat(&o));
    assert_eq!(teks_keluar(&o), "Halo, Nusantara!\n");
}

#[test]
fn interpolasi_belum_lengkap_ditolak() {
    periksa(
        "interpolasi-belum-lengkap",
        "fungsi utama() -> bil { cetak(\"{1 + }\") kembali 0 }\n",
        "E0119",
    );
}

#[test]
fn enum_di_loop_koleksi_didispatch_benar() {
    let keluaran = sama_di_dua_mesin(
        "enum-loop-koleksi",
        r#"
enumerasi E { A, B }
fungsi utama() -> bil {
    ub xs: [E; 2] = [E::A, E::B];
    untuk e dalam xs {
        cocok e {
            kasus A { cetak(1) }
            kasus B { cetak(2) }
        }
    }
    kembali 0
}
"#,
    );
    assert_eq!(keluaran, "1\n2\n");
}

#[test]
fn perbandingan_di_cetak_tidak_memindahkan_daftar() {
    let keluaran = sama_di_dua_mesin(
        "cetak-banding-daftar",
        r#"
struk S { a: Daftar<bil> }
fungsi utama() -> bil {
    ubah d: Daftar<bil> = daftar();
    tambah(&ubah d, 1);
    ub s: S = S { a: d };
    cetak(s == s);
    cetak(s.a.panjang());
    kembali 0
}
"#,
    );
    assert_eq!(keluaran, "benar\n1\n");
}

#[test]
fn verifikator_tidak_menganggap_cabang_enum_di_loop_tak_terjangkau() {
    let d = dir("loop-havoc");
    let f = tulis(
        &d,
        "program.ns",
        r#"
enumerasi Status { Aktif, Nonaktif }
fungsi utama() -> bil {
    ubah status: Status = Status::Aktif;
    ub data: [bil; 2] = [10, 20];
    untuk x dalam [1, 2] {
        jika status == Status::Nonaktif {
            cetak(data[2]);
        }
        status = Status::Nonaktif;
    }
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");
    assert!(gabung.contains("indeks dalam batas"), "{gabung}");
}

#[test]
fn pindah_di_cabang_henti_terbawa_keluar_loop() {
    periksa(
        "pindah-cabang-henti",
        r#"
enumerasi E { A(Daftar<bil>), B }
enumerasi Rute { Kiri, Kanan }
struk S { p: E }
fungsi utama() -> bil {
    ubah s: S = S { p: E::A(daftar()) };
    ub r: Rute = Rute::Kiri;
    untuk i dalam 0..2 {
        cocok r {
            kasus Kiri {
                cocok s.p {
                    kasus A(d) { cetak(panjang(d)) }
                    kasus B { cetak(0) }
                }
                jika i == 0 { henti }
                kembali 1
            }
            kasus Kanan { kembali 2 }
        }
    }
    cocok s.p {
        kasus A(d) { cetak(panjang(d)) }
        kasus B { cetak(0) }
    }
    kembali 0
}
"#,
        "E0320",
    );
}

#[test]
fn pindah_hanya_di_cabang_henti_tidak_menolak_iterasi_berikutnya() {
    let keluaran = sama_di_dua_mesin(
        "pindah-hanya-henti",
        r#"
enumerasi E { A(bil), B }
struk S { p: E }
fungsi utama() -> bil {
    ubah s: S = S { p: E::A(7) };
    ub i: bil = 0;
    selama i < 2 {
        i = i + 1;
        jika i == 1 {
            cocok s.p {
                kasus A(n) { cetak(n) }
                kasus B { cetak(0) }
            }
            henti
        }
        cetak(9)
    }
    kembali 0
}
"#,
    );
    assert_eq!(keluaran, "7\n");
}

#[test]
fn inisialisasi_ulang_di_setiap_cabang_cocok_diterima() {
    let keluaran = sama_di_dua_mesin(
        "inisialisasi-ulang-cabang",
        r#"
enumerasi E { A(bil), B }
fungsi utama() -> bil {
    ubah e: E = E::A(1);
    cocok e {
        kasus A(n) { e = E::A(n) }
        kasus B { e = E::B }
    }
    cocok e {
        kasus A(n) { cetak(n) }
        kasus B { cetak(0) }
    }
    kembali 0
}
"#,
    );
    assert_eq!(keluaran, "1\n");
}

#[test]
fn lanjut_membuang_bayangan_lokal_sebelum_iterasi_berikutnya() {
    periksa(
        "lanjut-bayangan-kedaluwarsa",
        r#"
fungsi utama() -> bil {
    ubah d: Daftar<bil> = daftar();
    tambah(&ubah d, 1);
    untuk i dalam 0..2 {
        ub x: Daftar<bil> = d;
        cetak(x.panjang());
        ub d: Daftar<bil> = daftar();
        lanjut
    }
    kembali 0
}
"#,
        "E0320",
    );
}

#[test]
fn henti_mati_setelah_kembali_tidak_meracuni_keluar_loop() {
    let keluaran = sama_di_dua_mesin(
        "henti-mati-setelah-kembali",
        r#"
enumerasi E { A, B }
fungsi uji(d: Daftar<bil>) -> bil {
    untuk i dalam 0..2 {
        cocok E::A {
            kasus A {
                kembali 0
                ub x: Daftar<bil> = d
                cetak(x.panjang())
                cetak(d.panjang())
                henti
            }
            kasus B { }
        }
    }
    kembali d.panjang()
}
fungsi utama() -> bil {
    ubah d: Daftar<bil> = daftar();
    tambah(&ubah d, 1);
    cetak(uji(d))
    kembali 0
}
"#,
    );
    assert_eq!(keluaran, "0\n");
}

#[test]
fn lanjut_mati_setelah_kembali_tidak_meracuni_keluar_loop() {
    let keluaran = sama_di_dua_mesin(
        "lanjut-mati-setelah-kembali",
        r#"
fungsi uji(d: Daftar<bil>) -> bil {
    untuk i dalam 0..2 {
        kembali 0
        ub x: Daftar<bil> = d
        cetak(x.panjang())
        lanjut
    }
    kembali d.panjang()
}
fungsi utama() -> bil {
    ubah d: Daftar<bil> = daftar();
    tambah(&ubah d, 1);
    cetak(uji(d))
    kembali 0
}
"#,
    );
    assert_eq!(keluaran, "0\n");
}

#[test]
fn indeks_nat_yang_di_havok_tetap_berdomain_nat() {
    let d = dir("indeks-nat-havok");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi uji(n: nat8) -> bil {
    ub a: [bil; 2] = [10, 20];
    ubah idx: nat8 = n;
    selama idx < 2 {
        jika idx < 2 {
            cetak(a[idx])
        }
        idx = 0
    }
    kembali 0
}
fungsi utama() -> bil { kembali uji(0) }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(!gabung.contains("TAK TERBUKTI"), "{gabung}");
    if ada_llc() {
        let biner = d.join("program");
        let b = jalankan(&[
            "bangun",
            f.to_str().unwrap(),
            "-o",
            biner.to_str().unwrap(),
            "--bebas-jaga",
        ]);
        assert!(b.status.success(), "{}", teks_galat(&b));
    }
}

#[test]
fn loop_rentang_tetap_membuktikan_luber_penghitung() {
    let d = dir("loop-rentang-luber");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ubah total: bil8 = 0;
    untuk i dalam 0..2 {
        total = total + 1
    }
    cetak(total)
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(!gabung.contains("TAK TERBUKTI"), "{gabung}");
    if ada_llc() {
        let biner = d.join("program");
        let b = jalankan(&[
            "bangun",
            f.to_str().unwrap(),
            "-o",
            biner.to_str().unwrap(),
            "--bebas-jaga",
        ]);
        assert!(b.status.success(), "{}", teks_galat(&b));
        let run = Command::new(&biner).output().unwrap();
        assert!(run.status.success(), "{}", teks_galat(&run));
        assert_eq!(teks_keluar(&run), "2\n");
    }
}

#[test]
fn loop_koleksi_tetap_membuktikan_luber_penghitung() {
    let d = dir("loop-koleksi-luber");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ubah total: bil8 = 0;
    ub xs: [bil8; 2] = [1, 2];
    untuk x dalam xs {
        total = total + x
    }
    cetak(total)
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(!gabung.contains("TAK TERBUKTI"), "{gabung}");
    if ada_llc() {
        let biner = d.join("program");
        let b = jalankan(&[
            "bangun",
            f.to_str().unwrap(),
            "-o",
            biner.to_str().unwrap(),
            "--bebas-jaga",
        ]);
        assert!(b.status.success(), "{}", teks_galat(&b));
        let run = Command::new(&biner).output().unwrap();
        assert!(run.status.success(), "{}", teks_galat(&run));
        assert_eq!(teks_keluar(&run), "3\n");
    }
}

#[test]
fn panjang_teks_bukan_batas_nol_palsu() {
    if !ada_z3() {
        return;
    }
    let d = dir("panjang-teks-loop");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ub n: bil = panjang("abc");
    ubah d: bil = 1;
    untuk i dalam 0..n {
        d = 0
    }
    kembali 1 / d
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success(), "{}", teks_keluar(&o));
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("pembagi tidak nol"), "{gabung}");
    if ada_llc() {
        let biner = d.join("program");
        let b = jalankan(&[
            "bangun",
            f.to_str().unwrap(),
            "-o",
            biner.to_str().unwrap(),
            "--bebas-jaga",
        ]);
        assert!(!b.status.success(), "{}", teks_galat(&b));
    }
}

#[test]
fn loop_ganda_tidak_meledakkan_ekspresi_verifier() {
    if !ada_z3() {
        return;
    }
    let d = dir("loop-ganda-ekspresi");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ubah x: bil = 0;
    untuk i dalam 0..32 {
        x = x + x
    }
    tegas x == 0
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(!gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn loop_bersarang_memakai_anggaran_unroll_bersama() {
    if !ada_z3() {
        return;
    }
    let d = dir("loop-bersarang-anggaran");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    untuk i dalam 0..64 {
        untuk j dalam 0..64 {
            untuk k dalam 0..64 {
                tegas i >= 0
            }
        }
    }
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(!gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn batas_rentang_negatif_tetap_diunroll() {
    if !ada_z3() {
        return;
    }
    let d = dir("batas-negatif-unroll");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ubah s: bil = 0;
    untuk i dalam -2..0 {
        s = s + 1
    }
    tegas s == 2
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(!gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn elemen_nat_yang_di_havok_tetap_berdomain_nat() {
    if !ada_z3() {
        return;
    }
    let d = dir("elemen-nat-havok");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi uji(n: bil) -> bil {
    ubah a: [nat8; 2] = [1, 2];
    ubah i: bil = 0;
    selama i < n {
        a[0] = 255;
        i = i + 1
    }
    tegas a[0] >= 0
    kembali 0
}
fungsi utama() -> bil { kembali uji(1) }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(!gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn panjang_teks_literal_akurat() {
    if !ada_z3() {
        return;
    }
    let d = dir("panjang-teks-akurat");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ub s: teks = "abc";
    tegas panjang("abc") == 3
    tegas panjang(s) == 3
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(!gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn loop_rentang_dan_koleksi_bersarang_berbagi_anggaran() {
    if !ada_z3() {
        return;
    }
    let d = dir("loop-campur-anggaran");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ub xs: [bil; 4] = [1, 2, 3, 4];
    untuk i dalam 0..4 {
        untuk x dalam xs {
            tegas i >= 0
            tegas x >= 1
        }
    }
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(!gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn batas_nat_yang_melewati_batas_tanda_tidak_diunroll() {
    if !ada_z3() {
        return;
    }
    let d = dir("batas-nat-tanda");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ub a: nat = 9223372036854775807;
    ub b: nat = a + 1;
    ubah d: bil = 0;
    untuk i dalam a..b {
        d = 1
    }
    kembali 1 / d
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn luber_konstan_verifier_tidak_panik() {
    if !ada_z3() {
        return;
    }
    let d = dir("luber-konstan-verifier");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    kembali (((-9223372036854775808 * -9223372036854775808) * -2) / -1)
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn definisi_loop_di_cabang_terbawa_ke_gabung() {
    if !ada_z3() {
        return;
    }
    let d = dir("gabung-definisi-loop");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi uji(p: log) -> bil {
    ubah x: bil = 0;
    jika p {
        untuk i dalam 0..1 {
            x = 1
        }
    }
    tegas x >= 0
    kembali 0
}
fungsi utama() -> bil { kembali uji(benar) }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

#[test]
fn batas_loop_kedua_tetap_konstan_setelah_loop_pertama() {
    if !ada_z3() {
        return;
    }
    let d = dir("batas-berurutan");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ubah n: bil = 0;
    ubah d: bil = 0;
    untuk i dalam 0..1 {
        n = 2
    }
    untuk j dalam 0..n {
        d = 1
    }
    kembali 1 / d
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

#[test]
fn loop_dalam_panjang_tidak_menghabiskan_anggaran_luar() {
    if !ada_z3() {
        return;
    }
    let d = dir("loop-dalam-panjang");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ubah d: bil = 0;
    untuk i dalam 0..2 {
        untuk j dalam 0..1000 { }
        d = 1
    }
    kembali 1 / d
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

#[test]
fn biaya_loop_bersarang_tidak_luber() {
    if !ada_z3() {
        return;
    }
    let d = dir("biaya-loop-luber");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    untuk i dalam 0..1 {
        untuk j dalam 0..1 {
            untuk k dalam -9223372036854775808..9223372036854775807 {
                kembali 0
            }
        }
    }
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

#[test]
fn panjang_rujukan_larik_tetap_terbaca() {
    if !ada_z3() {
        return;
    }
    let d = dir("panjang-rujukan");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ub a: [bil; 3] = [1, 2, 3];
    tegas panjang(&a) == 3
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

#[test]
fn batas_nat_biasa_tetap_diunroll() {
    if !ada_z3() {
        return;
    }
    let d = dir("batas-nat-biasa");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ub a: nat = 2;
    ub b: nat = 5;
    ubah s: bil = 0;
    untuk i dalam a..b {
        s = s + 1
    }
    tegas s == 3
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(o.status.success(), "{}", teks_galat(&o));
}

#[test]
fn batas_loop_yang_luber_tidak_memanaskan_verifier() {
    if !ada_z3() {
        return;
    }
    let d = dir("batas-loop-luber");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ubah lo: bil = 0;
    ubah hi: bil = 0;
    untuk i dalam 0..1 {
        lo = ((-9223372036854775808 * -9223372036854775808) * -2);
        hi = lo + 1
    }
    untuk j dalam lo..hi {
        tegas j == 0
    }
    kembali 0
}
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn batas_nat_simbolik_tinggi_ke_nol_tidak_dianggap_kosong() {
    if !ada_z3() {
        return;
    }
    let d = dir("batas-nat-simbolik");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi uji(a: nat) -> bil {
    untuk i dalam a..0 {
        tegas i >= 0
    }
    kembali 0
}
fungsi utama() -> bil { kembali uji(0) }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let gabung = format!("{}{}", teks_keluar(&o), teks_galat(&o));
    assert!(gabung.contains("TAK TERBUKTI"), "{gabung}");
}

#[test]
fn hapus_daftar_setara_di_dua_mesin() {
    let k = sama_di_dua_mesin(
        "daftar-hapus",
        r#"
fungsi utama() -> bil {
    ubah d: Daftar<bil> = daftar();
    d.tambah(1);
    d.tambah(2);
    d.tambah(3);
    d.hapus(1);
    cetak(d.panjang(), ":", d[0], ",", d[1]);
    hapus(&ubah d, 0);
    cetak(d[0]);
    kembali 0
}
"#,
    );
    assert_eq!(k, "2:1,3\n3\n");
}

#[test]
fn hapus_daftar_di_luar_batas_ditangkap_kedua_mesin() {
    let d = dir("daftar-hapus-oob");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    ubah d: Daftar<bil> = daftar();
    d.tambah(1);
    d.hapus(1);
    kembali 0
}
"#,
    );
    let i = jalankan(&["jalan", f.to_str().unwrap()]);
    assert_eq!(i.status.code(), Some(1));
    assert!(teks_galat(&i).contains("indeks di luar batas"));
    if ada_llc() {
        let b = d.join("program");
        assert!(
            jalankan(&["bangun", f.to_str().unwrap(), "-o", b.to_str().unwrap()])
                .status
                .success()
        );
        let r = Command::new(&b).output().unwrap();
        assert_eq!(r.status.code(), Some(1));
        assert!(teks_galat(&r).contains("indeks di luar batas"));
    }
}

#[test]
fn hapus_lewat_parameter_rujukan_setara() {
    let k = sama_di_dua_mesin(
        "hapus-param-rujukan",
        r#"
fungsi buang(d: &ubah Daftar<bil>) {
    d.hapus(0)
}
fungsi utama() -> bil {
    ubah d: Daftar<bil> = daftar();
    d.tambah(42);
    buang(&ubah d);
    cetak(d.panjang());
    kembali 0
}
"#,
    );
    assert_eq!(k, "0\n");
}

#[test]
fn hapus_lewat_pinjaman_tersimpan_setara() {
    let k = sama_di_dua_mesin(
        "hapus-pinjaman-tersimpan",
        r#"
fungsi utama() -> bil {
    ubah d: Daftar<bil> = daftar();
    d.tambah(42);
    tetap p = &ubah d;
    hapus(p, 0);
    cetak(p.panjang());
    kembali 0
}
"#,
    );
    assert_eq!(k, "0\n");
}

#[test]
fn hapus_lewat_pemilik_lama_ditolak() {
    periksa(
        "hapus-pemilik-lama",
        r#"
fungsi utama() -> bil {
    ubah d: Daftar<bil> = daftar();
    d.tambah(42);
    tetap e = d;
    d.hapus(0);
    cetak(e.panjang());
    kembali 0
}
"#,
        "E0320",
    );
}

#[test]
fn hapus_pada_pinjaman_bil_ditolak() {
    periksa(
        "hapus-pinjaman-bil",
        r#"
fungsi rusak(n: &ubah bil) {
    n.hapus(0)
}
fungsi utama() -> bil {
    ubah x: bil = 1;
    rusak(&ubah x);
    kembali 0
}
"#,
        "E0384",
    );
}

#[test]
fn ambil_tidak_boleh_memutasi_wadah_di_indeks() {
    periksa(
        "ambil-mutasi-indeks",
        r#"
fungsi buang(d: &ubah Daftar<bil>) -> bil {
    hapus(d, 0);
    kembali 0
}
fungsi utama() -> bil {
    ubah d: Daftar<bil> = daftar();
    d.tambah(42);
    cetak(ambil(d, buang(&ubah d)));
    kembali 0
}
"#,
        "E0333",
    );
}

#[test]
fn indeks_tidak_boleh_memutasi_daftar_lewat_pinjaman_tersimpan() {
    let buang = r#"
fungsi buang(d: &ubah Daftar<bil>) -> bil {
    hapus(d, 0);
    kembali 0
}
"#;
    for (nama, ekspr) in [
        ("ambil-alias-mutasi", "ambil(p, buang(p))"),
        ("kurung-alias-mutasi", "p[buang(p)]"),
    ] {
        periksa(
            nama,
            &format!(
                "{buang}fungsi utama() -> bil {{\n    ubah d: Daftar<bil> = daftar();\n    d.tambah(42);\n    tetap p = &ubah d;\n    cetak({ekspr});\n    kembali 0\n}}\n"
            ),
            "E0333",
        );
    }
    // Bentuk yang sama dengan variabel lokal sudah lama ditolak.
    periksa(
        "kurung-alias-lokal",
        &format!(
            "{buang}fungsi utama() -> bil {{\n    ubah d: Daftar<bil> = daftar();\n    d.tambah(42);\n    cetak(d[buang(&ubah d)]);\n    kembali 0\n}}\n"
        ),
        "E0333",
    );
}

#[test]
fn pinjaman_tersimpan_bisa_tambah_sisip_hapus() {
    let k = sama_di_dua_mesin(
        "pinjaman-tersimpan-mutasi",
        r#"
fungsi utama() -> bil {
    ubah d: Daftar<bil> = daftar();
    tetap p = &ubah d;
    tambah(p, 7);
    sisip(p, 0, 3);
    hapus(p, 0);
    cetak(p.panjang(), ":", p[0]);
    kembali 0
}
"#,
    );
    assert_eq!(k, "1:7\n");
}

#[test]
fn ambil_menolak_mutasi_wadah_selama_indeks_dievaluasi() {
    // Wadah sedang dibaca oleh `ambil`, jadi indeks tidak boleh
    // menggantinya lewat `&ubah`: berlaku sama untuk variabel lokal,
    // parameter `&ubah`, dan pinjaman yang disimpan.
    let kotak = r#"
struk Kotak {
    isi: Daftar<bil>,
}
fungsi isi_baru(s: &ubah Kotak) -> bil {
    ubah baru: Daftar<bil> = daftar();
    tambah(&ubah baru, 42);
    s.isi = baru;
    kembali 0
}"#;
    for (nama, isi) in [
        (
            "ambil-ganti-lokal",
            "fungsi utama() -> bil {\n    ubah s = Kotak { isi: daftar() };\n    cetak(ambil(s.isi, isi_baru(&ubah s)));\n    kembali 0\n}\n",
        ),
        (
            "ambil-ganti-parameter",
            "fungsi uji(s: &ubah Kotak) {\n    cetak(ambil(s.isi, isi_baru(s)));\n}\nfungsi utama() -> bil {\n    ubah s = Kotak { isi: daftar() };\n    uji(&ubah s);\n    kembali 0\n}\n",
        ),
        (
            "ambil-ganti-tersimpan",
            "fungsi utama() -> bil {\n    ubah s = Kotak { isi: daftar() };\n    tetap r = &ubah s;\n    cetak(ambil(r.isi, isi_baru(r)));\n    kembali 0\n}\n",
        ),
    ] {
        periksa(nama, &format!("{kotak}\n{isi}"), "E0333");
    }
}

#[test]
fn elemen_pinjaman_tidak_bertahan_melewati_perubahan_pemiliknya() {
    // `refs` memegang `&r.isi`, sedangkan `isi_baru(r)` mengganti `r.isi` di
    // tengah ekspresi. Dulu pinjaman di dalam larik tidak dilacak, jadi ini
    // lolos dan backend harus memuat ulang bidangnya.
    for (nama, panggil) in [
        ("ambil-bersarang", "ambil(ambil(refs, 0), isi_baru(r))"),
        ("kurung-bersarang", "ambil(refs, 0)[isi_baru(r)]"),
        ("metode-bersarang", "refs[0][isi_baru(r)]"),
    ] {
        periksa(
            nama,
            &format!(
                r#"
struk Kotak {{
    isi: Daftar<bil>,
}}
fungsi isi_baru(s: &ubah Kotak) -> bil {{
    ubah baru: Daftar<bil> = daftar();
    tambah(&ubah baru, 42);
    s.isi = baru;
    kembali 0
}}
fungsi utama() -> bil {{
    ubah s = Kotak {{ isi: daftar() }};
    tetap r = &ubah s;
    tetap refs = [&r.isi];
    cetak({panggil});
    cetak(r.isi[0]);
    kembali 0
}}
"#
            ),
            "E0333",
        );
    }
}

#[test]
fn salinan_larik_tetap_tidak_mengubah_baris_asli() {
    let k = sama_di_dua_mesin(
        "salin-larik-tetap",
        r#"
fungsi rusak(a: [[bil; 1]; 1]) -> bil {
    ubah b = a;
    b[0] = [77];
    kembali b[0][0]
}
fungsi utama() -> bil {
    tetap a = [[10]];
    ubah b = a;
    tetap p = &a[0];
    b[0] = [99];
    cetak(p[0]);
    cetak(a[0][0]);
    cetak(b[0][0]);
    cetak(rusak(a));
    cetak(a[0][0]);
    kembali 0
}
"#,
    );
    assert_eq!(k, "10\n10\n99\n77\n10\n");
}

#[test]
fn menyalin_rujukan_menunjuk_target_yang_sama() {
    // Pinjaman baca boleh disalin dan tetap menunjuk target yang sama.
    let k = sama_di_dua_mesin(
        "salin-rujukan",
        r#"
struk Kotak {
    isi: [bil; 1],
}
fungsi isi42(p: &ubah Kotak) {
    p.isi[0] = 42;
}
fungsi lihat(p: &Kotak) {
    tetap q = p;
    cetak(q.isi[0] + p.isi[0]);
}
fungsi utama() -> bil {
    ubah s = Kotak { isi: [10] };
    isi42(&ubah s);
    lihat(&s);
    kembali 0
}
"#,
    );
    assert_eq!(k, "84\n");
}

#[test]
fn pinjaman_ubah_tidak_boleh_digandakan() {
    // Dua jalan `&ubah` ke data yang sama membuat iterasi pada satu jalan
    // membaca penyangga yang sudah dibebaskan oleh jalan lain.
    let g = "fungsi g(x: &ubah Daftar<bil>, y: &ubah Daftar<bil>) -> bil {\n    kembali 0\n}\n";
    let kasus = [
        (
            "ubah-salin-variabel",
            // `q` mengambil isinya, bukan menjadi nama kedua pinjamannya.
            "tetap r = &ubah l;\n    tetap q = r;\n    cetak(g(r, q));",
            "E0320",
        ),
        (
            "ubah-salin-larik",
            "tetap r = &ubah l;\n    tetap rs = [r];\n    cetak(g(r, rs[0]));",
            "E0320",
        ),
        (
            "ubah-salin-elemen",
            "tetap rs = [&ubah l];\n    tetap q = rs[0];\n    cetak(g(q, rs[0]));",
            "E0377",
        ),
        (
            "ubah-dua-argumen",
            "tetap r = &ubah l;\n    cetak(g(r, r));",
            "E0333",
        ),
        (
            "ubah-ambil-elemen",
            "tetap rs = [&ubah l];\n    cetak(g(ambil(rs, 0), rs[0]));",
            "E0370",
        ),
    ];
    for (nama, badan, kode) in kasus {
        periksa(
            nama,
            &format!(
                "{g}fungsi utama() {{\n    ubah l: Daftar<bil> = daftar();\n    {badan}\n}}\n"
            ),
            kode,
        );
    }
    periksa(
        "ubah-dalam-daftar",
        "fungsi utama() {\n    ubah m: Daftar<&ubah bil> = daftar();\n}\n",
        "E0203",
    );
}

#[test]
fn pinjaman_ubah_tersimpan_tidak_boleh_beralias_dengan_irisan() {
    // Irisan menunjuk ke penyangga daftar; `&ubah` yang sama tidak boleh
    // menumbuhkan daftar itu selama irisan masih dipakai.
    let h = "fungsi h(s: [bil], d: &ubah Daftar<bil>) -> bil {\n    d.tambah(1);\n    kembali s[0]\n}\nfungsi h2(d: &ubah Daftar<bil>, s: [bil]) -> bil {\n    d.tambah(1);\n    kembali s[0]\n}\n";
    for (nama, badan) in [
        ("irisan-alias-tersimpan", "fungsi utama() {\n    ubah l: Daftar<bil> = daftar();\n    l.tambah(5);\n    tetap r = &ubah l;\n    cetak(h(r, r));\n}\n"),
        ("irisan-alias-parameter", "fungsi k(d: &ubah Daftar<bil>) -> bil {\n    kembali h(&d, d)\n}\nfungsi utama() {\n    ubah l: Daftar<bil> = daftar();\n    l.tambah(5);\n    cetak(k(&ubah l));\n}\n"),
        ("irisan-alias-urutan-balik", "fungsi k(d: &ubah Daftar<bil>) -> bil {\n    kembali h2(d, &d)\n}\nfungsi utama() {\n    ubah l: Daftar<bil> = daftar();\n    l.tambah(5);\n    cetak(k(&ubah l));\n}\n"),
        ("irisan-alias-lokal", "fungsi utama() {\n    ubah l: Daftar<bil> = daftar();\n    l.tambah(5);\n    cetak(h(&l, &ubah l));\n}\n"),
    ] {
        periksa(nama, &format!("{h}{badan}"), "E0333");
    }
}

#[test]
fn medan_langsung_pada_rujukan_hasil_salinan() {
    let k = sama_di_dua_mesin(
        "medan-rujukan-salinan",
        r#"
struk Kotak {
    angka: bil,
}
fungsi uji(p: &Kotak) {
    tetap refs = [p];
    cetak(refs[0].angka);
    ubah d: Daftar<&Kotak> = daftar();
    tambah(&ubah d, p);
    cetak(d[0].angka);
}
fungsi utama() -> bil {
    ubah s = Kotak { angka: 10 };
    uji(&s);
    kembali 0
}
"#,
    );
    assert_eq!(k, "10\n10\n");
}

#[test]
fn medan_langsung_pada_rujukan_tempat_terproyeksi() {
    let k = sama_di_dua_mesin(
        "medan-rujukan-tempat",
        r#"
struk Kotak {
    angka: bil,
}
struk Luar {
    kotak: Kotak,
}
fungsi uji(p: &Kotak) {
    tetap refs = [p];
    cetak(refs[0].angka);
    ubah d: Daftar<&Kotak> = daftar();
    tambah(&ubah d, p);
    cetak(d[0].angka);
}
fungsi utama() -> bil {
    ubah bingkai = Luar { kotak: Kotak { angka: 10 } };
    uji(&bingkai.kotak);
    kembali 0
}
"#,
    );
    assert_eq!(k, "10\n10\n");
}

#[test]
fn argumen_larik_dinilai_sebelum_argumen_berikut_mengubah_sumber() {
    let k = sama_di_dua_mesin(
        "argumen-larik-salinan",
        r#"
struk Kotak {
    isi: [[bil; 1]; 1],
}
fungsi ganti(k: &ubah Kotak) -> bil {
    k.isi[0][0] = 99;
    kembali 0
}
fungsi uji(x: [[bil; 1]; 1], y: bil) -> bil {
    cetak(x[0][0]);
    cetak(y);
    kembali 0
}
fungsi utama() -> bil {
    ubah k = Kotak { isi: [[10]] };
    cetak(uji(k.isi, ganti(&ubah k)));
    kembali 0
}
"#,
    );
    assert_eq!(k, "10\n0\n0\n");
}

#[test]
fn pinjam_larik_luar_batas_diperiksa_kedua_mesin() {
    let d = dir("pinjam-larik-oob");
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi utama() -> bil {
    tetap a = [10];
    tetap p = &a[1];
    cetak("done");
    kembali 0
}
"#,
    );
    let i = jalankan(&["jalan", f.to_str().unwrap()]);
    assert_eq!(i.status.code(), Some(1));
    assert!(teks_galat(&i).contains("indeks di luar batas"));
    if ada_llc() {
        let b = d.join("program");
        assert!(
            jalankan(&["bangun", f.to_str().unwrap(), "-o", b.to_str().unwrap()])
                .status
                .success()
        );
        let r = Command::new(&b).output().unwrap();
        assert_eq!(r.status.code(), Some(1));
        assert!(teks_galat(&r).contains("indeks di luar batas"));
    }
}

#[test]
fn pinjam_medan_langsung_menunjuk_bidang_asli() {
    // `uji(r, &r.isi)` memberi dua jalan (tulis dan baca) ke data yang sama
    // dan kini ditolak, sama seperti `uji(&ubah s, &s.isi)`.
    let program = |panggil: &str| {
        format!(
            r#"
struk Kotak {{
    isi: Daftar<bil>,
}}
fungsi isi_baru(s: &ubah Kotak) -> bil {{
    ubah baru: Daftar<bil> = daftar();
    tambah(&ubah baru, 42);
    s.isi = baru;
    kembali 0
}}
fungsi uji(r: &ubah Kotak, d: &Daftar<bil>) {{
    cetak(isi_baru(r));
    cetak(d[0]);
}}
fungsi utama() -> bil {{
    ubah awal: Daftar<bil> = daftar();
    tambah(&ubah awal, 1);
    ubah s = Kotak {{ isi: awal }};
    {panggil}
    kembali 0
}}
"#
        )
    };
    periksa(
        "pinjam-medan-tersimpan",
        &program("tetap r = &ubah s;\n    uji(r, &r.isi);"),
        "E0333",
    );
    periksa(
        "pinjam-medan-lokal",
        &program("uji(&ubah s, &s.isi);"),
        "E0333",
    );
}

#[test]
fn ambil_larik_di_dalam_daftar_memakai_salinan_awal() {
    let k = sama_di_dua_mesin(
        "ambil-larik-dalam-daftar",
        r#"
struk Rekaman {
    a: [bil; 2],
}
fungsi hapus_pertama(d: &ubah Daftar<Rekaman>) -> bil {
    hapus(d, 0);
    kembali 0
}
fungsi utama() -> bil {
    ubah d: Daftar<Rekaman> = daftar();
    tambah(&ubah d, Rekaman { a: [10, 11] });
    tambah(&ubah d, Rekaman { a: [20, 21] });
    cetak(ambil(d[0].a, hapus_pertama(&ubah d)));
    kembali 0
}
"#,
    );
    assert_eq!(k, "10\n");
}

#[test]
fn kurung_larik_memuat_ulang_setelah_penggantian() {
    let k = sama_di_dua_mesin(
        "kurung-ganti-larik",
        r#"
struk Wadah {
    a: [bil; 2],
}
fungsi ganti(w: &ubah Wadah) -> bil {
    w.a = [7, 8];
    kembali 0
}
fungsi uji(w: &ubah Wadah) {
    cetak(w.a[ganti(w)]);
}
fungsi utama() -> bil {
    ubah w = Wadah { a: [1, 2] };
    uji(&ubah w);
    kembali 0
}
"#,
    );
    assert_eq!(k, "7\n");

    let k = sama_di_dua_mesin(
        "kurung-ganti-larik-tersimpan",
        r#"
struk Wadah {
    a: [bil; 2],
}
fungsi ganti(w: &ubah Wadah) -> bil {
    w.a = [7, 8];
    kembali 0
}
fungsi utama() -> bil {
    ubah w = Wadah { a: [1, 2] };
    tetap r = &ubah w;
    cetak(r.a[ganti(r)]);
    kembali 0
}
"#,
    );
    assert_eq!(k, "7\n");
}

#[test]
fn kurung_daftar_memuat_ulang_setelah_mutasi() {
    // Mutasi di dalam indeks lewat pinjaman tersimpan kini ditolak (lihat
    // `indeks_tidak_boleh_memutasi_daftar_lewat_pinjaman_tersimpan`); mutasi
    // sebelum pembacaan tetap terlihat di kedua mesin.
    let k = sama_di_dua_mesin(
        "kurung-daftar-mutasi",
        r#"
fungsi hapus_pertama(d: &ubah Daftar<bil>) -> bil {
    hapus(d, 0);
    kembali 0
}
fungsi utama() -> bil {
    ubah d: Daftar<bil> = daftar();
    tambah(&ubah d, 10);
    tambah(&ubah d, 20);
    tetap p = &ubah d;
    tetap i = hapus_pertama(p);
    cetak(p[i]);
    kembali 0
}
"#,
    );
    assert_eq!(k, "20\n");
}

#[test]
fn kurung_daftar_menolak_pemindahan_basis() {
    periksa(
        "kurung-pindah-basis",
        r#"
struk Kotak {
    isi: Daftar<bil>,
}
fungsi simpan(d: Daftar<bil>, k: &ubah Kotak) -> bil {
    k.isi = d;
    kembali 0
}
fungsi utama() -> bil {
    ubah d: Daftar<bil> = daftar();
    tambah(&ubah d, 42);
    ubah kotak = Kotak { isi: daftar() };
    cetak(d[simpan(d, &ubah kotak)]);
    kembali 0
}
"#,
        "E0331",
    );
}

#[test]
fn ambil_larik_tetap_memakai_alamat_asli() {
    let k = sama_di_dua_mesin(
        "ambil-larik-tetap",
        r#"
struk Wadah {
    a: [bil; 2],
}
struk Bungkus {
    isi: [Wadah; 1],
}
fungsi ubah_larik(b: &ubah Bungkus) -> bil {
    b.isi[0].a[0] = 9;
    kembali 0
}
fungsi utama() -> bil {
    ubah b = Bungkus { isi: [Wadah { a: [1, 2] }] };
    cetak(ambil(b.isi[0].a, ubah_larik(&ubah b)));
    kembali 0
}
"#,
    );
    assert_eq!(k, "9\n");
}

#[test]
fn ambil_baris_larik_langsung_dan_lewat_rujukan() {
    let k = sama_di_dua_mesin(
        "baris-larik-rujukan",
        r#"
struk B {
    a: [[bil; 2]; 2],
}
fungsi utama() -> bil {
    ubah b = B { a: [[1, 2], [3, 4]] };
    cetak(ambil(b.a[0], 1));
    tetap row = [31, 32];
    tetap rows = [&row];
    cetak(ambil(rows[0], 0));
    cetak(rows[0][1]);
    kembali 0
}
"#,
    );
    assert_eq!(k, "2\n31\n32\n");
}

#[test]
fn indeks_daftar_lewat_rujukan_hanya_dievaluasi_sekali() {
    let k = sama_di_dua_mesin(
        "indeks-daftar-rujukan-sekali",
        r#"
fungsi pilih(c: &ubah Daftar<bil>) -> bil {
    ubah x = c[0];
    c.hapus(0);
    c.tambah(x + 1);
    kembali x
}
fungsi utama() -> bil {
    ubah a: Daftar<bil> = daftar();
    tambah(&ubah a, 10);
    ubah b: Daftar<bil> = daftar();
    tambah(&ubah b, 20);
    tetap refs = [&a, &b];
    ubah c: Daftar<bil> = daftar();
    tambah(&ubah c, 0);
    cetak(ambil(refs[pilih(&ubah c)], 0));
    cetak(c[0]);
    c.hapus(0);
    c.tambah(0);
    cetak(refs[pilih(&ubah c)][0]);
    cetak(c[0]);
    kembali 0
}
"#,
    );
    assert_eq!(k, "10\n1\n10\n1\n");
}

#[test]
fn indeks_larik_tetap_hanya_dievaluasi_sekali() {
    let k = sama_di_dua_mesin(
        "indeks-larik-sekali",
        r#"
struk Wadah {
    a: [bil; 2],
}
struk Bungkus {
    isi: [Wadah; 2],
}
fungsi pilih(c: &ubah Daftar<bil>) -> bil {
    ubah x = c[0];
    c.hapus(0);
    c.tambah(x + 1);
    kembali x
}
fungsi utama() -> bil {
    ubah b = Bungkus { isi: [Wadah { a: [10, 0] }, Wadah { a: [20, 0] }] };
    ubah c: Daftar<bil> = daftar();
    tambah(&ubah c, 0);
    cetak(ambil(b.isi[pilih(&ubah c)].a, 0));
    cetak(c[0]);
    c.hapus(0);
    c.tambah(0);
    cetak(b.isi[pilih(&ubah c)].a[0]);
    cetak(c[0]);
    kembali 0
}
"#,
    );
    assert_eq!(k, "10\n1\n10\n1\n");
}

#[test]
fn ambil_larik_baris_memakai_alamat_asli() {
    let k = sama_di_dua_mesin(
        "ambil-larik-baris",
        r#"
struk B {
    a: [[bil; 2]; 2],
}
fungsi ganti(b: &ubah B) -> bil {
    b.a = [[7, 8], [9, 10]];
    kembali 0
}
fungsi utama() -> bil {
    ubah b = B { a: [[1, 2], [3, 4]] };
    cetak(ambil(b.a[0], ganti(&ubah b)));
    kembali 0
}
"#,
    );
    assert_eq!(k, "7\n");
}

#[test]
fn indeks_daftar_mengizinkan_pindah_medan_lain() {
    let k = sama_di_dua_mesin(
        "indeks-pindah-saudara",
        r#"
struk P {
    aktif: Daftar<bil>,
    cadangan: Daftar<bil>,
}
fungsi pakai(d: Daftar<bil>) -> bil {
    kembali 0
}
fungsi utama() -> bil {
    ubah a: Daftar<bil> = daftar();
    tambah(&ubah a, 42);
    ubah c: Daftar<bil> = daftar();
    tambah(&ubah c, 7);
    ubah p = P { aktif: a, cadangan: c };
    cetak(p.aktif[pakai(p.cadangan)]);
    kembali 0
}
"#,
    );
    assert_eq!(k, "42\n");
}

#[test]
fn indeks_daftar_menolak_pindah_medan_penerima() {
    periksa(
        "indeks-pindah-penerima",
        r#"
struk P {
    aktif: Daftar<bil>,
}
fungsi pakai(d: Daftar<bil>) -> bil {
    kembali 0
}
fungsi utama() -> bil {
    ubah a: Daftar<bil> = daftar();
    tambah(&ubah a, 42);
    ubah p = P { aktif: a };
    cetak(p.aktif[pakai(p.aktif)]);
    kembali 0
}
"#,
        "E0331",
    );
}

#[test]
fn ambil_larik_dan_teks_tidak_mengunci_indeks_ubah() {
    let k = sama_di_dua_mesin(
        "ambil-larik-indeks-ubah",
        r#"
struk Wadah {
    a: [bil; 2],
}
fungsi f(w: &ubah Wadah) -> bil {
    w.a[0] = 9;
    kembali 0
}
fungsi utama() -> bil {
    ubah w = Wadah { a: [1, 2] };
    cetak(ambil(w.a, f(&ubah w)));
    kembali 0
}
"#,
    );
    assert_eq!(k, "9\n");

    let k = sama_di_dua_mesin(
        "ambil-larik-ganti-bidang",
        r#"
struk Wadah {
    a: [bil; 2],
}
fungsi ganti(w: &ubah Wadah) -> bil {
    w.a = [7, 8];
    kembali 0
}
fungsi utama() -> bil {
    ubah w = Wadah { a: [1, 2] };
    cetak(ambil(w.a, ganti(&ubah w)));
    kembali 0
}
"#,
    );
    assert_eq!(k, "7\n");

    let k = sama_di_dua_mesin(
        "ambil-teks-indeks-ubah",
        r#"
fungsi f(t: &ubah teks) -> bil {
    kembali 0
}
fungsi utama() -> bil {
    ubah t: teks = "a";
    cetak(ambil(t, f(&ubah t)));
    kembali 0
}
"#,
    );
    assert_eq!(k, "a\n");
}

#[test]
fn daftar_teks_dan_struk_berpadding_aman_di_biner() {
    // Dahulu ukuran elemen `teks` dihitung 8 byte (seharusnya 16) dan struk
    // tanpa padding, sehingga biner membaca di luar batas penyimpanan daftar.
    let program = r#"
struk Kecil { a: bil8, b: bil, c: huruf }
struk Orang { nama: teks, umur: bil }
fungsi utama() -> bil {
    ub t: Daftar<teks> = daftar();
    t.tambah("a");
    t.tambah("bc");
    sisip(&ubah t, 1, "def");
    hapus(&ubah t, 0);
    untuk s dalam t { tulis(s, ";"); }
    cetak(t[1], panjang(t));
    ub k: Daftar<Kecil> = daftar();
    untuk i dalam 0..4 { k.tambah(Kecil { a: i sebagai bil8, b: i * 100, c: 'k' }); }
    hapus(&ubah k, 1);
    untuk q dalam k { cetak(q.a, " ", q.b, " ", q.c); }
    ub o: Daftar<Orang> = daftar();
    o.tambah(Orang { nama: "Ani", umur: 30 });
    cetak(o[0].nama, " ", o[0].umur);
    kembali 0
}
"#;
    let harap = "def;bc;bc2\n0 0 k\n2 200 k\n3 300 k\nAni 30\n";
    assert_eq!(sama_di_dua_mesin("daftar-teks", program), harap);
    if let Some(k) = jalankan_asan("daftar-teks-asan", program) {
        assert_eq!(k, harap);
    }
}

#[test]
fn kesetaraan_struktural_sama_di_dua_mesin() {
    // `==` membandingkan isi per medan/elemen: teks menurut isinya, byte
    // padding tidak ikut, dan larik/irisan/daftar didukung di biner.
    let program = r#"
struk Kecil { a: bil8, b: bil, c: huruf }
struk Orang { nama: teks, umur: bil }
struk Pasangan { x: Kecil, y: [bil; 3] }
fungsi sama(p: [bil], q: [bil]) -> log { kembali p == q }
fungsi utama() -> bil {
    tetap k1: Kecil = Kecil { a: 1, b: 2, c: 'x' };
    tetap k2: Kecil = Kecil { a: 1, b: 2, c: 'x' };
    tetap k3: Kecil = Kecil { a: 1, b: 3, c: 'x' };
    cetak(k1 == k2, " ", k1 == k3, " ", k1 != k3);
    tetap l1: [bil; 3] = [1, 2, 3];
    tetap l2: [bil; 3] = [1, 2, 3];
    tetap l3: [bil; 3] = [1, 2, 4];
    cetak(l1 == l2, " ", l1 == l3, " ", sama(l1, l2), " ", sama(l1, l3));
    cetak(Pasangan { x: k1, y: l1 } == Pasangan { x: k2, y: l2 });
    cetak(Orang { nama: "Ani", umur: 3 } == Orang { nama: "Ani", umur: 3 });
    ub d1: Daftar<teks> = daftar();
    ub d2: Daftar<teks> = daftar();
    d1.tambah("satu");
    d2.tambah("satu");
    cetak(d1 == d2, " ", panjang(d1));
    d2.tambah("dua");
    cetak(d1 == d2, " ", d1 != d2);
    kembali 0
}
"#;
    assert_eq!(
        sama_di_dua_mesin("kesetaraan-struktural", program),
        "benar salah benar\nbenar salah benar salah\nbenar\nbenar\nbenar 1\nsalah benar\n"
    );
}

// ---- temuan uji diferensial (tests/diferensial.rs) -------------------------

/// Jalankan di penafsir dan (bila ada perakit) sebagai biner; kode keluar,
/// stdout, dan baris galat `Nusa:` harus sama. Mengembalikan milik penafsir.
fn perilaku_dua_mesin(
    nama: &str,
    isi: &str,
    opsi: &[&str],
    opsi_bangun: &[&str],
) -> (Option<i32>, String, String) {
    fn ringkas(o: &Output) -> (Option<i32>, String, String) {
        let galat: Vec<String> = teks_galat(o)
            .lines()
            .filter(|l| l.starts_with("Nusa:"))
            .map(str::to_string)
            .collect();
        (o.status.code(), teks_keluar(o), galat.join("\n"))
    }
    let d = dir(nama);
    let f = tulis(&d, "program.ns", isi);
    let mut a = vec!["jalan"];
    a.extend_from_slice(opsi);
    a.push(f.to_str().unwrap());
    let tafsir = ringkas(&jalankan(&a));
    if ada_llc() {
        let biner = d.join("program");
        let mut a = vec!["bangun"];
        a.extend_from_slice(opsi);
        a.extend_from_slice(opsi_bangun);
        a.extend_from_slice(&[f.to_str().unwrap(), "-o", biner.to_str().unwrap()]);
        let b = jalankan(&a);
        assert!(
            b.status.success(),
            "{nama}: bangun gagal:\n{}",
            teks_galat(&b)
        );
        let run = Command::new(&biner).output().unwrap();
        assert_eq!(tafsir, ringkas(&run), "{nama}: penafsir != biner");
    }
    tafsir
}

#[test]
fn negasi_dan_sisa_pecah_dikompilasi() {
    // Dulu: `fsub double 0, x` (IR tidak sah) dan `fmod` tanpa `-lm`.
    let k = sama_di_dua_mesin(
        "negasi_sisa_pecah",
        r#"fungsi utama() -> bil {
    ubah x: pecah = 2.5;
    cetak(-x, " ", -(0.0), " ", 7.5 % 2.0, " ", -(x % 1.0))
    kembali 0
}
"#,
    );
    assert_eq!(k, "-2.5 -0 1.5 -0.5\n");
}

#[test]
fn konversi_antar_tanda_dijaga_di_kedua_mesin() {
    // Dulu biner membungkus diam-diam (`bitcast`/`sext` tanpa penjaga).
    for (ekspr, ok) in [
        ("(b sebagai nat)", false),
        ("(n sebagai bil)", false),
        ("(k sebagai nat)", false),
        ("((b + 10) sebagai nat)", true),
    ] {
        let src = format!(
            "fungsi utama() -> bil {{\n    ubah b: bil = -3;\n    ubah n: nat = 9223372036854775807;\n    n += 1;\n    ubah k: bil8 = -1;\n    cetak({ekspr})\n    kembali 0\n}}\n"
        );
        let (kode, keluar, galat) = perilaku_dua_mesin("konversi_tanda", &src, &[], &[]);
        if ok {
            assert_eq!((kode, keluar.as_str()), (Some(0), "7\n"), "{ekspr}");
        } else {
            assert_eq!(kode, Some(1), "{ekspr}");
            assert!(galat.contains("luber"), "{ekspr}: {galat}");
        }
    }
}

#[test]
fn ergonomi_literal_kurung_dan_presedensi_sebagai() {
    let k = sama_di_dua_mesin(
        "ergonomi_literal",
        r#"struk T { x: bil }
fungsi utama() -> bil {
    ubah t = T { x: 1 };
    ubah v: bil8 = 5;
    ubah a: nat8 = 128 >> 2;
    jika (t == T { x: 1 }) { cetak("struk") }
    cetak(0 - v, " ", 1 < v, " ", a, " ", -1 sebagai pecah, " ", -v sebagai bil)
    kembali 0
}
"#,
    );
    assert_eq!(k, "struk\n-5 benar 32 -1 -5\n");
}

#[test]
fn iterasi_rujukan_dan_pinjaman_dua_fase() {
    let k = sama_di_dua_mesin(
        "dua_fase",
        r#"fungsi jumlah(p: &[bil; 3]) -> bil {
    ubah s = 0;
    untuk e dalam p { s += e }
    kembali s
}
fungsi isi(d: &ubah Daftar<bil>) -> bil {
    tambah(d, 7)
    kembali panjang(d)
}
fungsi utama() -> bil {
    ubah l = [1, 2, 3];
    ubah d: Daftar<bil> = daftar();
    tambah(&ubah d, panjang(d))
    tambah(&ubah d, d[0] + 10)
    d.tambah(panjang(d))
    cetak(jumlah(&l), " ", isi(&ubah d), " ", panjang(d), " ", d[1])
    kembali 0
}
"#,
    );
    assert_eq!(k, "6 4 4 10\n");
}

#[test]
fn pinjaman_dua_fase_tetap_menolak_alias() {
    periksa(
        "dua_fase_alias",
        "fungsi f(a: &ubah Daftar<bil>, b: &Daftar<bil>) -> bil { kembali 0 }\nfungsi utama() -> bil {\n    ubah d: Daftar<bil> = daftar();\n    tetap x = f(&ubah d, &d);\n    kembali x\n}\n",
        "E0333",
    );
    periksa(
        "dua_fase_pindah",
        "fungsi f(a: &ubah Daftar<bil>, b: Daftar<bil>) -> bil { kembali 0 }\nfungsi utama() -> bil {\n    ubah d: Daftar<bil> = daftar();\n    tetap x = f(&ubah d, d);\n    kembali x\n}\n",
        "E0331",
    );
    // Dulu lolos: penerima metode dipindahkan oleh argumennya sendiri.
    periksa(
        "metode_penerima_pindah",
        "fungsi g(d: Daftar<bil>) -> bil { kembali panjang(d) }\nfungsi utama() -> bil {\n    ubah d: Daftar<bil> = daftar();\n    d.tambah(g(d))\n    kembali 0\n}\n",
        "E0331",
    );
}

#[test]
fn nan_tanpa_tanda_dan_tidak_sama_nan_benar() {
    // Tanda NaN bergantung pada perangkat keras/pelipatan konstanta; `!=`
    // terhadap NaN harus `benar` (dulu biner memakai `fcmp one`).
    let k = sama_di_dua_mesin(
        "nan",
        r#"fungsi utama() -> bil {
    ubah z: pecah = 0.0;
    tetap n = z / z;
    cetak(n, " ", 0.0 / 0.0, " ", n != n, " ", 1.0 != n, " ", n == n)
    kembali 0
}
"#,
    );
    assert_eq!(k, "nan nan benar benar salah\n");
}

#[test]
fn takaman_terdefinisi_dan_leksikal_di_kedua_mesin() {
    // Di `takaman`: luber membungkus (dulu `nsw` = poison di -O2), geser
    // ekstrem terdefinisi, konversi pecah jenuh, bagi nol tetap galat.
    // Fungsi yang dipanggil dari dalam `takaman` tetap dijaga (dulu
    // penafsir mematikan penjaganya juga).
    let src = r#"fungsi f() -> nat8 {
    ubah x: nat8 = 200;
    kembali x + x
}
fungsi utama() -> bil {
    ubah a: bil8 = -100;
    ubah n: nat8 = 200;
    ubah b: bil = -5;
    ubah k: bil = 70;
    ubah g: pecah = 300.7;
    takaman {
        cetak(a + a, " ", n * n, " ", b << k, " ", b >> 3, " ", n >> 9, " ", g sebagai bil8)
    }
    takaman {
        cetak(f())
    }
    kembali 0
}
"#;
    for opt in ["0", "2"] {
        let (kode, keluar, galat) = perilaku_dua_mesin(
            "takaman_terdefinisi",
            src,
            &["--boleh-takaman"],
            &["--opt", opt],
        );
        assert_eq!(kode, Some(1));
        assert_eq!(keluar, "56 64 0 -1 0 44\n");
        assert!(
            galat.contains("luber") && galat.contains("baris 3"),
            "{galat}"
        );
    }
}

#[test]
fn tugas_majemuk_mengevaluasi_indeks_sekali_dan_geser_tugas() {
    // Dulu `a[f()] += 5` memanggil `f` dua kali, dan `<<=`/`>>=` tidak
    // pernah terurai karena lexer memecahnya menjadi `<` lalu `<=`.
    let k = sama_di_dua_mesin(
        "tugas-majemuk-sekali",
        r#"
fungsi f(jejak: &ubah Daftar<bil>) -> bil {
    cetak("f");
    jejak.tambah(1);
    kembali 1
}
fungsi utama() -> bil {
    ubah jejak: Daftar<bil> = daftar();
    ubah a = [10, 20, 30];
    a[f(&ubah jejak)] += 5;
    a[f(&ubah jejak) + 1] *= 2;
    cetak(a[0], " ", a[1], " ", a[2], " ", jejak.panjang());
    ubah x = 3;
    x <<= 2;
    x >>= 1;
    ubah d: Daftar<bil> = daftar();
    d.tambah(1);
    d[0] <<= 4;
    cetak(x, " ", d[0]);
    kembali 0
}
"#,
    );
    assert_eq!(k, "f\nf\n10 25 60 2\n6 16\n");
}

#[test]
fn tulis_medan_elemen_wadah_di_kedua_mesin() {
    // Dulu penafsir diam-diam membuang `l[1].x = 9` dan `d[0].x = 7`.
    let k = sama_di_dua_mesin(
        "tulis-medan-elemen",
        r#"
struk Titik { x: bil, y: bil }
struk Wadah { t: [Titik; 2] }
fungsi utama() -> bil {
    ubah l = [Titik { x: 1, y: 2 }, Titik { x: 3, y: 4 }];
    l[1].x = 9;
    ubah d: Daftar<Titik> = daftar();
    d.tambah(Titik { x: 5, y: 6 });
    d[0].x = 7;
    d[0].y += 10;
    ubah w = Wadah { t: l };
    w.t[0].y = 8;
    cetak(l[1].x, " ", d[0].x, " ", d[0].y, " ", w.t[0].y, " ", w.t[1].x);
    kembali 0
}
"#,
    );
    assert_eq!(k, "9 7 16 8 9\n");
}

#[test]
fn tulis_elemen_lewat_pinjaman_ubah() {
    let k = sama_di_dua_mesin(
        "tulis-elemen-pinjaman",
        r#"
struk Titik { x: bil, y: bil }
fungsi ubah_semua(d: &ubah Daftar<Titik>, l: &ubah Daftar<bil>, a: &ubah [bil; 3]) {
    d[0].x = 40;
    l[1] = 7;
    l[0] += 100;
    a[2] = 9;
}
fungsi utama() -> bil {
    ubah d: Daftar<Titik> = daftar();
    d.tambah(Titik { x: 1, y: 2 });
    ubah l: Daftar<bil> = daftar();
    l.tambah(1);
    l.tambah(2);
    ubah a = [1, 2, 3];
    ubah_semua(&ubah d, &ubah l, &ubah a);
    ubah t = Titik { x: 0, y: 0 };
    tetap r = &ubah t;
    r.x = 5;
    cetak(d[0].x, " ", l[0], " ", l[1], " ", a[2], " ", r.x);
    kembali 0
}
"#,
    );
    assert_eq!(k, "40 101 7 9 5\n");

    // Lewat pinjaman baca tetap ditolak, dengan pesan yang menunjuk `&ubah`.
    let d = dir("tulis-lewat-pinjaman-baca");
    let f = tulis(
        &d,
        "program.ns",
        "fungsi g(l: &Daftar<bil>) {\n    l[0] = 1;\n}\nfungsi utama() {}\n",
    );
    let o = jalankan(&["periksa", f.to_str().unwrap()]);
    assert!(!o.status.success());
    let galat = teks_galat(&o);
    assert!(
        galat.contains("E0306") && galat.contains("&ubah"),
        "{galat}"
    );

    // Menulis wadah yang sedang diiterasi tetap ditolak, dan hanya sekali.
    let d = dir("tulis-saat-iterasi");
    let f = tulis(
        &d,
        "program.ns",
        "fungsi g(d: &ubah Daftar<bil>) {\n    untuk v dalam d {\n        d[0] = v;\n    }\n}\nfungsi utama() {}\n",
    );
    let o = jalankan(&["periksa", f.to_str().unwrap()]);
    let galat = teks_galat(&o);
    assert_eq!(galat.matches("E0307").count(), 1, "{galat}");
}

#[test]
fn pinjaman_daftar_dan_larik_menjadi_irisan() {
    let k = sama_di_dua_mesin(
        "pinjaman-jadi-irisan",
        r#"
fungsi jumlah(s: [bil]) -> bil {
    ubah t = 0;
    untuk v dalam s { t += v; }
    kembali t + panjang(s) sebagai bil * 100
}
fungsi lewat(s: [bil]) -> bil { kembali jumlah(s) + s[0] }
fungsi tumbuh(d: &ubah Daftar<bil>) -> bil {
    d.tambah(10);
    kembali jumlah(d) + jumlah(&d)
}
fungsi utama() -> bil {
    ubah l: Daftar<bil> = daftar();
    l.tambah(1);
    l.tambah(2);
    ubah a = [3, 4, 5];
    cetak(jumlah(&l), " ", jumlah(&a), " ", lewat(&l));
    a[0] = 30;
    l.tambah(7);
    cetak(jumlah(&l), " ", jumlah(&a), " ", jumlah(a));
    cetak(tumbuh(&ubah l), " ", l.panjang());
    tetap kosong: Daftar<bil> = daftar();
    cetak(jumlah(&kosong));
    kembali 0
}
"#,
    );
    assert_eq!(k, "203 312 204\n310 339 339\n840 4\n0\n");
    if let Some(k) = jalankan_asan(
        "pinjaman-jadi-irisan-asan",
        "fungsi jumlah(s: [bil]) -> bil {\n    ubah t = 0;\n    untuk v dalam s { t += v; }\n    kembali t\n}\nfungsi utama() -> bil {\n    ubah l: Daftar<bil> = daftar();\n    ubah i = 0;\n    selama i < 100 { l.tambah(i); i += 1; }\n    cetak(jumlah(&l));\n    kembali 0\n}\n",
    ) {
        assert_eq!(k, "4950\n");
    }

    // Tanpa `&` daftar akan dipindahkan; pesan galat menyarankan `&`.
    let d = dir("daftar-tanpa-pinjam");
    let f = tulis(
        &d,
        "program.ns",
        "fungsi j(s: [bil]) -> bil { kembali 0 }\nfungsi utama() {\n    ubah l: Daftar<bil> = daftar();\n    cetak(j(l));\n}\n",
    );
    let o = jalankan(&["periksa", f.to_str().unwrap()]);
    let galat = teks_galat(&o);
    assert!(
        galat.contains("E0355") && galat.contains("f(&d)"),
        "{galat}"
    );
}

#[test]
fn irisan_tidak_boleh_lolos_dari_pemiliknya() {
    // Dulu biner native membaca tumpukan yang sudah mati: irisan ke larik
    // lokal dikembalikan atau disimpan di medan struk.
    periksa(
        "irisan-kembali-lokal",
        "fungsi buat(s: [bil]) -> [bil] {\n    tetap a = [11, 22];\n    tetap t: [bil] = a;\n    kembali t\n}\nfungsi utama() {}\n",
        "E0371",
    );
    periksa(
        "irisan-kembali-tanpa-parameter",
        "fungsi buat() -> [bil] {\n    tetap a = [11, 22];\n    kembali a\n}\nfungsi utama() {}\n",
        "E0371",
    );
    periksa(
        "irisan-kembali-bayangan",
        "fungsi buat(s: [bil]) -> [bil] {\n    tetap s: [bil] = [1];\n    kembali s\n}\nfungsi utama() {}\n",
        "E0371",
    );
    periksa(
        "irisan-di-medan",
        "struk S { s: [bil] }\nfungsi utama() {}\n",
        "E0372",
    );
    periksa(
        "irisan-di-daftar",
        "fungsi utama() {\n    ubah d: Daftar<[bil]> = daftar();\n}\n",
        "E0203",
    );
    periksa(
        "irisan-hasil-dari-daftar",
        "fungsi terus(s: [bil]) -> [bil] { kembali s }\nfungsi utama() {\n    ubah l: Daftar<bil> = daftar();\n    l.tambah(1);\n    tetap s = terus(&l);\n    l.tambah(2);\n    cetak(s[0]);\n}\n",
        "E0355",
    );
    // Mengembalikan parameter irisan tetap boleh, dan larik yang
    // diteruskan sebagai nilai disalin di kedua mesin (dulu penafsir
    // berbagi wadah sehingga mencetak 9, biner 1).
    let k = sama_di_dua_mesin(
        "irisan-kembali-parameter",
        r#"
fungsi terus(s: [bil]) -> [bil] { kembali s }
fungsi pertama(s: [bil], m: &ubah [bil; 2]) -> bil {
    m[0] = 9;
    kembali s[0]
}
fungsi utama() -> bil {
    ubah a = [1, 2];
    tetap s = terus(a);
    a[0] = 9;
    tetap t = s;
    cetak(s[0], " ", t[1], " ", panjang(terus(s)));
    ubah b = [1, 2];
    cetak(pertama(b, &ubah b), " ", b[0]);
    kembali 0
}
"#,
    );
    assert_eq!(k, "1 2 2\n1 9\n");
}

#[test]
fn pembersih_bersama_kembali_henti_lanjut_aman_di_asan() {
    // `kembali`, `henti`, dan `lanjut` melompat ke blok pembersih bersama
    // yang membebaskan semua lokal ber-heap; slot yang belum diisi, sudah
    // dipindah, atau sudah keluar cakupan harus nol agar tidak dibebaskan
    // dua kali atau dibebaskan sebagai sampah.
    let program = r#"
struk Kantong { isi: Daftar<bil>, n: bil }

fungsi f(c: bil) -> bil {
    ubah a: Daftar<bil> = daftar();
    a.tambah(1);
    jika c == 0 { kembali panjang(a) }
    ubah b: Daftar<bil> = daftar();
    b.tambah(2);
    b.tambah(3);
    jika c == 1 { kembali panjang(b) }
    tetap pindah = a;
    jika c == 2 { kembali panjang(pindah) + 10 }
    ubah isi0: Daftar<bil> = daftar();
    isi0.tambah(5);
    ubah k = Kantong { isi: isi0, n: 4 };
    jika c == 3 { kembali k.n + 1 }
    tetap isi = k.isi;
    kembali panjang(isi) + panjang(b) + 100
}

fungsi g(n: bil) -> bil {
    ubah total: bil = 0;
    untuk i dari 0 sampai n {
        ubah d: Daftar<bil> = daftar();
        d.tambah(i);
        jika i % 3 == 0 { lanjut }
        ubah e: Daftar<bil> = daftar();
        e.tambah(i);
        e.tambah(i);
        jika i == 7 { henti }
        untuk j dari 0 sampai 3 {
            ubah x: Daftar<bil> = daftar();
            x.tambah(j);
            jika j == 1 { lanjut }
            jika j == 2 { henti }
            total = total + panjang(x);
        }
        jika i == 5 {
            tetap ambil_e = e;
            total = total + panjang(ambil_e);
            lanjut
        }
        total = total + panjang(d) + panjang(e);
    }
    ubah k: bil = 0;
    selama k < 10 {
        k = k + 1;
        ubah w: Daftar<bil> = daftar();
        w.tambah(k);
        jika k == 2 { lanjut }
        jika k == 6 { kembali total + k }
        total = total + panjang(w);
    }
    kembali total
}

fungsi utama() {
    untuk c dari 0 sampai 5 {
        cetak(f(c));
    }
    cetak(g(10));
    cetak(g(4));
}
"#;
    let tafsir = sama_di_dua_mesin("pembersih-bersama", program);
    assert_eq!(tafsir.trim(), "1\n2\n11\n5\n103\n103\n25\n22");
    if let Some(k) = jalankan_asan("pembersih-bersama-asan", program) {
        assert_eq!(k, tafsir);
    }
}

/// Program yang gagal saat dijalankan di baris `baris` tidak boleh
/// dinyatakan aman oleh verifier: harus ada tugas yang tidak terbukti,
/// atau fungsinya dilewati.
fn bukti_tidak_mengklaim_aman(d: &Path, nama: &str, isi: &str, baris: u32, pesan_jalan: &str) {
    let f = tulis(d, nama, isi);
    let o = jalankan(&["jalan", f.to_str().unwrap()]);
    assert!(!o.status.success(), "{nama}: program seharusnya gagal");
    let g = teks_galat(&o);
    assert!(
        g.contains(pesan_jalan) && g.contains(&format!("pada baris {baris}")),
        "{nama}: {g}"
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    let keluar = teks_keluar(&o);
    assert!(
        !o.status.success(),
        "{nama}: verifier mengklaim aman\n{keluar}"
    );
    let pola = format!("baris {baris} ");
    let tak_aman = keluar
        .lines()
        .any(|l| l.contains(&pola) && (l.contains("TAK TERBUKTI") || l.contains("tidak tahu")));
    assert!(
        tak_aman || keluar.contains("[lewat]"),
        "{nama}: tidak ada tugas gagal di baris {baris}\n{keluar}"
    );
}

#[test]
fn bukti_sehat_terhadap_nilai_yang_tidak_dimodelkan() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-sehat");
    // MIN / -1 luber di kedua mesin eksekusi; dulu tidak ada tugasnya.
    bukti_tidak_mengklaim_aman(
        &d,
        "bagi.ns",
        "fungsi bagi(a: bil, b: bil) -> bil\n    perlu b != 0\n{\n    kembali a / b\n}\nfungsi utama() {\n    ubah m: bil = -9223372036854775807 - 1;\n    cetak(bagi(m, -1))\n}\n",
        4,
        "luber",
    );
    bukti_tidak_mengklaim_aman(
        &d,
        "sisa.ns",
        "fungsi sisa(a: bil, b: bil) -> bil\n    perlu b != 0\n{\n    kembali a % b\n}\nfungsi utama() {\n    ubah m: bil = -9223372036854775807 - 1;\n    cetak(sisa(m, -1))\n}\n",
        4,
        "luber",
    );
    // Medan struk dulu bernilai 0 di model, sehingga `a[t.x]` "terbukti".
    bukti_tidak_mengklaim_aman(
        &d,
        "medan.ns",
        "struk T { x: bil }\nfungsi buat(v: bil) -> T { kembali T { x: v } }\nfungsi pakai() -> bil {\n    tetap a = [1, 2, 3];\n    tetap t = buat(7);\n    kembali a[t.x]\n}\nfungsi utama() { cetak(pakai()) }\n",
        6,
        "indeks",
    );
    // `pecah` dulu bernilai 0: `1.5 > 1.0` menjadi salah dan cabangnya
    // dianggap mustahil.
    bukti_tidak_mengklaim_aman(
        &d,
        "pecah_banding.ns",
        "fungsi f() -> bil {\n    tetap a = [1, 2, 3];\n    jika 1.5 > 1.0 {\n        kembali a[9]\n    }\n    kembali 0\n}\nfungsi utama() { cetak(f()) }\n",
        4,
        "indeks",
    );
    bukti_tidak_mengklaim_aman(
        &d,
        "teks_banding.ns",
        "fungsi f() -> bil {\n    tetap a = [1, 2, 3];\n    jika \"b\" > \"a\" {\n        kembali a[9]\n    }\n    kembali 0\n}\nfungsi utama() { cetak(f()) }\n",
        4,
        "indeks",
    );
    bukti_tidak_mengklaim_aman(
        &d,
        "pecah_konversi.ns",
        "fungsi utama() -> bil {\n    cetak(1.0e30 sebagai bil)\n    kembali 0\n}\n",
        2,
        "luber",
    );
    // Indeks teks dulu tanpa tugas batas.
    bukti_tidak_mengklaim_aman(
        &d,
        "teks_indeks.ns",
        "fungsi utama() -> bil {\n    tetap t: teks = \"ab\";\n    kembali t[5] sebagai bil\n}\n",
        3,
        "indeks",
    );
    bukti_tidak_mengklaim_aman(
        &d,
        "sisip.ns",
        "fungsi utama() {\n    ubah d: Daftar<bil> = daftar();\n    sisip(&ubah d, 3, 1)\n}\n",
        3,
        "indeks",
    );
}

#[test]
fn bukti_interval_menghapus_alarm_palsu_yang_sehat() {
    if !ada_z3() {
        return;
    }
    let d = dir("bukti-interval");
    // Nilai hasil fungsi `bil8` pasti muat di `bil32`; perkalian dengan 1
    // tidak luber; indeks dalam `jika i < 3` aman; pembagi positif bukan
    // nol dan bukan -1.
    let f = tulis(
        &d,
        "program.ns",
        r#"
fungsi kecil() -> bil8 { kembali 5 }
fungsi uji(i: bil, n: bil) -> bil
    perlu n >= 1
    perlu n <= 100
{
    tetap a = [1, 2, 3];
    tetap k: bil32 = kecil() sebagai bil32;
    ubah s: bil = (k sebagai bil) * 1;
    jika i >= 0 dan i < 3 {
        s = s + a[i];
    }
    kembali s / n + s % n
}
fungsi utama() { cetak(uji(1, 2)) }
"#,
    );
    let o = jalankan(&["bukti", f.to_str().unwrap()]);
    let keluar = teks_keluar(&o);
    assert!(o.status.success(), "{keluar}{}", teks_galat(&o));
}

#[test]
fn untuk_dalam_pinjaman_medan_sama_di_dua_mesin() {
    // Penafsir dulu mengulang koleksi kosong untuk `&s.medan` (pinjaman
    // tempat), sehingga jumlahnya 0 sementara biner benar.
    let k = sama_di_dua_mesin(
        "untuk-pinjaman-medan",
        r#"
struk A { d: Daftar<bil>, l: [bil; 3], n: bil }
struk B { a: A, k: bil }
fungsi jl(x: &[bil; 3]) -> bil { ubah s: bil = 0; untuk v dalam x { s = s + v; } kembali s }
fungsi jd(x: &Daftar<bil>) -> bil { ubah s: bil = 0; untuk v dalam x { s = s + v; } kembali s }
fungsi ji(x: [bil]) -> bil { ubah s: bil = 0; untuk v dalam x { s = s + v; } kembali s }
fungsi lewat(b: &B) -> bil {
    ubah s: bil = 0;
    untuk v dalam &b.a.d { s = s + v; }
    untuk v dalam &b.a.l { s = s + v * 10; }
    s = s + jd(&b.a.d) + jl(&b.a.l) + b.a.d.panjang() + b.a.d[0] + b.a.l[2];
    kembali s
}
fungsi ubah_dalam(b: &ubah B) {
    b.a.l[0] = 9;
    b.k = b.k + 1;
}
fungsi utama() -> bil {
    ubah d: Daftar<bil> = daftar();
    d.tambah(1); d.tambah(2); d.tambah(3);
    ubah b = B { a: A { d: d, l: [4, 5, 6], n: 0 }, k: 0 };
    cetak(lewat(&b))
    ubah_dalam(&ubah b);
    cetak(lewat(&b), " ", b.k)
    cetak(ji(&b.a.l), " ", ji(&b.a.d), " ", ji(b.a.l))
    tetap r = &b.a;
    untuk v dalam &r.d { cetak(v) }
    kembali 0
}
"#,
    );
    assert_eq!(k, "187\n242 1\n20 6 20\n1\n2\n3\n");
}

/// Jalankan program yang harus gagal saat jalan di kedua mesin; hasilnya
/// stdout dan stderr yang sudah dipastikan sama.
fn gagal_sama_di_dua_mesin(nama: &str, isi: &str) -> (String, String) {
    let d = dir(nama);
    let f = tulis(&d, "program.ns", isi);
    let i = jalankan(&["jalan", f.to_str().unwrap()]);
    let hasil = (teks_keluar(&i), teks_galat(&i));
    assert_eq!(i.status.code(), Some(1), "{nama}: {hasil:?}");
    if ada_llc() {
        let biner = d.join("program");
        let b = jalankan(&["bangun", f.to_str().unwrap(), "-o", biner.to_str().unwrap()]);
        assert!(b.status.success(), "{nama}: {}", teks_galat(&b));
        let run = Command::new(&biner).output().unwrap();
        assert_eq!(run.status.code(), Some(1), "{nama}: {}", teks_galat(&run));
        assert_eq!(hasil, (teks_keluar(&run), teks_galat(&run)), "{nama}");
    }
    hasil
}

#[test]
fn agregat_besar_tetap_bersemantik_nilai() {
    // Larik/struk di atas 8 skalar diturunkan lewat alamat (memcpy) di biner.
    // Salinan, tukar lewat fungsi, dan pinjaman tidak boleh saling memengaruhi.
    let program = r#"
struk B { a: [bil; 12], k: bil }
struk C { b: B, c: B, t: teks }
struk H { a: [bil; 12], d: Daftar<bil> }
fungsi ubah_nol(x: &ubah [bil; 12]) -> bil { x[0] = x[0] + 100; kembali x[0] }
fungsi dua(x: [bil; 12], y: bil) -> bil { kembali x[0] * 1000 + y }
fungsi tukar(x: [bil; 12]) -> [bil; 12] { ubah y = x; y[1] = x[0]; y[0] = x[1]; kembali y }
fungsi id(x: [bil; 12]) -> [bil; 12] { kembali x }
fungsi pot(x: [bil]) -> [bil] { kembali x }
fungsi jml(x: [bil]) -> bil { ubah s = 0; untuk v dalam x { s = s + v; } kembali s }
fungsi buat(n: bil) -> B { ubah b = B { a: [n, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], k: n }; jika n > 0 { tetap c = buat(n - 1); b.a[1] = c.a[0] + c.a[1]; } kembali b }
fungsi bh(n: bil) -> H { ubah d: Daftar<bil> = daftar(); d.tambah(n); kembali H { a: [n, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], d: d } }
fungsi ph(h: H) -> bil { kembali h.a[0] + h.d[0] + panjang(&h.d) }
fungsi lewat(h: H) -> H { kembali h }
fungsi tumbuh(d: &ubah Daftar<B>) -> bil { untuk i dalam 0..20 { tambah(d, buat(1)); } kembali 2 }
fungsi utama() -> bil {
    ubah a = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
    cetak(dua(a, ubah_nol(&ubah a)), " ", a[0])
    a = tukar(a); cetak(a[0], " ", a[1])
    a = id(tukar(id(a))); cetak(a[0], " ", a[1])
    tetap s = pot(a); a[0] = 7; cetak(s[0], " ", a[0], " ", jml(s), " ", jml(a), " ", jml([9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 1, 2]))
    ubah c = C { b: buat(3), c: buat(5), t: "x" };
    c.b = c.c; c.c.a[0] = -1; cetak(c.b.a[0], " ", c.c.a[0], " ", c.b.a[1], " ", c.b == c.c)
    ubah z = c; z.b.k = 99; c = z; cetak(c.b.k, " ", z == c)
    ubah m = [a, tukar(a), a]; m[0] = m[1]; m[1][0] = 55; cetak(m[0][0], " ", m[1][0], " ", m[0] == m[1], " ", m[0] == m[2])
    untuk r dalam m { ubah q = r; q[2] = 5; cetak(q[0] + q[2], " ", jml(r)) }
    ubah d: Daftar<B> = daftar();
    d.tambah(buat(2)); d.tambah(d[0]); untuk i dalam 0..5 { tambah(&ubah d, d[i]); d[i].a[3] = i; }
    cetak(d[5].a[3], " ", d[0].a[tumbuh(&ubah d)], " ", d.panjang())
    d[0].a[tumbuh(&ubah d)] = 77; cetak(d[0].a[2])
    untuk e dalam &d { jika e.a[2] == 77 { cetak(e.k, jml(e.a)) } }
    ubah h = bh(4); h = bh(5); cetak(ph(lewat(h)))
    untuk i dalam 0..3 { tetap g = bh(i); jika i == 1 { lanjut } tetap w = lewat(g); cetak(w.a[0], w.d[0]) }
    tetap k = [[1, 2, 3], [4, 5, 6], [-7, 8, 9]]; cetak(k[2][0], k[1][2])
    tetap tt = ["a", "bc", "d", "e", "f"]; untuk x dalam tt { tulis(x) } cetak("")
    ubah lit = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]; lit[0] = 9; cetak(lit[0]); tetap lit2 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]; cetak(lit2 == lit)
    kembali 0
}
"#;
    let harap = "1101 101\n2 101\n101 2\n101 7 178 84 48\n5 -1 11 salah\n99 benar\n2 55 salah salah\n7 84\n60 137\n12 84\n3 2 27\n77\n2141\n11\n00\n22\n-76\nabcdef\n9\nsalah\n";
    assert_eq!(sama_di_dua_mesin("agregat-besar", program), harap);
    if let Some(k) = jalankan_asan("agregat-besar-asan", program) {
        assert_eq!(k, harap);
    }
}

#[test]
fn indeks_yang_mengubah_daftar_tidak_memakai_alamat_lama() {
    // Indeks dievaluasi lalu menumbuhkan daftar: alamat elemen yang dihitung
    // sebelumnya sudah dibebaskan (dulu use-after-free di biner).
    for (nama, program, harap) in [
        (
            "indeks-medan",
            r#"
struk T { x: bil, y: bil }
fungsi tumbuh(d: &ubah Daftar<T>) -> bil { untuk i dalam 0..200 { tambah(d, T { x: i, y: i }); } kembali 1 }
fungsi utama() { ubah d: Daftar<T> = daftar(); d.tambah(T { x: 1, y: 2 }); d.tambah(T { x: 3, y: 4 }); d[tumbuh(&ubah d)].x = 77; cetak(d[1].x) }
"#,
            "77\n",
        ),
        (
            "indeks-daftar",
            r#"
fungsi tumbuh(d: &ubah Daftar<bil>) -> bil { untuk i dalam 0..200 { tambah(d, i); } kembali 1 }
fungsi utama() { ubah d: Daftar<bil> = daftar(); d.tambah(1); d.tambah(2); d[tumbuh(&ubah d)] = 77; cetak(d[1]); d[150] = 5; d[tumbuh(&ubah d) + 149] += 1; cetak(d[150]); cetak(d[1], d.panjang()) }
"#,
            "77\n6\n77402\n",
        ),
        (
            "indeks-larik-dalam",
            r#"
struk T { a: [bil; 3], k: bil }
fungsi tumbuh(d: &ubah Daftar<T>) -> bil { untuk i dalam 0..200 { tambah(d, T { a: [i, i, i], k: 1 }); } kembali 1 }
fungsi utama() { ubah d: Daftar<T> = daftar(); d.tambah(T { a: [1, 2, 3], k: 1 }); d[0].a[tumbuh(&ubah d)] = 77; cetak(d[0].a[1]); cetak(d[0].a[tumbuh(&ubah d)]) }
"#,
            "77\n77\n",
        ),
        (
            "indeks-bertingkat",
            r#"
struk T { a: [[bil; 5]; 4], k: bil }
struk W { d: Daftar<T>, z: bil }
fungsi nol() -> T { kembali T { a: [[1, 2, 3, 4, 5], [1, 2, 3, 4, 5], [1, 2, 3, 4, 5], [1, 2, 3, 4, 5]], k: 0 } }
fungsi tumbuh(d: &ubah Daftar<T>, n: bil) -> bil { untuk i dalam 0..100 { tambah(d, nol()); } kembali n }
fungsi kosongkan(d: &ubah Daftar<T>) -> bil { selama panjang(d) > 0 { hapus(d, 0); } kembali 0 }
fungsi lewat(d: &ubah Daftar<T>) { d[1].a[2][3] += 1; cetak(d[1].a[2][3]) }
fungsi utama() { ubah d: Daftar<T> = daftar(); d.tambah(nol()); cetak(tumbuh(&ubah d, 0)); lewat(&ubah d); d[tumbuh(&ubah d, 1)].a[tumbuh(&ubah d, 2)][tumbuh(&ubah d, 3)] = 80; cetak(d[1].a[2][3]); cetak(d[0].a[1][kosongkan(&ubah d)]); cetak("tak sampai") }
"#,
            "0\n5\n80\n1\ntak sampai\n",
        ),
    ] {
        assert_eq!(sama_di_dua_mesin(nama, program), harap);
        if let Some(k) = jalankan_asan(&format!("{nama}-asan"), program) {
            assert_eq!(k, harap, "{nama}");
        }
    }
}

#[test]
fn menulis_ke_elemen_yang_dihapus_indeksnya_ditolak() {
    // Dulu penafsir diam-diam menulis ke larik yang sudah tidak dimiliki.
    let (keluar, galat) = gagal_sama_di_dua_mesin(
        "indeks-mengosongkan",
        r#"struk T { a: [bil; 3], k: bil }
fungsi kosongkan(d: &ubah Daftar<T>) -> bil {
    selama panjang(d) > 0 { hapus(d, 0) }
    kembali 0
}
fungsi utama() {
    ubah d: Daftar<T> = daftar();
    d.tambah(T { a: [1, 2, 3], k: 0 });
    cetak("awal");
    d[0].a[kosongkan(&ubah d)] = 5;
    cetak("tak sampai");
}
"#,
    );
    assert_eq!(keluar, "awal\n");
    assert_eq!(galat, "Nusa: indeks di luar batas pada baris 10\n");
}

#[test]
fn medan_ditulis_lewat_pinjaman_lokal() {
    // Dulu `r.z = 5` di penafsir menimpa `r`, bukan struk yang dipinjamnya.
    let k = sama_di_dua_mesin(
        "medan-pinjaman-lokal",
        r#"
struk T { x: bil, y: bil }
struk S { t: T, a: [bil; 3], z: bil }
fungsi g(r: &ubah S) { r.t.x = 9; r.a[1] = 8; r.z = 7 }
fungsi f(r: &ubah S) { g(r); r.t.y = 6; g(r) }
fungsi utama() {
    ubah s = S { t: T { x: 1, y: 2 }, a: [1, 2, 3], z: 3 };
    jika benar {
        tetap r = &ubah s;
        r.z = 5;
        r.t.x = 4;
        r.a[0] = 10;
    }
    cetak(s.z, " ", s.t.x, " ", s.a[0]);
    tetap k = s;
    f(&ubah s);
    cetak(s.z, " ", s.t.x, " ", s.t.y, " ", s.a[1], " ", k.z, " ", k.t.x, " ", k.a[1]);
}
"#,
    );
    assert_eq!(k, "5 4 10\n7 9 6 8 5 4 2\n");
}

#[test]
fn rentang_inklusif_sampai_bilangan_terbesar_berhenti() {
    // Dulu biner menambah melewati MAX lalu mengulang selamanya.
    let k = sama_di_dua_mesin(
        "rentang-maks",
        r#"
fungsi utama() {
    ubah n = 0;
    untuk i dalam 9223372036854775805..=9223372036854775807 {
        jika i == 9223372036854775806 { lanjut }
        n += 1;
    }
    untuk i dalam -3..=3 { n += i * i; }
    untuk i dalam 5..=4 { n += 1000; }
    cetak(n);
}
"#,
    );
    assert_eq!(k, "30\n");
}

#[test]
fn rekursi_terlalu_dalam_dilaporkan_di_dua_mesin() {
    // Dulu biner berhenti dengan SIGSEGV dan keluarannya hilang. `besar`
    // memakai bingkai yang lebih lebar dari satu halaman.
    for (nama, fungsi) in [
        (
            "rekursi-langsung",
            "fungsi r(n: bil) -> bil { kembali r(n + 1) + 1 }",
        ),
        (
            "rekursi-besar",
            "struk B { a: [bil; 2000] }\nfungsi r(n: bil) -> bil { ubah d: Daftar<B> = daftar(); jika n < 0 { ubah b = d[0]; b.a[1] = n; d.tambah(b) } kembali s(n + 1, &d) }\nfungsi s(n: bil, d: &Daftar<B>) -> bil { kembali r(n) + panjang(d) }",
        ),
    ] {
        let program = format!("{fungsi}\nfungsi utama() {{ cetak(\"sebelum\"); cetak(r(0)) }}\n");
        let (keluar, galat) = gagal_sama_di_dua_mesin(nama, &program);
        assert_eq!(keluar, "sebelum\n");
        assert_eq!(galat, "Nusa: rekursi terlalu dalam\n");
    }
}

#[test]
fn rekursi_dalam_yang_wajar_tetap_jalan() {
    let k = sama_di_dua_mesin(
        "rekursi-wajar",
        "fungsi r(n: bil) -> bil { jika n == 0 { kembali 0 } kembali r(n - 1) + 1 }\nfungsi utama() { cetak(r(100000)) }\n",
    );
    assert_eq!(k, "100000\n");
}

#[test]
fn cocok_memilih_kasus_menurut_varian() {
    let k = sama_di_dua_mesin(
        "cocok-tabel",
        r#"
enumerasi B { Kosong, Lingkaran(bil), Kotak(bil), Kata(teks) }
fungsi f(b: B) -> bil {
    cocok b {
        kasus Kata(t) { kembali panjang(t) }
        kasus Lingkaran(r) { kembali r * 3 }
        lainnya { kembali -1 }
    }
}
fungsi utama() {
    cetak(f(B::Kosong), " ", f(B::Lingkaran(4)), " ", f(B::Kotak(7)), " ", f(B::Kata("nusa")));
}
"#,
    );
    assert_eq!(k, "-1 12 -1 4\n");
}

#[test]
fn sesi_repl_menyimpan_nilai_dan_pulih_setelah_galat() {
    let sesi = r#"
struk T { a: bil, b: [bil; 3] }
ubah t = T { a: 1, b: [1, 2, 3] }
ubah d: Daftar<bil> = daftar()
fungsi isi(d: &ubah Daftar<bil>, n: bil) -> bil { tambah(d, n) kembali panjang(d) }
isi(&ubah d, 7)
t.a = 5
t.b[1] = d[0]
t.b[isi(&ubah d, 100)] = 1
t.b[isi(&ubah d, 3)] = 9
cetak(t.a, " ", t.b[1], " ", t.b[2], " ", panjang(d))
"#;
    let o = jalankan(&["-e", sesi]);
    let galat = teks_galat(&o);
    // `t.b[3] = 9` gagal setelah `d` terlanjur bertambah: entri itu dibatalkan
    // seluruhnya, jadi `d` kembali berisi dua elemen.
    assert!(galat.contains("indeks di luar batas"), "{galat}");
    assert!(
        teks_keluar(&o).ends_with("5 7 1 2\n"),
        "{}",
        teks_keluar(&o)
    );
}

#[test]
fn larik_ulang_di_semua_tipe_dan_ukuran() {
    // `[nilai; N]`: nilainya dievaluasi sekali, dan hasilnya larik biasa.
    let k = sama_di_dua_mesin(
        "larik-ulang",
        r#"
struk T { x: bil, y: bil8, t: teks }
struk M { a: [[bil; 20]; 30], k: [log; 5] }
enumerasi W { A, B, C }
fungsi hit() -> bil { cetak("sekali"); kembali 7 }
fungsi jml(x: [bil]) -> bil { ubah s = 0; untuk v dalam x { s += v } kembali s }
fungsi isi(n: bil) -> [bil; 1000] { ubah a = [n; 1000]; a[n] = -n; kembali a }
fungsi utama() {
    ubah a: [bil; 1000] = [0; 1000];
    a[3] = 5; a[999] = 2;
    cetak(jml(&a), " ", panjang(a));
    tetap b = [hit(); 3]; cetak(b[0] + b[1] + b[2]);
    tetap c = [hit(); 300]; cetak(jml(&c));
    ubah m = [[1; 50]; 40]; m[2][3] = 9; cetak(m[2][3], " ", m[3][3], " ", jml(&m[2]));
    ubah z = [[0; 4]; 5]; z[1][1] = 3; cetak(z[1][1], z[2][1]);
    tetap t = [T { x: 1, y: 2, t: "ya" }; 40]; cetak(t[39].x, t[39].y, t[0].t);
    ubah k = M { a: [[4; 20]; 30], k: [benar; 5] }; k.a[1][1] = 0; k.k[2] = salah; cetak(k.a[1][1], " ", k.a[29][19], " ", k.k[1], " ", k.k[2]);
    tetap w = [W::B; 12]; cetak(w[11] == W::B);
    tetap p: [pecah; 64] = [0.5; 64]; cetak(p[63]);
    tetap h: [bil8; 100] = [-1; 100]; cetak(h[99]);
    tetap u: [nat8; 9] = [200; 9]; cetak(u[8]);
    a = isi(5); cetak(a[5], " ", a[6]); a = [1; 1000]; cetak(jml(&a), " ", jml([2; 9]));
    untuk i dalam 0..3 { ubah q = [i; 10]; q[i] = 100; cetak(jml(&q)) }
    ubah d: Daftar<[bil; 16]> = daftar(); d.tambah([3; 16]); d.tambah(d[0]); d[1][2] = 1; cetak(jml(&d[1]), " ", jml(&d[0]));
    cetak([1; 4] == [1, 1, 1, 1], " ", [0; 20] == [1; 20]);
}
"#,
    );
    assert_eq!(
        k,
        "7 1000\nsekali\n21\nsekali\n2100\n9 1 58\n30\n12ya\n0 4 benar salah\nbenar\n0.5\n-1\n200\n-5 5\n1000 18\n100\n109\n118\n46 48\nbenar salah\n"
    );
}

#[test]
fn larik_ulang_yang_tidak_sah_ditolak() {
    let d = dir("larik-ulang-tolak");
    for (literal, kode) in [
        ("[0; 0]", "E0113"),
        ("[0; -1]", "E0113"),
        ("[0; n]", "E0113"),
        ("[0; ]", "E0113"),
        ("[; 3]", "E0112"),
        ("[0; 100000000000]", "melebihi batas 8 MiB"),
        ("[[0; 3000]; 3000]", "melebihi batas 8 MiB"),
        ("[cetak(1); 3]", "larik tidak boleh berisi nilai `kosong`"),
        ("[l; 3]", "E0373"),
        ("[&ubah n; 2]", "E0370"),
    ] {
        let isi = format!(
            "fungsi utama() {{ ubah n = 3; ubah l: Daftar<bil> = daftar(); tetap a = {literal}; cetak(n) }}\n"
        );
        let f = tulis(&d, "program.ns", &isi);
        let o = jalankan(&["periksa", f.to_str().unwrap()]);
        let g = teks_galat(&o);
        assert!(!o.status.success() && g.contains(kode), "{literal}: {g}");
    }
}

#[test]
fn alias_tipe_terurai_di_takaman_dan_kontrak() {
    // Isi `takaman` dan ekspresi `perlu`/`jamin` dulu terlewat saat nama
    // `jenis` diganti tipenya.
    let d = dir("alias-takaman");
    let f = tulis(
        &d,
        "program.ns",
        r#"
jenis Deret = [bil; 3]
jenis Kecil = bil8
fungsi f(x: bil) -> bil perlu (x sebagai Kecil) > 0 jamin hasil == x { kembali x }
fungsi utama() {
    takaman {
        ubah a: Deret = [1, 2, 3];
        a[1] = f(5);
        cetak(a[1]);
    }
}
"#,
    );
    let o = jalankan(&["jalan", "--boleh-takaman", f.to_str().unwrap()]);
    assert_eq!(teks_keluar(&o), "5\n", "{}", teks_galat(&o));
}

#[test]
fn nama_fungsi_boleh_sama_dengan_nama_runtime() {
    // Simbol runtime biner bernama `nusa_<nama>`; dulu fungsi pengguna
    // memakai ruang nama yang sama, jadi `nusa bangun` gagal.
    let k = sama_di_dua_mesin(
        "nama-runtime",
        "fungsi baris() -> bil { kembali 1 }
fungsi teks_sama(a: teks) -> bil { kembali panjang(a) }
fungsi panic(x: bil) -> bil { kembali x }
fungsi rekursi(n: bil) -> bil { jika n == 0 { kembali 0 } kembali 1 + rekursi(n - 1) }
fungsi main_() -> bil { kembali 5 }
fungsi utama() { cetak(baris(), teks_sama(\"ab\"), panic(3), rekursi(4), main_()) }
",
    );
    assert_eq!(k, "12345\n");
}

#[test]
fn memanggil_fungsi_luar_ditolak_dengan_jelas() {
    // Dulu penafsir diam-diam menghasilkan `kosong`, dan `bangun` gagal di
    // tengah jalan.
    let isi = "luar fungsi abs(x: bil) -> bil;\nfungsi utama() { cetak(abs(-3)) }\n";
    periksa("panggil-luar", isi, "E0404");
}

#[test]
fn kata_kunci_sebagai_nama_dilaporkan_sekali() {
    for (i, (isi, jumlah)) in [
        ("fungsi lanjut(x: bil) -> bil { kembali x }\nfungsi utama() { cetak(1) }\n", 1),
        ("fungsi utama() { ubah jika = 3; cetak(4) }\n", 1),
        // Dua nama, satu galat untuk masing-masing.
        ("fungsi f(syarat: bil, jika: bil) { }\nfungsi utama() { }\n", 2),
        // Deklarasinya dan pemanggilannya.
        ("fungsi lanjut(x: bil) -> bil { kembali x }\nfungsi utama() { cetak(lanjut(2) + 1); }\n", 2),
        // Ekspresi yang belum selesai tidak menelan `}` penutupnya.
        ("fungsi f() { ubah x = 1; x = x + }\nfungsi utama() { cetak(1) }\n", 1),
        ("fungsi f(x: &&bil) -> bil { kembali x }\nfungsi utama() { }\n", 1),
    ]
    .into_iter()
    .enumerate()
    {
        let d = dir(&format!("kata-kunci-{i}"));
        let f = tulis(&d, "program.ns", isi);
        let g = teks_galat(&jalankan(&["periksa", f.to_str().unwrap()]));
        assert_eq!(g.matches("galat[").count(), jumlah, "{isi}\n{g}");
    }
}

#[test]
fn kata_kunci_disebut_seperti_ditulis() {
    for (nama, sebutan) in [
        ("jika", "`jika` adalah"),
        ("syarat", "`syarat` (sama dengan `perlu`) adalah"),
        ("ht", "`ht` (sama dengan `henti`) adalah"),
        ("syr", "singkatan `perlu` adalah"),
    ] {
        let d = dir(&format!("ejaan-{nama}"));
        let f = tulis(
            &d,
            "p.ns",
            &format!("fungsi utama() {{ ubah {nama} = 1; }}\n"),
        );
        let g = teks_galat(&jalankan(&["periksa", f.to_str().unwrap()]));
        assert!(g.contains(sebutan), "{nama}:\n{g}");
    }
}

#[test]
fn medan_bersarang_tidak_dapat_dipindahkan_dari_pinjaman() {
    // Dulu diterima: penafsir mencetak isinya, biner mencetak 0.
    let isi = "struk A { d: Daftar<bil> }\nstruk S { a: A }\nfungsi f(s: &ubah S) { tetap d = s.a.d; cetak(panjang(d)) }\nfungsi utama() { }\n";
    periksa("pindah-medan-bersarang", isi, "E0377");
}

#[test]
fn koma_akhir_boleh_di_semua_daftar() {
    let k = sama_di_dua_mesin(
        "koma-akhir",
        "struk S { a: bil, }
enumerasi E { A(bil, bil,), B, }
fungsi f(
    a: bil,
    b: bil,
) -> bil { kembali a + b }
fungsi utama() {
    tetap s = S { a: 1, };
    tetap c = [f(1, 2,), s.a,];
    cocok E::A(4, 5,) { kasus A(x, y,) { cetak(c[0], c[1], x, y,) } lainnya { } }
}
",
    );
    assert_eq!(k, "3145\n");
}
