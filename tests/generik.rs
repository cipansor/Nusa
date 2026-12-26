//! Fungsi, struk, dan enumerasi generik.
//!
//! Uji acaknya menulis program yang sama dua kali: dengan generik, dan dengan
//! satu salinan tulisan tangan untuk setiap tipe (lihat `umum/generik.rs`).
//! Perilaku keduanya harus sama persis di penafsir dan biner.
//!
//! Sesi panjang:
//!
//! ```text
//! NUSA_GENERIK_ITER=500 NUSA_GENERIK_BENIH=3 cargo test --release --test generik acak -- --nocapture
//! ```

#[path = "umum/mesin.rs"]
mod mesin;
#[path = "umum/mod.rs"]
mod umum;

use mesin::{jalankan, nusa, teks, tulis};
use std::path::{Path, PathBuf};
use std::process::Output;

/// Galat runtime tanpa nomor barisnya: letak kode berbeda di kedua gaya.
fn perilaku(o: &Output) -> (Option<i32>, String, Vec<String>) {
    let galat = teks(&o.stderr);
    let galat = galat.lines().filter(|l| l.starts_with("Nusa:"));
    let bersih = |l: &str| match l.split_once(" pada baris ") {
        Some((awal, sisa)) => {
            let sisa = sisa.trim_start_matches(|c: char| c.is_ascii_digit());
            format!("{awal}{sisa}")
        }
        None => l.to_string(),
    };
    let galat = galat.map(bersih).collect();
    (o.status.code(), teks(&o.stdout), galat)
}

#[test]
fn program_acak_sama_dengan_tulisan_tangan() {
    let angka = |nama: &str, bawaan: u64| {
        let v = std::env::var(nama).ok();
        v.and_then(|v| v.parse().ok()).unwrap_or(bawaan)
    };
    let iterasi = angka("NUSA_GENERIK_ITER", 24);
    let benih = angka("NUSA_GENERIK_BENIH", 11);
    let mut r = umum::Acak::baru(benih);
    let program = PathBuf::from(env!("CARGO_BIN_EXE_nusa"));
    let (mut sah, mut biner) = (0, 0);
    for k in 0..iterasi {
        let src = umum::generik::program(&mut r);
        let masukan = umum::masukan(&mut r);
        let berkas =
            |gaya: &str, isi: String| tulis("generik", &format!("{gaya}{benih}-{k}"), &isi);
        let polos = berkas("polos", umum::generik::polos(&src));
        let generik = berkas("generik", umum::generik::generik(&src));
        let tujuan = generik.with_extension("tulis");
        let tujuan = tujuan.to_str().unwrap();
        let jalan = |program: &Path, awal: &[&str]| {
            let _ = std::fs::remove_file(tujuan);
            let args = [awal, &[tujuan], &umum::ARGUMEN].concat();
            let o = jalankan(program, &args, &masukan);
            (perilaku(&o), std::fs::read(tujuan).ok())
        };
        let periksa = |f: &Path| nusa(&["periksa", "--boleh-takaman", f.to_str().unwrap()]);
        let (a, b) = (periksa(&polos), periksa(&generik));
        let di = generik.display();
        assert_eq!(
            a.status.code(),
            b.status.code(),
            "{di}\npolos: {}\ngenerik: {}",
            teks(&a.stderr),
            teks(&b.stderr)
        );
        if !a.status.success() {
            continue;
        }
        sah += 1;
        let tafsir = |f: &Path| {
            let args = ["jalan", "--boleh-takaman", f.to_str().unwrap(), "--"];
            jalan(&program, &args)
        };
        let a = tafsir(&polos);
        assert_eq!(a, tafsir(&generik), "{di}");
        if k % 2 == 0 {
            let f = generik.with_extension("biner");
            let args = ["bangun", "--boleh-takaman", generik.to_str().unwrap(), "-o"];
            let o = nusa(&[&args[..], &[f.to_str().unwrap()]].concat());
            if teks(&o.stderr).contains("tidak ditemukan") {
                continue; // tanpa perakit
            }
            assert!(o.status.success(), "{di}: {}", teks(&o.stderr));
            assert_eq!(a, jalan(&f, &[]), "{di}");
            biner += 1;
        }
    }
    eprintln!("generik: {iterasi} program, {sah} sah, {biner} juga lewat biner");
    assert!(
        sah * 10 >= iterasi * 9,
        "generator menghasilkan {sah}/{iterasi} program sah"
    );
}

const WADAH: &str = r#"
struk Titik { x: bil, y: bil }
struk Tumpukan<T> { isi: Daftar<T>, maks: bil }
struk Pasangan<A, B> { kiri: A, kanan: B }
enumerasi Mungkin<T> { Ada(T), Tidak }
enumerasi Hasil<T, G> { Oke(T), Gagal(G) }
jenis TumpukanTeks = Tumpukan<teks>

fungsi baru<T>(maks: bil) -> Tumpukan<T> {
    kembali Tumpukan { isi: daftar(), maks: maks }
}

fungsi dorong<T>(t: &ubah Tumpukan<T>, x: T) -> Hasil<bil, teks> {
    jika t.isi.panjang() >= t.maks { kembali Hasil::Gagal("penuh: {t.maks}") }
    t.isi.tambah(x)
    kembali Hasil::Oke(t.isi.panjang())
}

fungsi ambil_atas<T>(t: &ubah Tumpukan<T>) -> Mungkin<T> {
    tetap n = t.isi.panjang();
    jika n == 0 { kembali Mungkin::Tidak }
    tetap x = t.isi[n - 1];
    t.isi.hapus(n - 1)
    kembali Mungkin::Ada(x)
}

fungsi atau_nilai<T>(m: Mungkin<T>, lain_: T) -> T {
    kembali cocok m { kasus Ada(x) -> x, kasus Tidak -> lain_ }
}

fungsi tukar<A, B>(p: Pasangan<A, B>) -> Pasangan<B, A> {
    kembali Pasangan { kiri: p.kanan, kanan: p.kiri }
}

fungsi terbesar<T>(d: &Daftar<T>) -> Mungkin<T> {
    jika d.panjang() == 0 { kembali Mungkin::Tidak }
    ubah m = d[0];
    untuk x dalam d { jika x > m { m = x } }
    kembali Mungkin::Ada(m)
}

fungsi urutkan<T>(d: &ubah Daftar<T>) {
    untuk i dalam 1..d.panjang() {
        ubah j = i;
        selama j > 0 dan d[j] < d[j - 1] {
            tetap t = d[j];
            d[j] = d[j - 1];
            d[j - 1] = t;
            j -= 1;
        }
    }
}

fungsi jumlah<T>(d: [T]) -> T {
    ubah total: T = 0;
    untuk x dalam d { total += x }
    kembali total
}

fungsi pangkat<T>(x: T, n: bil) -> T {
    jika n == 0 { kembali 1 }
    kembali x * pangkat(x, n - 1)
}

fungsi genap<T>(x: T, n: bil) -> teks {
    jika n == 0 { kembali "genap {x}" }
    kembali ganjil(x, n - 1)
}

fungsi ganjil<T>(x: T, n: bil) -> teks {
    jika n == 0 { kembali "ganjil {x}" }
    kembali genap(x, n - 1)
}
"#;

fn berjalan(nama: &str, utama: &str, harap: &str) {
    let isi = format!("{WADAH}\nfungsi utama() {{\n{utama}\n}}\n");
    mesin::berjalan("generik", nama, &isi, b"", harap);
}

#[test]
fn satu_deklarasi_untuk_banyak_tipe() {
    berjalan(
        "wadah",
        r#"
    ubah t: TumpukanTeks = baru(2);
    ubah b: Tumpukan<Titik> = baru(1);
    untuk s dalam ["a", "b", "c"] {
        cocok dorong(&ubah t, s + "!") {
            kasus Oke(n) { tulis(n, " ") }
            kasus Gagal(p) { tulis(p, " ") }
        }
    }
    tulis(dorong(&ubah b, Titik { x: 3, y: 4 }) == Hasil::Oke(1), " ")
    cocok ambil_atas(&ubah b) { kasus Mungkin::Ada(p) -> tulis(p.x + p.y, " "), kasus Tidak { } }
    tulis(atau_nilai(ambil_atas(&ubah t), "kosong"), atau_nilai(ambil_atas(&ubah t), "kosong"), " ")
    cetak(atau_nilai(ambil_atas(&ubah t), "kosong"))
"#,
        "1 2 penuh: 2 benar 7 b!a! kosong\n",
    );
}

#[test]
fn tipe_disimpulkan_dari_argumen_lalu_konteks() {
    berjalan(
        "simpul",
        r#"
    ubah d: Daftar<bil8> = daftar();
    tulis(atau_nilai(terbesar(&d), 5), " ")
    d.tambah(-3); d.tambah(100); d.tambah(7);
    urutkan(&ubah d)
    tulis(d[0], d[1], d[2], " ", atau_nilai(terbesar(&d), 0), " ")
    // Literal mengikuti argumen lain, di mana pun letaknya.
    tetap k: nat8 = 200;
    tetap p: Pasangan<nat8, Mungkin<huruf>> = Pasangan { kiri: 1, kanan: Mungkin::Tidak };
    tulis(atau_nilai(Mungkin::Ada(1), k), atau_nilai(Mungkin::Tidak, k), " ")
    tulis(tukar(p).kiri == Mungkin::Tidak, tukar(tukar(p)).kiri, " ")
    // Isi larik yang dipinjam dibaca nilainya.
    tetap r = &k;
    tulis(jumlah([r, 5]), " ", jumlah(&d), " ", jumlah([0.5, 0.25]), " ")
    cetak(k + atau_nilai(Mungkin::Tidak, jika k > 9 { ubah z = 1; z += 1; 3 } lain { 4 }))
"#,
        "5 -37100 100 1200 benar1 205 104 0.75 203\n",
    );
}

/// `1` di badan generik mengikuti `T`, juga bila `T` bilangan pecahan.
#[test]
fn literal_bulat_mengikuti_parameter_tipe() {
    berjalan(
        "literal",
        r#"
    tulis(pangkat(2, 10), " ", pangkat(1.5, 2), " ", pangkat(2 sebagai bil32, 3), " ")
    tetap kosong: [pecah; 1] = [0.0];
    cetak(jumlah(&kosong), " ", genap("x", 3), " ", genap(1.5, 4))
"#,
        "1024 2.25 8 0 ganjil x genap 1.5\n",
    );
}

/// `T` boleh berisi nilai yang berpindah, selama badannya memakainya sekali.
#[test]
fn isi_yang_berpindah() {
    berjalan(
        "pindah",
        r#"
    ubah d: Daftar<teks> = daftar();
    d.tambah("a"); d.tambah("b");
    tetap p = Pasangan { kiri: d, kanan: 3 };
    tetap q = tukar(p);
    ubah e = q.kanan;
    e.tambah("c")
    urutkan(&ubah e)
    tetap h: Hasil<Daftar<teks>, bil> = Hasil::Oke(e);
    cocok h { kasus Oke(e) -> cetak(e.panjang(), e[2], q.kiri), kasus Gagal(_) { } }
"#,
        "3c3\n",
    );
}

/// Parameter tipe menutupi struk bernama sama, dan `Kotak<T>` di dalam
/// deklarasi tidak tertukar dengan `Kotak<T>` untuk struk itu.
#[test]
fn parameter_bernama_seperti_struk() {
    mesin::berjalan(
        "generik",
        "nama",
        r#"
struk T { a: bil }
struk Kotak<T> { isi: T }
struk Dua<A, B> { a: Kotak<B>, b: Kotak<A> }
fungsi bungkus<T>(x: T) -> Kotak<T> { kembali Kotak { isi: x } }
fungsi dua<B, A>(b: B, a: A) -> Dua<A, B> { kembali Dua { b: bungkus(a), a: bungkus(b) } }
fungsi utama() {
    tetap k: Kotak<T> = bungkus(T { a: 7 });
    tetap l = bungkus(bungkus(k));
    tetap d = dua("teks", 1.5);
    cetak(k.isi.a, l.isi.isi.isi.a, d.a.isi, d.b.isi)
}
"#,
        b"",
        "77teks1.5\n",
    );
}

#[test]
fn berlaku_di_modul_dan_alias() {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("generik/modul");
    std::fs::create_dir_all(&d).unwrap();
    std::fs::write(d.join("wadah.ns"), WADAH).unwrap();
    let isi = r#"
impor "wadah"
impor Mungkin, atau_nilai sebagai atau_ dari "wadah"
struk Tumpukan { n: bil }
enumerasi Hasil { Titik, Garis }
jenis Kunci = wadah::Pasangan<Hasil, Mungkin<Tumpukan>>
fungsi tukar<T>(x: T, y: T) -> T { kembali jika x == y { x } lain { y } }
fungsi utama() {
    tetap k: Kunci = wadah::Pasangan { kiri: Hasil::Garis, kanan: Mungkin::Ada(Tumpukan { n: 4 }) };
    tetap b = wadah::tukar(k);
    ubah t: wadah::Tumpukan<bil> = wadah::baru(3);
    cetak(b.kanan, atau_(b.kiri, Tumpukan { n: 0 }).n, tukar(1, 2))
    cetak(wadah::dorong(&ubah t, 5) == wadah::Hasil::Oke(1))
}
"#;
    let f = d.join("utama.ns");
    std::fs::write(&f, isi).unwrap();
    for m in mesin::semua_mesin(&f) {
        let o = m.jalan(b"");
        assert_eq!(teks(&o.stdout), "Garis42\nbenar\n", "{}", teks(&o.stderr));
    }
}

/// Tepat satu galat berkode `kode` pada `baris`, yang memuat semua `memuat`.
fn ditolak(nama: &str, isi: &str, kode: &str, baris: usize, memuat: &[&str]) {
    let f = tulis("generik", &format!("tolak-{nama}"), isi);
    let o = nusa(&["periksa", f.to_str().unwrap()]);
    let galat = teks(&o.stderr);
    assert_eq!(o.status.code(), Some(1), "{nama}: {galat}");
    let banyak = galat.lines().filter(|l| l.starts_with("galat[")).count();
    assert_eq!(banyak, 1, "{nama}: {galat}");
    assert!(
        !galat.contains(['\u{1}', '\u{2}']),
        "{nama}: penanda bocor ke pesan: {galat:?}"
    );
    let letak = format!("{}:{baris}:", f.display());
    let kode = format!("galat[{kode}]");
    for m in memuat.iter().copied().chain([&*kode, &*letak]) {
        assert!(galat.contains(m), "{nama}: `{m}` tidak ada di:\n{galat}");
    }
}

#[test]
fn galat_generik_jelas_dan_tunggal() {
    const MAKS: &str = "fungsi maks<T>(a: T, b: T) -> T {\n    jika a > b { kembali a }\n    kembali b\n}\nstruk Titik { x: bil }\nstruk Kotak<T> { isi: T }\nenumerasi Mungkin<T> { Ada(T), Tidak }\n";
    // (nama, isi sesudah `MAKS`, kode, baris sesudah `MAKS`, isi pesan)
    let kasus: &[(&str, &str, &str, usize, &[&str])] = &[
        (
            "banding",
            "fungsi utama() { tetap a = maks(Titik { x: 1 }, Titik { x: 2 }) }",
            "E0412",
            1,
            &["`maks` tidak dapat dipakai untuk `T` = `Titik`: operator `>`", "baris 2, di badan `maks`"],
        ),
        // Dilaporkan sekali, di panggilan yang ditulis di luar badan generik.
        (
            "bertingkat",
            "fungsi g<T>(x: T) -> T { kembali maks(x, x) }\nfungsi h<U>(x: U) -> U { kembali g(x) }\nfungsi utama() {\n    tetap a = h(1);\n    tetap b = h(Titik { x: 1 });\n}",
            "E0412",
            5,
            &["`h` tidak dapat dipakai untuk `U` = `Titik`", "di badan `maks`"],
        ),
        (
            "campur",
            "fungsi utama() { cetak(maks(1.5, \"a\")) }",
            "E0355",
            1,
            &["argumen ke-2 `maks` bertipe `teks`, diharapkan `pecah`", "`T` = `pecah` menurut argumen ke-1"],
        ),
        (
            "simpul",
            "fungsi utama() { tetap x = Mungkin::Tidak; cetak(x == x) }",
            "E0411",
            1,
            &["`T` pada `Mungkin::Tidak` tidak dapat disimpulkan", "`tetap x: Mungkin<bil> = …`"],
        ),
        (
            "simpul_argumen",
            "fungsi p<T>(d: Daftar<T>) -> bil { kembali d.panjang() }\nfungsi utama() { cetak(p(daftar())) }",
            "E0411",
            2,
            &["`T` pada `p`", "`tetap x: Daftar<bil> = …`"],
        ),
        (
            "pindah",
            "fungsi dua<T>(x: T) -> T { tetap a = x; kembali x }\nfungsi utama() { ubah d: Daftar<bil> = daftar(); cetak(dua(1), dua(d).panjang()) }",
            "E0412",
            2,
            &["`T` = `Daftar<bil>`: `x` sudah dipindahkan"],
        ),
        (
            "pinjaman",
            "fungsi id<T>(x: T) -> T { kembali x }\nfungsi utama() { tetap a = 1; tetap b = id(&a); }",
            "E0412",
            2,
            &["`T` = `&bil`", "hanya meminjam"],
        ),
        (
            "definisi",
            "fungsi f<T>(x: T) -> bil { kembali x.nama }\nfungsi utama() { cetak(f(1), f(\"a\")) }",
            "E0339",
            1,
            &["`T` bukan struk", "disalin, dibandingkan, dihitung, dan dicetak"],
        ),
        (
            "definisi_tipe",
            "fungsi f<T>(x: T) -> bil { kembali x }\nfungsi utama() { cetak(f(1)) }",
            "E0315",
            1,
            &["mengharapkan `bil`, tetapi nilainya `T`"],
        ),
        (
            "tak_dipakai",
            "struk K<A, B> { a: A }\nfungsi f(k: K<bil, teks>) { }\nfungsi utama() { }",
            "E0410",
            1,
            &["parameter tipe `B` tidak dipakai di `K`"],
        ),
        (
            "tak_dipakai_fungsi",
            "fungsi f<T>(n: bil) { tetap d: Daftar<T> = daftar(); }\nfungsi utama() { f(1) }",
            "E0410",
            1,
            &["tidak dipakai di parameter maupun hasil `f`"],
        ),
        (
            "tanpa_isi",
            "fungsi f(k: Kotak) { }\nfungsi utama() { }",
            "E0407",
            1,
            &["tipe `Kotak` generik, jadi isinya harus disebut", "`Kotak<T>`"],
        ),
        (
            "kelebihan_isi",
            "fungsi f(k: Kotak<bil, teks>) { }\nfungsi utama() { }",
            "E0407",
            1,
            &["memerlukan 1 isi, tetapi diberi 2"],
        ),
        (
            "bukan_generik",
            "fungsi f(k: Titik<bil>) { }\nfungsi utama() { }",
            "E0407",
            1,
            &["tipe `Titik` tidak punya parameter tipe"],
        ),
        (
            "eksplisit",
            "fungsi utama() { cetak(maks<bil>(1, 2)) }",
            "E0128",
            1,
            &["isi parameter tipe `maks` tidak ditulis di sini", "cukup `maks(…)`"],
        ),
        (
            "eksplisit_struk",
            "fungsi utama() { tetap k = Kotak<Kotak<bil>> { isi: Kotak { isi: 1 } }; cetak(k.isi.isi) }",
            "E0128",
            1,
            &["cukup `Kotak { … }`"],
        ),
        (
            "eksplisit_varian",
            "fungsi utama() { tetap k: Mungkin<bil> = Mungkin<bil>::Tidak; }",
            "E0128",
            1,
            &["cukup `Mungkin::"],
        ),
        (
            "syarat",
            "fungsi f<T: Angka>(x: T) -> T { kembali x }\nfungsi utama() { cetak(f(1)) }",
            "E0128",
            1,
            &["syarat parameter tipe tidak perlu ditulis"],
        ),
        (
            "nama_bawaan",
            "fungsi f<teks>(x: teks) { }\nfungsi utama() { }",
            "E0128",
            1,
            &["`teks` adalah tipe bawaan"],
        ),
        (
            "jenis",
            "jenis K<T> = Kotak<T>\nfungsi f(k: K) { }\nfungsi utama() { }",
            "E0128",
            1,
            &["`jenis K` tidak dapat menerima parameter tipe", "`jenis K = Kotak<bil>`"],
        ),
        (
            "luar",
            "luar fungsi abs<T>(x: T) -> T;\nfungsi utama() { }",
            "E0128",
            1,
            &["`luar fungsi` tidak dapat menerima parameter tipe"],
        ),
        (
            "utama",
            "fungsi utama<T>(x: T) { }",
            "E0213",
            1,
            &["`utama` tidak boleh punya parameter"],
        ),
        (
            "medan_salah",
            "struk D<T> { d: Daftar<[T]> }\nstruk E<T> { d: D<T> }\nfungsi f<T>(x: E<T>, y: D<bil>) { }\nfungsi g(x: E<bil>, y: D<bil>) { f(x, y) }\nfungsi utama() { }",
            "E0372",
            1,
            &["medan `d` tidak boleh menyimpan pinjaman atau irisan"],
        ),
        (
            "medan_untuk_isi",
            "struk D<T> { d: [T; 900000] }\nfungsi f(x: Kotak<D<Kotak<teks>>>) { }\nfungsi utama() { }",
            "E0203",
            2,
            &["medan `d` di `D`: ukurannya 21 MiB"],
        ),
        // Isi yang tidak dapat disalin: hanya badan yang menyalinnya ditolak.
        (
            "isi_elemen",
            "fungsi awal<T>(d: &Daftar<T>) -> T { kembali d[0] }\nfungsi utama() {\n    ubah a: Daftar<bil> = daftar(); a.tambah(1); cetak(awal(&a));\n    ubah b: Daftar<Daftar<bil>> = daftar(); tetap c = awal(&b);\n}",
            "E0412",
            4,
            &["`awal` tidak dapat dipakai untuk `T` = `Daftar<bil>`: elemen `d`"],
        ),
        (
            "besar",
            "struk B<T> { a: [T; 600000], b: [T; 600000] }\nstruk C<T> { b: B<T> }\nfungsi f(x: C<bil>) { }\nfungsi utama() { }",
            "E0203",
            1,
            &["`B` tidak dapat dipakai: ukurannya 10 MiB"],
        ),
        (
            "siklus",
            "struk P<T> { a: T, b: Kotak<P<T>> }\nfungsi f(p: P<bil>) { }\nfungsi utama() { }",
            "E0204",
            1,
            &["struk `P` ikut dalam siklus tipe"],
        ),
        (
            "membesar",
            "fungsi f<T>(x: T, n: bil) {\n    jika n > 0 { f(Kotak { isi: x }, n - 1) }\n}\nfungsi utama() { f(1, 3) }",
            "E0412",
            4,
            &["melebihi batas panjang 512 huruf", "fungsi yang memanggil dirinya dengan tipe baru"],
        ),
        (
            "struk_membesar",
            "struk N<T> { a: Daftar<T>, b: M<Kotak<T>> }\nstruk M<T> { a: T, b: Daftar<bil> }\nfungsi g(a: N<bil>) -> bil { kembali a.b.a.isi }\nfungsi h(a: N<Zz>) { }\nfungsi utama() { }",
            "E0203",
            4,
            &["tipe `Zz` belum dideklarasikan"],
        ),
    ];
    for (nama, isi, kode, baris, memuat) in kasus {
        ditolak(nama, &format!("{MAKS}{isi}\n"), kode, baris + 7, memuat);
    }
    let banyak: Vec<String> = (0..9).map(|i| format!("T{i}")).collect();
    let banyak = banyak.join(", ");
    ditolak(
        "banyak",
        &format!("fungsi f<{banyak}>(x: T0) {{ }}\nfungsi utama() {{ }}\n"),
        "E0128",
        1,
        &["paling banyak 8"],
    );
}

/// Badan fungsi generik diperiksa walaupun belum pernah dipanggil.
#[test]
fn galat_di_modul_menyebut_berkasnya() {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("generik/galat");
    std::fs::create_dir_all(&d).unwrap();
    let alat = "fungsi catat<T>(x: T) {\n    cetak(\"{x}\")\n}\n";
    std::fs::write(d.join("alat.ns"), alat).unwrap();
    let f = d.join("utama.ns");
    let isi = "impor \"alat\"\nstruk S { n: bil }\nfungsi utama() {\n    alat::catat(1)\n    alat::catat(S { n: 1 })\n}\n";
    std::fs::write(&f, isi).unwrap();
    let o = nusa(&["periksa", f.to_str().unwrap()]);
    let galat = teks(&o.stderr);
    for m in [
        "galat[E0412]",
        "utama.ns:5:",
        "`T` = `S`",
        "baris 2 (alat.ns)",
    ] {
        assert!(galat.contains(m), "`{m}` tidak ada di:\n{galat}");
    }
}

/// Tanpa ruang di antara nama dan `<`, perbandingan tetap perbandingan.
#[test]
fn kurung_siku_tidak_mengubah_perbandingan() {
    mesin::berjalan(
        "generik",
        "banding",
        "jenis Umur = nat8\nstruk S { a: bil }\nfungsi f(a: log, b: log) -> bil { kembali jika a dan b { 1 } lain { 0 } }\n\
         fungsi utama() {\n    tetap a = 1; tetap b = 2; tetap c = 3; tetap s = S { a: 4 };\n\
         \x20   cetak(f(a<b, c>(b)), f(a<b, c>b), 5 sebagai Umur<7, s.a<b, 1<<2>>1, (a<b) == (c>b))\n\
         \x20   jika a<b { cetak(\"ya\") }\n    selama a<b dan b>c { henti }\n    cetak(a<c dan c>a)\n}\n",
        b"",
        "11benarsalah2benar\nya\nbenar\n",
    );
}

#[test]
fn repl_mengenal_generik() {
    let sesi = "struk Kotak<T> { isi: T }\n\
                fungsi bungkus<T>(x: T) -> Kotak<T> { kembali Kotak { isi: x } }\n\
                tetap a = bungkus(3)\n\
                a.isi + 1\n\
                bungkus(\"x\").isi\n\
                bungkus(&a)\n\
                bungkus(2.5).isi\n";
    let program = PathBuf::from(env!("CARGO_BIN_EXE_nusa"));
    let o = jalankan(&program, &["repl"], sesi.as_bytes());
    let (keluar, galat) = (teks(&o.stdout), teks(&o.stderr));
    let nilai: Vec<&str> = keluar.lines().filter(|l| !l.starts_with("ok")).collect();
    assert_eq!(nilai, ["4", "\"x\"", "2.5"], "{keluar}{galat}");
    assert_eq!(galat.matches("galat[E0412]").count(), 1, "{galat}");
}

/// Setiap salinan dibuktikan sendiri, dan yang tidak dipakai disebut.
#[test]
fn verifikasi_per_salinan() {
    let isi = "fungsi maks<T>(a: T, b: T) -> T\n    jamin hasil >= a dan hasil >= b\n{\n    jika a > b { kembali a }\n    kembali b\n}\n\
               fungsi selisih<T>(a: T, b: T) -> T\n    perlu a >= b dan b >= 0\n    jamin hasil <= a\n{\n    kembali a - b\n}\n\
               fungsi sepi<T>(x: T) -> T { kembali x }\n\
               fungsi utama() -> bil {\n    tetap k: nat8 = 7;\n    tegas maks(3, 4) >= 4;\n    tetap m = maks(k, 5);\n    kembali selisih(9, 4)\n}\n";
    let f = tulis("generik", "bukti", isi);
    let o = nusa(&["bukti", f.to_str().unwrap()]);
    let keluar = teks(&o.stdout) + &teks(&o.stderr);
    if keluar.contains("z3") && keluar.contains("tidak ditemukan") {
        return;
    }
    for m in [
        "maks<bil>",
        "maks<nat8>",
        "selisih<bil>",
        "sepi: fungsi generik dibuktikan per tipe",
        ", 0 tak terbukti",
    ] {
        assert!(keluar.contains(m), "`{m}` tidak ada di:\n{keluar}");
    }
}
