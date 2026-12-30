//! `jika` dan `cocok` sebagai nilai: `tetap n = jika a { 1 } lain { 2 };`.
//!
//! Setiap program sah dijalankan oleh penafsir, biner biasa, dan (bila clang
//! ada) biner ber-AddressSanitizer + LeakSanitizer; ketiganya harus mencetak
//! hal yang sama. Sisanya memeriksa aturan yang ditolak dan REPL.

#[path = "umum/mesin.rs"]
mod mesin;

use mesin::{jalankan, nusa, semua_mesin, teks, tulis};

const KELOMPOK: &str = "percabangan";

fn berjalan(nama: &str, isi: &str, harap: &str) {
    mesin::berjalan(KELOMPOK, nama, isi, b"", harap);
}

const DASAR: &str = r#"enumerasi Warna { Merah, Hijau, Biru(bil), Nama(teks) }
struk Titik { x: bil, y: bil }

fungsi besar(a: bil, b: bil) -> bil { kembali jika a > b { a } lain { b } }
fungsi sebut(w: Warna) -> teks {
    kembali cocok w {
        kasus Merah -> "merah",
        kasus Hijau -> "hijau",
        kasus Biru(n) -> { tetap d = n * 2; "biru {d}" }
        kasus Nama(t) -> t,
    }
}
fungsi kelas(n: bil) -> teks {
    kembali jika n >= 90 { "A" } selain jika n >= 80 { "B" } selain jika n >= 70 { "C" } lain { "D" }
}
fungsi cari(a: [bil], x: bil) -> bil {
    untuk i dalam 0..a.panjang() {
        tetap v = jika a[i] == x { kembali i } lain { a[i] };
        cetak("lewat {v}");
    }
    kembali -1
}
fungsi utama() {
    cetak(besar(3, 9), " ", besar(9, 3));
    cetak(sebut(Warna::Merah), " ", sebut(Warna::Biru(21)), " ", sebut(Warna::Nama("ungu")));
    untuk n dalam [95, 85, 75, 5] { cetak(kelas(n), " ") }
    tetap tiga = [5, 6, 7];
    cetak(cari(&tiga, 7));
    tetap p = jika besar(1,2) == 2 { Titik { x: 1, y: 2 } } lain { Titik { x: 0, y: 0 } };
    cetak(p.x + p.y);
    ubah d = jika p.x == 1 { [1, 2, 3] } lain { [0; 3] };
    d[1] = jika d[0] == 1 { ubah s = 0; untuk i dalam 0..10 { s += i } s } lain { 7 };
    cetak(d[0], d[1], d[2]);
    ubah l: Daftar<teks> = daftar();
    l.tambah(jika p.y == 2 { "ha" + "lo" } lain { "x" });
    l.tambah("{jika p.x == 1 {"satu"} lain {"dua"}}");
    cetak(l[0], l[1]);
    tetap m = jika p.x == 2 { daftar() } lain { l };
    cetak(m.panjang());
    tetap z = 1 + (jika p.x == 1 { 10 } lain { 20 }) * 2;
    cetak(z);
    ubah k = 0;
    selama benar {
        k += 1;
        tetap w = jika k % 2 == 0 { lanjut } selain jika k > 7 { henti } lain { k * k };
        cetak(w, " ");
    }
}"#;

#[test]
fn nilai_dari_cabang_disimpan_dikembalikan_dan_dirangkai() {
    berjalan(
        "dasar",
        DASAR,
        r#"9 9
merah biru 42 ungu
A 
B 
C 
D 
lewat 5
lewat 6
2
3
1453
halosatu
2
21
1 
9 
25 
49 
"#,
    );
}

/// Operand yang dibaca sebelum cabang memakai nilai lamanya, dan pemilik
/// (`teks`, `Daftar`, struk besar) berpindah keluar cabang tanpa bocor.
const URUTAN: &str = r#"struk Besar { a: [bil; 20], n: teks }
struk Pindah { d: Daftar<teks>, k: bil }
enumerasi Hasil { Ada(teks), Tiada, Angka(bil) }
fungsi dua(a: bil, b: bil) -> bil { kembali a * 100 + b }
fungsi tiga(a: teks, b: teks, c: teks) -> teks { kembali a + "|" + b + "|" + c }
fungsi buat(n: bil) -> Daftar<teks> { ubah d: Daftar<teks> = daftar(); untuk i dalam 0..n { d.tambah("e{i}" + "x") } kembali d }
fungsi pilih(n: bil) -> Hasil { kembali jika n == 0 { Hasil::Tiada } selain jika n > 5 { Hasil::Angka(n) } lain { Hasil::Ada("n=" + "{n}") } }
fungsi isi(d: Daftar<teks>) -> bil { kembali d.panjang() }
fungsi b(n: bil) -> Besar {
    kembali jika n > 2 { Besar { a: [n; 20], n: "besar{n}" } } lain { tetap s = Besar { a: [1; 20], n: "kecil" }; s }
}
fungsi utama() {
    ubah x = 1;
    cetak(dua(x, jika x == 1 { x = 5; x + 1 } lain { 2 }));
    cetak(x + (jika x == 5 { x = 7; x } lain { 0 }) + x);
    ubah s = "aw" + "al";
    cetak(tiga(s, jika x == 7 { s = s + "!"; s } lain { "z" }, s));
    cetak(s + (jika benar { s = "baru" + s; "-" } lain { "+" }) + s);
    ubah kata = buat(3);
    cetak(tiga(kata[0], jika kata.panjang() == 3 { kata[0] = "ganti" + "an"; kata[1] } lain { "" }, kata[0]));
    cetak(tiga(kata[0], jika benar { kata = buat(1); "k" } lain { "" }, kata[0]));
    untuk n dalam [0, 3, 9] {
        tetap t = cocok pilih(n) {
            kasus Ada(t) -> t + "?",
            kasus Tiada -> "tiada",
            kasus Angka(z) -> jika z % 2 == 0 { "genap" } lain { "ganjil {z}" },
        };
        cetak(t);
        cetak("[{cocok pilih(n) { kasus Ada(t) -> t, lainnya -> "lain" }}]");
    }
    cetak(isi(jika x > 0 { tetap tmp = buat(4); tmp } lain { kata }));
    tetap p = jika x > 0 { Pindah { d: buat(2), k: 4 } } lain { Pindah { d: daftar(), k: 0 } };
    cetak(p.d[1], p.k);
    cetak((jika x > 0 { buat(5) } lain { buat(1) }).panjang());
    cetak((jika x > 0 { buat(5) } lain { buat(1) })[4]);
    ubah besar = b(1);
    cetak(besar.n, besar.a[19]);
    besar = jika x > 0 { b(8) } lain { besar };
    cetak(besar.n, besar.a[19]);
    besar.a = jika x > 0 { [3; 20] } lain { besar.a };
    cetak(besar.a[7]);
    besar.a[jika x > 0 { besar.a[0] = 6; besar.a[0] } lain { 0 }] = jika x > 0 { 77 } lain { 0 };
    cetak(besar.a[6], besar.a[0]);
    x = 1;
    ubah v = [1, 2, 3, 4];
    v[jika x == 1 { x = 2; 1 } lain { 0 }] += jika x == 2 { 40 } lain { 50 };
    cetak(v[0], v[1], v[2]);
    x += jika x > 1 { x = 100; 1 } lain { 2 };
    cetak(x);
    cetak(jika x > 1 dan (jika x > 2 { benar } lain { salah }) { "ya" } lain { "tidak" });
    ubah i = 0;
    ubah total = 0;
    selama (jika i < 10 { i += 1; benar } lain { salah }) {
        total += jika i == 3 { 1000 } lain { i };
        jika i == 8 { henti }
    }
    cetak(total, i);
    tetap c: bil8 = jika x > 1 { 7 } lain { 100 };
    cetak(c);
    tetap q = jika x > 1 { 0 } lain { c };
    cetak(q + c);
    untuk k dalam (jika x > 1 { buat(2) } lain { buat(3) }) { cetak(k) }
    tegas (jika x > 1 { benar } lain { salah }), jika x > 1 { "a" + "b" } lain { "c" };
    tetap neg = -(jika x > 1 { 3 } lain { 4 }) * 2;
    cetak(neg);
}"#;

#[test]
fn cabang_mengubah_nilai_yang_sedang_dipakai() {
    berjalan(
        "urutan",
        URUTAN,
        r#"106
19
awal|awal!|awal!
awal!-baruawal!
e0x|e1x|gantian
gantian|k|e0x
tiada
[lain]
n=3?
[n=3]
ganjil 9
[lain]
4
e1x4
5
e4x
kecil1
besar88
3
776
1423
3
ya
10338
7
7
e0x
e1x
-6
"#,
    );
}

/// `kembali`, `henti`, `lanjut`, dan `gagal` keluar dari tengah cabang selagi
/// variabel di luarnya memegang memori.
const LOMPAT: &str = r#"struk P { d: Daftar<teks>, t: teks }
fungsi buat(n: bil) -> Daftar<teks> { ubah d: Daftar<teks> = daftar(); untuk i dalam 0..n { d.tambah("e{i}" + "x") } kembali d }
fungsi cari(kata: [teks], n: bil) -> teks {
    untuk k dalam kata {
        tetap sisa = "[" + k + "]";
        tetap r = jika k == "e{n}x" { tetap jauh = sisa + "!"; kembali jauh } lain { sisa };
        ubah z = buat(2);
        z[0] = jika r.panjang() > 100 { henti } selain jika r == "[e0x]" { lanjut } lain { r + "z" };
        cetak(z[0]);
    }
    kembali jika n > 10 { kembali "jauh" + "{n}" } lain { "tidak" };
}
fungsi rekur(n: bil) -> teks { kembali jika n == 0 { "" } lain { rekur(n - 1) + "{n % 10}" } }
fungsi rakit(n: bil) -> P {
    ubah p = P { d: buat(n), t: "p" + "q" };
    kembali jika n > 2 { p.t = p.t + "3"; p } selain jika n == 0 { gagal("nol") } lain { P { d: p.d, t: "x{n}" } }
}
fungsi utama() {
    tetap k = buat(4);
    cetak(cari(&k, 2));
    cetak(cari(&k, 11));
    cetak(cari(&k, 9));
    cetak(rekur(15));
    untuk n dalam [5, 1] { tetap p = rakit(n); cetak(p.t, " ", p.d.panjang()) }
    tetap hasil = 1 + (jika k.panjang() == 4 { gagal("ber" + "henti {k[1]}") } lain { 1 });
    cetak(hasil);
}"#;

#[test]
fn cabang_yang_melompat_membersihkan_miliknya() {
    let f = tulis(KELOMPOK, "lompat", LOMPAT);
    let harap = r#"[e1x]z
[e2x]!
[e1x]z
[e2x]z
[e3x]z
jauh11
[e1x]z
[e2x]z
[e3x]z
tidak
123456789012345
pq3 5
x1 1
"#;
    for m in semua_mesin(&f) {
        let o = m.jalan(b"");
        assert_eq!(teks(&o.stdout), harap, "{}", m.nama);
        assert!(!o.status.success(), "{}", m.nama);
        assert!(
            teks(&o.stderr).contains("Nusa: berhenti e1x"),
            "{}: {}",
            m.nama,
            teks(&o.stderr)
        );
    }
}

const ALAT: &str = r#"
enumerasi E { A, B(bil), C(teks) }
struk S { n: bil, d: Daftar<bil> }
fungsi e(n: bil) -> E { kembali jika n == 0 { E::A } lain { E::B(n) } }
fungsi habis(d: Daftar<bil>) -> bil { kembali d.panjang() }
fungsi pakai(a: &ubah bil, b: bil) -> bil { kembali b }
"#;

/// Awalan setiap badan di bawah.
const AWAL: &str = "ubah a = 3; ubah d: Daftar<bil> = daftar(); d.tambah(1); ";

fn periksa(nama: &str, badan: &str) -> (bool, String) {
    let isi = format!("{ALAT}fungsi utama() {{ {AWAL}{badan} }}\n");
    let f = tulis(KELOMPOK, nama, &isi);
    let o = nusa(&["periksa", f.to_str().unwrap()]);
    (o.status.success(), teks(&o.stderr))
}

#[test]
fn kesalahan_ditunjuk_dengan_satu_galat_yang_jelas() {
    const DITOLAK: &[(&str, &str)] = &[
        // Tanpa `lain` tidak ada nilai bila kondisinya salah.
        ("E0124", "tetap x = jika a > 1 { 1 };"),
        (
            "E0124",
            "tetap x = jika a > 1 { 1 } selain jika a > 0 { 2 };",
        ),
        // Tidak ada satu pun cabang yang bernilai.
        ("E0125", "tetap x = jika a > 1 { a = 1 } lain { a = 2 };"),
        (
            "E0125",
            "tetap x = jika a > 1 { gagal(\"p\") } lain { gagal(\"q\") };",
        ),
        // Salah satu cabang tidak bernilai.
        ("E0400", "tetap x = jika a > 1 { 1 } lain { a = 2 };"),
        ("E0400", "tetap x = jika a > 1 { 1 } lain { };"),
        ("E0400", "tetap x = jika a > 1 { cetak(1) } lain { 2 };"),
        (
            "E0400",
            "tetap x = cocok e(a) { kasus A -> 1, lainnya -> cetak(1) };",
        ),
        // Tipe cabang berbeda.
        ("E0401", "tetap x = jika a > 1 { 1 } lain { \"dua\" };"),
        ("E0401", "tetap x = jika a > 1 { 1 } lain { 2.5 };"),
        (
            "E0401",
            "tetap x = cocok e(a) { kasus A -> \"nol\", kasus B(n) -> n, lainnya -> \"c\" };",
        ),
        // Pinjaman tidak boleh keluar dari cabang.
        (
            "E0402",
            "tetap x = jika a > 1 { &d } lain { gagal(\"x\") };",
        ),
        // Melompat dari ekspresi yang belum selesai.
        (
            "E0403",
            "tetap x = 1 + (jika a > 1 { kembali } lain { 2 });",
        ),
        (
            "E0403",
            "untuk i dalam 0..3 { cetak(jika i > 1 { henti } lain { i }) }",
        ),
        (
            "E0403",
            "untuk i dalam 0..3 { d.tambah(jika i > 1 { lanjut } lain { i }) }",
        ),
        // Kelengkapan `cocok` dan kebiasaan `=>` dari bahasa lain.
        (
            "E0382",
            "tetap x = cocok e(a) { kasus A -> 1, kasus B(n) -> n };",
        ),
        (
            "E0101",
            "tetap x = cocok e(a) { kasus A => 1, lainnya -> 2 };",
        ),
        // Nama di dalam cabang tidak terlihat di luarnya.
        (
            "E0323",
            "tetap x = jika a > 1 { tetap y = 1; y } lain { 2 }; cetak(y);",
        ),
        ("E0323", "tetap x = jika a > 1 { zz } lain { 2 }; cetak(x);"),
        // Kepemilikan: dipindahkan di salah satu cabang berarti hilang.
        (
            "E0320",
            "tetap x = jika a > 1 { d } lain { daftar() }; cetak(d.panjang());",
        ),
        (
            "E0320",
            "tetap x = jika a > 1 { habis(d) } lain { 0 }; cetak(d.panjang());",
        ),
        (
            "E0320",
            "tetap x = (jika a > 1 { habis(d) } lain { 0 }) + d.panjang();",
        ),
        // Pinjaman yang masih hidup di sekitar cabang.
        (
            "E0307",
            "tetap x = pakai(&ubah a, jika a > 1 { a = 2; 1 } lain { 2 });",
        ),
        ("E0319", "tetap x: bil8 = jika a > 1 { 1 } lain { 300 };"),
    ];
    let mut salah = Vec::new();
    for (i, (kode, badan)) in DITOLAK.iter().enumerate() {
        let (lolos, g) = periksa(&format!("tolak{i}"), badan);
        let n = g.matches("galat[").count();
        if lolos || n != 1 || !g.contains(&format!("galat[{kode}]")) {
            salah.push(format!("{kode} {badan}\n{g}"));
        }
    }
    assert!(salah.is_empty(), "{}", salah.join("\n"));
}

#[test]
fn bentuk_yang_sah_diterima_dan_bernilai_benar() {
    const SAH: &[(&str, &str)] = &[
        // Literal dan `daftar()` mengikuti tipe cabang lain atau konteksnya.
        ("tetap k: bil8 = 5; tetap x = jika a > 9 { k } lain { 7 }; cetak(x + k);", "12"),
        ("tetap k: bil8 = 5; tetap x = jika a > 1 { 7 } lain { k }; cetak(x + k);", "12"),
        ("tetap k: nat = 5; cetak((jika a > 1 { 7 } lain { 8 }) * k);", "35"),
        ("tetap k: nat = 5; cetak(k * (jika a > 1 { 7 } lain { 8 }));", "35"),
        ("tetap x = jika a > 9 { d } lain { daftar() }; cetak(x.panjang());", "0"),
        ("tetap x = jika a > 9 { daftar() } lain { d }; cetak(x.panjang());", "1"),
        // Titik koma sesudah nilai boleh ada, boleh tidak.
        ("tetap x = jika a > 1 { 1; } lain { 2; }; cetak(x);", "1"),
        // Cabang boleh berakhir dengan `gagal` di mana saja.
        ("cetak(1 + (jika a > 1 { 4 } lain { gagal(\"tidak\") }));", "5"),
        // Loop di dalam cabang punya `henti` sendiri.
        ("cetak(1 + (jika a > 1 { untuk i dalam 0..9 { henti } 4 } lain { 0 }));", "5"),
        // Rantai `selain jika` dengan `cocok` di dalamnya.
        ("cetak(jika a > 5 { 1 } selain jika a > 2 { cocok e(a) { kasus B(n) -> n * 2, lainnya -> 0 } } lain { 3 });", "6"),
        ("cetak(cocok e(0) { kasus A -> { a += 1; a } kasus B(n) { n } lainnya { 0 } });", "4"),
        // Pemindahan: tiap cabang memindahkan sendiri-sendiri.
        ("tetap x = jika a > 1 { habis(d) } lain { habis(d) + 1 }; cetak(x);", "1"),
        ("d = jika a > 1 { d.tambah(2); d } lain { d }; cetak(d.panjang());", "2"),
        // Nilai lama dibaca sebelum cabang menulisnya.
        ("cetak(a * 100 + (jika a == 3 { a = 9; a } lain { 0 }) * 10 + a);", "399"),
        ("a += jika a > 1 { a = 100; 1 } lain { 2 }; cetak(a);", "4"),
        // Di dalam lubang interpolasi, dengan tanda kutip sendiri.
        ("cetak(\"<{jika a > 1 { \"ya\" } lain { \"tidak\" }}>\");", "<ya>"),
        // Bentuk pernyataan tidak berubah.
        ("jika a > 1 { cetak(1) } lain { cetak(2) }", "1"),
        ("cocok e(a) { kasus A { } kasus B(n) -> cetak(n), lainnya { } }", "3"),
    ];
    let mut isi = String::from(ALAT);
    let (mut utama, mut harap) = (String::new(), String::new());
    for (i, (badan, keluar)) in SAH.iter().enumerate() {
        isi += &format!("fungsi kasus{i}() {{ {AWAL}{badan} }}\n");
        utama += &format!("    tulis(\"{i}: \"); kasus{i}();\n");
        harap += &format!("{i}: {keluar}\n");
    }
    isi += &format!("fungsi utama() {{\n{utama}}}\n");
    berjalan("sah", &isi, &harap);
}

#[test]
fn repl_menampilkan_nilai_percabangan() {
    let masukan = "\
tetap a = 5
jika a > 1 { \"besar\" } lain { \"kecil\" }
1 + jika a > 1 { 7 } lain { 2 }
enumerasi E { A, B(bil) }
cocok E::B(4) { kasus A -> 0, kasus B(n) -> n * 3 }
jika a > 1 { cetak(\"pernyataan\") } lain { cetak(2) }
jika a > 1 { 1 } lain { \"dua\" }
ubah d: Daftar<bil> = daftar()
jika a > 1 { d.tambah(4) }
jika a > 1 { d } lain { d }
d.panjang() + 10
";
    let o = jalankan(
        env!("CARGO_BIN_EXE_nusa").as_ref(),
        &["repl"],
        masukan.as_bytes(),
    );
    let keluar = teks(&o.stdout);
    assert_eq!(
        keluar.lines().collect::<Vec<_>>(),
        [
            "\"besar\"",
            "8",
            "ok: enumerasi `E`",
            "12",
            "pernyataan",
            "[4]",
            "11"
        ],
        "{}",
        teks(&o.stderr)
    );
    let galat = teks(&o.stderr);
    assert!(galat.contains("<repl>:1:14"), "{galat}");
    assert_eq!(galat.matches("galat[").count(), 1, "{galat}");
}
