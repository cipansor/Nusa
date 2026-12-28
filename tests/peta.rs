//! `Peta<K, V>` dan `Himpunan<T>`: kunci dan nilai segala tipe, kepemilikan
//! isinya, urutan, kesetaraan, dan kunci yang tidak ada.
//!
//! Setiap program sah dijalankan oleh penafsir, biner biasa, dan (bila clang
//! ada) biner ber-AddressSanitizer + LeakSanitizer; ketiganya harus mencetak
//! hal yang sama. Uji acaknya membandingkan ketiganya dengan rujukan polos
//! yang ditulis di sini.

#[path = "umum/mesin.rs"]
mod mesin;
mod umum;

use mesin::{jalankan, nusa, semua_mesin, teks, tulis};

const KELOMPOK: &str = "peta";

fn berjalan(nama: &str, isi: &str, harap: &str) {
    mesin::berjalan(KELOMPOK, nama, isi, b"", harap);
}

/// Bilangan segala lebar, `huruf`, `log`, teks yang dibuat saat jalan, struk
/// (juga yang kosong dan yang besar), larik, dan enumerasi sebagai kunci.
#[test]
fn kunci_segala_tipe() {
    berjalan(
        "kunci",
        r#"struk Titik { x: bil, y: bil8 }
struk Nama { depan: teks, belakang: teks }
struk Hampa {}
struk Besar { a: [bil; 12], n: Nama }
enumerasi Arah { Utara, Selatan }
enumerasi Bentuk { Kosong, Lingkar(bil), Kotak(Titik, teks), Banyak([bil32; 9]) }

fungsi uji_bulat() {
    ubah a: Peta<bil8, bil> = peta()
    ubah b: Peta<bil32, bil> = peta()
    ubah c: Peta<bil, bil> = peta()
    ubah d: Peta<nat8, bil> = peta()
    ubah e: Peta<nat, bil> = peta()
    ubah maks: nat = 9223372036854775807 sebagai nat
    maks = maks * 2 + 1
    untuk i dalam -128..=127 { a[i sebagai bil8] = i }
    untuk i dalam -500..500 { b[(i * 1000003) sebagai bil32] = i }
    untuk i dalam 0..1000 { c[i << 40] = i; c[-i] = i * 2 }
    untuk i dalam 0..256 { d[i sebagai nat8] = i }
    e[maks] = 1
    e[0] = 2
    ubah n = 0
    untuk i dalam -128..=127 { n += a[i sebagai bil8] }
    untuk i dalam -500..500 { n += b[(i * 1000003) sebagai bil32] * i }
    untuk i dalam 1..1000 { n += c[i << 40] - c[-i] }
    cetak(n, " ", c[0], " ", panjang(a), " ", panjang(b), " ", panjang(c), " ", panjang(d))
    cetak(e[maks], e[0], e.punya(1))
}
fungsi uji_kecil() {
    ubah h: Peta<huruf, bil> = peta()
    untuk c dalam "halo dunia yang indah" { h[c] = h.ambil(c, 0) + 1 }
    untuk k, v dalam h { tulis(k, v) }
    cetak("")
    ubah l: Peta<log, teks> = peta()
    l[1 < 2] = "ya"; l[salah] = "tidak"
    cetak(l[benar], l[3 < 2])
    ubah z: Himpunan<Hampa> = himpunan()
    cetak(z.punya(Hampa {}))
    z.tambah(Hampa {}); z.tambah(Hampa {})
    cetak(panjang(z), z.punya(Hampa {}))
    z.hapus(Hampa {})
    cetak(panjang(z), z.punya(Hampa {}))
}
fungsi uji_teks() {
    ubah p: Peta<teks, bil> = peta()
    ubah s = ""
    untuk i dalam 0..40 {
        p[s] = i
        p["{i}" + s] = 1000 + i
        s += "a"
    }
    s = ""
    ubah n = 0
    untuk i dalam 0..40 { n += p[s] * (i + 1); n += p["{i}{s}"]; s = s + "a" }
    cetak(panjang(p), " ", n, " ", p.punya("b"), " ", p.punya("aaab"))
}
fungsi uji_struk() {
    ubah t: Peta<Titik, teks> = peta()
    untuk i dalam 0..50 { t[Titik { x: i / 2, y: (i % 2) sebagai bil8 }] = "t{i}" }
    cetak(t[Titik { x: 3, y: 1 }], t[Titik { x: 24, y: 0 }], t.punya(Titik { x: 3, y: 2 }))
    ubah n: Himpunan<Nama> = himpunan()
    n.tambah(Nama { depan: "ab", belakang: "c" })
    n.tambah(Nama { depan: "a", belakang: "bc" })
    n.tambah(Nama { depan: "a" + "b", belakang: "" + "c" })
    cetak(panjang(n))
    untuk x dalam n { tulis(x.depan, "|", x.belakang, ";") }
    cetak("")
    ubah b: Peta<Besar, bil> = peta()
    untuk i dalam 0..20 {
        ubah k = Besar { a: [i; 12], n: Nama { depan: "d{i}", belakang: "" } }
        k.a[11] = 7
        b[k] = i
        k.a[0] = 99
        jika i == 3 { cetak(b.punya(k)) }
    }
    ubah m = 0
    untuk k, v dalam &b { m += k.a[3] * v + panjang(k.n.depan) }
    cetak(m)
}
fungsi uji_larik() {
    ubah p: Peta<[bil; 3], bil> = peta()
    p[[1, 2, 3]] = 6
    p[[3, 2, 1]] = 7
    p[[1, 2, 3]] += 1
    cetak(p[[1, 2, 3]], p[[3, 2, 1]], p.punya([1, 2, 2]))
    ubah q: Peta<[teks; 40], bil> = peta()
    ubah k = ["x"; 40]
    q[k] = 1
    k[39] = "y" + ""
    q[k] = 2
    cetak(q[["x"; 40]], q[k], panjang(q))
}
fungsi uji_enum() {
    ubah a: Peta<Arah, bil> = peta()
    a[Arah::Utara] = 1; a[Arah::Selatan] = 2; a[Arah::Utara] += 5
    cetak(a[Arah::Utara], a[Arah::Selatan])
    ubah b: Peta<Bentuk, teks> = peta()
    b[Bentuk::Kosong] = "k"
    b[Bentuk::Lingkar(0)] = "l0"
    b[Bentuk::Lingkar(1)] = "l1"
    b[Bentuk::Kotak(Titik { x: 0, y: 0 }, "")] = "ko"
    b[Bentuk::Kotak(Titik { x: 0, y: 0 }, "a")] = "ka"
    b[Bentuk::Banyak([4; 9])] = "b"
    cetak(b[Bentuk::Kosong], b[Bentuk::Lingkar(1)], b[Bentuk::Kotak(Titik { x: 0, y: 0 }, "" + "a")], b[Bentuk::Banyak([4; 9])], panjang(b))
    b.hapus(Bentuk::Lingkar(0))
    untuk k, v dalam b {
        cocok k {
            kasus Kosong -> tulis("kosong ")
            kasus Lingkar(r) -> tulis("lingkar ", r, " ")
            kasus Kotak(t, n) -> tulis("kotak ", t.x, n, " ")
            kasus Banyak(x) -> tulis("banyak ", x[8], " ")
        }
        tulis(v, ",")
    }
    cetak("")
}
fungsi utama() { uji_bulat(); uji_kecil(); uji_teks(); uji_struk(); uji_larik(); uji_enum() }
"#,
        "\
82833872 0 256 1000 1999 256\n\
12salah\n\
h2a4l1o1 3d2u1n3i2y1g1\n\
yatidak\n\
salah\n\
1benar\n\
0salah\n\
80 62100 salah salah\n\
t7t48salah\n\
2\n\
ab|c;a|bc;\n\
salah\n\
2520\n\
77salah\n\
122\n\
62\n\
kl1kab6\n\
kosong k,lingkar 1 l1,kotak 0 ko,kotak 0a ka,banyak 4 b,\n",
    );
}

/// Nilai yang memiliki heap: diganti, dipinjam, dikeluarkan, dan dibuang
/// bersama petanya, juga di dalam struk, larik, `Daftar`, varian, dan closure.
#[test]
fn nilai_yang_dimiliki() {
    berjalan(
        "nilai",
        r#"enumerasi Pohon { Daun, Simpul(Pohon, teks, Pohon) }
struk Kelas { nama: teks, nilai: Peta<teks, Daftar<bil>>, hadir: Himpunan<bil> }
enumerasi Hasil { Ada(Peta<bil, teks>), Nihil }

fungsi kelompok(d: &Daftar<teks>) -> Peta<bil, Daftar<teks>> {
    ubah p: Peta<bil, Daftar<teks>> = peta()
    untuk s dalam d {
        jika !p.punya(panjang(s)) { p[panjang(s)] = daftar() }
        p[panjang(s)].tambah(s)
    }
    kembali p
}
fungsi buat(n: bil) -> Peta<bil, teks> {
    ubah p: Peta<bil, teks> = peta()
    untuk i dalam 0..n { p[i * i] = "k{i}" }
    kembali p
}
fungsi total(p: Peta<bil, teks>) -> bil { ubah n = 0; untuk k, v dalam p { n += k * panjang(v) } kembali n }
fungsi isi(k: &ubah Kelas, siapa: teks, n: bil) {
    jika !k.nilai.punya(siapa) { k.nilai[siapa] = daftar() }
    k.nilai[siapa].tambah(n)
    k.hadir.tambah(n)
}
fungsi ganti(p: &ubah Peta<bil, teks>) { p = buat(3) }
fungsi hasil(n: bil) -> Hasil { jika n == 0 { kembali Hasil::Nihil } kembali Hasil::Ada(buat(n)) }

fungsi utama() {
    ubah d: Daftar<teks> = daftar()
    untuk w dalam "aku kamu dia mereka kita saya".pisah(" ") { d.tambah(w) }
    tetap g = kelompok(&d)
    untuk k, v dalam g {
        tulis(k, ":")
        untuk i, s dalam v { tulis(i, s, " ") }
    }
    cetak("")
    cetak(total(buat(5)), " ", panjang(buat(7)))
    untuk k, v dalam buat(4) { tulis(k, v, " ") }
    cetak("")
    ubah kelas = Kelas { nama: "x", nilai: peta(), hadir: himpunan() }
    isi(&ubah kelas, "budi", 7); isi(&ubah kelas, "budi", 8); isi(&ubah kelas, "ani", 7)
    cetak(kelas.nilai["budi"][1], panjang(kelas.nilai["ani"]), panjang(kelas.hadir))
    kelas.nilai["budi"] = daftar()
    kelas.nilai["budi"].tambah(3)
    cetak(kelas.nilai["budi"][0], panjang(kelas.nilai))
    ubah pindah = kelas.nilai.keluarkan("budi")
    pindah.tambah(4)
    cetak(panjang(pindah), panjang(kelas.nilai))
    ubah p = buat(2)
    ganti(&ubah p)
    cetak(panjang(p), p[4])
    p = buat(6)
    cetak(panjang(p), p[25])
    p = peta()
    cetak(panjang(p), p.punya(0))
    ubah sarang: Peta<teks, Peta<teks, bil>> = peta()
    untuk a dalam "xyz" { untuk b dalam "pq" {
        tetap ka = "{a}"
        jika !sarang.punya(ka) { sarang[ka] = peta() }
        sarang[ka]["{b}{a}"] = panjang(sarang[ka]) + 10
    } }
    untuk k, v dalam sarang { untuk m, n dalam v { tulis(k, m, n, " ") } }
    cetak("")
    sarang.hapus("y")
    sarang["x"].hapus("px")
    cetak(panjang(sarang), panjang(sarang["x"]), sarang["z"]["qz"])
    ubah t: Peta<bil, Pohon> = peta()
    t[1] = Pohon::Simpul(Pohon::Daun, "a" + "b", Pohon::Daun)
    t[1] = Pohon::Simpul(Pohon::Daun, "c" + "d", Pohon::Daun)
    t[2] = Pohon::Daun
    cocok &t[1] { kasus Simpul(_, s, _) -> cetak(s) kasus Daun -> cetak("daun") }
    ubah f: Peta<teks, fungsi(bil) -> bil> = peta()
    tetap tambahan = panjang("abc")
    f["ganda"] = |x| x * 2
    f["tambah"] = |x| x + tambahan
    cetak(f["ganda"](4), f["tambah"](4))
    cocok hasil(3) { kasus Ada(m) -> cetak(panjang(m), m[4]) kasus Nihil -> cetak("nihil") }
    ubah semua: Daftar<Peta<bil, teks>> = daftar()
    semua.tambah(buat(2)); semua.tambah(buat(3))
    semua[0][100] = "baru" + "!"
    cetak(semua[0][100], panjang(semua[0]), semua[0] == semua[1], buat(3) == semua[1])
    tetap milik = buat(3)
    tetap tutup = |k: bil| milik.ambil(k, "?")
    cetak(tutup(4), tutup(5))
    ubah lar = [buat(1), buat(2)]
    lar[1][1] = "z"
    cetak(lar[1][1], lar[0][0])
}
"#,
        "\
3:0aku 1dia 4:0kamu 1kita 2saya 6:0mereka \n\
60 7\n\
0k0 1k1 4k2 9k3 \n\
812\n\
32\n\
21\n\
3k2\n\
6k5\n\
0salah\n\
xpx10 xqx11 ypy10 yqy11 zpz10 zqz11 \n\
2111\n\
cd\n\
87\n\
3k2\n\
baru!3salahbenar\n\
k2?\n\
zk0\n",
    );
}

/// Peta bertipe kunci dan nilai generik, lewat alias, dan lewat rekursi.
#[test]
fn generik_dan_alias() {
    berjalan(
        "generik",
        r#"jenis Kamus = Peta<teks, Daftar<teks>>
struk Kotak<K, V> { isi: Peta<K, V>, bawaan: V }
fungsi hitung<K>(d: &Daftar<K>) -> Peta<K, bil> {
    ubah p: Peta<K, bil> = peta()
    untuk x dalam d { p[x] = p.ambil(x, 0) + 1 }
    kembali p
}
fungsi unik<T>(d: &Daftar<T>) -> Himpunan<T> { ubah h: Himpunan<T> = himpunan(); untuk x dalam d { h.tambah(x) } kembali h }
fungsi irisan<T>(a: &Himpunan<T>, b: &Himpunan<T>) -> Himpunan<T> { ubah h: Himpunan<T> = himpunan(); untuk x dalam a { jika b.punya(x) { h.tambah(x) } } kembali h }
fungsi ambil_atau<K, V>(k: &Kotak<K, V>, x: K) -> V { kembali k.isi.ambil(x, k.bawaan) }
fungsi kunci_terurut<V>(p: &Peta<teks, V>) -> Daftar<teks> { ubah d: Daftar<teks> = daftar(); untuk k dalam p { d.tambah(k) } d.urutkan(); kembali d }
fungsi tiap<K, V>(p: &Peta<K, V>, f: &ubah fungsi(&K, &V)) { untuk k, v dalam p { f(&k, &v) } }
fungsi fib(n: bil, ingat: &ubah Peta<bil, bil>) -> bil {
    jika n < 2 { kembali n }
    jika ingat.punya(n) { kembali ingat[n] }
    tetap h = (fib(n - 1, ingat) + fib(n - 2, ingat)) % 1000007
    ingat[n] = h
    kembali h
}
fungsi utama() {
    ubah d: Daftar<teks> = daftar()
    untuk w dalam "c a b a c a".pisah(" ") { d.tambah(w) }
    tetap p = hitung(&d)
    untuk k dalam kunci_terurut(&p) { tulis(k, p[k], " ") }
    cetak("")
    ubah e: Daftar<bil> = daftar(); e.tambah(3); e.tambah(3); e.tambah(4)
    tetap ua = unik(&d)
    ubah uc = unik(&d); uc.hapus("a")
    cetak(panjang(hitung(&e)), hitung(&e)[3], panjang(unik(&e)), panjang(irisan(&ua, &uc)))
    ubah k = Kotak { isi: p, bawaan: -1 }
    cetak(ambil_atau(&k, "a"), ambil_atau(&k, "z"))
    ubah m = 0
    tiap(&k.isi, |a, b| m += b * panjang(a))
    cetak(m)
    ubah ingat: Peta<bil, bil> = peta()
    cetak(fib(80, &ubah ingat), " ", panjang(ingat))
    ubah kamus: Kamus = peta()
    kamus["x"] = daftar()
    kamus["x"].tambah("y")
    kamus["x"][0] += "z"
    cetak(kamus["x"][0])
}
"#,
        "\
a3 b1 c2 \n\
2222\n\
3-1\n\
6\n\
516661 79\n\
yz\n",
    );
}

/// `==` tidak melihat urutan, dan mengikuti aturan `==` nilainya: `-0.0` sama
/// dengan `0.0`, NaN tidak sama dengan dirinya. Yang dihapus lalu ditambahkan
/// lagi pindah ke akhir urutan.
#[test]
fn kesetaraan_dan_urutan() {
    berjalan(
        "sama",
        r#"struk Pasang { a: Peta<teks, pecah>, b: Himpunan<teks> }
fungsi himp(s: teks) -> Himpunan<teks> { ubah h: Himpunan<teks> = himpunan(); untuk k dalam s.pisah(" ") { h.tambah(k) } kembali h }
fungsi utama() {
    ubah a: Peta<teks, pecah> = peta()
    ubah b: Peta<teks, pecah> = peta()
    cetak(a == b)
    a["x"] = 1.0; a["y"] = 0.0
    b["y"] = -0.0; b["x"] = 1.0
    cetak(a == b, a != b, a == a)
    b["x"] = 2.0
    cetak(a == b)
    b["x"] = 1.0; b["z"] = 1.0; b.hapus("y")
    cetak(a == b)
    a["y"] = 0.0 / 0.0
    cetak(a == a)
    cetak(himp("a b c") == himp("c b a"), himp("a b") == himp("a c"), himp("a b") == himp("a b c"))
    a["y"] = 5.0
    ubah p = Pasang { a: a, b: himp("q r") }
    ubah c: Peta<teks, pecah> = peta(); c["y"] = 5.0; c["x"] = 1.0
    ubah q = Pasang { a: c, b: himp("r q") }
    cetak(p == q)
    q.b.hapus("r")
    cetak(p == q)
    ubah h = himp("a b c d")
    h.hapus("b"); h.hapus("c"); h.tambah("b")
    untuk k dalam h { tulis(k) }
    cetak(" ", panjang(h))
    h.hapus("a"); h.hapus("d"); h.hapus("b")
    untuk k dalam h { tulis(k) }
    cetak(panjang(h))
    h.tambah("z")
    untuk i, k dalam "pq" { tulis(i, k) }
    untuk k dalam h { cetak(k) }
}
"#,
        "\
benar\n\
benarsalahbenar\n\
salah\n\
salah\n\
salah\n\
benarsalahsalah\n\
benar\n\
salah\n\
adb 3\n\
0\n\
0p1qz\n",
    );
}

/// Nilai dihitung sebelum kunci, dan `s[k] = s[k2]` aman walau penambahannya
/// memindahkan seluruh isi peta.
#[test]
fn urutan_menghitung() {
    berjalan(
        "urutan",
        r#"fungsi kunci(s: teks) -> teks { tulis("[k ", s, "]"); kembali s + "" }
fungsi nilai(n: bil) -> bil { tulis("[n ", n, "]"); kembali n }
fungsi indeks(n: bil) -> bil { tulis("[i ", n, "]"); kembali n }
fungsi utama() {
    ubah p: Peta<teks, bil> = peta()
    p[kunci("a")] = nilai(1)
    p[kunci("a")] += nilai(2)
    cetak(p.ambil(kunci("a"), nilai(9)), p.ambil(kunci("b"), nilai(9)))
    ubah d: Peta<teks, Daftar<bil>> = peta()
    d[kunci("x")] = daftar()
    d[kunci("x")].tambah(nilai(5))
    d[kunci("x")][indeks(0)] = nilai(6)
    d[kunci("x")][indeks(0)] += nilai(1)
    cetak(d["x"][0], panjang(d))
    ubah s: Peta<teks, teks> = peta()
    s["a"] = "a" + "b"
    s[s["a"]] = s["a"]
    s["a"] = s["a"]
    s["c"] = s["ab"] + s["a"]
    s[s["c"]] = s["c"]
    untuk k, v dalam s { tulis(k, "=", v, " ") }
    cetak("")
    ubah b: Peta<bil, [bil; 20]> = peta()
    b[0] = [3; 20]
    untuk i dalam 0..100 { b[i + 1] = b[i]; b[i + 1][i % 20] += 1 }
    ubah n = 0
    untuk k, v dalam b { untuk j, x dalam v { n += j * x + k } }
    cetak(n)
    jika n > 0 { tetap r = &ubah b[7]; r[3] = 1000 }
    cetak(b[7][3], (&b[7])[4])
}
"#,
        "\
[n 1][k a][k a][n 2][k a][n 9]3[k b][n 9]9\n\
[k x][k x][n 5][n 6][k x][i 0][k x][i 0][n 1]71\n\
a=ab ab=ab c=abab abab=abab \n\
203220\n\
10004\n",
    );
}

/// `peta`, `himpunan`, `Peta`, dan `punya` bukan kata kunci: nama buatan
/// sendiri tetap menang.
#[test]
fn nama_sendiri_tetap_menang() {
    berjalan(
        "sendiri",
        r#"struk Peta { x: bil }
fungsi peta(x: bil) -> bil { kembali x + 1 }
fungsi himpunan() -> bil { kembali 3 }
struk K { punya: fungsi(bil) -> log }
fungsi punya(x: bil) -> bil { kembali x }
fungsi utama() { cetak(peta(3), himpunan(), Peta { x: 3 }.x); tetap k = K { punya: |x| x > 1 }; cetak(k.punya(2), punya(3)) }
"#,
        "\
433\n\
benar3\n",
    );
    berjalan(
        "lokal",
        r#"fungsi f(peta: Peta<bil, bil>) -> bil { kembali panjang(peta) + peta[3] }
fungsi utama() { ubah peta: Peta<bil, bil> = peta(); peta[3] = 4; ubah himpunan: Himpunan<bil> = himpunan(); himpunan.tambah(3); cetak(f(peta), panjang(himpunan)) }
"#,
        "\
51\n",
    );
}

/// Kunci yang tidak ada menghentikan program di barisnya, di setiap mesin dan
/// juga di blok `takaman`.
#[test]
fn kunci_tidak_ada() {
    const KASUS: [&str; 8] = [
        "cetak(p[2])",
        "p[2] += 1",
        "takaman { cetak(p[2]) }",
        "cetak(p.keluarkan(2))",
        "p.hapus(1); cetak(p[1])",
        "d[2].tambah(3)",
        "d[1][0] = 3; tetap r = &d[3]; cetak(panjang(r))",
        "jika panjang(p) > 0 { tetap r = &ubah p[1]; r = 9 } cetak(p[p[1]])",
    ];
    for (i, badan) in KASUS.iter().enumerate() {
        let isi = format!(
            "fungsi utama() {{\n    ubah p: Peta<bil, bil> = peta(); p[1] = 5\n    ubah d: Peta<bil, Daftar<bil>> = peta(); d[1] = daftar(); d[1].tambah(1)\n    cetak(\"mulai\", panjang(p), panjang(d))\n\n    {badan}\n}}\n"
        );
        let f = tulis(KELOMPOK, &format!("tidak_ada{i}"), &isi);
        for m in semua_mesin(&f) {
            let o = m.jalan(b"");
            let galat = teks(&o.stderr);
            assert_eq!(o.status.code(), Some(1), "{}: {badan}\n{galat}", m.nama);
            assert_eq!(teks(&o.stdout), "mulai11\n", "{}: {badan}", m.nama);
            let harap = "Nusa: kunci tidak ada di peta pada baris 6";
            assert!(galat.contains(harap), "{}: {badan}\n{galat}", m.nama);
        }
    }
}

/// Program yang menjalankan operasi dari stdin pada lima wadah sekaligus.
const ACAK: &str = r#"struk Kunci { x: bil8, n: teks }
enumerasi Rupa { Nol, Satu(bil), Dua(teks, bil32), Tiga([bil; 9]) }

fungsi nama(a: bil) -> teks {
    ubah s = "k{a}"
    untuk i dalam 0..a % 19 { s += "x" }
    kembali s
}
fungsi kunci(a: bil) -> Kunci { kembali Kunci { x: (a % 100) sebagai bil8, n: "{a / 100}" } }
fungsi rupa(a: bil) -> Rupa {
    jika a == 0 { kembali Rupa::Nol }
    jika a % 3 == 0 { kembali Rupa::Satu(a) }
    jika a % 3 == 1 { kembali Rupa::Dua("r{a % 5}", a sebagai bil32) }
    kembali Rupa::Tiga([a; 9])
}
fungsi satu(b: bil) -> Peta<bil, teks> { ubah p: Peta<bil, teks> = peta(); p[b] = "{b}"; kembali p }
fungsi balik(a: &Peta<bil, bil>) -> Peta<bil, bil> {
    ubah semua: Daftar<bil> = daftar()
    untuk k dalam a { semua.tambah(k) }
    ubah p: Peta<bil, bil> = peta()
    untuk i, _ dalam semua { tetap k = semua[panjang(semua) - 1 - i]; p[k] = a[k] }
    kembali p
}

struk Semua {
    a: Peta<bil, bil>,
    b: Peta<teks, teks>,
    c: Peta<Kunci, Daftar<bil>>,
    d: Himpunan<Rupa>,
    e: Peta<[bil; 2], Peta<bil, teks>>,
}
fungsi kosongkan() -> Semua { kembali Semua { a: peta(), b: peta(), c: peta(), d: himpunan(), e: peta() } }
fungsi simpan(s: &ubah Semua, a: bil, b: bil) {
    s.a[a] = b
    s.b[nama(a)] = "v{b}"
    s.c[kunci(a)] = daftar()
    s.c[kunci(a)].tambah(b)
    s.d.tambah(rupa(a))
    s.e[[a, -a]] = satu(b)
}
fungsi tambahkan(s: &ubah Semua, a: bil, b: bil) {
    jika !s.a.punya(a) { simpan(s, a, 0) }
    s.a[a] += b
    tetap n = nama(a)
    s.b[n] = s.b[n] + "+{b}"
    s.c[kunci(a)].tambah(b)
    s.e[[a, -a]][b] = "{b}"
}
fungsi buang(s: &ubah Semua, a: bil) {
    s.a.hapus(a); s.b.hapus(nama(a)); s.c.hapus(kunci(a)); s.d.hapus(rupa(a)); s.e.hapus([a, -a])
}
fungsi keluar(s: &ubah Semua, a: bil) {
    tetap p = s.e.keluarkan([a, -a])
    tetap c = s.c.keluarkan(kunci(a))
    cetak(s.a.keluarkan(a), s.b.keluarkan(nama(a)), panjang(p), panjang(c))
    s.d.hapus(rupa(a))
}
fungsi tampil(s: &Semua) {
    untuk k, v dalam s.a { tulis(k, "=", v, " ") }
    untuk k, v dalam s.b { tulis(k, "=", v, " ") }
    untuk k, v dalam s.c { tulis(k.n, ":", k.x, "="); untuk x dalam v { tulis(x, ",") } }
    untuk k dalam s.d { cocok k {
        kasus Nol -> tulis("nol ")
        kasus Satu(x) -> tulis("satu ", x, " ")
        kasus Dua(t, x) -> tulis(t, x, " ")
        kasus Tiga(l) -> tulis("tiga ", l[8], " ")
    } }
    untuk k, v dalam s.e { tulis(k[1], "="); untuk m, t dalam v { tulis(m, t, ",") } }
    cetak(panjang(s.a), panjang(s.b), panjang(s.c), panjang(s.d), panjang(s.e))
}
fungsi utama() {
    ubah s = kosongkan()
    selama ada_baris() {
        tetap w = baca_baris().pisah(" ")
        tetap a = w[1] sebagai bil
        tetap b = w[2] sebagai bil
        cocok w[0] {
            kasus "simpan" -> simpan(&ubah s, a, b)
            kasus "tambah" -> tambahkan(&ubah s, a, b)
            kasus "hapus" -> buang(&ubah s, a)
            kasus "keluarkan" -> keluar(&ubah s, a)
            kasus "tanya" -> cetak(s.a.punya(a), s.b.punya(nama(a)), s.c.punya(kunci(a)), s.d.punya(rupa(a)), s.e.punya([a, -a]), s.a.ambil(a, b), s.b.ambil(nama(a), "-"))
            kasus "tampil" -> tampil(&s)
            kasus "banding" -> {
                ubah p = balik(&s.a)
                tulis(p == s.a, s.a == p)
                p[a] = p.ambil(a, 0) + 1
                cetak(p == s.a, s.a == p)
            }
            kasus "ulang" -> { ubah t = s; s = kosongkan(); jika b > 0 { s = t } }
            lainnya -> gagal("?")
        }
    }
    tampil(&s)
}
"#;

/// Isi yang seharusnya: `(kunci, jumlah, nilai yang pernah ditambahkan)`
/// menurut urutan ditambahkan.
type Rujukan = Vec<(i64, i64, Vec<i64>)>;

fn nama_kunci(a: i64) -> String {
    format!("k{a}{}", "x".repeat((a % 19) as usize))
}

fn teks_nilai(isi: &[i64]) -> String {
    let isi: Vec<String> = isi.iter().map(i64::to_string).collect();
    format!("v{}", isi.join("+"))
}

fn tampil(r: &Rujukan, hasil: &mut String) {
    use std::fmt::Write;
    let tulis = &mut |s: std::fmt::Arguments| hasil.write_fmt(s).unwrap();
    for (a, n, _) in r {
        tulis(format_args!("{a}={n} "));
    }
    for (a, _, isi) in r {
        tulis(format_args!("{}={} ", nama_kunci(*a), teks_nilai(isi)));
    }
    for (a, _, isi) in r {
        tulis(format_args!("{}:{}=", a / 100, a % 100));
        isi.iter().for_each(|x| tulis(format_args!("{x},")));
    }
    for (a, ..) in r {
        match a % 3 {
            _ if *a == 0 => tulis(format_args!("nol ")),
            0 => tulis(format_args!("satu {a} ")),
            1 => tulis(format_args!("r{}{a} ", a % 5)),
            _ => tulis(format_args!("tiga {a} ")),
        }
    }
    for (a, _, isi) in r {
        tulis(format_args!("{}=", -a));
        unik(isi)
            .iter()
            .for_each(|x| tulis(format_args!("{x}{x},")));
    }
    tulis(format_args!("{}\n", r.len().to_string().repeat(5)));
}

fn unik(isi: &[i64]) -> Vec<i64> {
    let mut hasil = Vec::new();
    for x in isi {
        if !hasil.contains(x) {
            hasil.push(*x);
        }
    }
    hasil
}

/// Operasi acak beserta keluaran yang diharapkan. `lebar` menentukan
/// banyaknya kunci yang mungkin, jadi seberapa sering kunci dipakai ulang.
fn operasi(r: &mut umum::Acak, banyak: usize, lebar: usize) -> (String, String) {
    let (mut masukan, mut harap) = (String::new(), String::new());
    let mut isi: Rujukan = Vec::new();
    let log = |b: bool| if b { "benar" } else { "salah" };
    // Berganti antara masa tumbuh dan masa menyusut.
    let mut tumbuh = true;
    for _ in 0..banyak {
        if r.peluang(2) {
            tumbuh = !tumbuh;
        }
        let a = r.bawah(lebar) as i64;
        // Kunci yang ada lebih sering dipilih, terutama yang paling awal.
        let a = match isi.len() {
            n if n > 0 && r.peluang(25) => isi[r.bawah(n.min(3))].0,
            n if n > 0 && r.peluang(25) => isi[r.bawah(n)].0,
            _ => a,
        };
        let b = r.bawah(50) as i64;
        let letak = isi.iter().position(|x| x.0 == a);
        let operasi = match r.bawah(100) {
            0..=54 if tumbuh => ["simpan", "tambah"][r.bawah(2)],
            0..=54 => ["hapus", "keluarkan"][r.bawah(2)],
            55..=64 => "simpan",
            65..=74 => "hapus",
            75..=91 => "tanya",
            92..=95 => "banding",
            96..=98 => "tampil",
            _ if r.peluang(20) => "ulang",
            _ => "tampil",
        };
        let operasi = match operasi {
            "keluarkan" if letak.is_none() => "hapus",
            o => o,
        };
        masukan += &format!("{operasi} {a} {b}\n");
        match operasi {
            "simpan" => match letak {
                Some(i) => isi[i] = (a, b, vec![b]),
                None => isi.push((a, b, vec![b])),
            },
            "tambah" => {
                let i = letak.unwrap_or_else(|| {
                    isi.push((a, 0, vec![0]));
                    isi.len() - 1
                });
                isi[i].1 += b;
                isi[i].2.push(b);
            }
            "hapus" => isi.retain(|x| x.0 != a),
            "keluarkan" => {
                let (_, n, x) = isi.remove(letak.unwrap());
                let (p, d) = (unik(&x).len(), x.len());
                harap += &format!("{n}{}{p}{d}\n", teks_nilai(&x));
            }
            "tanya" => {
                let x = letak.map(|i| &isi[i]);
                harap += &log(x.is_some()).repeat(5);
                harap += &x.map_or(b, |x| x.1).to_string();
                harap += &x.map_or("-".into(), |x| teks_nilai(&x.2));
                harap += "\n";
            }
            "banding" => harap += "benarbenarsalahsalah\n",
            "tampil" => tampil(&isi, &mut harap),
            _ if b > 0 => {}
            _ => isi.clear(),
        }
    }
    tampil(&isi, &mut harap);
    (masukan, harap)
}

/// Ribuan operasi acak: tumbuh, menyusut, lubang di mana-mana, dan kunci yang
/// dihapus lalu ditambahkan lagi.
#[test]
fn operasi_acak_sesuai_rujukan() {
    let atur = |nama: &str, bawaan: u64| {
        let v = std::env::var(nama).ok().and_then(|v| v.parse().ok());
        v.unwrap_or(bawaan)
    };
    let benih = atur("NUSA_PETA_BENIH", 7);
    let mut r = umum::Acak::baru(benih);
    let mesin = semua_mesin(&tulis(KELOMPOK, &format!("acak{benih}"), ACAK));
    for putaran in 0..atur("NUSA_PETA_ITER", 12) {
        let lebar = [4, 12, 60, 900][putaran as usize % 4];
        let (masukan, harap) = operasi(&mut r, 700, lebar);
        for m in &mesin {
            let o = m.jalan(masukan.as_bytes());
            let galat = teks(&o.stderr);
            let keluar = teks(&o.stdout);
            if keluar != harap || !o.status.success() {
                let simpan = tulis(KELOMPOK, "acak_masukan", &masukan);
                let beda = keluar.lines().zip(harap.lines()).position(|(a, b)| a != b);
                let baris = |s: &str| beda.and_then(|i| s.lines().nth(i)).map(str::to_string);
                panic!(
                    "{} putaran {putaran}, masukan {}: baris {beda:?}\n  {:?}\n  {:?}\n{galat}",
                    m.nama,
                    simpan.display(),
                    baris(&keluar),
                    baris(&harap)
                );
            }
        }
    }
}

const ALAT: &str = "\
struk Titik { x: bil, y: pecah }
enumerasi Daun { Kosong, Isi(Daun) }
fungsi ubah1(p: &ubah Peta<bil, Daftar<bil>>) -> bil { p.hapus(1); kembali 1 }
fungsi ubah2(p: &ubah Peta<bil, [bil; 2]>) -> bil { p.hapus(1); kembali 1 }
fungsi hitung<K>(x: K) -> bil { ubah p: Peta<K, bil> = peta(); p[x] = 1; kembali panjang(p) }
";

/// Setiap baris badan ditolak dengan tepat satu galat yang menyebut sebabnya.
#[test]
fn aturan_dijaga() {
    let kasus: &[(&str, &str, &str)] = &[
        // Tipe.
        (
            "ubah p: Peta<pecah, bil> = peta()",
            "E0203",
            "`pecah` tidak dapat menjadi kunci",
        ),
        (
            "ubah p: Himpunan<Titik> = himpunan()",
            "E0203",
            "`Titik` tidak dapat menjadi kunci",
        ),
        (
            "ubah p: Himpunan<Daun> = himpunan()",
            "E0203",
            "`Daun` tidak dapat menjadi kunci",
        ),
        (
            "ubah p: Himpunan<Daftar<bil>> = himpunan()",
            "E0203",
            "hanya dapat dipindahkan",
        ),
        (
            "ubah p: Himpunan<Himpunan<bil>> = himpunan()",
            "E0203",
            "hanya dapat dipindahkan",
        ),
        (
            "ubah p: Himpunan<fungsi(bil)> = himpunan()",
            "E0203",
            "tidak dapat menjadi kunci",
        ),
        (
            "ubah p: Peta<&bil, bil> = peta()",
            "E0203",
            "pinjaman dapat berakhir",
        ),
        (
            "ubah p: Peta<bil, &bil> = peta()",
            "E0203",
            "hanya meminjam",
        ),
        (
            "ubah p: Peta<bil, kosong> = peta()",
            "E0203",
            "pakai `Himpunan<bil>`",
        ),
        (
            "ubah p: Peta<bil> = peta()",
            "E0407",
            "memerlukan 2 isi, tetapi diberi 1",
        ),
        (
            "ubah p: Himpunan = himpunan()",
            "E0407",
            "tulis `Himpunan<T>`",
        ),
        ("ubah p = peta()", "E0358", "memerlukan anotasi tipe"),
        ("cetak(hitung(1.5))", "E0412", "`K` = `pecah`"),
        // Kunci dan nilai.
        (
            "ubah p: Peta<teks, bil> = peta(); p[3] = 4",
            "E0420",
            "harus `teks`, bukan `bil`",
        ),
        (
            "ubah p: Peta<teks, bil> = peta(); cetak(p.punya(3))",
            "E0420",
            "harus `teks`",
        ),
        (
            "ubah p: Himpunan<teks> = himpunan(); p.tambah(3)",
            "E0420",
            "harus `teks`, bukan `bil`",
        ),
        (
            "ubah p: Peta<teks, bil> = peta(); p[\"a\"] = \"b\"",
            "E0308",
            "`teks` ke tempat bertipe `bil`",
        ),
        (
            "ubah p: Peta<teks, bil> = peta(); cetak(p.ambil(\"a\", \"b\"))",
            "E0420",
            "nilai bawaannya harus `bil`",
        ),
        (
            "ubah p: Peta<bil, Daftar<bil>> = peta(); cetak(panjang(p.ambil(1, daftar())))",
            "E0421",
            "tidak dapat disalin",
        ),
        (
            "ubah p: Peta<bil, Daftar<bil>> = peta(); tetap x = p[1]; cetak(panjang(x))",
            "E0377",
            "p.keluarkan(k)",
        ),
        // Metode.
        (
            "ubah p: Peta<bil, bil> = peta(); p.tambah(3)",
            "E0384",
            "tulis `p[k] = v`",
        ),
        (
            "ubah p: Peta<bil, bil> = peta(); p.urutkan()",
            "E0384",
            "urutan ditambahkan",
        ),
        (
            "ubah p: Himpunan<bil> = himpunan(); cetak(p.keluarkan(3))",
            "E0384",
            "`h.hapus(x)`",
        ),
        (
            "ubah p: Himpunan<bil> = himpunan(); cetak(p[3])",
            "E0337",
            "tulis `h.punya(x)`",
        ),
        (
            "ubah p: Daftar<bil> = daftar(); cetak(p.punya(3))",
            "E0384",
            "hanya untuk `Peta` dan `Himpunan`",
        ),
        (
            "ubah p: Peta<bil, bil> = peta(); cetak(p.ambil(3))",
            "E0364",
            "p.ambil(k, bawaan)",
        ),
        (
            "ubah p: Peta<bil, bil> = peta(); cetak(p.keluarkan())",
            "E0359",
            "memerlukan kuncinya",
        ),
        (
            "ubah p: Peta<bil, bil> = peta(); p.punya(3)",
            "E0317",
            "tidak dipakai",
        ),
        (
            "ubah p: Peta<bil, bil> = peta(); p.keluarkan(3)",
            "E0317",
            "p.hapus(k)",
        ),
        (
            "ubah p: Peta<bil, bil> = peta(); cetak(p)",
            "E0356",
            "tidak dapat mencetak",
        ),
        (
            "ubah p: Peta<bil, bil> = peta(); cetak(p < p)",
            "E0326",
            "operator `<`",
        ),
        ("cetak(punya(3, 4))", "E0353", "tulis `p.punya(k)`"),
        ("ubah p: Peta<bil, bil> = peta(3)", "E0353", "`p[k] = v`"),
        // Loop dua variabel.
        (
            "untuk a, b dalam 0..3 { cetak(a, b) }",
            "E0131",
            "hanya punya satu variabel",
        ),
        (
            "ubah h: Himpunan<bil> = himpunan(); untuk a, b dalam h { cetak(a, b) }",
            "E0312",
            "satu nilai per putaran",
        ),
        (
            "untuk a, a dalam \"abc\" { cetak(a) }",
            "E0305",
            "sama-sama bernama `a`",
        ),
        // Kepemilikan.
        (
            "tetap p: Peta<bil, bil> = peta(); p[1] = 3",
            "E0306",
            "bersifat tetap",
        ),
        (
            "tetap p: Himpunan<bil> = himpunan(); p.hapus(1)",
            "E0383",
            "penerima `ubah`",
        ),
        (
            "ubah p: Peta<bil, bil> = peta(); tetap q = p; cetak(panjang(p), panjang(q))",
            "E0320",
            "sudah dipindahkan",
        ),
        (
            "ubah p: Peta<bil, bil> = peta(); tetap r = &p[1]; p[2] = 3; cetak(r)",
            "E0307",
            "selama ada `&p[…]`",
        ),
        (
            "ubah p: Peta<bil, bil> = peta(); untuk k dalam p { p.hapus(k) }",
            "E0336",
            "dipakai iterasi `k`",
        ),
        (
            "ubah p: Peta<bil, bil> = peta(); untuk k, v dalam p { p[k] = v }",
            "E0307",
            "dipakai iterasi `k`",
        ),
        // Kunci dihitung selagi petanya dipinjam.
        (
            "ubah p: Peta<bil, Daftar<bil>> = peta(); p[ubah1(&ubah p)].tambah(3)",
            "E0333",
            "`&ubah p`",
        ),
        (
            "ubah p: Peta<bil, Daftar<bil>> = peta(); p[ubah1(&ubah p)] = daftar()",
            "E0333",
            "`&ubah p`",
        ),
        (
            "ubah p: Peta<bil, Daftar<bil>> = peta(); cetak(p.punya(ubah1(&ubah p)))",
            "E0333",
            "`&ubah p`",
        ),
        (
            "ubah p: Peta<bil, Daftar<bil>> = peta(); cetak(p[1][ubah1(&ubah p)])",
            "E0333",
            "`&ubah p`",
        ),
        (
            "ubah p: Peta<bil, [bil; 2]> = peta(); p[1][ubah2(&ubah p)] = 3",
            "E0333",
            "`&ubah p`",
        ),
    ];
    for (i, (badan, kode, memuat)) in kasus.iter().enumerate() {
        let isi = format!("{ALAT}fungsi utama() {{\n    {badan}\n}}\n");
        let f = tulis(KELOMPOK, &format!("salah{i}"), &isi);
        let o = nusa(&["periksa", f.to_str().unwrap()]);
        let galat = teks(&o.stderr);
        assert_eq!(o.status.code(), Some(1), "{badan}\n{galat}");
        assert!(
            galat.matches("galat[").count() == 1
                && galat.contains(&format!("galat[{kode}]"))
                && galat.contains(memuat),
            "{kode} `{memuat}`: {badan}\n{galat}"
        );
    }
}

/// Isi peta tidak dimodelkan: tidak ada klaim tentangnya yang terbukti, dan
/// fungsi yang dapat berhenti karena kunci yang tidak ada dilewati.
#[test]
fn verifier_tidak_mengarang_isi_peta() {
    const ISI: &str = "\
struk S { p: Peta<bil, bil>, n: bil }
fungsi punya_k(p: &Peta<teks, bil>, k: teks) -> bil jamin hasil >= 0 { jika p.punya(k) { kembali 1 } kembali 0 }
fungsi indeks(x: &Daftar<bil>, y: [bil; 90]) -> bil { untuk i, v dalam x { tegas i >= 0 dan i + 1 > 0 } untuk i, v dalam y { tegas i < 90 dan v == y[i] } kembali 0 }
fungsi buka(x: [bil; 3]) -> bil jamin hasil == 3 { ubah n = 0; untuk i, v dalam x { n += i; tegas v == x[i] } kembali n }
fungsi rentang(p: &Peta<bil8, nat8>, h: &Himpunan<bil8>) -> bil { untuk k, v dalam p { tegas k >= -128 dan v <= 255 } untuk k dalam h { tegas k <= 127 } kembali 0 }
fungsi isi(k: bil) -> bil jamin hasil == 2 { ubah p: Peta<bil, bil> = peta(); p[k] = 3; p.hapus(k); ubah h: Himpunan<bil> = himpunan(); h.tambah(k); kembali 2 }
fungsi medan(a: S) -> S jamin hasil.n == 3 { ubah b = a; b.p[1] = 2; b.n = 3; kembali b }
fungsi catat(p: &ubah Peta<bil, bil>, n: &ubah bil) jamin n == lama(n) - lama(n) { p[n] = 3; n = 0 }
fungsi x_tulis(p: &ubah Peta<bil, bil>) jamin p == lama(p) { p[1] = 3 }
fungsi x_punya(p: &ubah Peta<bil, bil>) jamin p.punya(1) == lama(p).punya(1) { p[1] = 3 }
fungsi x_ada(k: bil) -> log jamin hasil { ubah p: Peta<bil, bil> = peta(); p[k] = 3; kembali p.punya(k + 0) }
fungsi x_sama(a: S) -> log jamin hasil { ubah b = a; b.p[1] = 2; kembali b.p == b.p }
fungsi x_kosong() -> log jamin bukan hasil { ubah p: Peta<bil, bil> = peta(); kembali p.punya(1) }
fungsi x_ambil(p: &Peta<bil, bil>) -> bil jamin hasil >= 0 { kembali p.ambil(1, 5) }
fungsi x_batas(x: &Daftar<bil>) -> bil { untuk i, v dalam x { tegas i < 5 } kembali 0 }
fungsi x_jumlah(p: &Peta<bil, bil>) -> bil jamin hasil == 0 { ubah n = 0; untuk k, v dalam p { n = 1 } kembali n }
fungsi x_pembagi(k: bil) { ubah p: Peta<bil, bil> = peta(); p[1 / k] = 3 }
fungsi l_baca(p: &Peta<bil, bil>) -> bil { kembali p[1] }
fungsi l_tambah(k: bil) { ubah p: Peta<bil, bil> = peta(); p[k] = 1; p[k] += 1 }
fungsi l_keluarkan() -> bil { ubah p: Peta<bil, bil> = peta(); kembali p.keluarkan(1) }
fungsi l_dalam() { ubah p: Peta<bil, [bil; 2]> = peta(); p[1][0] = 3 }
fungsi l_ubah(p: &ubah Peta<bil, bil>) { p[1] += 3 }
fungsi l_panjang(p: &Peta<bil, bil>) -> bil jamin hasil >= 0 { kembali panjang(p) }
fungsi utama() { }
";
    let f = tulis(KELOMPOK, "bukti", ISI);
    let o = nusa(&["bukti", f.to_str().unwrap()]);
    let k = teks(&o.stdout);
    if k.is_empty() {
        let galat = teks(&o.stderr);
        assert!(galat.contains("z3"), "{galat}");
        eprintln!("dilewati: {galat}");
        return;
    }
    for baris in ISI.lines().filter(|l| l.starts_with("fungsi ")) {
        let nama = baris["fungsi ".len()..].split('(').next().unwrap();
        let harap = match nama.split_once('_') {
            Some(("x", _)) => format!("[!!] {nama}\n"),
            Some(("l", _)) => format!("[lewat] {nama}: "),
            _ if nama == "utama" => format!("[ok]    {nama}: "),
            _ => format!("[ok] {nama}\n"),
        };
        assert!(k.contains(&harap), "{harap}\n{k}");
    }
    // Penjaga kunci tidak dapat dilepas, sebab tidak pernah dibuktikan.
    let f = f.to_str().unwrap();
    let o = nusa(&["bangun", "--bebas-jaga", f, "-o", "/dev/null"]);
    assert!(!o.status.success() && teks(&o.stderr).contains("`--bebas-jaga` ditolak"));
}

#[test]
fn repl_menyimpan_peta() {
    let masukan = "\
ubah p: Peta<teks, bil> = peta()
p
p[\"a\"] = 3
p[\"b\"] = 4
p
p.punya(\"a\")
p[\"c\"]
p[\"b\"]
p.hapus(\"a\")
p[\"c\"] = p[\"b\"] * 2
p
ubah h: Himpunan<Daftar<bil>> = himpunan()
ubah h: Himpunan<huruf> = himpunan()
untuk c dalam \"halo\" { h.tambah(c) }
h
untuk k, v dalam p { cetak(k, v) }
ubah q = p
panjang(q)
q == q
p.panjang()
";
    let o = jalankan(
        env!("CARGO_BIN_EXE_nusa").as_ref(),
        &["repl"],
        masukan.as_bytes(),
    );
    let harap = "\
{}
{\"a\": 3, \"b\": 4}
benar
4
{\"b\": 4, \"c\": 8}
{'h', 'a', 'l', 'o'}
b4
c8
2
benar
";
    assert_eq!(teks(&o.stdout), harap, "{}", teks(&o.stderr));
    let galat = teks(&o.stderr);
    assert!(galat.contains("kunci tidak ada di peta"), "{galat}");
    assert!(galat.contains("galat[E0203]"), "{galat}");
    assert_eq!(galat.matches("galat[").count(), 2, "{galat}");
}
