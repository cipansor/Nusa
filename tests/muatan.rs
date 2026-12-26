//! Muatan varian: beberapa nilai, struk, larik, `Daftar`, dan enumerasi lain.
//!
//! Setiap program sah dijalankan oleh penafsir, biner biasa, dan (bila clang
//! ada) biner ber-AddressSanitizer + LeakSanitizer; ketiganya harus mencetak
//! hal yang sama. Sisanya memeriksa aturan yang ditolak dan REPL.

#[path = "umum/mesin.rs"]
mod mesin;

use mesin::{jalankan, nusa, teks, tulis};

const KELOMPOK: &str = "muatan";

fn berjalan(nama: &str, isi: &str, harap: &str) {
    mesin::berjalan(KELOMPOK, nama, isi, b"", harap);
}

/// Semua jenis muatan, dibaca lewat rujukan, dipindahkan, dan ditulis lewat
/// `&ubah`.
const BENTUK: &str = r#"struk Titik { x: bil, y: bil }
struk Kotak { nama: teks, isi: [bil; 4] }
struk Rak { nama: teks, isi: Daftar<bil> }
enumerasi Warna { Merah, Biru }
enumerasi Bentuk {
    Kosong,
    Garis(Titik, Titik),
    Label(teks, bil8, log),
    Kotak(Kotak),
    Warna(Warna, pecah),
}
enumerasi Muatan {
    Nihil,
    Angka(bil, Daftar<bil>),
    Rak(Rak, teks),
    Bentuk(Bentuk),
}
fungsi luas(b: &Bentuk) -> bil {
    cocok b {
        kasus Garis(a, c) { kembali (c.x - a.x) * (c.y - a.y) }
        kasus Label(s, n, _) { kembali panjang(s) + (n sebagai bil) }
        kasus Kotak(k) { kembali k.isi[0] + k.isi[3] + panjang(k.nama) }
        kasus Warna(w, p) { cocok w { kasus Merah { kembali 1 } kasus Biru { kembali p sebagai bil } } }
        kasus Kosong { kembali 0 }
    }
}
fungsi tambahi(m: Muatan, n: bil) -> Muatan {
    kembali cocok m {
        kasus Angka(a, d) -> { ubah e = d
            e.tambah(n)
            Muatan::Angka(a + n, e) },
        kasus Rak(r, s) -> { ubah q = r
            q.isi.tambah(n)
            Muatan::Rak(q, s + "!") },
        lainnya -> m,
    }
}
fungsi tampil(m: &Muatan) {
    cocok m {
        kasus Nihil { cetak("nihil") }
        kasus Angka(a, d) { cetak("angka {a} {panjang(d)} {d[0]} {d[panjang(d)-1]}") }
        kasus Rak(r, s) { cetak("rak {r.nama} {s} {panjang(r.isi)} {r.isi[0]}") }
        kasus Bentuk(b) { cetak("bentuk {luas(&b)}") }
    }
}
fungsi ganda(m: &ubah Muatan) {
    cocok m {
        kasus Angka(a, d) { untuk i dari 0 sampai panjang(d) - 1 { d[i] = d[i] * 2 }
            d.tambah(a) }
        kasus Rak(r, _) { r.isi.tambah(99)
            r.nama = r.nama + "+" }
        lainnya { }
    }
}
fungsi isi3() -> Daftar<bil> { ubah d: Daftar<bil> = daftar()
 d.tambah(1) d.tambah(2) d.tambah(3) kembali d }
fungsi satu7() -> Daftar<bil> { ubah d: Daftar<bil> = daftar()
 d.tambah(7) kembali d }
fungsi utama() -> bil {
    tetap g = Bentuk::Garis(Titik { x: 1, y: 2 }, Titik { x: 4, y: 6 })
    cetak(luas(&g))
    cetak(luas(&g))
    cetak(g == Bentuk::Garis(Titik { x: 1, y: 2 }, Titik { x: 4, y: 6 }))
    cetak(g != Bentuk::Kosong)
    tetap k = Bentuk::Kotak(Kotak { nama: "abc", isi: [1, 2, 3, 4] })
    cetak(luas(&k))
    cocok k { kasus Kotak(q) { cetak(q.isi[2], q.nama) } lainnya { } }
    cetak(k)
    ubah m = Muatan::Angka(5, isi3())
    untuk i dari 0 sampai 3 { m = tambahi(m, i) }
    tampil(&m)
    ganda(&ubah m)
    tampil(&m)
    ubah r = Muatan::Rak(Rak { nama: "satu" + "dua", isi: satu7() }, "x")
    r = tambahi(r, 8)
    ganda(&ubah r)
    tampil(&r)
    tampil(&m)
    tetap b = Muatan::Bentuk(k)
    tampil(&b)
    cetak(r == b, m == m)
    ubah t = 0
    ubah d: Daftar<Bentuk> = daftar()
    d.tambah(g)
    d.tambah(k)
    d.tambah(Bentuk::Label("héé", 7, benar))
    d.tambah(Bentuk::Warna(Warna::Biru, 2.5))
    untuk x dalam d { t = t + luas(&x)
        cocok x { kasus Label(s, n, l) { cetak(s, n, l) } lainnya { } } }
    cetak(t)
    cocok d[2] { kasus Label(s, _, _) { cetak("d2 {s}") } lainnya { } }
    kembali 0
}"#;

#[test]
fn semua_jenis_muatan_dibaca_dipindahkan_dan_ditulis() {
    berjalan(
        "bentuk",
        BENTUK,
        r#"12
12
benar
benar
8
3abc
Kotak
angka 11 7 1 3
angka 11 8 2 11
rak satudua+ x! 3 7
angka 11 8 2 11
bentuk 8
salahbenar
héé7benar
34
d2 héé
"#,
    );
}

/// Muatan pemilik heap: dipindahkan hanya di cabang yang mengikatnya, dari
/// variabel, medan, dan nilai sementara, juga saat cabangnya melompat keluar.
const PEMILIK: &str = r#"struk Rak { nama: teks, isi: Daftar<bil>, papan: [bil; 12] }
enumerasi E { Nihil, A(bil, Daftar<bil>), R(Rak, teks), Dua(Daftar<teks>, Daftar<bil>), P([bil; 3], teks) }
struk Induk { e: E, n: bil }
fungsi baru(n: bil) -> E {
    ubah d: Daftar<bil> = daftar()
    untuk i dalam 0..n { d.tambah(i) }
    kembali E::A(n, d)
}
fungsi rak(s: teks) -> E {
    ubah d: Daftar<bil> = daftar()
    d.tambah(panjang(s))
    kembali E::R(Rak { nama: s + "-rak", isi: d, papan: [3; 12] }, s + "-x")
}
fungsi dua(k: log) -> E {
    ubah a: Daftar<teks> = daftar()
    a.tambah("p" + "q")
    a.tambah("r" + "s")
    ubah b: Daftar<bil> = daftar()
    b.tambah(1)
    kembali jika k { E::Dua(a, b) } lain { E::P([7, 8, 9], a[0] + "!") }
}
fungsi awal(e: E) -> bil {
    cocok e {
        kasus A(n, _) { jika n > 2 { kembali n } }
        kasus R(r, t) { kembali panjang(r.isi) + panjang(t) }
        kasus Dua(x, _) { untuk s dalam x { jika s == "rs" { kembali 77 } } }
        lainnya { }
    }
    kembali -1
}
fungsi utama() -> bil {
    ubah x = baru(2)
    untuk i dalam 0..5 {
        x = cocok x { kasus A(n, d) -> { ubah q = d
            q.tambah(n * 10)
            E::A(n + 1, q) }, lainnya -> x }
    }
    cocok &x { kasus A(n, d) { cetak(n, " ", panjang(d), " ", d[6]) } lainnya { } }
    cetak(awal(x), awal(baru(1)), awal(rak("abc")), awal(dua(benar)), awal(dua(salah)))
    // sementara
    cocok rak("zz") { kasus R(r, t) { cetak(r.nama, t, r.papan[11]) } lainnya { } }
    cocok rak("zz") { kasus R(_, t) { cetak(t) } lainnya { } }
    cocok rak("zz") { kasus R(r, _) { ubah s = r
        s.isi.tambah(4)
        s.papan[0] = 9
        cetak(panjang(s.isi) + s.papan[0]) } lainnya { } }
    cocok dua(benar) { kasus Dua(a, _) { cetak(a[1]) } lainnya { } }
    cocok dua(salah) { kasus P(a, t) { cetak(a[1], t) } lainnya { } }
    untuk i dalam 0..6 {
        cocok (jika i % 2 == 0 { dua(benar) } lain { rak("k{i}") }) {
            kasus Dua(_, b) { jika i == 2 { lanjut }
                cetak(b[0]) }
            kasus R(r, t) { jika i == 5 { henti }
                cetak(r.nama, t) }
            lainnya { }
        }
    }
    // medan
    ubah s = Induk { e: rak("ind"), n: 3 }
    cocok &ubah s.e { kasus R(r, t) { r.isi.tambah(5)
        r.papan[3] = 100
        r.nama = r.nama + t } lainnya { } }
    cocok &s.e { kasus R(r, t) { cetak(r.nama, t, panjang(r.isi), r.papan[3], s.n) } lainnya { } }
    cocok s.e { kasus R(r, t) { cetak(r.nama, t, r.isi[1]) } lainnya { } }
    s.e = E::Nihil
    s.n = s.n + 1
    cetak(s.e, s.n)
    s.e = baru(3)
    s.e = cocok s.e { kasus A(n, d) -> E::A(n * 2, d), lainnya -> E::Nihil }
    cocok s.e { kasus A(n, d) { cetak(n, d[2]) } lainnya { } }
    // salinan vs pandang
    ubah p = E::Nihil
    p = dua(salah)
    cocok &p { kasus P(a, t) { cetak(a[0], t) } lainnya { p = E::Nihil } }
    p = E::Nihil
    cetak(p == E::Nihil)
    kembali 0
}"#;

#[test]
fn muatan_heap_berpindah_per_cabang_tanpa_bocor() {
    berjalan(
        "pemilik",
        PEMILIK,
        r#"7 7 60
7-1677-1
zz-rakzz-x3
zz-x
11
rs
8pq!
1
k1-rakk1-x
k3-rakk3-x
1
ind-rakind-xind-x21003
ind-rakind-xind-x5
Nihil4
62
7pq!
benar
"#,
    );
}

/// Ikatan muatan yang dapat disalin punya nilainya sendiri: menulis ulang
/// enumerasinya di dalam cabang tidak mengubah yang sudah diikat.
const SALINAN: &str = r#"struk K { isi: [bil; 10], t: teks }
enumerasi E { N, K(K), T(teks, teks), G(E2) }
enumerasi E2 { Q(bil8, log, pecah, huruf), S(teks) }
fungsi pakai(e: &ubah E) {
    cocok e { kasus K(k) { k.isi[1] = 55
        k.t = k.t + "u" } kasus T(a, b) { cetak(a, b) } kasus G(g) { cocok g { kasus S(s) { cetak("s", s) } kasus Q(a, b, c, d) { cetak(a, b, c, d) } } } lainnya { } }
}
fungsi buat(n: bil) -> E {
    jika n == 0 { kembali E::K(K { isi: [n + 1; 10], t: "k" + "{n}" }) }
    jika n == 1 { kembali E::T("a{n}", "b{n}") }
    jika n == 2 { kembali E::G(E2::Q(-3, benar, 1.5, 'z')) }
    jika n == 3 { kembali E::G(E2::S("dalam{n}")) }
    kembali E::N
}
fungsi utama() -> bil {
    ubah e = buat(0)
    cocok e { kasus K(k) { e = buat(1)
        cetak(k.isi[9], k.t) } lainnya { } }
    cocok e { kasus T(a, b) { e = buat(0)
        cetak(a + b) } lainnya { } }
    cocok e { kasus K(k) { pakai(&ubah e)
        cetak(k.isi[1], k.t) } lainnya { } }
    cocok e { kasus K(k) { cetak(k.isi[1], k.t) } lainnya { } }
    ubah d: Daftar<E> = daftar()
    untuk i dalam 0..5 { d.tambah(buat(i)) }
    untuk x dalam d { cocok x { kasus N { cetak("n") } kasus K(k) { cetak(k.t) } kasus T(_, b) { cetak(b) } kasus G(g) { cocok g { kasus Q(a, b, c, h) { cetak(a, b, c, h) } kasus S(s) { cetak(s) } } } } }
    cocok d[0] { kasus K(k) { d.tambah(E::K(k))
        d[0] = E::N
        cetak(k.isi[0], k.t) } lainnya { } }
    cocok d[5] { kasus K(k) { cetak(k.isi[0], k.t) } lainnya { } }
    untuk i dalam 0..5 { pakai(&ubah d[i]) }
    cetak(d[1] == buat(1), d[2] == buat(2), d[3] == buat(3), d[3] == buat(1), d[2] != E::G(E2::Q(-3, benar, 1.5, 'y')), d[0] == d[4])
    tetap larik = [buat(0), buat(1), buat(3)]
    cetak(larik == [buat(0), buat(1), buat(3)], larik == [buat(0), buat(1), buat(2)])
    cocok larik[2] { kasus G(g) { cetak(g, g == E2::S("dalam3")) } lainnya { } }
    tetap c = d[1]
    cocok c { kasus T(a, b) { tetap a2 = a
        d[1] = E::N
        cetak(a2, b, c) } lainnya { } }
    ubah u = E::T("x" + "1", "y" + "2")
    untuk i dalam 0..4 { u = cocok u { kasus T(a, b) -> E::T(b, a + "{i}"), lainnya -> u } }
    cocok u { kasus T(a, b) { cetak(a, " ", b) } lainnya { } }
    kembali 0
}"#;

#[test]
fn ikatan_tidak_berubah_saat_enumerasinya_ditulis_ulang() {
    berjalan(
        "salinan",
        SALINAN,
        r#"1k0
a1b1
1k0
55k0u
k0
b1
-3benar1.5z
dalam3
n
1k0
1k0
a1b1
-3benar1.5z
sdalam3
benarbenarbenarsalahbenarbenar
benarsalah
Sbenar
a1b1T
x102 y213
"#,
    );
}

/// Muatan yang keluar dari `cocok` sebagai nilainya hidup lebih lama daripada
/// enumerasi asalnya, juga di tengah ekspresi dan saat loop berhenti.
const KELUAR: &str = r#"struk K { isi: [bil; 10], t: teks }
enumerasi G { S(teks), K(K), Z }
enumerasi E { N, K(K, [teks; 3]), H(Daftar<teks>, K), G(G, bil8) }
struk W { e: E, x: bil }
fungsi b(n: bil) -> E {
    kembali jika n % 3 == 0 { E::K(K { isi: [n; 10], t: "k{n}" }, ["a{n}", "b", "c"]) } selain jika n % 3 == 1 {
        ubah d: Daftar<teks> = daftar()
        d.tambah("h{n}")
        d.tambah("i{n}")
        E::H(d, K { isi: [n + 1; 10], t: "hk{n}" }) } lain { E::G(G::K(K { isi: [n; 10], t: "gk{n}" }), 3) }
}
fungsi kosong_k() -> K { kembali K { isi: [0; 10], t: "" } }
fungsi g() -> G { kembali G::K(K { isi: [4; 10], t: "x" + "y" }) }
fungsi utama() {
    tetap a = cocok b(3) { kasus K(k, _) -> k.isi, lainnya -> [0; 10] }
    cetak(a[9])
    tetap k = cocok b(6) { kasus K(k, _) -> k, lainnya -> kosong_k() }
    cetak(k.isi[1], k.t)
    cetak((cocok b(3) { kasus K(k, _) -> k, lainnya -> kosong_k() }).isi[3] * 100 + (cocok b(4) { kasus H(_, k) -> k, lainnya -> kosong_k() }).isi[2])
    cetak((cocok b(3) { kasus K(k, _) -> k, lainnya -> kosong_k() }).t + (cocok b(4) { kasus H(d, k) -> d[1] + k.t, lainnya -> "" }) + (cocok b(6) { kasus K(_, s) -> s[0], lainnya -> "" }))
    tetap d = cocok b(4) { kasus H(d, _) -> d, lainnya -> daftar() }
    cetak(panjang(d), d[0], d[1])
    cetak(panjang((cocok b(7) { kasus H(d, _) -> d, lainnya -> daftar() })))
    tetap e = cocok b(5) { kasus G(q, _) -> q, lainnya -> G::Z }
    cocok e { kasus K(k) -> cetak(k.t, k.isi[0]), lainnya { } }
    cetak(cocok (cocok b(5) { kasus G(q, _) -> q, lainnya -> G::Z }) { kasus K(k) -> k.t, kasus S(s) -> s, kasus Z -> "z" })
    ubah w = W { e: b(4), x: 0 }
    untuk i dalam 0..9 {
        w.e = cocok w.e {
            kasus H(d, k) -> { ubah l = d
                l.tambah(k.t + "{i}")
                w.x += panjang(l)
                jika i == 4 { E::K(k, [l[0], l[1], l[2]]) } lain { tetap u = l[panjang(l) - 1][..2]
 E::H(l, K { isi: k.isi, t: u }) } }
            kasus K(k, s) -> jika i > 6 { w.x += 1000
                w.e = E::N
                henti } lain { E::K(K { isi: [k.isi[0] + 1; 10], t: s[2] }, [k.t, s[0], s[1]]) },
            lainnya -> E::N,
        }
    }
    cetak(w.x, w.e)
    ubah s = W { e: b(4), x: 1 }
    cocok s.e { kasus H(d, _) { cetak(panjang(d)) } lainnya { } }
    s.e = b(1)
    cocok &s.e { kasus H(d, k) { cetak(d[0], k.t) } lainnya { } }
    cocok s.e { kasus H(_, k) { s.e = b(3)
        cetak(k.t) } lainnya { } }
    cetak(s.e, s.x)
    cetak(cocok g() { kasus K(k) -> cocok g() { kasus K(q) -> q.t + k.t, lainnya -> "" }, lainnya -> "" })
}"#;

#[test]
fn muatan_boleh_menjadi_hasil_cocok() {
    berjalan(
        "keluar",
        KELUAR,
        r#"3
6k6
305
k3i4hk4a6
2h4i4
2
gk55
gk5
1025N
2
h1hk1
hk1
K1
xyxy
"#,
    );
}

/// Muatan dihitung dari kiri ke kanan; yang sudah dibaca tidak ikut berubah
/// bila muatan berikutnya menulis asalnya.
const URUTAN: &str = r#"enumerasi E { N, T(teks, teks), H(teks, Daftar<teks>) , B([teks; 4], teks)}
struk S { a: teks, b: teks }
fungsi ganti_(s: &ubah S) -> teks { s.a = "baru" + s.b
 kembali "g" + s.b }
fungsi utama() {
    ubah s = "aw" + "al"
    tetap e = E::T(s, jika benar { s = "baru" + s
        "-" } lain { "" })
    cocok e { kasus T(a, b) -> cetak(a, b, s), lainnya { } }
    ubah q = S { a: "q" + "1", b: "r" + "2" }
    tetap f = E::T(q.a, ganti_(&ubah q))
    cocok f { kasus T(a, b) -> cetak(a, b, q.a), lainnya { } }
    q.a = "x" + "yz"
    tetap h = E::H(q.a, jika benar { q.a = q.a + "!"
        ubah d: Daftar<teks> = daftar()
        d.tambah(q.a)
        d } lain { daftar() })
    cocok h { kasus H(a, d) -> cetak(a, d[0], q.a), lainnya { } }
    q.a = "m" + "n"
    tetap b = E::B([q.a, q.b, q.a, "z" + q.a], ganti_(&ubah q))
    cocok b { kasus B(l, t) -> cetak(l[0], l[3], t, q.a), lainnya { } }
    cetak(E::T(q.a, ganti_(&ubah q)) == E::T("x", q.a))
}"#;

#[test]
fn muatan_dihitung_berurutan() {
    berjalan(
        "urutan",
        URUTAN,
        r#"awal-baruawal
q1gr2barur2
xyzxyz!xyz!
mnzmngr2barur2
salah
"#,
    );
}

const ALAT: &str = r#"
struk Rak { nama: teks, isi: Daftar<bil> }
struk Titik { x: bil, y: bil }
enumerasi E { N, A(bil, Daftar<bil>), R(Rak, teks), T(Titik, teks) }
enumerasi Kecil { P(bil8, log), Q }
struk Induk { e: E, n: bil }
fungsi buat() -> E { ubah d: Daftar<bil> = daftar(); d.tambah(4); kembali E::A(1, d) }
fungsi titik(x: bil) -> E { kembali E::T(Titik { x: x, y: 2 }, "t") }
"#;

fn periksa_utuh(nama: &str, isi: &str) -> (bool, String) {
    let f = tulis(KELOMPOK, nama, isi);
    let o = nusa(&["periksa", f.to_str().unwrap()]);
    (o.status.success(), teks(&o.stderr))
}

#[test]
fn kesalahan_ditunjuk_dengan_satu_galat_yang_jelas() {
    // Badan `utama`, sesudah `ALAT`.
    const BADAN: &[(&str, &str)] = &[
        // Muatan yang sudah berpindah tidak dapat dipakai lagi.
        (
            "E0331",
            "tetap e = buat(); cocok e { kasus A(_, d) { cetak(d[0]) } lainnya { } } cocok &e { lainnya { } }",
        ),
        (
            "E0320",
            "tetap e = buat(); untuk i dalam 0..2 { cocok e { kasus A(_, d) { cetak(d[0]) } lainnya { } } }",
        ),
        (
            "E0331",
            "tetap e = buat(); tetap r = &e; cocok e { kasus A(_, d) { cetak(d[0]) } lainnya { } } cocok r { kasus A(n, _) { cetak(n) } lainnya { } }",
        ),
        // Selama muatannya dirujuk, enumerasinya tidak boleh ditulis.
        (
            "E0307",
            "ubah e = buat(); cocok &e { kasus A(_, d) { e = E::N; cetak(d[0]) } lainnya { } }",
        ),
        (
            "E0307",
            "ubah e = titik(1); cocok &e { kasus T(t, _) { e = E::N; cetak(t.x) } lainnya { } }",
        ),
        (
            "E0332",
            "tetap e = buat(); cocok &ubah e { kasus A(_, d) { d.tambah(1) } lainnya { } }",
        ),
        (
            "E0383",
            "tetap e = buat(); cocok &e { kasus A(_, d) { d.tambah(1) } lainnya { } }",
        ),
        (
            "E0301",
            "cocok &buat() { kasus A(_, d) { cetak(d[0]) } lainnya { } }",
        ),
        ("E0306", "cocok buat() { kasus A(n, _) { n = 3 } lainnya { } }"),
        // Pola.
        ("E0305", "cocok buat() { kasus A(a, a) { } lainnya { } }"),
        ("E0390", "cocok buat() { kasus A(a) { cetak(a) } lainnya { } }"),
        (
            "E0390",
            "cocok buat() { kasus A(a, b, c) { cetak(a, c) } lainnya { } }",
        ),
        ("E0390", "cocok buat() { kasus N(a) { cetak(a) } lainnya { } }"),
        ("E0379", "tetap y = cocok 1.5 { kasus A(n, _) -> n, lainnya -> 0 }; cetak(y);"),
        ("E0405", "tetap y = cocok 3 { kasus A(n, _) -> n, lainnya -> 0 }; cetak(y);"),
        // Konstruksi.
        ("E0387", "tetap e = E::A(1);"),
        ("E0387", "tetap e = E::A(1, daftar(), 3);"),
        ("E0387", "tetap e = E::A;"),
        ("E0388", "tetap e = E::N(1);"),
        ("E0303", "tetap e = E::T(Titik { x: 1, y: 2 }, 3);"),
        // Yang memiliki heap tidak dapat disalin keluar dari wadahnya.
        ("E0377", "ubah d: Daftar<E> = daftar(); tetap e = d[0];"),
    ];
    // Program utuh: deklarasi yang salah.
    const DEKLARASI: &[(&str, &str)] = &[
        ("E0386", "enumerasi E { A(&bil) }"),
        ("E0386", "enumerasi E { A(bil, [bil]) }"),
        ("E0386", "enumerasi E { A(kosong) }"),
        ("E0203", "enumerasi E { A(Hantu) }"),
        ("E0203", "enumerasi E { A([bil; 900000000]) }"),
        ("E0203", "enumerasi E { A([bil; 1000000], [bil; 1000000]) }"),
        ("E0204", "enumerasi E { A(E) }"),
        ("E0204", "enumerasi E { A([E; 2]), B(E) }"),
        ("E0206", "enumerasi E { A, A(bil) }"),
        // Hanya meminjam `s`, jadi muatannya tidak dapat berpindah.
        (
            "E0377",
            "enumerasi E { N, A(Daftar<bil>) } struk S { e: E }
fungsi f(s: &S) { cocok s.e { kasus A(d) { cetak(panjang(d)) } lainnya { } } }",
        ),
    ];
    let badan = BADAN
        .iter()
        .map(|(k, b)| (*k, format!("{ALAT}fungsi utama() {{ {b} }}\n")));
    let deklarasi = DEKLARASI
        .iter()
        .map(|(k, d)| (*k, format!("{d}\nfungsi utama() {{ }}\n")));
    let mut salah = Vec::new();
    for (i, (kode, isi)) in badan.chain(deklarasi).enumerate() {
        let (lolos, g) = periksa_utuh(&format!("tolak{i}"), &isi);
        let n = g.matches("galat[").count();
        if lolos || n != 1 || !g.contains(&format!("galat[{kode}]")) {
            salah.push(format!("{kode} {isi}\n{g}"));
        }
    }
    assert!(salah.is_empty(), "{}", salah.join("\n"));
}

#[test]
fn siklus_lewat_struk_dan_enumerasi() {
    // Tanpa varian penutup: enumerasinya ditunjuk sekali, pemakainya tidak.
    let isi = |varian: &str| {
        format!("enumerasi E {{ {varian} }}\nstruk S {{ e: [E; 2] }}\nstruk Luar {{ s: S }}\nfungsi utama() {{ }}\n")
    };
    let (lolos, g) = periksa_utuh("siklus", &isi("A(S)"));
    assert!(!lolos);
    assert_eq!(g.matches("galat[E0204]").count(), 1, "{g}");
    assert_eq!(g.matches("galat[").count(), 1, "{g}");
    let (lolos, g) = periksa_utuh("siklus_sah", &isi("N, A(S)"));
    assert!(lolos, "{g}");
}

#[test]
fn bentuk_yang_sah_diterima_dan_bernilai_benar() {
    const SAH: &[(&str, &str)] = &[
        // Enumerasi yang semua muatannya dapat disalin tidak berpindah.
        ("tetap e = Kecil::P(3, benar); cocok e { kasus P(n, _) -> tulis(n), lainnya { } } cetak(cocok e { kasus P(_, b) -> b, lainnya -> salah });", "3benar"),
        ("tetap a = Kecil::P(3, benar); tetap b = a; cetak(a == b, a != Kecil::Q, a == Kecil::P(3, salah));", "benarbenarsalah"),
        // Yang tidak mengikat muatan heap juga tidak memindahkan.
        ("tetap e = buat(); cocok e { kasus A(n, _) -> tulis(n), lainnya { } } cocok e { kasus A(_, d) -> cetak(d[0]), lainnya { } }", "14"),
        ("tetap e = buat(); cocok e { kasus A -> tulis(\"a\"), lainnya { } } cocok e { kasus A(_, d) -> cetak(d[0]), lainnya { } }", "a4"),
        // Menulis ulang di cabang yang tidak merujuk apa pun.
        ("ubah e = buat(); cocok &e { kasus A(n, _) { e = E::N; tulis(n) } lainnya { } } cetak(e);", "1N"),
        ("ubah e = E::N; cocok &e { kasus A(_, d) -> cetak(d[0]), lainnya -> { e = buat() } } cetak(e);", "A"),
        ("ubah e = buat(); untuk i dalam 0..3 { e = cocok e { kasus A(n, d) -> { ubah b = d; b.tambah(n); E::A(n * 2, b) } lainnya -> e } } cocok &e { kasus A(n, d) -> cetak(n, panjang(d), d[3]), lainnya { } }", "844"),
        // Lewat medan pinjaman: disalin atau dirujuk.
        ("tetap s = Induk { e: titik(7), n: 1 }; tetap r = &s; cocok r.e { kasus T(t, x) -> cetak(t.x, x), lainnya { } }", "7t"),
        ("ubah s = Induk { e: buat(), n: 1 }; cocok &ubah s.e { kasus A(_, d) { d.tambah(s.n); d[0] = 9 } lainnya { } } cocok s.e { kasus A(_, d) -> cetak(d[0], d[1]), lainnya { } }", "91"),
        // Elemen `Daftar` dan larik.
        ("ubah l: Daftar<Kecil> = daftar(); l.tambah(Kecil::P(5, salah)); l.tambah(Kecil::Q); untuk k dalam l { cocok k { kasus P(n, _) -> tulis(n), kasus Q -> cetak(\"q\") } }", "5q"),
        ("ubah l = [Kecil::Q, Kecil::P(1, benar)]; cocok &ubah l[1] { kasus P(_, b) -> tulis(b), lainnya { } } l[0] = l[1]; cetak(l[0] == l[1]);", "benarbenar"),
        // `daftar()` mengikuti tipe muatannya; koma akhir dan `()` boleh.
        ("tetap e = E::A(1, daftar(),); cocok &e { kasus N() { } kasus A(_, d,) -> cetak(panjang(d)), lainnya { } }", "0"),
        // Nilai sementara: sisanya dibuang sesudah `cocok`.
        ("cocok E::R(Rak { nama: \"a\" + \"b\", isi: daftar() }, \"c\") { kasus R(_, t) -> cetak(t), lainnya { } }", "c"),
        ("cetak(cocok buat() { kasus A(n, d) -> n + d[0], lainnya -> 0 });", "5"),
    ];
    let mut isi = String::from(ALAT);
    let (mut utama, mut harap) = (String::new(), String::new());
    for (i, (badan, keluar)) in SAH.iter().enumerate() {
        isi += &format!("fungsi kasus{i}() {{ {badan} }}\n");
        utama += &format!("    tulis(\"{i}: \"); kasus{i}();\n");
        harap += &format!("{i}: {keluar}\n");
    }
    isi += &format!("fungsi utama() {{\n{utama}}}\n");
    berjalan("sah", &isi, &harap);
}

#[test]
fn repl_menampilkan_semua_muatan() {
    let masukan = "\
struk T { x: bil, n: teks }
enumerasi E { N, A(bil, T), D(Daftar<bil>, log), K([bil; 2]) }
E::A(3, T { x: 1, n: \"ab\" })
ubah d: Daftar<bil> = daftar()
d.tambah(4)
ubah f = E::D(d, benar)
cocok &ubah f { kasus D(x, _) { x.tambah(5) } lainnya { } }
f
E::K([1, 2])
cocok f { kasus D(x, b) { cetak(x[1], b) } lainnya { } }
f = E::N
f
";
    let o = jalankan(
        env!("CARGO_BIN_EXE_nusa").as_ref(),
        &["repl"],
        masukan.as_bytes(),
    );
    let k = teks(&o.stdout);
    let k: Vec<&str> = k.lines().filter(|b| !b.starts_with("ok: ")).collect();
    assert_eq!(
        k,
        [
            "A(3, T { x: 1, n: \"ab\" })",
            "D([4, 5], benar)",
            "K([1, 2])",
            "5benar",
            "N"
        ],
        "{}",
        teks(&o.stderr)
    );
}
