//! Fungsi sebagai nilai: closure yang disimpan, diteruskan, dan dikembalikan;
//! closure yang meminjam variabel pemanggilnya; dan `urutkan`.
//!
//! Setiap program sah dijalankan oleh penafsir, biner biasa, dan (bila clang
//! ada) biner ber-AddressSanitizer + LeakSanitizer; ketiganya harus mencetak
//! hal yang sama. Sisanya memeriksa aturan yang ditolak, verifier, dan REPL.

#[path = "umum/mesin.rs"]
mod mesin;

use mesin::{jalankan, nusa, teks, tulis};

const KELOMPOK: &str = "closure";

fn berjalan(nama: &str, isi: &str, harap: &str) {
    mesin::berjalan(KELOMPOK, nama, isi, b"", harap);
}

/// Closure dan nama fungsi disimpan di variabel, struk, larik, `Daftar`, dan
/// muatan varian, lalu dikembalikan dan diteruskan.
#[test]
fn disimpan_dan_dikembalikan() {
    berjalan(
        "dasar",
        r#"struk Tombol { nama: teks, klik: fungsi(bil) -> bil }
enumerasi Aksi { Diam, Jalan(fungsi(bil) -> bil) }
fungsi ganda(x: bil) -> bil { kembali x * 2 }
fungsi id<T>(x: T) -> T { kembali x }
fungsi terap(f: fungsi(bil) -> bil, x: bil) -> bil { kembali f(x) }
fungsi peta<T, U>(d: &Daftar<T>, f: &fungsi(T) -> U) -> Daftar<U> {
    ubah h: Daftar<U> = daftar()
    untuk x dalam d { h.tambah(f(x)) }
    kembali h
}
fungsi setiap(d: &Daftar<bil>, f: &ubah fungsi(bil)) { untuk x dalam d { f(x) } }
fungsi dua_kali(d: &Daftar<bil>, f: &ubah fungsi(bil)) { setiap(d, f); setiap(d, f) }
fungsi penambah(n: bil) -> fungsi(bil) -> bil { kembali |x| x + n }
fungsi utama() {
    tetap f = |x: bil| x + 1
    cetak(f(1), " ", terap(f, 2), " ", terap(ganda, 3), " ", terap(|x| x * x, 4))
    tetap g = penambah(10)
    cetak(g(5), " ", penambah(1)(2))
    ubah d: Daftar<bil> = daftar()
    d.tambah(3); d.tambah(1); d.tambah(2)
    d.urutkan(|a, b| a < b)
    d.urutkan(|a, b| b < a)
    d.urutkan()
    ubah jumlah = 0
    setiap(&d, |x| jumlah += x)
    dua_kali(&d, |x| { jika x > 1 { jumlah += x } })
    dua_kali(&d, |x| jika x > 1 { jumlah += x } lain { jumlah -= 1 })
    cetak(jumlah)
    tetap batas = 1
    tetap e = peta(&d, |x| x > batas)
    tetap s = peta(&d, |x| "n{x}")
    tetap h = peta(&d, ganda)
    tetap i = peta(&d, id)
    cetak(e[0], s[1], h[2], i[0])
    tetap t = Tombol { nama: "a", klik: |x| x + jumlah }
    cetak(t.klik(3))
    ubah semua: Daftar<fungsi(bil) -> bil> = daftar()
    semua.tambah(f); semua.tambah(ganda); semua.tambah(|x| x - batas)
    untuk k dalam semua { cetak(k(5)) }
    cetak(semua[1](7))
    tetap a = Aksi::Jalan(ganda)
    cocok a { kasus Jalan(k) -> cetak(k(4)) kasus Diam -> cetak("diam") }
    tetap milik: Daftar<bil> = daftar()
    tetap p = || milik.panjang()
    cetak(p())
    tetap gabung = |a: teks, b: teks| -> teks { kembali a + b }
    cetak(gabung("x", "y"))
    tetap tanda = |x: bil| { jika x < 0 { kembali "neg" } "pos" }
    cetak(tanda(0 - 1), tanda(1))
}
"#,
        "\
2 3 6 16\n\
15 3\n\
24\n\
salahn261\n\
27\n\
6\n\
10\n\
4\n\
14\n\
8\n\
0\n\
xy\n\
negpos\n",
    );
    berjalan(
        "wadah",
        r#"enumerasi Pohon { Daun, Simpul(Pohon, bil, Pohon) }
struk Simpan { d: Daftar<fungsi(bil) -> bil>, nama: teks }
fungsi rantai(n: bil) -> fungsi(bil) -> bil {
    ubah f: fungsi(bil) -> bil = |x| x
    untuk i dalam 0..n { tetap g = f; f = |x| g(x + 0) + 1 }
    kembali f
}
fungsi buat(d: Daftar<teks>) -> fungsi(bil) -> teks { kembali |i| d[i] }
fungsi buat_pohon(n: bil) -> Pohon { jika n == 0 { kembali Pohon::Daun } kembali Pohon::Simpul(buat_pohon(n - 1), n, Pohon::Daun) }
fungsi tinggi(p: &Pohon) -> bil { cocok p { kasus Daun -> { kembali 0 } kasus Simpul(a, _, _) -> { kembali tinggi(a) + 1 } } }
fungsi panggil(f: fungsi() -> bil) -> bil { kembali f() }
fungsi cari(f: &fungsi(bil) -> log, d: &Daftar<bil>) -> bil { untuk x dalam d { jika f(x) { kembali x } } kembali 0 - 1 }
fungsi utama() {
    cetak(rantai(1000)(1))
    ubah d: Daftar<teks> = daftar(); d.tambah("a" + "1"); d.tambah("b" + "2")
    tetap f = buat(d)
    cetak(f(0), f(1), f(0))
    tetap p = buat_pohon(5)
    cetak(panggil(|| tinggi(&p)))
    ubah s = Simpan { d: daftar(), nama: "x" + "y" }
    s.d.tambah(rantai(3)); s.d.tambah(|x| x * 3)
    cetak(s.d[0](1) + s.d[1](2))
    tetap s2 = s
    cetak(s2.d[0](1))
    ubah e: Daftar<bil> = daftar(); untuk i dalam 0..5 { e.tambah(i * i) }
    cetak(cari(|x| x > 3, &e), cari(|x| x > 100, &e))
    ubah kumpulan: Daftar<fungsi() -> teks> = daftar()
    untuk i dalam 0..3 { tetap nama = "k{i}"; kumpulan.tambah(|| nama + nama) }
    untuk k dalam kumpulan { cetak(k()) }
    ubah h: fungsi() -> teks = kumpulan[1]
    kumpulan = daftar()
    cetak(h())
    h = kumpulan_baru("q" + "r")
    cetak(h())
    tetap larik = [h, h]
    cetak(larik[1]())
    ubah hitung = 0
    ulangi(3, || { ulangi(2, || { hitung += 1 }); hitung += 10 })
    cetak(hitung)
    tetap banding = |a: Daftar<bil>| { ubah x = a; x.tambah(1); x.panjang() }
    cetak(banding(e))
}
fungsi kumpulan_baru(t: teks) -> fungsi() -> teks { kembali jika t.panjang() > 1 { || t } lain { || "kosong" } }
fungsi ulangi(n: bil, f: &ubah fungsi()) { untuk i dalam 0..n { f() } }
"#,
        "\
1001\n\
a1b2a1\n\
5\n\
10\n\
4\n\
4-1\n\
k0k0\n\
k1k1\n\
k2k2\n\
k1k1\n\
qr\n\
qr\n\
36\n\
6\n",
    );
    berjalan(
        "cabang",
        r#"// Percabangan yang menghasilkan fungsi; muatan enumerasi; tukar; keluarkan.
enumerasi Mungkin<T> { Ada(T), Kosong }
fungsi pilih(op: teks) -> Mungkin<fungsi(bil, bil) -> bil> {
    kembali cocok op {
        kasus "+" -> Mungkin::Ada(|a, b| a + b)
        kasus "-" -> Mungkin::Ada(|a, b| a - b)
        lainnya -> Mungkin::Kosong
    }
}
fungsi akhir(d: &ubah Daftar<fungsi() -> teks>) -> fungsi() -> teks { kembali d.keluarkan() }
fungsi pakai(r: &ubah Daftar<teks>, f: &ubah fungsi(&ubah Daftar<teks>)) { f(r); f(r) }
fungsi beri(f: &fungsi(Daftar<teks>) -> Daftar<teks>, d: Daftar<teks>) -> Daftar<teks> { kembali f(d) }
fungsi utama() {
    untuk o dalam ["+", "-", "?"] {
        cocok pilih(o) { kasus Ada(f) -> cetak(o, f(7, 5)) kasus Kosong -> cetak("tak ada ", o) }
    }
    ubah d: Daftar<fungsi() -> teks> = daftar()
    untuk i dalam 0..4 { tetap s = "s{i}"; d.tambah(|| s) }
    d.tukar(0, 3); d.hapus(1)
    cetak(d[0](), akhir(&ubah d)(), d.panjang())
    d[0] = || "baru" + "!"
    cetak(d[0]())
    d.urutkan(|a, b| a() < b())
    cetak(d[0](), d[1]())
    ubah f = d[0]
    f = f
    f = d[1]
    d = daftar()
    cetak(f())
    ubah t: Daftar<teks> = daftar()
    ubah n = 0
    pakai(&ubah t, |r| { n += 1; r.tambah("n{n}") })
    cetak(t.panjang(), t[1])
    tetap u = beri(|x| { ubah y = x; y.tambah("akhir"); y }, t)
    cetak(u.panjang(), u[2])
    tetap g = jika n > 1 { |x: bil| x + n } lain { |x: bil| x }
    cetak(g(1))
    tetap h = cocok n { kasus 2 -> |x: bil| "dua{x}" lainnya -> |x: bil| "lain" }
    cetak(h(1))
}
"#,
        "\
+12\n\
-2\n\
tak ada ?\n\
s3s02\n\
baru!\n\
baru!s2\n\
s2\n\
2n2\n\
3akhir\n\
3\n\
dua1\n",
    );
    berjalan(
        "sudut",
        r#"struk Hampa {}
struk Dua { f: fungsi(bil) -> bil, g: fungsi() }
struk Isi { a: [fungsi(bil) -> bil; 3], h: Hampa }
fungsi isi_ulang(f: fungsi(bil) -> bil) -> [fungsi(bil) -> bil; 4] { kembali [f; 4] }
fungsi pilih<T>(k: log, a: T, b: T) -> T { jika k { kembali a } kembali b }
fungsi buat<T>(x: T) -> fungsi() -> T { kembali || x }
fungsi hitung<T>(d: &Daftar<T>, f: &fungsi(&T) -> log) -> bil { ubah n = 0; untuk i dalam 0..d.panjang() { jika f(&d[i]) { n += 1 } } kembali n }
fungsi utama() {
    tetap s = "a" + "b"
    tetap a = isi_ulang(|x| x + s.panjang())
    cetak(a[0](1) + a[3](2))
    ubah b = [a[1], |x| x * 2]
    b[0] = b[1]; cetak(b[0](4))
    tetap h = Hampa {}
    tetap i = Isi { h: h, a: [a[0]; 3] }
    cetak(i.a[2](5))
    tetap k: fungsi() -> Hampa = || h
    ubah kk = k(); kk = k()
    cetak(pilih(benar, |x: bil| x + 1, |x: bil| x)(1))
    cetak(buat(s)(), buat(3)(), buat([1, 2])()[1], buat(a)()[0](0))
    ubah d: Daftar<Daftar<bil>> = daftar(); ubah z: Daftar<bil> = daftar(); z.tambah(1); d.tambah(z); d.tambah(daftar())
    cetak(hitung(&d, |x| x.panjang() == 0))
    tetap du = Dua { g: || cetak("g", s), f: |x| x }
    (du.g)(); du.g()
    ubah n = 5
    tetap foto = || n
    n = 6
    cetak(foto(), n)
    selama benar { tetap p = || s; jika p().panjang() == 2 { cetak("keluar"); henti } }
    tetap rek = |x: bil| { ubah r = 0; untuk i dalam 0..x { jika i == 2 { lanjut } r += i } r }
    cetak(rek(5))
    tetap c8: fungsi(nat8, bil8, huruf, log, pecah, bil32) -> teks = |a, b, c, d, e, f| "{a}{b}{c}{d}{e}{f}"
    cetak(c8(255, -128, 'q', benar, 1.5, -7))
}
"#,
        "\
7\n\
8\n\
7\n\
2\n\
ab322\n\
1\n\
gab\n\
gab\n\
56\n\
keluar\n\
8\n\
255-128qbenar1.5-7\n",
    );
}

/// Closure yang dipinjamkan membaca dan mengubah variabel pemanggilnya di
/// tempat, juga dari closure di dalam closure.
#[test]
fn meminjam_variabel_pemanggil() {
    berjalan(
        "pinjam",
        r#"// Pinjaman: tangkapan &x dan &ubah x dari parameter, medan, elemen; closure bersarang.
struk Akun { nama: teks, saldo: bil, log_: Daftar<teks> }
fungsi tiap(d: &Daftar<bil>, f: &ubah fungsi(bil)) { untuk x dalam d { f(x) } }
fungsi catat(a: &ubah Akun, d: &Daftar<bil>) -> bil {
    ubah total = 0
    tiap(d, |x| {
        a.saldo += x
        a.log_.tambah("{a.nama}:{x}")
        tiap(d, |y| total += y * x)
    })
    kembali total
}
fungsi dua(f: &ubah fungsi(bil), g: &fungsi() -> bil) { f(g()); f(g() + 1) }
fungsi lewat(f: &ubah fungsi(bil), n: bil) { jika n > 0 { f(n); lewat(f, n - 1) } }
fungsi lewat2(f: &ubah fungsi(bil), n: bil) { jika n > 0 { lewat2(|x| { f(x); f(x * 10) }, n - 1) } lain { f(1) } }
fungsi utama() {
    ubah a = Akun { nama: "A" + "z", saldo: 10, log_: daftar() }
    ubah d: Daftar<bil> = daftar(); d.tambah(2); d.tambah(3)
    cetak(catat(&ubah a, &d), " ", a.saldo, " ", a.log_[1])
    tetap k = 5
    ubah j = 0
    dua(|x| j += x, || k * 2)
    cetak(j)
    lewat(|x| j += x, 10); cetak(j)
    j = 0
    ubah kali = 0
    lewat2(|x| { j += x; kali += 1 }, 8); cetak(j, " ", kali)
    tetap dd = a_daftar(); tiap(&dd, |x| a.saldo -= x); cetak(a.saldo)
    tiap(&d, |x| { a.nama = a.nama + "{x}"; a.log_ = daftar() })
    cetak(a.nama, a.log_.panjang())
    ubah la = [1, 2, 3]
    tiap(&d, |x| la[x - 1] = la[0] + x); cetak(la[0], la[1], la[2])
    ubah tt = ""
    untuk i dalam 0..3 { ubah lok = "l{i}"; tiap(&d, |x| { lok = lok + "."; tt = lok }) ; tulis(lok, tt) } cetak("")
}
fungsi a_daftar() -> Daftar<bil> { ubah d: Daftar<bil> = daftar(); d.tambah(1); d.tambah(4); kembali d }
"#,
        "\
25 15 Az:3\n\
21\n\
76\n\
214358881 256\n\
10\n\
Az230\n\
134\n\
l0..l0..l1..l1..l2..l2..\n",
    );
    berjalan(
        "lipat",
        r#"struk P { nama: teks, umur: bil }
enumerasi Pohon { Daun, Simpul(Pohon, bil, Pohon) }
fungsi ulangi(n: bil, f: &ubah fungsi()) { untuk i dalam 0..n { f() } }
fungsi lipat<T, U>(d: &Daftar<T>, awal: U, f: &ubah fungsi(U, &T) -> U) -> U {
    ubah h = awal
    untuk x dalam d { h = f(h, &x) }
    kembali h
}
fungsi hitung(p: &Pohon, f: &ubah fungsi(bil)) {
    cocok p { kasus Daun -> {} kasus Simpul(a, n, b) -> { hitung(a, f); f(n); hitung(b, f) } }
}
fungsi gabung(f: fungsi(bil) -> bil, g: fungsi(bil) -> bil) -> fungsi(bil) -> bil { kembali |x| g(f(x)) }
fungsi isi(d: &ubah Daftar<bil>, n: bil) { ulangi(n, || d.tambah(d.panjang())) }
fungsi utama() {
    ubah d: Daftar<P> = daftar()
    d.tambah(P { nama: "c", umur: 3 }); d.tambah(P { nama: "a", umur: 1 }); d.tambah(P { nama: "b", umur: 3 })
    d.urutkan(|a, b| a.umur < b.umur)
    untuk p dalam &d { cetak(p.nama, p.umur) }
    ubah banding = 0
    d.urutkan(|a, b| { banding += 1; a.nama < b.nama })
    untuk p dalam &d { cetak(p.nama, p.umur) }
    cetak(banding)
    ubah n = 0
    ulangi(5, || n += 2)
    ulangi(3, || ulangi(2, || n += 1))
    cetak(n)
    ubah e: Daftar<bil> = daftar()
    isi(&ubah e, 4)
    cetak(lipat(&e, 0, |a, x| a * 10 + x))
    tetap p = Pohon::Simpul(Pohon::Simpul(Pohon::Daun, 1, Pohon::Daun), 2, Pohon::Daun)
    ubah s = 0
    hitung(&p, |x| s = s * 10 + x)
    cetak(s)
    ubah f: fungsi(bil) -> bil = |x| x
    untuk i dalam 0..200000 { tetap g = f; f = |x| x + 1; jika i % 2 == 0 { f = g } }
    untuk i dalam 0..1000 { tetap g = f; f = |x| g(x) + 1 }
    cetak(f(0))
    cetak(gabung(|x| x + 1, |x| x * 2)(5))
    ubah l: [bil; 3] = [3, 1, 2]
    ulangi(2, || l[0] += 1)
    tetap salin_l = |i: bil| l[i]
    l[0] = 100
    cetak(salin_l(0), " ", l[0])
    ubah w: Daftar<teks> = daftar()
    w.tambah("zeta"); w.tambah("alfa"); w.tambah("beta"); w.urutkan()
    cetak(w.gabung(","))
    ubah q: Daftar<pecah> = daftar(); q.tambah(2.5); q.tambah(0.0 - 1.0); q.urutkan(); cetak(q[0])
}
"#,
        "\
a1\n\
c3\n\
b3\n\
a1\n\
b3\n\
c3\n\
4\n\
16\n\
123\n\
12\n\
1001\n\
12\n\
5 100\n\
alfa,beta,zeta\n\
-1\n",
    );
    berjalan(
        "agregat",
        r#"// Closure di dalam struk besar, larik besar tertangkap, kembalian lewat closure, enumerasi bermuatan.
struk Besar { a: [bil; 50], n: teks }
enumerasi Bentuk { Titik, Kotak(bil, teks), Dalam(Besar) }
struk Alat { b: Besar, f: fungsi(Besar) -> Bentuk, e: Bentuk }
fungsi jalan(f: &fungsi() -> Besar) -> Besar { kembali f() }
fungsi beda(a: &Alat) -> bil { cocok (a.f)(a.b) { kasus Dalam(b) -> { kembali b.a[1] + b.n.panjang() } lainnya -> { kembali 0 } } }
fungsi beri(x: Bentuk) -> teks { kembali cocok x { kasus Titik -> "titik" kasus Kotak(n, t) -> "{n}{t}" kasus Dalam(b) -> b.n } }
fungsi peta(d: Daftar<Besar>, f: &fungsi(Besar) -> Besar) -> Daftar<Besar> { ubah h: Daftar<Besar> = daftar(); untuk x dalam d { h.tambah(f(x)) } kembali h }
fungsi ubahlah(f: &ubah fungsi(Besar)) { ubah b = Besar { a: [3; 50], n: "u" + "v" }; f(b); b.a[2] = 77; f(b) }
fungsi utama() {
    ubah b = Besar { a: [1; 50], n: "nn" + "x" }
    b.a[1] = 5
    tetap c = b
    tetap g: fungsi() -> Besar = || c
    cetak(g().a[1], g().n)
    cetak(jalan(|| b).n, jalan(g).a[3])
    tetap al = Alat { f: |x| Bentuk::Dalam(x), b: c, e: Bentuk::Kotak(3, "q" + "r") }
    cetak(beda(&al))
    tetap t = al.e
    tetap h: fungsi() -> Bentuk = || t
    cetak(beri(h()), beri(h()))
    ubah d: Daftar<Besar> = daftar(); d.tambah(b); d.tambah(c)
    tetap p = peta(d, |x| { ubah y = x; y.a[0] = y.a[0] + c.a[1]; y.n = x.n + x.n; y })
    cetak(p[0].a[0], p[1].n, p.panjang())
    ubah s = 0
    ubahlah(|x| { s += x.a[2]; b = x })
    cetak(s, b.a[2], b.n)
    ubah w: Daftar<Bentuk> = daftar(); w.tambah(h()); w.tambah(Bentuk::Titik); w.tambah(Bentuk::Dalam(b))
    w.urutkan(|a, b| beri(a) < beri(b))
    untuk x dalam &w { tulis(beri(x), " ") } cetak("")
    ubah m = [Bentuk::Titik, h()]
    tetap ff: fungsi(bil) -> Bentuk = |i| m[i]
    m[1] = Bentuk::Titik
    cetak(beri(ff(1)), beri(m[1]))
}
"#,
        "\
5nnx\n\
nnx1\n\
8\n\
3qr3qr\n\
6nnxnnx2\n\
8077uv\n\
3qr titik uv \n\
3qrtitik\n",
    );
}

/// Argumen dan medan dihitung menurut urutan ditulis, closure paling akhir;
/// nilai yang sudah dikirim tidak ikut berubah.
#[test]
fn urutan_menghitung() {
    berjalan(
        "urutan",
        r#"fungsi catat(x: teks) -> bil { tulis(x, " "); kembali x.panjang() }
fungsi f3(g: &ubah fungsi() -> bil, x: bil, y: bil) -> bil { cetak("f3 ", x, y); kembali g() + x + y }
fungsi buat(s: teks) -> fungsi(bil, bil) -> bil { tulis("buat ", s, " "); kembali |a, b| a * b }
fungsi utama() {
    ubah n = 0
    cetak(f3(|| { n += 1; catat("g") }, catat("aa"), catat("bbb")), n)
    cetak(buat("p")(catat("x"), catat("yy")))
    ubah d: Daftar<fungsi(bil) -> bil> = daftar()
    d.tambah(|x| x + 1)
    cetak(d[catat("") ](catat("abc")))
    cetak(f3(|| { n += 10; n }, n, n), n)
    jika f3(|| n, 1, 2) > 3 dan f3(|| 1, 1, 1) == 3 { cetak("ya") }
    selama f3(|| { n += 1; n }, 0, 0) < 16 { cetak("putar ", n) }
    cetak("{f3(|| 5, 1, 1)} dan {(|x: bil| x)(4)}")
}
"#,
        "\
aa bbb f3 23\n\
g 61\n\
buat p x yy 2\n\
\x20abc 4\n\
f3 11\n\
1311\n\
f3 12\n\
f3 11\n\
ya\n\
f3 00\n\
putar 12\n\
f3 00\n\
putar 13\n\
f3 00\n\
putar 14\n\
f3 00\n\
putar 15\n\
f3 00\n\
f3 11\n\
7 dan 4\n",
    );
    berjalan(
        "cuplikan",
        r#"struk Besar { a: [bil; 20], t: teks }
struk Orang { nama: teks, umur: bil32, bobot: pecah }
enumerasi Aksi { Diam, Satu(fungsi(teks) -> teks), Dua(fungsi(bil) -> bil, Daftar<teks>) }
fungsi terap(f: &fungsi(Besar) -> Besar, b: Besar) -> Besar { kembali f(b) }
fungsi ubah_dua(f: &ubah fungsi(bil), x: teks) -> teks { f(1); f(2); kembali x }
fungsi pakai(b: Besar, f: &ubah fungsi()) -> bil { f(); kembali b.a[0] }
fungsi ganda(x: bil) -> bil { kembali x * 2 }
fungsi terap_ref(f: &(fungsi(bil) -> bil)) -> bil { kembali f(21) }
fungsi ganti(f: &ubah (fungsi(bil) -> bil), g: fungsi(bil) -> bil) { f = g }
fungsi utama() {
    ubah b = Besar { a: [0; 20], t: "a" + "b" }
    tetap k = 7
    tetap c = terap(|x| { ubah y = x; y.a[3] = k; y.t = y.t + "!"; y }, b)
    cetak(c.a[3], c.t, b.a[3], b.t)
    // x dibaca lalu diubah closure pada panggilan yang sama
    cetak(pakai(b, || b.a[0] = 99), b.a[0])
    ubah s = "s" + "0"
    cetak(ubah_dua(|i| s = s + "{i}", s), s)
    ubah t = [s, s + "x"]
    cetak(ubah_dua(|i| t[1] = t[0] + "{i}", t[1]), t[1])
    ubah f: fungsi(bil) -> bil = ganda
    cetak(terap_ref(&f))
    ganti(&ubah f, |x| x + k)
    cetak(f(1), terap_ref(&f))
    ubah aksi: Daftar<Aksi> = daftar()
    aksi.tambah(Aksi::Diam)
    aksi.tambah(Aksi::Satu(|x| x + s))
    ubah isi: Daftar<teks> = daftar(); isi.tambah(s + "z")
    aksi.tambah(Aksi::Dua(|x| x * k, isi))
    untuk a dalam &aksi {
        cocok a {
            kasus Diam -> cetak("diam")
            kasus Satu(g) -> cetak(g("p" + "q"))
            kasus Dua(g, d) -> cetak(g(3), d[0])
        }
    }
    ubah o: Daftar<Orang> = daftar()
    untuk i dalam 0..37 { o.tambah(Orang { nama: "n{i * 7919 % 37}", umur: (i % 5) sebagai bil32, bobot: 1.0 }) }
    o.urutkan(|a, b| a.nama < b.nama)
    ubah banyak = 0
    o.urutkan(|a, b| { banyak += 1; a.umur < b.umur })
    untuk p dalam &o { tulis(p.nama, ":", p.umur, " ") }
    cetak(banyak)
}
"#,
        "\
7ab!0ab\n\
099\n\
s0s012\n\
s012xs0122\n\
42\n\
828\n\
diam\n\
pqs012\n\
21s012z\n\
n0:0 n10:0 n15:0 n20:0 n25:0 n30:0 n35:0 n5:0 n1:1 n11:1 n16:1 n21:1 n26:1 n31:1 n36:1 n6:1 n12:2 n17:2 n2:2 n22:2 n27:2 n32:2 n7:2 n13:3 n18:3 n23:3 n28:3 n3:3 n33:3 n8:3 n14:4 n19:4 n24:4 n29:4 n34:4 n4:4 n9:4 171\n",
    );
    berjalan(
        "medan",
        r#"struk S { b: Daftar<bil>, a: bil }
struk T { b: S, a: bil }
fungsi utama() {
    ubah d: Daftar<bil> = daftar(); d.tambah(4); d.tambah(5)
    tetap s = S { a: d.panjang(), b: d }
    cetak(s.a, s.b.panjang())
    tetap t = T { a: s.b[1], b: s }
    cetak(t.a, t.b.a)
}
"#,
        "\
22\n\
52\n",
    );
}

/// Tipe parameter closure dan isi parameter generik disimpulkan dari tempat
/// pakainya.
#[test]
fn penyimpulan_tipe() {
    berjalan(
        "generik",
        r#"// Medan lewat pinjaman, elemen, alias, dan generik.
jenis Uji = fungsi(bil) -> log
struk Kotak<T> { isi: T, peta: fungsi(T) -> T }
struk Mesin { langkah: Daftar<fungsi(bil) -> bil>, nama: teks }
fungsi terapkan<T>(k: &Kotak<T>) -> T { kembali k.peta(k.isi) }
fungsi saring<T>(d: &Daftar<T>, f: &fungsi(T) -> log) -> Daftar<T> { ubah h: Daftar<T> = daftar(); untuk x dalam d { jika f(x) { h.tambah(x) } } kembali h }
fungsi jalankan(m: &Mesin, x: bil) -> bil { ubah h = x; untuk f dalam &m.langkah { h = f(h) } kembali h + m.langkah[0](0) }
fungsi semua(d: [bil], f: Uji) -> log { untuk x dalam d { jika bukan f(x) { kembali salah } } kembali benar }
fungsi banding<T>(a: T, b: T, f: &fungsi(T, T) -> log) -> T { kembali jika f(a, b) { a } lain { b } }
fungsi komposisi<A, B, C>(f: fungsi(A) -> B, g: fungsi(B) -> C) -> fungsi(A) -> C { kembali |x| g(f(x)) }
fungsi id<T>(x: T) -> T { kembali x }
fungsi teks_dari(x: bil) -> teks { kembali "<{x}>" }
fungsi utama() {
    tetap k = Kotak { isi: "a" + "b", peta: |x: teks| x + x }
    cetak(terapkan(&k), k.peta("z"))
    tetap k2 = Kotak { isi: 5, peta: id }
    cetak(terapkan(&k2))
    ubah d: Daftar<teks> = daftar(); d.tambah("satu"); d.tambah("dua" + ""); d.tambah("tiga")
    tetap n = 3
    untuk x dalam saring(&d, |x| x.panjang() > n) { tulis(x, " ") } cetak("")
    ubah m = Mesin { langkah: daftar(), nama: "m" }
    untuk i dalam 1..4 { m.langkah.tambah(|x| x * 10 + i) }
    cetak(jalankan(&m, 0))
    cetak(semua([1, 2], |x| x > 0), semua([1, 0 - 2], |x| x > 0))
    cetak(banding("x", "y" + "y", |a, b| a.panjang() > b.panjang()))
    cetak(komposisi(teks_dari, |t: teks| t.panjang())(12345))
    cetak(komposisi(|x: bil| x + 1, teks_dari)(1))
    cetak((|x: nat8| x + (250 sebagai nat8))(5 sebagai nat8))
    tetap luber = |x: nat8| x + (250 sebagai nat8)
    cetak(luber(5 sebagai nat8))
}
"#,
        "\
ababzz\n\
5\n\
satu tiga \n\
124\n\
benarsalah\n\
yy\n\
7\n\
<2>\n\
255\n\
255\n",
    );
    berjalan(
        "literal",
        r#"struk Kotak<T> { peta: fungsi(T) -> T, isi: T }
enumerasi E<T> { A(fungsi(T) -> T, T), B }
fungsi id<T>(x: T) -> T { kembali x }
fungsi utama() {
    tetap a = Kotak { isi: 5, peta: id }
    tetap b = Kotak { peta: id, isi: 5 }
    tetap c = Kotak { isi: 5, peta: |x| x + 1 }
    tetap d = Kotak { peta: |x| x + 1, isi: 5 }
    cetak((a.peta)(1), (b.peta)(1), c.peta(2), d.peta(3))
    cocok E::A(id, 4) { kasus A(f, x) -> cetak(f(x)) kasus B -> {} }
    cocok E::A(|x| x * 2, 4) { kasus A(f, x) -> cetak(f(x)) kasus B -> {} }
}
"#,
        "\
1134\n\
4\n\
8\n",
    );
}

/// Pembangkit bilangan yang sama di Rust dan di program Nusa.
fn acak(n: usize, benih: i64) -> Vec<i64> {
    let mut x = benih;
    let mut maju = || {
        x = (x * 1103515245 + 12345) % 2147483648;
        x / 65536
    };
    (0..n).map(|_| maju()).collect()
}

/// Rujukan `urutkan`: hasilnya dan banyaknya perbandingan.
fn urut_gabung<T: Clone>(d: &[T], kurang: impl Fn(&T, &T) -> bool) -> (Vec<T>, usize) {
    let (mut a, mut banyak, mut lebar) = (d.to_vec(), 0, 1);
    while lebar < a.len() {
        let mut b = Vec::new();
        for ruas in a.chunks(2 * lebar) {
            let (p, q) = ruas.split_at(lebar.min(ruas.len()));
            let (mut p, mut q) = (p.to_vec(), q.to_vec());
            banyak += !q.is_empty() as usize;
            if !q.is_empty() && kurang(&q[0], &p[p.len() - 1]) {
                while !p.is_empty() && !q.is_empty() {
                    banyak += 1;
                    let dari = if kurang(&q[0], &p[0]) { &mut q } else { &mut p };
                    b.push(dari.remove(0));
                }
            }
            b.append(&mut p);
            b.append(&mut q);
        }
        a = b;
        lebar *= 2;
    }
    (a, banyak)
}

fn deret<T: ToString>(d: &[T]) -> String {
    d.iter().map(|x| x.to_string() + " ").collect::<String>() + "\n"
}

/// `urutkan` untuk segala panjang dan tipe elemen, dengan dan tanpa pembanding:
/// terurut, stabil, dan memanggil pembandingnya sebanyak yang diharapkan.
#[test]
fn urutkan_sesuai_rujukan() {
    const TIPE: [&str; 6] = ["bil", "bil8", "bil32", "nat", "nat8", "pecah"];
    let mut isi = String::from(
        "\
struk Titik { k: bil, i: bil, sisa: [bil; 9] }
struk Nama { n: teks, d: Daftar<bil> }
fungsi acak(n: bil, benih: bil) -> Daftar<bil> {
    ubah x = benih
    ubah d: Daftar<bil> = daftar()
    untuk i dalam 0..n { x = (x * 1103515245 + 12345) % 2147483648; d.tambah(x / 65536) }
    kembali d
}
fungsi tampil<T>(d: &Daftar<T>, f: &fungsi(&T) -> teks) {
    untuk i dalam 0..d.panjang() { tulis(f(&d[i]), \" \") }
    cetak(\"\")
}
fungsi uji(n: bil, benih: bil) {
    tetap a = acak(n, benih)
    ubah c = 0
",
    );
    for t in TIPE {
        isi += &format!(
            "    ubah d_{t}: Daftar<{t}> = daftar()
    untuk x dalam &a {{ d_{t}.tambah((x % 101) sebagai {t}) }}
    d_{t}.urutkan(); tampil(&d_{t}, |x| x sebagai teks)
    d_{t}.urutkan(|a, b| b < a); tampil(&d_{t}, |x| x sebagai teks)
"
        );
    }
    isi += "    ubah t: Daftar<teks> = daftar()
    untuk x dalam &a { t.tambah(\"t{x % 1000}\") }
    t.urutkan(); tampil(&t, |x| x)
    t.urutkan(|a, b| { c += 1; a.panjang() < b.panjang() }); tampil(&t, |x| x)
    ubah s: Daftar<Titik> = daftar()
    untuk x dalam &a { s.tambah(Titik { k: x % 7, i: s.panjang(), sisa: [x; 9] }) }
    s.urutkan(|a, b| { c += 1; a.k < b.k }); tampil(&s, |x| \"{x.k}:{x.i}:{x.sisa[8]}\")
    ubah m: Daftar<Nama> = daftar()
    untuk x dalam &a { ubah d: Daftar<bil> = daftar(); d.tambah(x); m.tambah(Nama { n: \"n{x % 5}\", d: d }) }
    m.urutkan(|a, b| { c += 1; a.n < b.n }); tampil(&m, |x| \"{x.n}:{x.d[0]}\")
    ubah aneh = a
    aneh.urutkan(|a, b| { c += 1; (a * 3 + b) % 5 < 3 }); tampil(&aneh, |x| \"{x}\")
    aneh.urutkan(|_, _| { c += 1; benar }); tampil(&aneh, |x| \"{x}\")
    cetak(c)
}
fungsi utama() {
";
    let mut harap = String::new();
    for (n, benih) in [
        (0, 1),
        (1, 1),
        (2, 5),
        (3, 9),
        (7, 4),
        (12, 3),
        (13, 3),
        (25, 8),
        (64, 7),
        (200, 6),
    ] {
        isi += &format!("    uji({n}, {benih})\n");
        let a = acak(n, benih);
        let mut kecil: Vec<i64> = a.iter().map(|x| x % 101).collect();
        kecil.sort();
        let turun: Vec<i64> = kecil.iter().rev().copied().collect();
        for _ in TIPE {
            harap += &deret(&kecil);
            harap += &deret(&turun);
        }
        let mut t: Vec<String> = a.iter().map(|x| format!("t{}", x % 1000)).collect();
        t.sort();
        harap += &deret(&t);
        let (t, mut banyak) = urut_gabung(&t, |a, b| a.len() < b.len());
        harap += &deret(&t);
        let s: Vec<(i64, usize, i64)> = a.iter().enumerate().map(|(i, x)| (x % 7, i, *x)).collect();
        let (urut, c) = urut_gabung(&s, |a, b| a.0 < b.0);
        let mut stabil = s;
        stabil.sort_by_key(|x| x.0);
        assert_eq!(urut, stabil);
        harap += &deret(
            &urut
                .iter()
                .map(|(k, i, x)| format!("{k}:{i}:{x}"))
                .collect::<Vec<_>>(),
        );
        banyak += c;
        let m: Vec<(i64, i64)> = a.iter().map(|x| (x % 5, *x)).collect();
        let (m, c) = urut_gabung(&m, |a, b| a.0 < b.0);
        harap += &deret(
            &m.iter()
                .map(|(k, x)| format!("n{k}:{x}"))
                .collect::<Vec<_>>(),
        );
        banyak += c;
        let (aneh, c) = urut_gabung(&a, |a, b| (a * 3 + b) % 5 < 3);
        harap += &deret(&aneh);
        banyak += c;
        let (aneh, c) = urut_gabung(&aneh, |_, _| true);
        harap += &deret(&aneh);
        harap += &format!("{}\n", banyak + c);
    }
    berjalan("urutkan", &(isi + "}\n"), &harap);
}

/// NaN tidak punya urutan dan bilangan di ujung jangkauan tidak boleh meluap;
/// semua mesin tetap sepakat.
#[test]
fn urutkan_nilai_ujung() {
    berjalan(
        "ujung",
        "\
fungsi utama() {
    ubah n: Daftar<nat> = daftar()
    tetap atas = (9223372036854775807 sebagai nat) * 2 + 1
    n.tambah(atas); n.tambah(0); n.tambah(atas - 1); n.tambah(1)
    n.urutkan(); untuk x dalam n { tulis(x, \" \") } cetak(\"\")
    ubah b: Daftar<bil> = daftar()
    b.tambah(9223372036854775807); b.tambah(-9223372036854775807 - 1); b.tambah(0)
    b.urutkan(); untuk x dalam b { tulis(x, \" \") } cetak(\"\")
    ubah k: Daftar<bil8> = daftar()
    k.tambah(127); k.tambah(-128); k.tambah(-1); k.tambah(0)
    k.urutkan(); untuk x dalam k { tulis(x, \" \") } cetak(\"\")
    ubah h: Daftar<huruf> = daftar()
    untuk c dalam \"zaZA09\" { h.tambah(c) }
    h.urutkan(); untuk x dalam h { tulis(x) } cetak(\"\")
    ubah p: Daftar<pecah> = daftar()
    tetap nol = 0.0
    untuk i dalam 0..20 { p.tambah(jika i % 4 == 1 { nol / nol } lain { (i * 7 % 11) sebagai pecah }) }
    p.urutkan(); ubah jumlah = 0.0
    untuk x dalam p { jika x == x { jumlah += x } }
    cetak(jumlah, \" \", p.panjang())
    untuk x dalam p { tulis(jika x == x { \"{x}\" } lain { \"?\" }, \" \") } cetak(\"\")
}
",
        &{
            let p: Vec<f64> = (0..20)
                .map(|i| if i % 4 == 1 { f64::NAN } else { (i * 7 % 11) as f64 })
                .collect();
            let jumlah: f64 = p.iter().filter(|x| !x.is_nan()).sum();
            let (p, _) = urut_gabung(&p, |a, b| a < b);
            let p: Vec<String> = p
                .iter()
                .map(|x| if x.is_nan() { "?".into() } else { x.to_string() })
                .collect();
            format!(
                "0 1 18446744073709551614 18446744073709551615 \n\
                 -9223372036854775808 0 9223372036854775807 \n\
                 -128 -1 0 127 \n09AZaz\n{jumlah} 20\n{}",
                deret(&p)
            )
        },
    );
}

/// Rantai closure sejuta mata rantai dibuat dan dilepas tanpa rekursi, dan
/// yang memanggil dirinya tanpa henti berhenti dengan pesan yang sama.
#[test]
fn rantai_panjang_dan_rekursi_lewat_nilai() {
    berjalan(
        "rantai",
        "\
fungsi utama() {
    ubah f: fungsi(bil) -> bil = |x| x
    untuk i dalam 0..1000000 { tetap g = f; f = |x| g(x) + 1 }
    cetak(\"jadi\")
    f = |x| x
    cetak(f(3))
}
",
        "jadi\n3\n",
    );
    const TAK_HENTI: [&str; 3] = [
        "fungsi t(f: &fungsi(bil) -> bil, x: bil) -> bil { kembali t(|y| f(y) + 1, x + 1) }
fungsi utama() { cetak(\"mulai\"); cetak(t(|x| x, 0)) }",
        "struk B { f: Daftar<fungsi(&B, bil) -> bil> }
fungsi utama() {
    ubah b = B { f: daftar() }
    b.f.tambah(|b, n| b.f[0](b, n) + 1)
    cetak(\"mulai\"); cetak(b.f[0](&b, 1))
}",
        "fungsi u(n: bil) -> bil {
    ubah d: Daftar<bil> = daftar(); d.tambah(2); d.tambah(1)
    d.urutkan(|a, b| u(a + b) < 0)
    kembali d[0]
}
fungsi utama() { cetak(\"mulai\"); cetak(u(0)) }",
    ];
    for (i, isi) in TAK_HENTI.iter().enumerate() {
        gagal_berjalan(&format!("takhenti{i}"), isi, "rekursi terlalu dalam");
    }
}

/// Program berhenti setelah mencetak `mulai`, dengan pesan `galat` yang sama
/// di semua mesin.
fn gagal_berjalan(nama: &str, isi: &str, galat: &str) {
    let f = tulis(KELOMPOK, nama, isi);
    for m in mesin::semua_mesin(&f) {
        let o = m.jalan(b"");
        let g = teks(&o.stderr);
        assert_eq!(o.status.code(), Some(1), "{nama} di {}: {g}", m.nama);
        assert_eq!(teks(&o.stdout), "mulai\n", "{nama} di {}: {g}", m.nama);
        assert!(g.contains(galat), "{nama} di {}: {g}", m.nama);
    }
}

#[test]
fn galat_di_dalam_closure_menyebut_barisnya() {
    const KASUS: [(&str, &str); 4] = [
        ("tetap f = |x: bil|\n    10 / x\ncetak(f(0))", "pembagian dengan nol pada baris 4"),
        ("tetap f = |x: nat8| {\n    x + 1\n}\ncetak(f(255 sebagai nat8))", "luber bilangan (overflow) pada baris 4"),
        ("ubah d: Daftar<bil> = daftar(); d.tambah(1); d.tambah(2)\nd.urutkan(|a, b|\n    d2()[a] < b)", "indeks di luar batas pada baris 5"),
        ("tetap f: fungsi() = || gagal(\"henti di sini\")\nf()", "henti di sini"),
    ];
    for (i, (badan, galat)) in KASUS.iter().enumerate() {
        let isi = format!("fungsi d2() -> [bil; 2] {{ kembali [0, 0] }}\nfungsi utama() {{ cetak(\"mulai\")\n{badan}\n}}\n");
        gagal_berjalan(&format!("galat{i}"), &isi, galat);
    }
}

/// Kurung di awal baris memulai pernyataan baru.
#[test]
fn kurung_di_awal_baris() {
    berjalan(
        "kurung",
        "\
struk S { f: fungsi() -> bil }
fungsi satu() -> bil { kembali 1 }
fungsi utama() {
    tetap s = S { f: satu }
    tetap f = satu
    (|| cetak(\"a\"))()
    tetap x = f()
    (|y: bil| cetak(y))(x + s.f())
    cetak((s.f)(), s.f())
}
",
        "a\n2\n11\n",
    );
}

/// Tepat satu galat berkode `kode` yang memuat `memuat`.
fn ditolak(nama: &str, isi: &str, kode: &str, memuat: &str) {
    let f = tulis(KELOMPOK, nama, isi);
    let o = nusa(&["periksa", f.to_str().unwrap()]);
    let galat = teks(&o.stderr);
    assert_eq!(o.status.code(), Some(1), "{isi}\n{galat}");
    let banyak = galat.matches("galat[").count();
    assert!(
        banyak == 1 && galat.contains(&format!("galat[{kode}]")) && galat.contains(memuat),
        "{kode} `{memuat}`:\n{isi}\n{galat}"
    );
}

const ALAT: &str = "\
struk S { d: Daftar<bil>, nama: teks }
struk P { f: fungsi(bil) -> bil }
fungsi tiap(d: &Daftar<bil>, f: &ubah fungsi(bil)) { untuk x dalam d { f(x) } }
fungsi baca(f: &fungsi(bil) -> bil) -> bil { kembali f(1) }
fungsi simpan(f: fungsi(bil) -> bil) -> bil { kembali f(1) }
fungsi ubahlah(d: &ubah Daftar<bil>, f: &ubah fungsi()) { f() }
fungsi dua(f: &ubah fungsi(), g: &ubah fungsi()) { f(); g() }
fungsi habis(s: S) { }
fungsi id<T>(x: T) -> T { kembali x }
fungsi peta<T, U>(x: T, f: &fungsi(T) -> U) -> U { kembali f(x) }
";

#[test]
fn aturan_closure_dijaga() {
    const KASUS: &[(&str, &str, &str)] = &[
        // Tipe parameter tidak terlihat dari mana pun.
        ("tetap f = |x| x + 1", "E0414", "`|x: bil| …`"),
        ("tetap f = id", "E0411", "`T`"),
        // `fungsi(…)` dan `&fungsi(…)` tidak mengubah apa pun di luarnya.
        (
            "ubah n = 0; cetak(baca(|x| { n = 1; x })); cetak(n)",
            "E0306",
            "`&ubah fungsi(…)`",
        ),
        (
            "ubah n = 0; cetak(simpan(|x| { n = 1; x })); cetak(n)",
            "E0306",
            "salinannya sendiri",
        ),
        (
            "ubah s = S { d: daftar(), nama: \"\" }; cetak(baca(|x| { s.d.tambah(x); x }))",
            "E0383",
            "`s`",
        ),
        ("tetap n = 0; tiap(&d, |x| n += x)", "E0306", "`n`"),
        // Yang sedang dipinjam tidak dapat diubah closure, dan sebaliknya.
        ("tiap(&d, |x| d.tambah(x))", "E0333", "`&ubah d`"),
        (
            "ubahlah(&ubah d, || cetak(d.panjang()))",
            "E0333",
            "`&ubah d`",
        ),
        (
            "ubah n = 0; dua(|| n += 1, || n += 2); cetak(n)",
            "E0333",
            "`&ubah n`",
        ),
        (
            "ubah n = 0; dua(|| n += 1, || cetak(n))",
            "E0321",
            "`&ubah n`",
        ),
        ("d.urutkan(|a, b| d.panjang() < b)", "E0333", "`&ubah d`"),
        (
            "d.urutkan(|a, b| { d.tambah(a); a < b })",
            "E0333",
            "`&ubah d`",
        ),
        // Pemilik heap berpindah ke closure yang disimpan.
        (
            "tetap f = |x: bil| d.panjang() + x; cetak(d.panjang())",
            "E0320",
            "`d`",
        ),
        (
            "untuk i dalam 0..2 { tetap f = || d.panjang(); cetak(f()) }",
            "E0320",
            "`d`",
        ),
        ("tetap f = || d; cetak(f().panjang())", "E0377", "`d`"),
        ("cetak(baca(|x| { tetap e = d; x }))", "E0377", "`d`"),
        (
            "tetap s = S { d: daftar(), nama: \"\" }; tiap(&d, |x| habis(s))",
            "E0377",
            "`s`",
        ),
        // Pinjaman tidak keluar dari fungsinya.
        ("tetap r = &d; tetap f = || r.panjang()", "E0413", "`r`"),
        ("tetap f: &fungsi(bil) -> bil = |x| x", "E0303", "tanpa `&`"),
        (
            "ubah l: Daftar<&fungsi()> = daftar()",
            "E0203",
            "hanya dapat menjadi parameter",
        ),
        // Bentuk dan tipe.
        ("cetak(baca(|x| \"a\"))", "E0315", "`bil`"),
        ("cetak(baca(|x, y| x))", "E0354", "2"),
        ("cetak(baca(|x: teks| 1))", "E0355", "`teks`"),
        ("cetak(baca(3))", "E0355", "`&fungsi(bil) -> bil`"),
        ("cetak(baca(id2))", "E0323", "`id2`"),
        ("tetap f = |x: bil| x; cetak(f(1, 2))", "E0354", "1"),
        ("tetap f = |x: bil| x; cetak(f(\"a\"))", "E0355", "`bil`"),
        ("tetap f = |x: bil| x; f(1)", "E0317", "`bil`"),
        (
            "tetap f = |x: bil| x; cetak(f == f)",
            "E0415",
            "dibandingkan",
        ),
        (
            "tetap f = |x: bil| x; cetak(P { f: f } == P { f: f })",
            "E0415",
            "`P`",
        ),
        ("tetap f = |x: bil| x; cetak(f)", "E0356", "`(…)`"),
        ("tetap x = 3; cetak(x(1))", "E0110", "`bil`"),
        ("tetap f = |x: bil, x: bil| x", "E0210", "`x`"),
        ("tetap f: fungsi(&bil) -> &bil = |x| x", "E0203", "meminjam"),
        (
            "untuk i dalam 0..2 { tiap(&d, |x| { henti }) }",
            "E0318",
            "`henti`",
        ),
        ("cetak(peta(1, |x| y))", "E0323", "`y`"),
        // `urutkan`.
        (
            "ubah l: Daftar<S> = daftar(); l.urutkan()",
            "E0416",
            "`d.urutkan(|a, b| a.nilai < b.nilai)`",
        ),
        (
            "ubah l: Daftar<log> = daftar(); l.urutkan()",
            "E0416",
            "`log`",
        ),
        ("d.urutkan(|a, b| a)", "E0315", "`log`"),
        ("d.urutkan(|a| benar)", "E0354", "1"),
        (
            "tetap e: Daftar<bil> = daftar(); e.urutkan()",
            "E0383",
            "`ubah`",
        ),
        ("ubah a = [2, 1]; a.urutkan()", "E0384", "`Daftar<T>`"),
        (
            "ubah l: Daftar<S> = daftar(); l.urutkan(|a, b| { habis(a); benar })",
            "E0377",
            "`a`",
        ),
    ];
    for (i, (badan, kode, memuat)) in KASUS.iter().enumerate() {
        let isi = format!(
            "{ALAT}fungsi utama() {{ ubah d: Daftar<bil> = daftar(); d.tambah(1); {badan} }}\n"
        );
        ditolak(&format!("tolak{i}"), &isi, kode, memuat);
    }
    const DEKLARASI: &[(&str, &str, &str)] = &[
        ("struk K { f: &fungsi() }", "E0372", "`f`"),
        (
            "fungsi f(g: &fungsi()) -> &fungsi() { kembali g }",
            "E0371",
            "`f`",
        ),
        (
            "fungsi f(g: &fungsi(bil) -> bil) -> bil { kembali simpan(g) }",
            "E0355",
            "`fungsi(bil) -> bil`",
        ),
        (
            "fungsi f(g: &fungsi()) -> fungsi() { kembali || g() }",
            "E0413",
            "`g`",
        ),
        (
            "fungsi f(g: &ubah fungsi(bil)) -> bil { kembali baca(|x| { g(x); x }) }",
            "E0413",
            "`g`",
        ),
        (
            "fungsi f(d: &ubah Daftar<bil>) -> fungsi() -> bil { kembali || d.panjang() }",
            "E0413",
            "`d`",
        ),
    ];
    for (i, (isi, kode, memuat)) in DEKLARASI.iter().enumerate() {
        let isi = format!("{ALAT}{isi}\nfungsi utama() {{ }}\n");
        ditolak(&format!("deklarasi{i}"), &isi, kode, memuat);
    }
}

/// Badan dan kontrak fungsi yang dipanggil lewat nilai tidak diketahui, jadi
/// fungsi yang memakainya dilewati, tidak pernah dinyatakan terbukti.
#[test]
fn verifier_melewati_nilai_fungsi() {
    let f = tulis(
        KELOMPOK,
        "bukti",
        "\
fungsi ganda(x: bil) -> bil perlu x < 1000 dan x > -1000 jamin hasil == x + x { kembali x * 2 }
fungsi terap(f: &fungsi(bil) -> bil, x: bil) -> bil jamin hasil == x { kembali f(x) }
fungsi ubah_n(f: &ubah fungsi(bil)) { f(5) }
fungsi lokal() -> bil jamin hasil == 3 { tetap f = |x: bil| x + 1; kembali f(2) }
fungsi tertulis() -> bil jamin hasil == 0 { ubah n = 0; ubah_n(|x| n += x); kembali n }
fungsi nama() -> bil jamin hasil == 1 { tetap g = ganda; kembali 1 }
fungsi langsung() -> bil jamin hasil == 2 { kembali (|x: bil| x)(1) }
fungsi berputar(x: bil) -> bil perlu x < 9 jamin hasil > 9 { ubah i = x; selama i < 9 invarian i <= 9 { i += 1; ubah_n(|y| i = 5) } kembali i }
fungsi urut() -> bil jamin hasil == 1 { ubah d: Daftar<bil> = daftar(); d.urutkan(|a, b| b < a); kembali 1 }
fungsi nyata() -> bil jamin hasil == 4 { kembali ganda(2) }
fungsi utama() { cetak(nyata()) }
",
    );
    let o = nusa(&["bukti", f.to_str().unwrap()]);
    let k = teks(&o.stdout);
    if k.is_empty() {
        let galat = teks(&o.stderr);
        assert!(galat.contains("z3"), "{galat}");
        eprintln!("dilewati: {galat}");
        return;
    }
    for nama in [
        "terap", "ubah_n", "lokal", "tertulis", "nama", "langsung", "berputar", "urut",
    ] {
        assert!(k.contains(&format!("[lewat] {nama}:")), "{nama}\n{k}");
    }
    for nama in ["ganda", "nyata"] {
        assert!(k.contains(&format!("[ok] {nama}")), "{nama}\n{k}");
    }
}

/// Closure yang dibuat satu masukan tetap dapat dipanggil setelah deklarasi
/// baru, dengan tangkapannya sendiri.
#[test]
fn repl_menyimpan_closure() {
    let masukan = "\
ubah n = 10
tetap f = |x: bil| x + n
f
n = 0
fungsi ganda(x: bil) -> bil { kembali x * 2 }
f(1)
ubah d: Daftar<fungsi(bil) -> bil> = daftar()
d.tambah(f)
d.tambah(ganda)
struk S { g: fungsi(bil) -> bil }
tetap s = S { g: d[0] }
s.g(d[1](4))
d
fungsi salah_satu(x: bil) -> bil { kembali 1 / x }
d.tambah(salah_satu)
d[2](0)
d[2](1)
ubah e: Daftar<bil> = daftar()
e.tambah(2)
e.tambah(1)
e.urutkan(|a, b| ganda(a) < f(b) - 10)
e
";
    let o = jalankan(
        env!("CARGO_BIN_EXE_nusa").as_ref(),
        &["repl"],
        masukan.as_bytes(),
    );
    let k = teks(&o.stdout);
    let k: Vec<&str> = k.lines().filter(|b| !b.starts_with("ok: ")).collect();
    let galat = teks(&o.stderr);
    assert_eq!(
        k,
        [
            "fungsi(bil) -> bil",
            "11",
            "18",
            "[fungsi(bil) -> bil, fungsi(bil) -> bil]",
            "1",
            "[2, 1]"
        ],
        "{galat}"
    );
    assert!(galat.contains("pembagian dengan nol"), "{galat}");
}
