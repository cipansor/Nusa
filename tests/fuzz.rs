//! Fuzzing tanpa dependensi: program acak hasil mutasi korpus dimasukkan ke
//! seluruh pipeline (urai, analisis, IR LLVM, VC SMT, penafsir terbatas).
//! Tidak boleh ada yang panik atau macet; program apa pun hanya boleh
//! ditolak dengan diagnostik atau berhenti dengan galat runtime.
//!
//! Jumlah iterasi bawaan kecil agar `cargo test` tetap cepat. Untuk sesi
//! panjang:
//!
//! ```text
//! NUSA_FUZZ_ITER=200000 NUSA_FUZZ_BENIH=7 cargo test --release --test fuzz -- --nocapture
//! (`NUSA_FUZZ_SIMPAN=<dir>` menyimpan setiap masukan ke berkas)
//! ```

#[path = "umum/pecah.rs"]
mod pecah;
mod umum;

use nusa::kompilasi::{self, Gagal, OpsiMuat, Program};
use nusa::sintaks::ast::SEBUTAN_GALAT;
use std::panic::{self, AssertUnwindSafe};
use std::path::Path;
use umum::Acak;

const POTONGAN: &[&str] = &[
    "fungsi ",
    "utama",
    "() -> bil ",
    "{",
    "}",
    "(",
    ")",
    "[",
    "]",
    ";",
    ",",
    ":",
    "::",
    ".",
    "..",
    "..=",
    "->",
    "=",
    "==",
    "!=",
    "<",
    "<=",
    ">",
    ">=",
    "+",
    "-",
    "*",
    "/",
    "%",
    "<<",
    ">>",
    "&",
    "&ubah ",
    "!",
    "dan ",
    "atau ",
    "bukan ",
    "jika ",
    "selain ",
    "selama ",
    "untuk ",
    "dalam ",
    "kembali ",
    "henti",
    "lanjut",
    "tetap ",
    "ubah ",
    "ub ",
    "struk ",
    "enumerasi ",
    "cocok ",
    "kasus ",
    " -> ",
    "lain { ",
    "selain jika ",
    "= jika ",
    "(jika benar { ",
    "= cocok ",
    "cocok &ubah ",
    "= &ubah ",
    ": &ubah bil",
    "x = x + 1; ",
    "kasus A(x, _) ",
    "kasus A(B(x), 1) -> ",
    "kasus -1 ",
    "kasus \"a\" -> ",
    "kasus E::A(_, 'a') ",
    "kasus benar -> ",
    "(bil, Daftar<bil>)",
    "lainnya ",
    "takaman ",
    "tegas ",
    "perlu ",
    "jamin ",
    "invarian ",
    "susut ",
    " susut n ",
    "lemma ",
    "lemma l(n: bil) jamin n == n susut n { }\n",
    "l(n); ",
    "jamin hasil == ",
    "jamin cocok hasil { ",
    "&hasil",
    "lama(",
    "lama(r).x",
    "jamin x == lama(x) ",
    "fungsi u(x: &ubah bil) jamin x == lama(x) + 1 { x += 1 }\n",
    "{ tetap r = &ubah x; r = 1 }",
    "tetap r = &ubah ",
    "&Titik { x: 1, y: 2 }",
    "lemma m(t: &Titik) jamin t == t { m(t) }\n",
    "jika t == Titik { x: 1, y: 2 } { ",
    "sebagai ",
    "impor ",
    "impor \"m1\"\n",
    "impor \"utama\" sebagai q1\n",
    "impor x, Titik sebagai T dari \"m2\"\n",
    " sebagai T",
    " dari \"m1\"\n",
    "m1::",
    "q1::",
    "jenis T = ",
    "<T>",
    "<A, B>",
    "<T: bil>",
    "<bil>",
    ": T",
    " -> T ",
    "K<T>",
    "K<bil>",
    "K<K<T>>",
    "g(",
    "K { a: ",
    "M::A(",
    "struk K<T> { a: T }\n",
    "fungsi g<T>(x: T) -> T { kembali x }\n",
    "benar",
    "salah",
    "bil",
    "bil8",
    "bil32",
    "nat",
    "nat8",
    "pecah",
    "huruf",
    "teks",
    "log",
    "Daftar<bil>",
    "[bil; 3]",
    "[bil]",
    "x",
    "y",
    "n",
    "i",
    "d",
    "t",
    "0",
    "1",
    "-1",
    "255",
    "9223372036854775807",
    "-9223372036854775808",
    "18446744073709551615",
    "1.5",
    "0.0",
    "'a'",
    "'\\n'",
    "\"halo\"",
    "\"{x}\"",
    "\"{\"",
    "\"a{(\"b\" + ",
    ")}c\"",
    "{{",
    "}}",
    "\\\"",
    ".cari(",
    ".pisah(\",\")",
    ".ganti(\"a\", ",
    ".gabung(\", \")",
    ".bisa_bil()",
    ".baris()",
    "baca_baris(",
    "ada_baris()",
    "baca_berkas(",
    "bisa_baca(",
    "tulis_berkas(",
    "tambah_berkas(",
    "bisa_tulis(",
    "argumen()",
    "sebagai teks",
    "cetak(",
    "tulis(",
    "panjang(",
    "ambil(",
    "tambah(",
    "sisip(",
    "hapus(",
    ".keluarkan(",
    ".tukar(0, ",
    ".urutkan(",
    "|x| ",
    "|a, b| ",
    "|| ",
    "fungsi(bil) -> bil",
    "&fungsi(bil) -> bil",
    "&ubah fungsi(bil)",
    "Daftar<Daftar<bil>>",
    "daftar()",
    "Peta<teks, bil>",
    "Himpunan<bil>",
    "peta()",
    "himpunan()",
    "ubah p: Peta<bil, teks> = peta(); ",
    "p[1] = \"a\"; ",
    ".punya(",
    ".ambil(1, 2)",
    "untuk k, v dalam ",
    "gagal(",
    "\n",
    " ",
    "//",
    "/*",
    "*/",
    "\"",
    "'",
    "{x}",
    "Titik",
    "Titik { x: 1, y: 2 }",
    "Arah::Utara",
    "Pesan::Angka(1)",
    "\u{0}",
    "\u{ff}",
    "é",
    "🙂",
];

const BENIH_PROGRAM: &[&str] = &[
    "fungsi utama() -> bil { kembali 0 }",
    "struk Titik { x: bil, y: bil }\nenumerasi Arah { Utara, Selatan }\nenumerasi Pesan { Angka(bil), Kosong }\nfungsi utama() -> bil {\n    ubah t: Titik = Titik { x: 1, y: 2 };\n    t.x = t.y + 3;\n    cetak(t.x)\n    kembali 0\n}\n",
    "fungsi f(a: &ubah [bil; 3], i: bil) { }\nfungsi utama() -> bil {\n    ubah a: [bil; 3] = [1, 2, 3];\n    f(&ubah a, 1);\n    untuk x dalam a { cetak(x) }\n    kembali 0\n}\n",
    "fungsi utama() -> bil {\n    ub d: Daftar<bil> = daftar();\n    untuk i dalam 0..10 { d.tambah(i * i); }\n    hapus(&ubah d, 0);\n    sisip(&ubah d, 2, 7);\n    cetak(panjang(d), ambil(d, 3), d[1])\n    kembali 0\n}\n",
    "struk R { nama: teks, isi: Daftar<bil> }\nenumerasi K { P(bil8, log), Q }\nenumerasi E { N, A(bil, Daftar<bil>), R(R, teks), L([bil; 3], K) }\nfungsi tulisi(e: &ubah E) {\n    cocok e {\n        kasus A(n, d) { d.tambah(n) }\n        kasus R(r, _) { r.isi.tambah(1); r.nama += \"x\" }\n        kasus L(a, k) { a[1] = 5; cocok k { kasus P(n, b) -> cetak(n, b), lainnya { } } }\n        lainnya { }\n    }\n}\nfungsi utama() -> bil {\n    ubah d: Daftar<bil> = daftar();\n    d.tambah(3);\n    ubah e = E::A(1, d);\n    untuk i dalam 0..3 {\n        e = cocok e { kasus A(n, x) -> E::A(n + i, x), lainnya -> e };\n        tulisi(&ubah e);\n    }\n    cocok &e { kasus A(_, x) -> cetak(panjang(x)), lainnya -> { e = E::N } }\n    tetap l = E::L([1, 2, 3], K::P(4, benar));\n    cetak(l == E::L([1; 3], K::Q), e);\n    cocok E::R(R { nama: \"a\", isi: daftar() }, \"b\") { kasus R(r, t) -> cetak(r.nama + t), lainnya { } }\n    kembali 0\n}\n",
    "enumerasi W { M, H }\nenumerasi I { Nol, Satu(bil8), Daf(Daftar<bil>, log) }\nenumerasi E { K, A(bil, W), T(teks, huruf), D(I, I) }\nfungsi f(e: &E) -> bil {\n    kembali cocok e {\n        kasus A(1, M) -> 1,\n        kasus A(n, W::H) -> n,\n        kasus A(-9223372036854775808, _) -> 2,\n        kasus T(\"a{{\", 'x') -> 3,\n        kasus T(s, _) -> panjang(s),\n        kasus D(Nol, Satu(-128)) -> 4,\n        kasus D(Daf(d, benar), _) -> d[0],\n        lainnya -> 0,\n    }\n}\nfungsi g(e: &ubah E) {\n    cocok e { kasus D(Daf(d, k), x) { d.tambah(2); k = salah; x = I::Satu(3) } kasus A(n, M) { n += 1 } lainnya { } }\n}\nfungsi utama() -> bil {\n    ubah d: Daftar<bil> = daftar();\n    d.tambah(5);\n    ubah e = E::D(I::Daf(d, benar), I::Nol);\n    cetak(f(&e));\n    g(&ubah e);\n    cetak(cocok e { kasus D(Daf(d, salah), Satu(3)) -> d[1], kasus K -> 0, lainnya -> 9 });\n    untuk i dalam -1..2 { cetak(cocok i { kasus -1 -> \"min\", kasus 0 -> \"nol\", lainnya -> \"?\" }); }\n    cocok \"ab\" + \"c\" { kasus \"abc\" -> cetak('y'), kasus \"\" -> cetak('n'), lainnya { } }\n    tetap k = E::K;\n    kembali cocok f(&k) == 0 { kasus benar -> 0, kasus salah -> 1 }\n}\n",
    "enumerasi Pesan { Angka(bil), Kata(teks), Kosong }\nfungsi baca(p: Pesan) -> teks {\n    kembali cocok p {\n        kasus Angka(n) -> jika n > 3 { \"besar\" } selain jika n < 0 { gagal(\"minus\") } lain { \"{n}\" },\n        kasus Kata(t) -> { tetap u = t + \"!\"; u }\n        lainnya -> \"-\",\n    }\n}\nfungsi utama() -> bil {\n    ubah x = 1;\n    ubah d: Daftar<teks> = daftar();\n    untuk i dalam 0..5 {\n        tetap t = jika i == 3 { lanjut } lain { x += i; baca(Pesan::Angka(x)) };\n        d = jika x > 4 { d.tambah(t); d } lain { daftar() };\n        cetak(x + (jika x == 2 { x = 9; x } lain { 1 }) * 2, \"{jika x > 1 { t } lain { \"b\" }}\");\n    }\n    kembali jika d.panjang() > 9 { 1 } lain { 0 }\n}\n",
    "enumerasi E { N, A(bil, teks), D(Daftar<bil>) }\nstruk S { e: E, n: bil }\nfungsi naik(x: &ubah bil) { x = x + 1; x += 2 }\nfungsi tukar(a: &ubah E, b: &ubah E) { tetap c = a; a = b; b = c }\nfungsi maju(e: &ubah E, n: &bil) -> bil {\n    tetap lama = e;\n    e = cocok lama { kasus A(k, _) -> E::A(k + n, \"c\"), kasus D(d) -> { ubah b = d; b.tambah(n); E::D(b) } lainnya -> E::A(n, \"a\") };\n    kembali n + 1\n}\nfungsi utama() -> bil {\n    ubah s = S { e: E::N, n: 1 };\n    naik(&ubah s.n);\n    ubah lain_ = E::A(4, \"b\");\n    tukar(&ubah s.e, &ubah lain_);\n    cocok &ubah s.e { kasus A(k, t) { k += 1; t = t + \"!\"; naik(k) } lainnya { } }\n    jika benar { tetap p = &ubah lain_; tetap y = p; p = y; tetap m = 3; cetak(maju(p, &m)); }\n    untuk i dalam 0..3 { tetap q = [&ubah s.n]; q[0] = q[0] * 2 + i }\n    cetak(s.n, lain_, s.e == E::N);\n    kembali 0\n}\n",
    "struk K<T> { a: T, d: Daftar<T> }\nstruk P<A, B> { a: A, b: B }\nenumerasi M<T> { A(T), D(K<T>), N }\njenis KB = K<bil>\nfungsi buat<T>(x: T, n: bil) -> K<T> {\n    ubah d: Daftar<T> = daftar();\n    untuk i dalam 0..n { d.tambah(x) }\n    kembali K { a: x, d: d }\n}\nfungsi besar<T>(d: &Daftar<T>, awal: T) -> T {\n    ubah m = awal;\n    untuk x dalam d { jika x > m { m = x } }\n    kembali m\n}\nfungsi isi<T>(m: M<T>, b: T) -> T { kembali cocok m { kasus A(x) -> x, kasus D(k) -> besar(&k.d, k.a), kasus N -> b } }\nfungsi balik<A, B>(p: P<A, B>) -> P<B, A> { kembali P { a: p.b, b: p.a } }\nfungsi rek<T>(x: T, n: bil) -> bil { jika n == 0 { kembali 0 } kembali 1 + rek(x, n - 1) }\nfungsi utama() -> bil {\n    tetap k: KB = buat(3, 2);\n    ubah m: M<teks> = M::N;\n    cetak(isi(m, \"b\"), isi(M::D(k), 1), isi(M::A(2.5), 0.5));\n    m = M::A(\"c\");\n    tetap p = balik(balik(P { a: 1, b: M::A('x') }));\n    cetak(p.b == M::N, rek(p.a, 3), isi(m, \"\"));\n    kembali 0\n}\n",
    "enumerasi P { Daun, Simpul(P, teks, P), Cabang(Daftar<P>), Dua([P; 2]) }\nenumerasi L<T> { K, X(T, L<T>) }\nstruk G { a: Daftar<G>, d: Daftar<Daftar<bil>>, n: teks }\nfungsi baru(n: teks) -> G { kembali G { a: daftar(), d: daftar(), n: n } }\nfungsi tinggi(p: &P) -> bil {\n    kembali cocok p {\n        kasus Daun -> 0,\n        kasus Simpul(a, _, b) -> 1 + tinggi(a) + tinggi(b),\n        kasus Cabang(d) -> { ubah n = 1; untuk x dalam d { n += tinggi(x) } n }\n        kasus Dua(a) -> tinggi(&a[0]) + tinggi(&a[1]),\n    }\n}\nfungsi tanam(p: &ubah P, s: teks) {\n    cocok p {\n        kasus Simpul(a, t, b) { jika s < t { tanam(a, s) } lain { tanam(b, s) } }\n        kasus Cabang(d) { d.tambah(P::Daun); tanam(&ubah d[0], s); d.tukar(0, d.panjang() - 1) }\n        lainnya { tetap lama = p; p = P::Simpul(lama, s, P::Daun) }\n    }\n}\nfungsi balik<T>(l: L<T>) -> L<T> {\n    ubah l = l;\n    ubah h: L<T> = L::K;\n    selama l != L::K { cocok l { kasus X(x, e) { h = L::X(x, h); l = e } kasus K { } } }\n    kembali h\n}\nfungsi utama() -> bil {\n    ubah p = P::Daun;\n    untuk s dalam \"b,a,c\".pisah(\",\") { tanam(&ubah p, s) }\n    p = cocok p { kasus Simpul(Simpul(a, s, b), t, c) -> P::Simpul(a, s, P::Simpul(b, t, c)), lainnya -> p };\n    ubah d: Daftar<P> = daftar();\n    d.tambah(p);\n    d.sisip(0, P::Dua([P::Daun, P::Simpul(P::Daun, \"z\", P::Daun)]));\n    p = P::Cabang(d);\n    tanam(&ubah p, \"q\");\n    cetak(tinggi(&p), p == P::Cabang(daftar()));\n    ubah g = baru(\"a\");\n    g.a.tambah(baru(\"b\"));\n    ubah y: Daftar<bil> = daftar();\n    y.tambah(3);\n    g.d.tambah(y);\n    g.d[0][0] += 1;\n    g.a[0].d.tambah(g.d.keluarkan());\n    untuk x dalam g.a { untuk z dalam x.d { cetak(x.n, z[0], z.panjang()) } }\n    g = g.a.keluarkan(0);\n    ubah a = [daftar_isi(2), daftar_isi(3)];\n    a[0] = daftar_isi(1);\n    cetak(g.n, a[0] == a[1], balik(L::X(\"a\", L::X(\"b\", L::K))) == L::X(\"b\", L::X(\"a\", L::K)));\n    kembali 0\n}\nfungsi daftar_isi(n: bil) -> Daftar<bil> { ubah d: Daftar<bil> = daftar(); untuk i dalam 0..n { d.tambah(i) } kembali d }\n",
    "struk T { x: bil, a: [bil; 3] }\nenumerasi E { K, S(bil, T) }\nfungsi naik(x: &ubah bil) -> bil perlu x < 99 jamin x == lama(x) + 1 dan hasil == lama(x) { x += 1; kembali x - 1 }\nfungsi f(e: &ubah E, t: &ubah T, n: bil) -> bil perlu n >= 0 dan n < 3 jamin cocok lama(e) { kasus K { e == lama(e) } kasus S(_, _) { benar } } jamin t.x == lama(t).x atau hasil > 0 {\n    tetap r = &ubah t.a[n];\n    cocok e { kasus S(m, u) { tetap n = &ubah u.a[1]; n = m; m = r; jika m > 5 { r = n; kembali naik(&ubah u.x) } } lainnya { } }\n    untuk i dalam 0..n invarian r >= 0 atau r == lama(t).a[n] { r = i }\n    tetap s = &ubah r;\n    { tetap r = 4; s = r }\n    kembali 0\n}\nfungsi utama() -> bil { ubah e = E::S(7, T { x: 1, a: [1, 2, 3] }); ubah t = T { x: 5, a: [6, 7, 8] }; cetak(f(&ubah e, &ubah t, 1), t.x, e == E::K); kembali 0 }\n",
    "fungsi g(n: bil) -> bil\n    perlu n >= 0\n    jamin hasil >= 0\n{\n    ubah i: bil = 0;\n    selama i < n invarian i <= n { i = i + 1 }\n    kembali i\n}\nfungsi utama() -> bil { cetak(g(5)) kembali 0 }\n",
    "struk T { x: bil, k: nat8, a: [bil; 3] }\nenumerasi E { K, S(bil), D(T, E), W([T; 2], teks) }\nfungsi c(e: &E) -> E {\n    kembali cocok e { kasus D(t, r) { E::D(T { x: -t.x, k: t.k, a: t.a }, c(r)) } kasus S(n) { E::S(0 - n) } lainnya { E::K } }\n}\nfungsi p(e: &E) -> bil perlu e != &E::K jamin hasil >= 0 {\n    cocok e { kasus D(_, r) { tetap k = E::K; jika r == &k { kembali 1 } tetap m = p(r); kembali jika m < 9 { m + 1 } lain { 9 } } lainnya { } }\n    kembali 0\n}\nlemma l(e: &E) perlu e != &E::K jamin p(&c(&c(e))) == p(e) atau c(&c(e)) != e {\n    cocok e { kasus D(t, D(_, r)) { l(r) } kasus D(_, r) { tegas r == r } lainnya { } }\n}\nfungsi u(e: E, n: bil) -> E perlu n >= 0 dan n < 3 jamin cocok hasil { kasus S(m) { m == n atau e == hasil } lainnya { hasil == hasil } } {\n    ubah h = e;\n    ubah s = [T { x: n, k: 1, a: [n; 3] }; 2];\n    untuk i dalam 0..n invarian s[1].k == 1 { s[0].a[i] += s[1].x; s[1].x = i }\n    cocok &ubah h { kasus S(m) { tetap n = m; m = 3; jika n > 2 { kembali E::S(n) } } kasus D(t, r) { t.a[n] = t.x; r = E::W(s, \"a\") } kasus W(a, _) { a[1] = s[0] } lainnya { } }\n    jika h == E::D(T { x: 1, k: 2, a: [1, 2, 3] }, E::K) { h = E::S(n) }\n    kembali h\n}\nfungsi utama() -> bil { tetap e = u(E::D(T { x: 4, k: 2, a: [1, 2, 3] }, E::K), 2); l(&e); cetak(p(&e), c(&e) == e); kembali 0 }\n",
    "struk Titik { x: bil, y: teks }\nenumerasi Warna { Merah, Kustom(bil, teks) }\n\nfungsi hitung(kalimat: teks) -> Peta<teks, bil> {\n    ubah p: Peta<teks, bil> = peta()\n    untuk k dalam kalimat.pisah(\" \") {\n        jika p.punya(k) { p[k] += 1 } lain { p[k] = 1 }\n    }\n    kembali p\n}\n\nfungsi jumlah(p: &Peta<teks, bil>) -> bil {\n    ubah n = 0\n    untuk k, v dalam p { n += v * panjang(k) }\n    kembali n\n}\n\nfungsi naik(p: &ubah Peta<teks, bil>, k: teks) {\n    p[k] = p.ambil(k, 0) + 10\n}\n\nfungsi utama() {\n    ubah p = hitung(\"a b a cc b a\")\n    untuk k, v dalam p { cetak(\"{k}={v}\") }\n    cetak(panjang(p), \" \", jumlah(&p))\n    naik(&ubah p, \"cc\")\n    naik(&ubah p, \"baru\")\n    p.hapus(\"a\")\n    p.hapus(\"tidak ada\")\n    untuk k dalam &p { cetak(k, \":\", p[k]) }\n    cetak(p.keluarkan(\"b\"), p.punya(\"b\"))\n\n    ubah h: Himpunan<Titik> = himpunan()\n    h.tambah(Titik { x: 1, y: \"a\" })\n    h.tambah(Titik { x: 1, y: \"a\" })\n    h.tambah(Titik { x: 2, y: \"a\" })\n    untuk t dalam h { cetak(t.x, t.y) }\n    cetak(h.panjang(), h.punya(Titik { x: 2, y: \"a\" }), h.punya(Titik { x: 2, y: \"b\" }))\n\n    ubah w: Peta<Warna, Daftar<bil>> = peta()\n    w[Warna::Merah] = daftar()\n    w[Warna::Kustom(3, \"x\")] = daftar()\n    w[Warna::Merah].tambah(5)\n    w[Warna::Merah].tambah(6)\n    w[Warna::Kustom(3, \"x\")].tambah(7)\n    untuk k, v dalam w {\n        ubah n = 0\n        untuk i, x dalam v { n += (i + 1) * x }\n        cetak(panjang(v), \" \", n)\n    }\n    ubah d = w.keluarkan(Warna::Merah)\n    d[0] = 9\n    cetak(d[0], d[1], panjang(w))\n    ubah s: Peta<bil, Titik> = peta()\n    s[7] = Titik { x: 1, y: \"z\" }\n    s[7].x = 5\n    s[7].y = s[7].y + \"!\"\n    cetak(s[7].x, s[7].y)\n    untuk i, c dalam \"abc\" { tulis(i, c, \" \") }\n    cetak(\"\")\n    cetak(s[8].x)\n}\n",
];

fn korpus() -> Vec<String> {
    let mut k: Vec<String> = BENIH_PROGRAM.iter().map(|s| s.to_string()).collect();
    let akar = Path::new(env!("CARGO_MANIFEST_DIR"));
    for dir in ["contoh", "uji/tolak", "bench"] {
        if let Ok(isi) = std::fs::read_dir(akar.join(dir)) {
            let mut berkas: Vec<_> = isi.flatten().map(|e| e.path()).collect();
            berkas.sort();
            for b in berkas {
                if b.extension().is_some_and(|e| e == "ns") {
                    if let Ok(t) = std::fs::read_to_string(&b) {
                        k.push(t);
                    }
                }
            }
        }
    }
    // Program yang tertanam di uji regresi: sumber variasi yang paling kaya.
    for uji in [
        "tests/regresi.rs",
        "tests/percabangan.rs",
        "tests/peta.rs",
        "tests/pinjaman.rs",
        "tests/nilai_utuh.rs",
        "tests/rekursif.rs",
        "tests/closure.rs",
    ] {
        let t = std::fs::read_to_string(akar.join(uji)).unwrap_or_default();
        for bagian in t.split("r#\"").skip(1) {
            if let Some((isi, _)) = bagian.split_once("\"#") {
                if isi.contains("fungsi") {
                    k.push(isi.to_string());
                }
            }
        }
    }
    k
}

fn mutasi(r: &mut Acak, korpus: &[String]) -> String {
    let mut s: Vec<u8> = r.pilih(korpus).as_bytes().to_vec();
    let n = 1 + r.bawah(6);
    for _ in 0..n {
        let pos = r.bawah(s.len() + 1);
        match r.bawah(9) {
            // Sisipkan potongan sintaks.
            0..=2 => {
                let p = r.pilih(POTONGAN).as_bytes();
                s.splice(pos..pos, p.iter().copied());
            }
            // Hapus rentang pendek.
            3 => {
                let akhir = (pos + 1 + r.bawah(12)).min(s.len());
                if pos < akhir {
                    s.drain(pos..akhir);
                }
            }
            // Ganti satu byte dengan byte acak (bisa memecah UTF-8).
            4 => {
                if pos < s.len() {
                    s[pos] = r.berikut() as u8;
                }
            }
            // Gandakan sepotong program.
            5 => {
                let a = r.bawah(s.len() + 1);
                let b = (a + r.bawah(80)).min(s.len());
                let salinan = s[a..b].to_vec();
                s.splice(pos..pos, salinan);
            }
            // Sambung dengan potongan program lain.
            6 => {
                let lain = r.pilih(korpus).as_bytes();
                let a = r.bawah(lain.len() + 1);
                let b = (a + r.bawah(200)).min(lain.len());
                s.splice(pos..pos, lain[a..b].iter().copied());
            }
            // Ganti angka dengan nilai ekstrem.
            7 => {
                if let Some(i) = s[pos.min(s.len())..].iter().position(u8::is_ascii_digit) {
                    let i = pos + i;
                    let ekstrem = *r.pilih(&[
                        "0",
                        "-1",
                        "64",
                        "127",
                        "128",
                        "255",
                        "256",
                        "2147483648",
                        "9223372036854775807",
                    ]);
                    s.splice(i..i + 1, ekstrem.bytes());
                }
            }
            // Potong program.
            _ => s.truncate(pos),
        }
    }
    String::from_utf8_lossy(&s).into_owned()
}

/// Jalankan satu masukan melalui seluruh pipeline. Panik apa pun adalah bug.
/// Mengembalikan `true` bila program lolos analisis (dan karenanya juga
/// dibangkitkan IR-nya, dibuktikan, dan dijalankan).
fn uji_satu(teks: &str) -> bool {
    let opsi = OpsiMuat {
        boleh_takaman: true,
        boleh_modul: true,
    };
    uji_pemuatan(kompilasi::muat_teks("fuzz.ns", teks, opsi), "fuzz.ns")
}

fn uji_pemuatan(hasil: Result<Program, Gagal>, berkas: &str) -> bool {
    let p = match hasil {
        Ok(p) => p,
        Err(g) => {
            // Setiap penolakan punya alasan, dan galat susulan tidak bocor.
            let diag = g.diagnostik();
            assert!(!diag.is_empty(), "ditolak tanpa galat");
            for d in diag {
                assert!(!d.pesan.contains(SEBUTAN_GALAT), "{}", d.pesan);
            }
            return false;
        }
    };
    let _ = kompilasi::bangun::ir(&p, true, 0);
    let _ = kompilasi::bangun::ir(&p, false, 2);
    let _ = nusa::bukti::periksa(&p.ast, &p.sema, berkas);
    let _ = nusa::tafsir::jalan_uji(
        &p.ast,
        &p.sema,
        20_000,
        b"12\nhalo, dunia\r\n\n-5\nakhir",
        &["7".into(), "a b".into()],
    );
    true
}

/// Jalankan `f` di utas bertumpukan 256 MiB, sama dengan CLI `nusa`.
fn dengan_tumpukan(f: impl FnOnce() + Send + 'static) {
    let h = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(f)
        .expect("utas fuzz");
    if let Err(e) = h.join() {
        panic::resume_unwind(e);
    }
}

#[test]
fn fuzz_pipeline_tidak_panik() {
    dengan_tumpukan(fuzz_pipeline);
}

fn fuzz_pipeline() {
    // VC dibangun tetapi tidak dikirim ke Z3 (cepat dan deterministik).
    std::env::set_var("NUSA_Z3", "/tidak/ada/z3");
    let iterasi: usize = std::env::var("NUSA_FUZZ_ITER")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1500);
    let benih: u64 = std::env::var("NUSA_FUZZ_BENIH")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(0x5EED_1234);
    // NUSA_FUZZ_SIMPAN=<dir> menyimpan setiap masukan (mis. untuk
    // membandingkan keluaran dua versi kompiler).
    let simpan = std::env::var("NUSA_FUZZ_SIMPAN")
        .ok()
        .map(std::path::PathBuf::from);
    if let Some(d) = &simpan {
        let _ = std::fs::create_dir_all(d);
    }
    let korpus = korpus();
    assert!(korpus.len() > 20, "korpus terlalu kecil");
    let mut r = Acak::baru(benih);
    let lapor_lama = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    let mut gagal = Vec::new();
    let mut lolos = 0usize;
    for k in 0..iterasi {
        // Sepertiga masukan adalah program sah hasil generator bertipe (agar
        // IR, VC, dan penafsir benar-benar teruji, bukan hanya penolakan),
        // sebagian lagi mutasi dari program tersebut.
        let t = match k % 6 {
            0 | 3 => umum::program(&mut r),
            1 => {
                let g = vec![umum::program(&mut r)];
                mutasi(&mut r, &g)
            }
            _ => mutasi(&mut r, &korpus),
        };
        if let Some(d) = &simpan {
            let _ = std::fs::write(d.join(format!("f{k}.ns")), &t);
        }
        match panic::catch_unwind(AssertUnwindSafe(|| uji_satu(&t))) {
            Ok(true) => lolos += 1,
            Ok(false) => {}
            Err(_) => {
                gagal.push(t);
                if gagal.len() >= 5 {
                    break;
                }
            }
        }
    }
    panic::set_hook(lapor_lama);
    eprintln!("fuzz: {iterasi} masukan, {lolos} lolos analisis dan dijalankan");
    if let Some(contoh) = gagal.first() {
        // Ulangi sekali dengan penanganan panik bawaan agar pesannya tampil.
        let _ = panic::catch_unwind(AssertUnwindSafe(|| {
            uji_satu(contoh);
        }));
        panic!(
            "{} masukan membuat pipeline panik; contoh terkecil:\n-----\n{}\n-----",
            gagal.len(),
            gagal.iter().min_by_key(|s| s.len()).unwrap_or(contoh)
        );
    }
}

/// Program acak yang dipecah menjadi beberapa berkas, dengan sebagian
/// berkasnya dirusak.
#[test]
fn fuzz_modul_tidak_panik() {
    dengan_tumpukan(fuzz_modul);
}

fn fuzz_modul() {
    std::env::set_var("NUSA_Z3", "/tidak/ada/z3");
    let angka = |nama: &str| std::env::var(nama).ok().and_then(|v| v.parse::<u64>().ok());
    let iterasi = angka("NUSA_FUZZ_ITER").unwrap_or(1500) / 3;
    let benih = angka("NUSA_FUZZ_BENIH").unwrap_or(0x5EED_4321);
    let mut r = Acak::baru(benih ^ 0xBEEF);
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("fuzz-modul-{benih}"));
    let _ = std::fs::create_dir_all(&dir);
    let utama = dir.join("utama.ns");
    let utama = utama.to_str().unwrap();
    let opsi = OpsiMuat {
        boleh_takaman: true,
        boleh_modul: true,
    };
    let mut lolos = 0;
    for k in 0..iterasi {
        let src = umum::program(&mut r);
        let mut berkas = pecah::pecah(&mut r, &src);
        let korpus: Vec<String> = berkas.iter().map(|b| b.1.clone()).collect();
        for _ in 0..k % 4 {
            let i = r.bawah(berkas.len());
            let asal = vec![berkas[i].1.clone()];
            berkas[i].1 = if r.peluang(80) {
                mutasi_ringan(&mut r, &asal, &korpus)
            } else {
                mutasi(&mut r, &asal)
            };
        }
        for (nama, isi) in &berkas {
            std::fs::write(dir.join(format!("{nama}.ns")), isi).unwrap();
        }
        let hasil = panic::catch_unwind(AssertUnwindSafe(|| {
            uji_pemuatan(kompilasi::muat(utama, opsi), utama)
        }));
        match hasil {
            Ok(b) => lolos += u64::from(b),
            Err(e) => {
                eprintln!("berkasnya ada di {}", dir.display());
                panic::resume_unwind(e);
            }
        }
    }
    eprintln!("fuzz modul: {iterasi} program, {lolos} lolos analisis dan dijalankan");
    assert!(lolos * 5 >= iterasi, "terlalu sedikit yang lolos: {lolos}");
}

/// Hapus, gandakan, atau pindahkan satu baris utuh: sintaksnya hampir selalu
/// tetap sah, jadi yang diuji adalah ruang nama dan analisis.
fn mutasi_ringan(r: &mut Acak, asal: &[String], korpus: &[String]) -> String {
    let mut baris: Vec<&str> = asal[0].lines().collect();
    let sumber: Vec<&str> = r.pilih(korpus).lines().collect();
    let tingkat_atas = |b: &[&str]| -> Vec<usize> {
        let awal = ["impor ", "jenis ", "struk ", "enumerasi "];
        (0..b.len())
            .filter(|i| awal.iter().any(|a| b[*i].starts_with(a)))
            .collect()
    };
    let (sini, sana) = (tingkat_atas(&baris), tingkat_atas(&sumber));
    match r.bawah(3) {
        0 if !sini.is_empty() => {
            baris.remove(*r.pilih(&sini));
        }
        _ if !sana.is_empty() => baris.insert(0, sumber[*r.pilih(&sana)]),
        _ => baris.push("impor \"m1\""),
    }
    baris.join("\n") + "\n"
}

#[test]
fn masukan_patologis_tidak_panik() {
    dengan_tumpukan(masukan_patologis);
}

fn masukan_patologis() {
    let kasus = [
        String::new(),
        "\u{0}".repeat(1000),
        "(".repeat(100_000),
        "{".repeat(100_000),
        "[".repeat(50_000) + &"]".repeat(50_000),
        "fungsi utama() -> bil { kembali ".to_string() + &"-".repeat(100_000) + "1 }",
        "fungsi utama() -> bil { kembali ".to_string() + &"1 + ".repeat(100_000) + "1 }",
        "\"".repeat(10_001),
        "/*".repeat(10_000),
        "fungsi utama() -> bil { cetak(\"".to_string() + &"{".repeat(10_000) + "\") kembali 0 }",
        "fungsi utama() -> bil { ubah x: [bil; 99999999999] = [0]; kembali 0 }".to_string(),
        "fungsi utama() -> bil { kembali 99999999999999999999999999 }".to_string(),
        "fungsi utama() -> bil { kembali 1 << 64 }".to_string(),
        "fungsi utama() -> bil { kembali -9223372036854775808 / -1 }".to_string(),
        "fungsi utama() -> bil { kembali (-9223372036854775807 - 1) % -1 }".to_string(),
        "fungsi utama() -> bil { takaman { kembali 5 / 0 } }".to_string(),
        "fungsi utama() -> bil { takaman { kembali 1 << 200 } }".to_string(),
        "fungsi utama() -> bil { tetap t: teks = \"ab\"; kembali t[5] sebagai bil }".to_string(),
        "fungsi utama() -> bil { selama benar { } kembali 0 }".to_string(),
        "fungsi f() -> bil { kembali f() }\nfungsi utama() -> bil { kembali f() }".to_string(),
        "fungsi utama() -> bil { ".to_string()
            + &"jika benar { } selain ".repeat(20_000)
            + "{ } kembali 0 }",
        "fungsi utama() -> bil { ".to_string()
            + &"jika benar { } selain ".repeat(999)
            + "{ } kembali 0 }",
    ];
    std::env::set_var("NUSA_Z3", "/tidak/ada/z3");
    for k in &kasus {
        let hasil = panic::catch_unwind(AssertUnwindSafe(|| {
            uji_satu(k);
        }));
        let cuplikan: String = k.chars().take(80).collect();
        assert!(hasil.is_ok(), "panik pada masukan: {cuplikan:?}");
    }
}
