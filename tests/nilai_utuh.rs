//! Nilai utuh lewat pinjaman: `x + 1` dan `x = v` dengan `x: &ubah T`.
//!
//! Program sah dijalankan oleh penafsir, biner biasa, dan (bila clang ada)
//! biner ber-AddressSanitizer + LeakSanitizer; ketiganya harus mencetak hal
//! yang sama. Sisanya memeriksa aturan kepemilikannya dan REPL.

#[path = "umum/mesin.rs"]
mod mesin;

use mesin::{jalankan, nusa, teks, tulis};

const KELOMPOK: &str = "nilai_utuh";

fn berjalan(nama: &str, isi: &str, harap: &str) {
    mesin::berjalan(KELOMPOK, nama, isi, b"", harap);
}

/// Tiap jenis nilai dibaca lewat `&`, diganti lewat `&ubah`, diteruskan, dan
/// dipinjam ulang.
const SEMUA_JENIS: &str = r#"struk T { x: bil, n: teks }
struk H { d: Daftar<bil>, t: T }
enumerasi W { P, Q }
enumerasi E { N, A(bil, teks), D(Daftar<bil>) }
fungsi set(x: &ubah bil) { x = 3 }
fungsi naik(x: &ubah bil) { x = x + 1; x += 1 }
fungsi baca(x: &bil) -> bil { kembali x * 2 + x }
fungsi teruskan(x: &ubah bil) { naik(x); naik(&ubah x); cetak(baca(x), baca(&x), x) }
fungsi tbh(t: &ubah teks) { t += "a"; t = t + "b"; t = "<{t}>" }
fungsi tl(t: &teks) { cetak(t, panjang(t), t[0], t[1..], t == "x", t < "z", t.cari("b"), t + "!"); untuk c dalam t { tulis(c, ' ') } cetak("") }
fungsi ganti_t(x: &ubah T) { x = T { x: x.x + 1, n: x.n + "!" } }
fungsi tukar(a: &ubah T, b: &ubah T) { tetap c: T = a; a = b; b = c }
fungsi ganti_h(x: &ubah H) { ubah d: Daftar<bil> = daftar(); d.tambah(7); d.tambah(8); x = H { d: d, t: x.t } }
fungsi kosongkan(d: &ubah Daftar<bil>) { d = daftar(); d.tambah(5) }
fungsi balik(w: &ubah W) { cocok w { kasus P { w = W::Q } kasus Q { w = W::P } } }
fungsi maju(e: &ubah E) { cocok e { kasus A(n, s) { e = E::A(n + 1, s + "x") } kasus N { e = E::A(0, "") } lainnya { e = E::N } } }
fungsi arr(a: &ubah [bil; 3]) { a = [a[2], a[1], a[0]]; a[1] = a[1] * 10 }
fungsi log2(a: &log, b: &ubah log) { b = bukan a dan b; jika a { cetak("a") } selain jika b { cetak("b") } }
fungsi idx(i: &bil, a: [bil]) -> bil { ubah s = 0; untuk k dalam 0..i { s += a[k] } kembali s + a[i] }
fungsi pch(p: &ubah pecah) { p = p * 2.0; p /= 4.0; p = -p }
fungsi hr(h: &ubah huruf) { jika h == 'a' { h = 'b' } }
fungsi salin(x: &T) -> T { tetap y: T = x; kembali y }
fungsi salin2(x: &T) -> T { kembali x }
fungsi maks(a: &bil, b: &bil) -> bil { kembali jika a > b { a } lain { b } }
fungsi tukar_d(a: &ubah Daftar<bil>, b: &ubah Daftar<bil>) { tetap c = a; a = b; b = c }
fungsi geser(h: &ubah H) { tetap d = h.d; ubah k: Daftar<bil> = daftar(); untuk x dalam d { k.tambah(x * 2) } h.d = k }
fungsi pakai_e(e: &ubah E) { e = cocok e { kasus D(d) -> E::A(panjang(d), "d"), lainnya -> E::N } }
fungsi lewat(a: &ubah bil, b: &bil) { a = b; a += b }
fungsi utama() {
    ubah x = 1
    set(&ubah x); cetak(x)
    naik(&ubah x); cetak(x)
    teruskan(&ubah x); cetak(x)
    ubah t = "k"
    tbh(&ubah t); cetak(t); tl(&t)
    ubah a = T { x: 1, n: "a" }
    ubah b = T { x: 2, n: "b" }
    ganti_t(&ubah a); tukar(&ubah a, &ubah b); cetak(a.x, a.n, b.x, b.n)
    ubah h = H { d: daftar(), t: a }
    ganti_h(&ubah h); cetak(panjang(h.d), h.d[1], h.t.n)
    geser(&ubah h); cetak(h.d[0], h.d[1])
    naik(&ubah h.t.x); cetak(h.t.x); tbh(&ubah h.t.n); cetak(h.t.n)
    kosongkan(&ubah h.d); cetak(panjang(h.d), h.d[0])
    ubah w = W::P
    balik(&ubah w); cetak(w); balik(&ubah w); cetak(w)
    ubah e = E::N
    maju(&ubah e); maju(&ubah e); cetak(e == E::A(1, "x"))
    pakai_e(&ubah e); cetak(e == E::N)
    ubah l = [1, 2, 3]
    arr(&ubah l); cetak(l[0], l[1], l[2]); naik(&ubah l[1]); cetak(l[1])
    ubah q = benar; tetap ya = benar; tetap tdk = salah; log2(&tdk, &ubah q); log2(&ya, &ubah q); cetak(q)
    tetap dua = 2; cetak(idx(&dua, l))
    ubah p = 3.0; pch(&ubah p); cetak(p)
    ubah c = 'a'; hr(&ubah c); cetak(c)
    cetak(salin(&a).n, salin2(&b).n, maks(&dua, &x))
    ubah d1: Daftar<bil> = daftar(); d1.tambah(1); ubah d2: Daftar<bil> = daftar(); d2.tambah(2); d2.tambah(3)
    tukar_d(&ubah d1, &ubah d2); cetak(panjang(d1), panjang(d2), d1[1], d2[0])
    naik(&ubah d1[1]); cetak(d1[1])
    lewat(&ubah x, &dua); cetak(x)
    { tetap r = &ubah x; r = 9; r += 1; tetap s = r; cetak(s, r) } cetak(x)
    ubah m = 5; ubah n = 6
    { tetap rs = [&ubah m, &ubah n]; rs[0] = rs[1] + 1; rs[1] += rs[0]; naik(rs[0]); cetak(rs[0], rs[1]) } cetak(m, n)
    ubah ld: Daftar<&bil> = daftar(); ld.tambah(&m); ld.tambah(&n)
    ubah jum = 0; untuk v dalam ld { jum += v } cetak(jum, ld[0] + ld[1])
}"#;

#[test]
fn semua_jenis_nilai_dibaca_dan_diganti() {
    berjalan(
        "semua",
        SEMUA_JENIS,
        r#"3
5
27279
9
<kab>
<kab>5<kab>salahbenar3<kab>!
< k a b > 
2b2a!
28b
1416
4
<bab>
15
Q
P
benar
benar
3201
22
b
a
salah
26
-1.5
b
ba!9
2131
5
4
1010
10
913
913
2222
"#,
    );
}

/// Isi yang memiliki heap dipindahkan keluar dari pinjamannya, lalu tempatnya
/// diisi lagi sebelum pinjaman itu berakhir.
const ISI_HEAP: &str = r#"struk Titik { x: bil, y: bil }
struk Kotak { isi: Daftar<teks>, awal: Titik, nama: teks }
enumerasi Mesin { Diam, Jalan(bil), Muat(Daftar<teks>, bil), Selesai(teks) }
struk Dunia { m: Mesin, log_: Daftar<teks>, n: bil }
fungsi langkah(m: &ubah Mesin) {
    m = cocok m {
        kasus Diam -> Mesin::Jalan(1),
        kasus Jalan(n) -> jika n > 2 { Mesin::Muat(daftar(), n) } lain { Mesin::Jalan(n + 1) },
        kasus Muat(d, n) -> jika panjang(d) < 2 { ubah b: Daftar<teks> = daftar(); untuk s dalam d { b.tambah(s) } b.tambah("k{n}"); Mesin::Muat(b, n + 1) } lain { Mesin::Selesai(d[0] + d[1]) },
        kasus Selesai(_) -> Mesin::Diam
    }
}
fungsi teruskan(m: Mesin) -> Mesin {
    cocok m {
        kasus Muat(d, n) { ubah b = d; b.tambah("z"); kembali Mesin::Muat(b, n) }
        kasus Diam { kembali Mesin::Muat(daftar(), 0) }
        lainnya { }
    }
    kembali Mesin::Diam
}
fungsi rupa(m: &Mesin) -> teks {
    kembali cocok m { kasus Diam -> "diam", kasus Jalan(n) -> "jalan {n}", kasus Muat(d, n) -> "muat {panjang(d)} {n}", kasus Selesai(t) -> "selesai " + t }
}
fungsi dunia(w: &ubah Dunia) {
    w.log_.tambah(rupa(&w.m))
    langkah(&ubah w.m)
    w.n += 1
}
fungsi pindah_dunia(w: &ubah Dunia) {
    w.m = teruskan(w.m)
    w.m = teruskan(w.m)
    tetap l = w.log_
    ubah baru: Daftar<teks> = daftar()
    untuk s dalam l { baru.tambah("<" + s + ">") }
    w.log_ = baru
}
fungsi utuh(w: &ubah Dunia) {
    ubah lama = w
    lama.n = lama.n * 10
    lama.log_.tambah("utuh")
    w = lama
}
fungsi bersyarat(d: &ubah Daftar<teks>, a: log) {
    jika a { tetap y = d; d = daftar(); d.tambah(y[0]) }
    jika bukan a { d = daftar() }
    untuk i dalam 0..3 { ubah y = d; y.tambah("i{i}"); jika i == 1 { d = y; lanjut } d = y }
}
fungsi dalam_blok(k: &ubah Kotak) {
    { tetap r = &ubah k.isi; ubah v = r; v.tambah("v"); r = v; r.tambah("r") }
    { tetap r = &ubah k.awal; r = Titik { x: r.y, y: r.x }; r.x += 100 }
    { tetap r = &ubah k.nama; r += "-"; r = r + r }
    k.nama += "."
}
fungsi buat() -> Kotak { ubah d: Daftar<teks> = daftar(); d.tambah("a"); kembali Kotak { isi: d, awal: Titik { x: 1, y: 2 }, nama: "n" } }
fungsi ganti(k: &ubah Kotak) { k = buat(); k.isi.tambah("g") }
fungsi rekursi(d: &ubah Daftar<teks>, n: bil) { jika n > 0 { ubah a = d; a.tambah("{n}"); rekursi(&ubah a, n - 1); d = a } }
fungsi pilih(a: &ubah teks, b: &ubah teks, k: log) { jika k { a = b } lain { b = a } a += "1"; b += "2" }
fungsi larik(a: &ubah [teks; 3], n: bil) { ubah c = a; c[n] += "c"; a = c; a[0] = a[1] + a[2] }
fungsi larik2(a: &ubah [[bil; 3]; 4]) { tetap b: [bil; 3] = a[0]; a[0] = a[1]; a[1] = b; a = a; a = jika b[0] > 0 { a[2][2] = 7; a } lain { a } }
struk Ek { t: teks, p: Titik }
fungsi elemen(d: &ubah Daftar<Ek>) { untuk i dalam 0..panjang(d) { tetap l: Ek = d[i]; ganti_ek(&ubah d[i], &l); naikkan(&ubah d[i].p.x); sambungkan(&ubah d[i].t) } { tetap r = &ubah d[0]; r = Ek { t: r.t + "R", p: r.p } } }
fungsi ganti_ek(k: &ubah Ek, a: &Ek) { k = a; k.t += "E"; k = Ek { t: k.t + a.t, p: k.p } }
fungsi naikkan(x: &ubah bil) { x *= 5 }
fungsi sambungkan(t: &ubah teks) { t = "{t}{panjang(t)}" + t }
fungsi utama() {
    ubah m = Mesin::Diam
    untuk i dalam 0..12 { langkah(&ubah m); cetak(rupa(&m)) }
    ubah w = Dunia { m: m, log_: daftar(), n: 0 }
    untuk i dalam 0..5 { dunia(&ubah w) }
    pindah_dunia(&ubah w); utuh(&ubah w)
    untuk s dalam w.log_ { cetak(s) } cetak(rupa(&w.m), w.n)
    ubah d: Daftar<teks> = daftar(); d.tambah("x"); d.tambah("y")
    bersyarat(&ubah d, benar); untuk s dalam d { tulis(s, ' ') } cetak("")
    bersyarat(&ubah d, salah); untuk s dalam d { tulis(s, ' ') } cetak("")
    ubah k = buat(); dalam_blok(&ubah k)
    untuk s dalam k.isi { tulis(s, ' ') } cetak(k.awal.x, k.awal.y, k.nama)
    ganti(&ubah k); cetak(panjang(k.isi), k.nama)
    rekursi(&ubah d, 5); untuk s dalam d { tulis(s, ' ') } cetak("")
    ubah a = "aa"; ubah b = "bb"
    pilih(&ubah a, &ubah b, benar); cetak(a, ' ', b); pilih(&ubah a, &ubah b, salah); cetak(a, ' ', b)
    ubah l = ["p", "q", "r"]; larik(&ubah l, 2); cetak(l[0], l[1], l[2])
    ubah g = [[1, 2, 3], [4, 5, 6], [7, 8, 9], [0, 0, 0]]; larik2(&ubah g); cetak(g[0][0], g[1][0], g[2][2])
    ubah dk: Daftar<Ek> = daftar(); dk.tambah(Ek { t: "e1", p: Titik { x: 1, y: 2 } }); dk.tambah(Ek { t: "e2", p: Titik { x: 3, y: 4 } }); elemen(&ubah dk)
    untuk e dalam dk { cetak(e.t, e.p.x) }
}"#;

#[test]
fn isi_heap_dipindahkan_lalu_diisi_lagi_tanpa_bocor() {
    berjalan(
        "heap",
        ISI_HEAP,
        r#"jalan 1
jalan 2
jalan 3
muat 0 3
muat 1 4
muat 2 5
selesai k3k4
diam
jalan 1
jalan 2
jalan 3
muat 0 3
<muat 0 3>
<muat 1 4>
<muat 2 5>
<selesai k3k4>
<diam>
utuh
muat 0 050
x i0 i1 i2 
i0 i1 i2 
a v r 1021n-n-.
2n
i0 i1 i2 5 4 3 2 1 
bb1 bb2
bb11 bb12
qrcqrc
417
e1Ee15e1Ee1R5
e2Ee25e2Ee215
"#,
    );
}

/// Ikatan `kasus` atas `&ubah` yang ditulis cabangnya merujuk muatannya,
/// termasuk angka dan teks.
const MUATAN: &str = r#"struk T { x: bil, y: bil }
enumerasi W { P, Q }
enumerasi E { N, A(bil, teks), F(pecah, log, huruf, W, bil8), T(T, bil), K(Kc, bil) }
enumerasi Kc { U, V(bil, teks) }
struk S { e: E, n: bil }
fungsi naik(x: &ubah bil) { x += 1 }
fungsi f(e: &ubah E) { cocok e { kasus A(n, s) { n += 1; naik(n); naik(&ubah n); s += "x"; s = s + "{n}" } lainnya { } } }
fungsi g(e: &ubah E) { cocok e {
  kasus F(p, l, h, w, b) { p = p * 2.0; l = bukan l; h = 'z'; w = jika w == W::P { W::Q } lain { W::P }; b = b + 1 }
  kasus T(t, n) { t = T { x: t.y, y: t.x }; n = n + t.x }
  kasus K(k, n) { cocok k { kasus V(m, s) { m += n; s = "{m}" + s } kasus U { k = Kc::V(n, "u") } } n = 9 }
  lainnya { e = E::A(5, "n") } } }
fungsi h(e: &ubah E) { cocok e { kasus A(n, s) { { ubah n = n; n += 1; cetak(n) } ubah k = n; k += 1; e = E::A(k, s + "b") } lainnya { } } }
fungsi rupa(e: &E) -> teks { kembali cocok e { kasus A(n, s) -> "A {n} {s}", kasus F(p, l, h, w, b) -> "F {p} {l} {h} {w == W::P} {b}", kasus T(t, n) -> "T {t.x} {t.y} {n}", kasus K(k, n) -> cocok k { kasus V(m, s) -> "K {m} {s} {n}", lainnya -> "K U {n}" }, lainnya -> "N" } }
fungsi utama() {
  ubah e = E::A(1, "a" + "b"); f(&ubah e); cetak(rupa(&e)); h(&ubah e); cetak(rupa(&e))
  ubah semua = [E::N, E::N]
  semua[0] = E::F(1.5, benar, 'a', W::P, 3)
  semua[1] = E::T(T { x: 1, y: 2 }, 10)
  untuk i dalam 0..2 { g(&ubah semua[i]); cetak(rupa(&semua[i])) }
  ubah s = S { e: E::K(Kc::U, 4), n: 1 }
  g(&ubah s.e); cetak(rupa(&s.e)); g(&ubah s.e); cetak(rupa(&s.e))
  s.e = E::N; g(&ubah s.e); cetak(rupa(&s.e))
  cocok &ubah s.e { kasus A(n, _) -> { n = n * 7 }, lainnya { } } cetak(rupa(&s.e))
  untuk i dalam 0..3 { cocok &ubah s.e { kasus A(n, t) { n = n + i; jika i == 1 { lanjut } t += "!" } lainnya { } } } cetak(rupa(&s.e))
}"#;

#[test]
fn muatan_apa_pun_dapat_diganti_di_tempatnya() {
    berjalan(
        "muatan",
        MUATAN,
        r#"A 4 abx4
5
A 5 abx4b
F 3 salah z salah 4
T 2 1 12
K 4 u 9
K 13 13u 9
A 5 n
A 35 n
A 38 n!!
"#,
    );
}

const ALAT: &str = r#"
struk T { x: bil, n: teks }
struk H { d: Daftar<bil>, t: T }
struk G { h: H, e: E, k: bil }
enumerasi W { P, Q }
enumerasi E { N, A(bil, teks), D(Daftar<bil>) }
fungsi lihat(h: &H) { }
fungsi ubahlah(h: &ubah H) { }
fungsi dua(a: &ubah H, b: &ubah H) { }
fungsi dub(a: &ubah bil, b: &bil) { }
fungsi olah(h: H) -> H { kembali h }
fungsi olah_d(d: Daftar<bil>) -> Daftar<bil> { kembali d }
fungsi pj(d: Daftar<bil>, n: bil) -> Daftar<bil> { kembali d }
fungsi irisan(a: &ubah [bil; 3]) { }
"#;

fn periksa(nama: &str, params: &str, badan: &str) -> (bool, String) {
    let isi = format!("{ALAT}fungsi uji_({params}) {{ {badan} }}\nfungsi utama() {{ }}\n");
    let f = tulis(KELOMPOK, nama, &isi);
    let o = nusa(&["periksa", f.to_str().unwrap()]);
    (o.status.success(), teks(&o.stderr))
}

fn kode_galat(g: &str) -> Vec<&str> {
    g.lines()
        .filter_map(|b| b.strip_prefix("galat[")?.split(']').next())
        .collect()
}

#[test]
fn kesalahan_ditunjuk_dengan_kode_yang_tepat() {
    // Kode galatnya, parameter fungsinya, dan badannya.
    const KASUS: &[(&str, &str, &str)] = &[
        ("E0306", "x: &bil", "x = 1"),
        ("E0306", "x: &bil", "x += 1"),
        ("E0306", "x: &teks", r#"x += "a""#),
        ("E0306", "x: &T", r#"x = T { x: 1, n: "" }"#),
        ("E0377", "x: &ubah H", "tetap y = x"),
        ("E0377", "x: &ubah H", "ubah y = x; y.d.tambah(1)"),
        ("E0377", "x: &ubah H", "tetap y = x.d"),
        ("E0377", "x: &H", "tetap y: H = x"),
        ("E0377", "x: &H", "ubah y = x"),
        ("E0377", "x: &H", "tetap y = x.d"),
        ("E0377", "x: &H", "tetap y = olah(x)"),
        ("E0377", "x: &ubah H, a: log", "jika a { tetap y = x }"),
        (
            "E0377",
            "x: &ubah H, a: log",
            r#"jika a { tetap y = x } lain { x = H { d: daftar(), t: T { x: 1, n: "" } } }"#,
        ),
        (
            "E0377",
            "x: &ubah H, a: log",
            "tetap y = x; jika a { x = y } lain { }",
        ),
        (
            "E0377",
            "x: &ubah H, a: log",
            "tetap y = x; jika a { kembali } x = y",
        ),
        ("E0320", "x: &ubah H", "tetap y = x; lihat(x); x = y"),
        ("E0320", "x: &ubah H", "tetap y = x; cetak(x.t.x); x = y"),
        ("E0320", "x: &ubah H", "tetap y = x.d; lihat(x); x.d = y"),
        ("E0320", "x: &ubah H", "tetap y = x.d; ubahlah(x); x.d = y"),
        ("E0320", "x: &ubah H", "tetap y = x.d; tetap z = x; x = z"),
        ("E0320", "x: &ubah H", "tetap y = x; x.d = daftar(); x = y"),
        ("E0320", "x: &ubah H", "selama benar { tetap y = x }"),
        (
            "E0377",
            "x: &ubah H, a: log",
            "selama benar { tetap y = x; jika a { henti } x = y }",
        ),
        (
            "E0320",
            "x: &ubah H, a: log",
            "selama benar { tetap y = x; jika a { lanjut } x = y }",
        ),
        (
            "E0377",
            "x: &ubah H, a: log",
            "selama benar { tetap r = &ubah x.d; tetap y = r; jika a { henti } r = y }",
        ),
        (
            "E0377",
            "x: &ubah H, a: log",
            "selama benar { tetap r = &ubah x.d; tetap y = r; jika a { lanjut } r = y }",
        ),
        (
            "E0377",
            "x: &ubah H",
            "{ tetap r = &ubah x.d; tetap y = r }",
        ),
        (
            "E0307,E0377",
            "x: &ubah H",
            r#"tetap r = &ubah x.d; tetap y = r; x = H { d: y, t: T { x: 1, n: "" } }"#,
        ),
        ("E0307,E0331", "x: &ubah H", "tetap r = &x.d; x = olah(x)"),
        ("E0307", "x: &ubah H", "tetap r = &x.d; x.d = daftar()"),
        ("E0307", "x: &ubah bil", "tetap r = &x; x = 2; cetak(r)"),
        ("E0321", "x: &ubah bil", "tetap r = &ubah x; cetak(x)"),
        ("E0333", "a: &ubah H", "dua(a, a)"),
        ("E0333", "a: &ubah bil", "dub(a, a)"),
        ("E0333", "a: &ubah bil", "dub(&ubah a, &a)"),
        (
            "E0307",
            "x: &ubah E",
            "cocok x { kasus D(d) { x = E::N } lainnya { } }",
        ),
        (
            "E0377",
            "x: &ubah E",
            "cocok x { kasus D(d) { tetap y = d } lainnya { } }",
        ),
        (
            "E0306",
            "x: &E",
            "cocok x { kasus D(d) { d = daftar() } lainnya { } }",
        ),
        (
            "E0377",
            "x: &ubah G",
            "cocok x.e { kasus D(d) { cetak(panjang(d)) } lainnya { } }",
        ),
        ("E0308", "x: &ubah [bil; 3]", "x = [1, 2]"),
        ("E0308", "x: &ubah bil", r#"x = "a""#),
        ("E0308", "x: &ubah bil", "x = benar"),
        ("E0308", "x: &ubah bil8, y: &bil", "x = y"),
        ("E0309", "x: &bil", "jika x { }"),
        ("E0330", "x: &bil", "cetak(bukan x)"),
        ("E0328", "x: &teks", "cetak(x * 2)"),
        ("E0126", "x: &&bil", "cetak(1)"),
        ("E0126", "x: &ubah &ubah bil", "x = 1"),
        ("E0126", "x: [&&bil]", "cetak(1)"),
        ("E0370", "x: &ubah [bil]", "ubah a = [1, 2]; x = a"),
        ("E0377", "x: &ubah H", "tetap a = [&ubah x]; tetap y = a[0]"),
        (
            "E0377",
            "x: &ubah H",
            r#"tetap y = jika x.t.x > 0 { x } lain { H { d: daftar(), t: T { x: 1, n: "" } } }"#,
        ),
        ("E0320", "x: &ubah Daftar<bil>", "x = pj(x, panjang(x))"),
        ("E0112", "x: &ubah bil", "x = x +"),
        ("E0370", "x: &ubah bil", "tetap y: &bil = x; cetak(y)"),
        (
            "E0307",
            "x: &ubah Daftar<bil>",
            "untuk i dalam x { x = daftar() }",
        ),
        (
            "E0307",
            "x: &ubah [bil; 3]",
            "untuk i dalam x { x = [1, 2, 3] }",
        ),
        ("E0301", "x: &ubah teks", "x[0] = 'a'"),
        ("E0327", "x: &ubah teks", "x += 1"),
        ("E0370", "d: &ubah Daftar<&bil>, x: &bil", "d.tambah(x)"),
        ("E0355", "x: &H", "ubahlah(x)"),
        ("E0332", "x: &H", "ubahlah(&ubah x)"),
        (
            "E0306",
            "e: E",
            "cocok e { kasus A(n, _) { n = 3 } lainnya { } }",
        ),
        (
            "E0306",
            "e: &E",
            r#"cocok e { kasus A(_, s) { s += "a" } lainnya { } }"#,
        ),
        (
            "E0306",
            "",
            "ubah f = E::N; cocok f { kasus D(d) { d = daftar() } lainnya { } }",
        ),
        (
            "E0307",
            "e: &ubah E",
            "cocok e { kasus A(n, _) { n = 3; e = E::N } lainnya { } }",
        ),
        (
            "E0308",
            "e: &ubah E",
            r#"cocok e { kasus A(n, _) { n = "a" } lainnya { } }"#,
        ),
        (
            "E0377",
            "e: &ubah E",
            "e = cocok e { kasus D(d) -> E::D(d), lainnya -> E::N }",
        ),
    ];
    let mut salah = Vec::new();
    for (i, (kode, params, badan)) in KASUS.iter().enumerate() {
        let (lolos, g) = periksa(&format!("tolak{i}"), params, badan);
        if lolos || kode_galat(&g).join(",") != *kode {
            salah.push(format!("{kode} ({params}) {badan}\n{g}"));
        }
    }
    assert!(salah.is_empty(), "{}", salah.join("\n"));
}

#[test]
fn bentuk_yang_sah_diterima() {
    const KASUS: &[(&str, &str)] = &[
        ("x: &H", "tetap y = x; lihat(y)"),
        ("x: &ubah H", "x = olah(x)"),
        ("x: &ubah H", "x.d = olah_d(x.d)"),
        ("x: &ubah G", "x.h.d = olah_d(x.h.d)"),
        ("x: &ubah H", "tetap y = x; x = olah(y)"),
        ("x: &ubah H", "tetap y = x; x = H { d: y.d, t: y.t }"),
        ("x: &ubah H, a: log", "jika a { tetap y = x; x = y }"),
        (
            "x: &ubah H, a: log",
            r#"jika a { tetap y = x } x = H { d: daftar(), t: T { x: 1, n: "" } }"#,
        ),
        (
            "x: &ubah H, a: log",
            r#"tetap y = x; jika a { gagal("z") } x = y"#,
        ),
        ("x: &ubah H", "tetap y = x.d; cetak(x.t.x); x.d = y"),
        (
            "x: &ubah H",
            r#"tetap y = x.d; x = H { d: y, t: T { x: 1, n: "" } }"#,
        ),
        ("x: &ubah H", "selama benar { tetap y = x; x = y }"),
        (
            "x: &ubah H, a: log",
            r#"selama benar { tetap y = x; jika a { henti } x = y } x = H { d: daftar(), t: T { x: 1, n: "" } }"#,
        ),
        (
            "x: &ubah H, a: log",
            "selama benar { tetap y = x; jika a { x = y; henti } x = y }",
        ),
        ("x: &ubah H", "{ tetap r = &ubah x.d; tetap y = r; r = y }"),
        ("x: &ubah H", "tetap r = &x.t; tetap y = x.d; x.d = y"),
        ("x: &ubah bil", "{ tetap r = &ubah x; r = 1 } x = 2"),
        ("a: &ubah bil, b: &bil", "dub(a, b)"),
        (
            "x: &ubah E",
            "cocok x { kasus D(_) { x = E::N } lainnya { } }",
        ),
        (
            "x: &ubah E",
            "cocok x { kasus D(d) { tetap y = d; d = y } lainnya { } }",
        ),
        (
            "x: &ubah E",
            "cocok x { kasus D(d) { d = olah_d(d) } lainnya { } }",
        ),
        (
            "x: &ubah G",
            "cocok x.e { kasus D(d) { x.e = E::D(d) } lainnya { } }",
        ),
        (
            "x: &ubah G",
            "cocok &x.e { kasus D(d) { cetak(panjang(d)) } lainnya { } }",
        ),
        ("x: &ubah [bil]", "cetak(x[0])"),
        (
            "x: &ubah bil",
            "ubah z = 1; tetap r = &ubah z; r = 5; cetak(r)",
        ),
        ("x: &ubah bil", "ubah r = x; r = 5; cetak(r, x)"),
        (
            "x: &ubah H",
            r#"tetap a = [&ubah x]; a[0] = H { d: daftar(), t: T { x: 1, n: "" } }"#,
        ),
        ("x: &ubah bil", "tetap a = [x, 1]; cetak(a[0])"),
        ("x: &bil", "tetap a = [x; 4]; cetak(a[0] + 1)"),
        ("x: &ubah bil", "tetap y = x; x = 3; cetak(y)"),
        (
            "x: &ubah H",
            r#"x = jika x.t.x > 0 { x } lain { H { d: daftar(), t: T { x: 1, n: "" } } }"#,
        ),
        ("x: &ubah Daftar<bil>", "x = pj(x, 1)"),
        ("x: &ubah bil", "tetap y = &x; cetak(y, x)"),
        ("x: &ubah H", "x = x"),
        ("x: &ubah H", "x.d = x.d"),
        ("x: &ubah H", "x.t = x.t"),
        ("x: &ubah bil", "untuk i dalam 0..x { x = 1 }"),
        ("x: &ubah W", "x = W::P; cetak(x == W::Q)"),
        ("x: &H", "lihat(&x); lihat(x)"),
        (
            "x: &ubah H",
            "lihat(x); ubahlah(x); lihat(&x); ubahlah(&ubah x)",
        ),
        (
            "e: &ubah E",
            "cocok e { kasus A(n, _) { e = E::N; cetak(n) } lainnya { } }",
        ),
        (
            "e: &ubah E",
            r#"cocok e { kasus A(n, _) { { ubah n = 1; n = 2; cetak(n) } e = E::A(n, "") } lainnya { } }"#,
        ),
        (
            "e: &ubah E",
            "tetap l = e; e = cocok l { kasus D(d) -> E::D(d), lainnya -> E::N }",
        ),
        (
            "e: &ubah E",
            "cocok e { kasus A(n, _) { jika n > 0 { tetap r = &ubah n; r = 3 } } lainnya { } }",
        ),
    ];
    let mut salah = Vec::new();
    for (i, (params, badan)) in KASUS.iter().enumerate() {
        let (lolos, g) = periksa(&format!("sah{i}"), params, badan);
        if !lolos {
            salah.push(format!("({params}) {badan}\n{g}"));
        }
    }
    assert!(salah.is_empty(), "{}", salah.join("\n"));
}

#[test]
fn isi_yang_belum_diisi_lagi_disebut_namanya() {
    let (_, g) = periksa(
        "pesan",
        "x: &ubah H, a: log",
        "tetap y = x.d; jika a { kembali } x.d = y",
    );
    assert!(
        g.contains("isi `x.d` dipindahkan keluar dari pinjamannya"),
        "{g}"
    );
    assert!(g.contains("saat fungsinya ditinggalkan `kembali`"), "{g}");
    assert!(g.contains("`x.d = …`"), "{g}");
}

#[test]
fn repl_menulis_lewat_pinjaman() {
    let masukan = "\
ubah x = 1
tetap r = &ubah x
r = 5
r += 2
r + 1
fungsi naik(x: &ubah bil) { x = x + 1 }
naik(r)
r
ubah t = \"a\"
{ tetap q = &ubah t; q += \"b\"; q = q + q }
t
";
    let o = jalankan(
        env!("CARGO_BIN_EXE_nusa").as_ref(),
        &["repl"],
        masukan.as_bytes(),
    );
    let k = teks(&o.stdout);
    let k: Vec<&str> = k.lines().filter(|b| !b.starts_with("ok: ")).collect();
    assert_eq!(k, ["8", "8", "\"abab\""], "{}", teks(&o.stderr));
}
