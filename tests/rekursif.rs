//! Tipe rekursif dan wadah yang elemennya memiliki heap: pohon, senarai,
//! `Daftar<Daftar<T>>`, dan metode `keluarkan`/`tukar`.
//!
//! Setiap program sah dijalankan oleh penafsir, biner biasa, dan (bila clang
//! ada) biner ber-AddressSanitizer + LeakSanitizer; ketiganya harus mencetak
//! hal yang sama. Sisanya memeriksa aturan yang ditolak, verifier, dan REPL.

#[path = "umum/mesin.rs"]
mod mesin;

use mesin::{jalankan, nusa, teks, tulis};

const KELOMPOK: &str = "rekursif";

fn berjalan(nama: &str, isi: &str, harap: &str) {
    mesin::berjalan(KELOMPOK, nama, isi, b"", harap);
}

/// Senarai dan pohon, generik dan tidak: dibuat, dibalik, ditelusuri, diubah
/// lewat `&ubah`, dibandingkan, dan dibuang sebagian.
#[test]
fn senarai_dan_pohon() {
    berjalan(
        "senarai",
        r#"enumerasi Senarai<T> { Kosong, Sambung(T, Senarai<T>) }
struk Simpul { nama: teks, anak: Daftar<Simpul> }
enumerasi Mungkin<T> { Tidak, Ada(T) }
struk Rantai { nilai: bil, sesudah: Mungkin<Rantai> }

fungsi balik(s: Senarai<bil>) -> Senarai<bil> {
    ubah s = s
    ubah h: Senarai<bil> = Senarai::Kosong
    ubah lagi = benar
    selama lagi {
        cocok s {
            kasus Kosong { lagi = salah; s = Senarai::Kosong }
            kasus Sambung(v, ekor) { s = ekor; h = Senarai::Sambung(v, h) }
        }
    }
    kembali h
}
fungsi naikkan(s: &ubah Senarai<bil>) {
    cocok s {
        kasus Kosong { }
        kasus Sambung(v, ekor) { v = v + 1; naikkan(ekor) }
    }
}
fungsi dalam_simpul(s: &Simpul) -> bil {
    ubah m = 0
    untuk a dalam s.anak { tetap d = dalam_simpul(a); jika d > m { m = d } }
    kembali m + 1
}
fungsi tandai(s: &ubah Simpul, awalan: teks) {
    s.nama = awalan + s.nama
    untuk i dalam 0..s.anak.panjang() { tandai(&ubah s.anak[i], s.nama + "/") }
}
fungsi tampil(s: &Simpul) {
    cetak(s.nama)
    untuk a dalam s.anak { tampil(a) }
}
fungsi utama() {
    ubah s: Senarai<bil> = Senarai::Kosong
    untuk i dalam 0..5 { s = Senarai::Sambung(i, s) }
    ubah t = balik(s)
    naikkan(&ubah t)
    cocok t { kasus Sambung(a, Sambung(b, _)) { cetak(a, " ", b) } lainnya { cetak("?") } }
    ubah akar = Simpul { nama: "a", anak: daftar() }
    ubah b = Simpul { nama: "b", anak: daftar() }
    b.anak.tambah(Simpul { nama: "c", anak: daftar() })
    akar.anak.tambah(b)
    akar.anak.tambah(Simpul { nama: "d", anak: daftar() })
    tandai(&ubah akar, "")
    tampil(&akar)
    cetak(dalam_simpul(&akar))
    akar.anak.tukar(0, 1)
    tetap k = akar.anak.keluarkan()
    cetak(k.nama, " ", akar.anak.panjang(), " ", k.anak[0].nama)
    ubah dd: Daftar<Daftar<bil>> = daftar()
    untuk i dalam 0..3 { ubah x: Daftar<bil> = daftar(); untuk j dalam 0..=i { x.tambah(i * j) } dd.tambah(x) }
    dd[2][1] = 42
    dd[1].tambah(9)
    ubah jml = 0
    untuk x dalam dd { untuk y dalam x { jml = jml + y } }
    cetak(jml)
    ubah r = Rantai { nilai: 1, sesudah: Mungkin::Ada(Rantai { nilai: 2, sesudah: Mungkin::Tidak }) }
    tetap r2 = Rantai { nilai: 1, sesudah: Mungkin::Ada(Rantai { nilai: 2, sesudah: Mungkin::Tidak }) }
    cetak(r == r2)
    cocok &ubah r.sesudah { kasus Ada(x) { x.nilai = 7 } kasus Tidak { } }
    cetak(r == r2)
}
"#,
        "\
1 2\n\
a\n\
a/b\n\
a/b/c\n\
a/d\n\
3\n\
a/b 1 a/b/c\n\
56\n\
benar\n\
salah\n",
    );
    berjalan(
        "kamus",
        r#"enumerasi Pohon<K, V> { Daun, Simpul(Pohon<K, V>, K, V, Pohon<K, V>) }
enumerasi Mungkin<T> { Tidak, Ada(T) }
fungsi pasang<V>(p: &ubah Pohon<teks, V>, k: teks, v: V) {
    cocok p {
        kasus Daun { p = Pohon::Simpul(Pohon::Daun, k, v, Pohon::Daun) }
        kasus Simpul(kiri, kk, vv, kanan) {
            jika k < kk { pasang(kiri, k, v) } selain jika k == kk { vv = v } lain { pasang(kanan, k, v) }
        }
    }
}
fungsi cari<V>(p: &Pohon<teks, V>, k: teks) -> Mungkin<V> {
    kembali cocok p {
        kasus Daun { Mungkin::Tidak }
        kasus Simpul(kiri, kk, vv, kanan) {
            jika k == kk { Mungkin::Ada(vv) } selain jika k < kk { cari(kiri, k) } lain { cari(kanan, k) }
        }
    }
}
fungsi dalamnya<V>(p: &Pohon<teks, V>) -> bil {
    kembali cocok p { kasus Daun { 0 } kasus Simpul(a, _, _, b) { tetap x = dalamnya(a); tetap y = dalamnya(b); jika x > y { x + 1 } lain { y + 1 } } }
}
fungsi utama() {
    ubah p: Pohon<teks, bil> = Pohon::Daun
    ubah x = 17
    untuk i dalam 0..200 { x = (x * 31 + 7) % 1009; pasang(&ubah p, "k{x}", i) }
    cocok cari(&p, "k534") { kasus Ada(v) { cetak(v) } kasus Tidak { cetak("tidak") } }
    cocok cari(&p, "zzz") { kasus Ada(v) { cetak(v) } kasus Tidak { cetak("tidak") } }
    cetak(dalamnya(&p))
}
"#,
        "\
0\n\
tidak\n\
14\n",
    );
}

/// Elemen yang memiliki heap: disisip, dihapus, dikeluarkan, ditukar, diganti,
/// dipinjam oleh `untuk`, dan dimuat larik maupun muatan varian.
#[test]
fn elemen_yang_memiliki_heap() {
    berjalan(
        "elemen",
        r#"# Kepemilikan elemen: tambah, sisip, hapus, keluarkan, tukar, ganti
struk S { nama: teks, d: Daftar<bil> }
enumerasi E { Kosong, Isi(Daftar<teks>, bil), Dua(E, E), Larik([E; 2]) }
fungsi buat(n: bil) -> S {
    ubah d: Daftar<bil> = daftar()
    untuk i dalam 0..n { d.tambah(i) }
    kembali S { nama: "s" + (n sebagai teks), d: d }
}
fungsi daftar_teks(n: bil) -> Daftar<teks> {
    ubah d: Daftar<teks> = daftar()
    untuk i dalam 0..n { d.tambah("t" + (i sebagai teks)) }
    kembali d
}
fungsi jumlah(d: [bil]) -> bil { ubah n = 0; untuk x dalam d { n = n + x } kembali n }
fungsi jumlah_s(d: [S]) -> bil { ubah n = 0; untuk x dalam d { n = n + jumlah(&x.d) } kembali n }
fungsi hitung(e: &E) -> bil {
    kembali cocok e {
        kasus Kosong { 0 }
        kasus Isi(d, n) { d.panjang() + n }
        kasus Dua(a, b) { hitung(a) + hitung(b) }
        kasus Larik(a) { hitung(&a[0]) * hitung(&a[1]) }
    }
}
fungsi pilih(b: log) -> S { kembali jika b { buat(2) } lain { buat(3) } }
fungsi utama() {
    ubah d: Daftar<S> = daftar()
    untuk i dalam 0..5 { d.tambah(buat(i)) }
    d.sisip(2, buat(10))
    d.hapus(0)
    cetak(jumlah_s(&d))
    d[1] = buat(7)
    d[0].d = daftar()
    d[2].d.tambah(100)
    d[2].nama = d[2].nama + "!"
    d.tukar(0, 3)
    d.tukar(1, 1)
    tetap k = d.keluarkan(1)
    cetak(k.nama, " ", k.d.panjang(), " ", d.panjang(), " ", d.keluarkan(0).nama)
    cetak(d.keluarkan().d.panjang())
    untuk x dalam d { cetak(x.nama, " ", x.d.panjang()) }
    tetap a: [Daftar<bil>; 2] = [buat(3).d, buat(4).d]
    cetak(a[0].panjang(), a[1][2], " ", jumlah(&a[1]))
    untuk x dalam a { cetak(jumlah(x)) }
    ubah b = [buat(1), pilih(benar)]
    b[0] = pilih(salah)
    b[1].d.tambah(5)
    cetak(jumlah_s(&b))
    ubah e = E::Dua(E::Isi(daftar_teks(3), 4), E::Larik([E::Isi(daftar_teks(1), 1), E::Isi(daftar_teks(2), 2)]))
    cetak(hitung(&e))
    cetak(E::Dua(E::Kosong, E::Isi(daftar_teks(2), 1)) == E::Dua(E::Kosong, E::Isi(daftar_teks(2), 1)))
    cetak(E::Dua(E::Kosong, E::Isi(daftar_teks(2), 1)) == E::Dua(E::Kosong, E::Isi(daftar_teks(3), 1)))
    cetak(e == E::Dua(E::Kosong, E::Kosong), e)
    cocok &ubah e {
        kasus Dua(x, _) {
            cocok x { kasus Isi(dd, n) { dd.tambah("baru"); n = n * 10 } lainnya { } }
        }
        lainnya { }
    }
    cetak(hitung(&e))
    cocok &ubah e { kasus Dua(x, y) { x = E::Kosong; y = E::Dua(E::Kosong, E::Isi(daftar_teks(1), 8)) } lainnya { } }
    cetak(hitung(&e))
    cocok e {
        kasus Dua(Kosong, Dua(p, q)) { cetak(hitung(&p), hitung(&q)); e = q }
        lainnya { cetak("lain") }
    }
    cetak(hitung(&e))
    ubah t: Daftar<Daftar<teks>> = daftar()
    t.tambah(daftar_teks(2)); t.tambah(daftar_teks(3))
    tetap kata = t[1][2]
    t[1] = daftar_teks(1)
    cetak(kata, t[0][1])
    ubah tt = t
    tt[0].tambah(tt[1][0] + "x")
    untuk r dalam tt { untuk w dalam r { tulis(w, " ") } cetak("") }
    t = daftar()
    t.tambah(tt.keluarkan(0))
    cetak(t == tt, t[0].panjang())
    ubah mt: Daftar<teks> = daftar_teks(3)
    cetak(mt.keluarkan(0), mt.keluarkan(), mt.panjang())
    mt.tukar(0, 0)
}
"#,
        "\
55\n\
s7 7 4 s3\n\
4\n\
s2! 3\n\
s1 0\n\
32 6\n\
3\n\
6\n\
9\n\
15\n\
benar\n\
salah\n\
salahDua\n\
52\n\
9\n\
09\n\
9\n\
t2t1\n\
t0 t1 t0x \n\
t0 \n\
salah3\n\
t0t21\n",
    );
}

/// Indeks yang mengubah wadahnya, muatan sementara, dan pola bersarang.
#[test]
fn urutan_hitung_dan_nilai_sementara() {
    berjalan(
        "urutan",
        r#"struk S { nama: teks, d: Daftar<bil>, anak: Daftar<S> }
enumerasi E { N, X(E, bil), Y(Daftar<E>, teks) }
fungsi baru(n: bil) -> S { ubah d: Daftar<bil> = daftar(); untuk i dalam 0..5 { d.tambah(n * 10 + i) } kembali S { nama: "s{n}", d: d, anak: daftar() } }
fungsi tumbuh(l: &ubah Daftar<Daftar<bil>>) -> bil { untuk i dalam 0..20 { ubah x: Daftar<bil> = daftar(); x.tambah(i); x.tambah(i + 1); x.tambah(5); l.sisip(0, x) } kembali 1 }
fungsi tumbuh_s(l: &ubah Daftar<S>) -> bil { untuk i dalam 0..20 { l.sisip(0, baru(i)) } kembali 1 }
fungsi ganti_s(l: &ubah Daftar<S>) -> bil { l[0] = baru(77); l[1].d = daftar(); l[1].d.tambah(1000); l[1].d.tambah(2000); kembali 1 }
fungsi kecil(l: &ubah Daftar<S>) -> bil { l[0].d = daftar(); kembali 1 }
fungsi larik(a: [Daftar<bil>; 2], b: [S; 2]) -> [S; 2] { cetak(a[0].panjang() + a[1].panjang()); kembali b }
fungsi nilai(e: E) -> bil { kembali cocok e { kasus N { 0 } kasus X(a, n) { n + nilai(a) } kasus Y(d, s) { ubah j = s.panjang(); untuk x dalam d { j = j + lihat(x) } j } } }
fungsi lihat(e: &E) -> bil { kembali cocok e { kasus N { 0 } kasus X(a, n) { n + lihat(a) } kasus Y(d, s) { ubah j = s.panjang(); untuk x dalam d { j = j + lihat(x) } j } } }
fungsi utama() {
    ubah l: Daftar<Daftar<bil>> = daftar()
    ubah x: Daftar<bil> = daftar(); x.tambah(9); x.tambah(8); l.tambah(x)
    l[0][tumbuh(&ubah l)] = 55
    cetak(l[0][0], l[0][1], l[20][1], l.panjang())
    l[tumbuh(&ubah l)][0] = 66
    cetak(l[1][0])
    l[0][tumbuh(&ubah l)] += 3
    cetak(l[0][1])
    cetak(l[0].panjang() + tumbuh(&ubah l), l[0][0] + tumbuh(&ubah l) + l[0][0])
    ubah s: Daftar<S> = daftar(); s.tambah(baru(1)); s.tambah(baru(2)); s.tambah(baru(3))
    s[1].d[ganti_s(&ubah s)] = 5
    cetak(s[1].d[1], s[0].d[0])
    s[ganti_s(&ubah s)].d[ganti_s(&ubah s)] = 6
    cetak(s[1].d[1], s[1].d[0])
    s[1].nama = s[0].nama + s.keluarkan(0).nama + s[0].nama
    cetak(s[1].nama)
    s[0].anak.tambah(baru(5))
    s[0].anak[0].anak.tambah(baru(6))
    s[0].anak[0].anak[0].d.tambah(s[0].d[0])
    cetak(s[0].anak[0].anak[0].d[5], s[0].anak[0].anak[0].d.panjang())
    tetap u = larik([daftar(), baru(1).d], [baru(3), s.keluarkan()])
    cetak(u[0].nama, u[1].nama)
    ubah e = E::N
    untuk i dalam 0..4 { e = E::X(e, i) }
    ubah f: Daftar<E> = daftar(); f.tambah(e); f.tambah(E::X(E::N, 40)); f.tambah(E::Y(daftar(), "abc"))
    cetak(lihat(&f[0]), nilai(E::Y(f, "abcd")))
    cocok E::X(E::X(E::N, 3), 4) { kasus X(q, n) { cetak(nilai(q), n) } lainnya { } }
    cocok E::X(E::X(E::N, 3), 4) { kasus X(X(_, m), n) { cetak(m, n) } lainnya { } }
    ubah g = E::X(E::X(E::N, 3), 4)
    cocok g { kasus X(X(q, m), n) { g = E::X(q, m + n) } lainnya { } }
    cetak(lihat(&g))
    g = cocok g { kasus X(q, n) { E::X(E::X(q, n), n) } lainnya { E::N } }
    cetak(lihat(&g), g == E::X(E::X(E::N, 7), 7), g != E::X(E::X(E::N, 7), 7))
    cocok &ubah g { kasus X(q, n) { tetap r = &ubah q; r = E::Y(daftar(), "z"); n = 100 } lainnya { } }
    cetak(lihat(&g))
    cocok &ubah g { kasus X(q, _) { tetap lama = q; q = E::X(lama, 1) } lainnya { } }
    cetak(lihat(&g))
}
"#,
        "\
1955821\n\
66\n\
23\n\
439\n\
5770\n\
61000\n\
s77s77s2\n\
10006\n\
5\n\
s3s77s77s2\n\
653\n\
34\n\
34\n\
7\n\
14benarsalah\n\
101\n\
102\n",
    );
}

/// Membandingkan, menyalin alamat, dan membuang struktur sedalam ini tidak
/// boleh memakai tumpukan sebanyak simpulnya.
#[test]
fn struktur_sangat_dalam() {
    berjalan(
        "dalam",
        r#"
enumerasi Senarai { Kosong, Sambung(bil, Senarai) }
enumerasi Pohon { Daun, Simpul(Pohon, teks, Pohon) }
struk Rantai { nilai: bil, anak: Daftar<Rantai> }
fungsi senarai(n: bil) -> Senarai {
    ubah s = Senarai::Kosong
    untuk i dalam 0..n { s = Senarai::Sambung(1, s) }
    kembali s
}
fungsi jumlah(s: Senarai) -> bil {
    ubah s = s
    ubah n = 0
    selama s != Senarai::Kosong {
        cocok s {
            kasus Sambung(v, ekor) { n += v; s = ekor }
            kasus Kosong { }
        }
    }
    kembali n
}
fungsi rantai(n: bil) -> Rantai {
    ubah s = Rantai { nilai: 0, anak: daftar() }
    untuk i dalam 0..n { ubah t = Rantai { nilai: i, anak: daftar() }; t.anak.tambah(s); s = t }
    kembali s
}
fungsi pohon(n: bil) -> Pohon {
    ubah p = Pohon::Daun
    untuk i dalam 0..n {
        p = jika i % 2 == 0 { Pohon::Simpul(p, "k{i}", Pohon::Daun) }
            lain { Pohon::Simpul(Pohon::Simpul(Pohon::Daun, "d", Pohon::Daun), "k", p) }
    }
    kembali p
}
fungsi utama() {
    ubah a = senarai(200000)
    tetap b = senarai(200000)
    tetap c = senarai(200001)
    cetak(a == b, " ", a == c, " ", jumlah(b))
    a = Senarai::Kosong
    cetak(a == Senarai::Kosong)
    tetap x = rantai(100000)
    cetak(x == rantai(100000), " ", x != rantai(99999))
    cetak(pohon(100001) == pohon(100001), " ", pohon(5) == pohon(6))
}
"#,
        "benar salah 200000\nbenar\nbenar benar\nbenar salah\n",
    );
}

/// Indeks di luar batas berhenti di baris yang sama di semua mesin, juga di
/// daftar kosong dan di `takaman`.
#[test]
fn indeks_di_luar_batas() {
    for (i, langkah) in [
        "tetap x = d.keluarkan(2)",
        "tetap x = d.keluarkan(-1)",
        "tetap x = k.keluarkan()",
        "tetap x = k.keluarkan(0)",
        "d.tukar(0, 2)",
        "d.tukar(-1, 0)",
        "d.tukar(1, 9223372036854775807)",
        "d.hapus(2)",
        "takaman { d.tukar(0, 2) }",
        "takaman { tetap x = d.keluarkan(2) }",
    ]
    .iter()
    .enumerate()
    {
        let isi = format!(
            "fungsi utama() {{\n    ubah d: Daftar<Daftar<teks>> = daftar(); d.tambah(daftar()); d.tambah(daftar())\n    ubah k: Daftar<bil> = daftar(); k.tambah(1); k.hapus(0)\n    cetak(d.panjang() + k.panjang())\n    {langkah}\n    cetak(\"tidak sampai\")\n}}\n"
        );
        let f = tulis(KELOMPOK, &format!("batas{i}"), &isi);
        for m in mesin::semua_mesin(&f) {
            let o = m.jalan(b"");
            let galat = teks(&o.stderr);
            let nama = format!("{langkah} di {}: {galat}", m.nama);
            assert_eq!(o.status.code(), Some(1), "{nama}");
            assert_eq!(teks(&o.stdout), "2\n", "{nama}");
            assert!(galat.contains("indeks di luar batas"), "{nama}");
            // Di `takaman` penjaganya milik runtime, yang tidak tahu barisnya.
            assert!(
                langkah.starts_with("takaman") || galat.contains("baris 5"),
                "{nama}"
            );
        }
    }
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

#[test]
fn tipe_yang_tidak_mungkin_ditolak() {
    const TIPE: &[(&str, &str, &str)] = &[
        // Struk yang memuat dirinya sendiri berukuran tak hingga.
        ("struk A { a: A }", "E0204", "`A`"),
        (
            "struk K<T> { isi: T } struk A { k: K<A> }",
            "E0204",
            "siklus",
        ),
        // Enumerasi tanpa varian penutup tidak pernah dapat dibuat.
        ("enumerasi E { A(E) }", "E0204", "tidak pernah dapat dibuat"),
        (
            "enumerasi E { A(E, E), B(bil, E) }",
            "E0204",
            "varian penutup",
        ),
        (
            "enumerasi E { A(S) } struk S { e: E }",
            "E0204",
            "tidak pernah dapat dibuat",
        ),
        (
            "enumerasi E { A(F) } enumerasi F { B(E) }",
            "E0204",
            "tidak pernah dapat dibuat",
        ),
        (
            "enumerasi P<T> { X(T, P<P<T>>), Y }",
            "E0203",
            "terus membesar",
        ),
        ("struk S { d: Daftar<[bil]> }", "E0372", "medan `d`"),
    ];
    for (i, (tipe, kode, memuat)) in TIPE.iter().enumerate() {
        let isi = format!("{tipe}\nfungsi utama() {{ }}\n");
        ditolak(&format!("tipe{i}"), &isi, kode, memuat);
    }
    // Setiap struk di siklusnya ditunjuk.
    let f = tulis(
        KELOMPOK,
        "siklus",
        "struk A { b: B }\nstruk B { a: [A; 2] }\nstruk C { b: B }\nfungsi utama() { }\n",
    );
    let g = teks(&nusa(&["periksa", f.to_str().unwrap()]).stderr);
    assert_eq!(g.matches("galat[").count(), 2, "{g}");
    assert!(
        g.contains("struk `A` ikut") && g.contains("struk `B` ikut"),
        "{g}"
    );
    // Lewat `Daftar`, varian lain, atau muatan yang dikotakkan: sah.
    let sah = "\
struk A { d: Daftar<A>, e: E }
enumerasi E { N, A(A, E), L([E; 2]), M(Mungkin<E>), D(Daftar<Daftar<E>>) }
enumerasi Mungkin<T> { Tidak, Ada(T) }
enumerasi Bisa { X(Bisa, Bisa), Y(Daftar<Bisa>) }
struk B { m: Mungkin<B>, p: Pasang<bil, Mungkin<B>> }
struk Pasang<K, V> { k: K, v: V }
fungsi utama() {
    tetap a = A { d: daftar(), e: E::L([E::N, E::M(Mungkin::Ada(E::N))]) }
    tetap b = B { m: Mungkin::Tidak, p: Pasang { k: 1, v: Mungkin::Ada(B { m: Mungkin::Tidak, p: Pasang { k: 2, v: Mungkin::Tidak } }) } }
    tetap c = Bisa::X(Bisa::Y(daftar()), Bisa::Y(daftar()))
    cetak(a.e == E::L([E::N, E::N]), b.p.k, c == c)
}
";
    berjalan("sah", sah, "salah1benar\n");
}

const ALAT: &str = "\
struk S { d: Daftar<bil>, nama: teks }
enumerasi M { Tidak, Ada(S), Rek(M) }
fungsi buat() -> S { kembali S { d: daftar(), nama: \"a\" } }
fungsi buat_m() -> Daftar<M> { kembali daftar() }
fungsi dua(a: &S, b: S) { cetak(a.nama, b.nama) }
fungsi habis(s: S) { }
fungsi habis_m(m: M) { }
fungsi lihat(s: &S) { }
fungsi tumbuh(d: &ubah Daftar<Daftar<bil>>) -> bil { d.tambah(daftar()); kembali 0 }
";

#[test]
fn kepemilikan_elemen_dijaga() {
    const AWAL: &str = "ubah d: Daftar<S> = daftar(); d.tambah(buat());";
    const KASUS: &[(&str, &str, &str)] = &[
        // Memindahkan elemen lewat indeks melubangi wadahnya.
        ("tetap x = d[0]", "E0377", "`d.keluarkan(i)`"),
        ("tetap x = ambil(d, 0)", "E0377", "`&d[i]`"),
        ("habis(d[0])", "E0377", "`&d[i]`"),
        ("d.tambah(d[0])", "E0377", "`&d[i]`"),
        ("tetap x = d[0].d", "E0377", "`d[…].d`"),
        ("d[0].d = d[0].d", "E0377", "`d[…].d`"),
        ("tetap x = jika benar { d[0] } lain { buat() }", "E0377", "`&d[i]`"),
        ("tetap a = [buat(), buat()]; habis(a[0])", "E0377", "pinjam dengan `&a[i]`"),
        ("ubah m = buat_m(); cocok m[0] { kasus Ada(s) { habis(s) } lainnya { } }", "E0377", "`cocok &m[…]"),
        ("untuk x dalam d { habis(x) }", "E0377", "`x`"),
        ("untuk x dalam d { x.nama = \"b\" }", "E0306", "`x`"),
        // `[nilai; N]` menyalin.
        ("tetap a = [buat(); 2]", "E0373", "satu per satu"),
        // Selama elemennya dipinjam, wadahnya tidak boleh berubah.
        ("dua(&d[0], d.keluarkan(0))", "E0336", "`&d[…]`"),
        ("untuk x dalam d { tetap y = d.keluarkan(0) }", "E0336", "iterasi `x`"),
        ("tetap r = &ubah d[0]; d.tambah(buat()); r.nama = \"x\"", "E0336", "`r`"),
        ("tetap r = &d[0]; d.tukar(0, 1); lihat(r)", "E0336", "`r`"),
        ("ubah m = buat_m(); cocok &m[0] { kasus Rek(x) { m.hapus(0); cetak(x == M::Tidak) } lainnya { } }", "E0336", "`cocok`"),
        ("ubah r: Daftar<&S> = daftar(); untuk x dalam d { r.tambah(x) } d.hapus(0); lihat(r[0])", "E0370", "`r`"),
        ("ubah l: Daftar<Daftar<bil>> = daftar(); cetak(l[0][tumbuh(&ubah l)])", "E0333", "`&ubah l`"),
        // Muatan yang dikotakkan mengikuti aturan yang sama dengan medan.
        ("ubah m = M::Rek(M::Tidak); habis_m(m); habis_m(m)", "E0320", "`m`"),
        ("tetap m = M::Rek(M::Tidak); untuk i dalam 0..2 { habis_m(m) }", "E0320", "`m`"),
        ("ubah m = M::Rek(M::Tidak); cocok m { kasus Rek(x) { habis_m(x); habis_m(m) } lainnya { } }", "E0320", "`m`"),
        ("ubah m = M::Rek(M::Tidak); cocok &m { kasus Rek(x) { m = M::Tidak; cetak(x == M::Tidak) } lainnya { } }", "E0307", "`m`"),
        ("ubah m = M::Rek(M::Tidak); cocok &ubah m { kasus Rek(x) { habis_m(x) } lainnya { } }", "E0377", "`x`"),
        // Bentuk panggilan.
        ("tetap e: Daftar<S> = daftar(); tetap x = e.keluarkan(0)", "E0383", "`ubah`"),
        ("tetap x = d.keluarkan(0, 1)", "E0359", "paling banyak 1"),
        ("d.tukar(0)", "E0359", "2 argumen"),
        ("d.tukar(0, benar)", "E0365", "`tukar`"),
        ("d.keluarkan(0)", "E0317", "`d.hapus(i)`"),
        ("tetap x = keluarkan(d, 0)", "E0353", "`d.keluarkan(i)`"),
        ("ubah a = [1, 2]; a.tukar(0, 1)", "E0384", "`Daftar<T>`"),
        // Wadah tidak menyimpan pinjaman lewat elemen pemilik.
        ("ubah l: Daftar<Daftar<&bil>> = daftar()", "E0203", "memuat pinjaman"),
        ("ubah l: Daftar<[bil]> = daftar()", "E0203", "irisan"),
        ("ubah l: Daftar<&ubah bil> = daftar()", "E0203", "`&ubah`"),
    ];
    for (i, (badan, kode, memuat)) in KASUS.iter().enumerate() {
        let isi = format!("{ALAT}fungsi utama() {{ {AWAL} {badan} }}\n");
        ditolak(&format!("tolak{i}"), &isi, kode, memuat);
    }
}

/// Isi `Daftar` tidak dimodelkan: fungsi yang mengubahnya dilewati, tidak
/// pernah dinyatakan terbukti. Tipe rekursif dimodelkan tanpa berputar.
#[test]
fn verifier_melewati_yang_tidak_dimodelkan() {
    let f = tulis(
        KELOMPOK,
        "bukti",
        "\
enumerasi P { Daun, X(P, bil) }
fungsi keluar(d: &ubah Daftar<bil>) -> bil jamin hasil == 0 { kembali d.keluarkan() }
fungsi tukar_dua(d: &ubah Daftar<bil>) { d.tukar(0, 1); tegas d[0] == 1, \"salah\" }
fungsi tinggi(p: &P) -> bil jamin hasil == 7 { kembali cocok p { kasus Daun { 0 } kasus X(a, _) { 1 + tinggi(a) } } }
fungsi nyata(n: bil) -> bil perlu n > 0 dan n < 9 jamin hasil > 1 { kembali n + 1 }
fungsi utama() { cetak(nyata(1)) }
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
    for nama in ["keluar", "tukar_dua"] {
        assert!(k.contains(&format!("[lewat] {nama}:")), "{k}");
    }
    assert!(k.contains("[!!] tinggi\n"), "{k}");
    assert!(
        k.contains("[ok]    nyata") || k.contains("[ok] nyata"),
        "{k}"
    );
}

#[test]
fn repl_menampilkan_struktur_bersarang() {
    let masukan = "\
enumerasi P { N, X(P, bil) }
ubah p = P::N
untuk i dalam 0..3 { p = P::X(p, i) }
p
ubah d: Daftar<Daftar<teks>> = daftar()
d.tambah(daftar())
d[0].tambah(\"a\")
d
d.keluarkan()
d
untuk i dalam 0..100000 { p = P::X(p, i) }
p
";
    let o = jalankan(
        env!("CARGO_BIN_EXE_nusa").as_ref(),
        &["repl"],
        masukan.as_bytes(),
    );
    let k = teks(&o.stdout);
    let k: Vec<&str> = k.lines().filter(|b| !b.starts_with("ok: ")).collect();
    assert_eq!(
        k[..4],
        ["X(X(X(N, 0), 1), 2)", "[[\"a\"]]", "[\"a\"]", "[]"],
        "{}",
        teks(&o.stderr)
    );
    // Sarang yang sangat dalam diringkas, bukan ditelusuri seluruhnya.
    assert!(
        k.len() == 5 && k[4].contains('…') && k[4].ends_with(", 99999)") && k[4].len() < 500,
        "{k:?}"
    );
}
