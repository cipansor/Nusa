//! Struk, enumerasi bermuatan, larik berisi keduanya, dan `cocok` di
//! `nusa bukti`.
//!
//! Setiap uji berpasangan: klaim yang benar harus terbukti, dan klaim yang
//! hampir sama tetapi salah harus ditolak. Program dan klaim acaknya ada di
//! `bentuk_acak.rs`.

#[path = "umum/mesin.rs"]
mod mesin;

use mesin::{jalankan, nusa, semua_mesin, teks, tulis};
use std::process::Command;

const KELOMPOK: &str = "bentuk";

const TIPE: &str = "enumerasi W { A, B, C }
struk T { x: bil, k: nat8, l: log }
struk K { t: T, w: W, d: [bil; 3], n: teks }
enumerasi E { Kosong, Satu(bil), Dua(T, bil), Tiga(W, [bil; 2]) }
enumerasi Q { X(E, E), Y }
enumerasi P { Daun, Cabang(P, bil, P) }
";

fn ada_z3() -> bool {
    Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

/// Laporan `nusa bukti` atas `isi`, didahului `TIPE`.
fn bukti(nama: &str, isi: &str) -> String {
    let utama = match isi.contains("fungsi utama") {
        true => "",
        false => "\nfungsi utama() { }\n",
    };
    let f = tulis(KELOMPOK, nama, &format!("{TIPE}{isi}{utama}"));
    let o = nusa(&["bukti", f.to_str().unwrap()]);
    let keluar = teks(&o.stdout) + &teks(&o.stderr);
    assert!(keluar.contains("ringkasan:"), "{nama}: {isi}\n{keluar}");
    keluar
}

/// Semua tugas program ini terbukti, tanpa fungsi yang dilewati.
fn terbukti(nama: &str, isi: &str) {
    let k = bukti(nama, isi);
    let penuh = "0 tak terbukti, 0 tidak diketahui, 0 fungsi dilewati";
    assert!(k.contains(penuh), "{nama}: {isi}\n{k}");
    assert!(!k.contains("ringkasan: 0 tugas"), "{nama}: {k}");
}

/// Setiap baris `badan` dibuktikan sendiri di `utama`. Yang diawali `!`
/// harus gagal.
fn badan(nama: &str, alat: &str, badan: &[&str]) {
    for (i, b) in badan.iter().enumerate() {
        let (b, harus) = match b.strip_prefix('!') {
            Some(b) => (b, false),
            None => (*b, true),
        };
        let k = bukti(nama, &format!("{alat}\nfungsi utama() {{ {b} }}\n"));
        let ada = |t: &str| k.contains(&format!("{t} utama"));
        assert!(!ada("[lewat]"), "{nama} {i}: {b}\n{k}");
        assert_eq!(ada("[ok]"), harus, "{nama} {i}: {b}\n{k}");
    }
}

#[test]
fn medan_struk_diketahui() {
    if !ada_z3() {
        return;
    }
    badan(
        "medan",
        "fungsi k(x: bil) -> K { kembali K { t: T { x: x, k: 5, l: benar }, w: W::B, d: [1, 2, 3], n: \"ab\" } }",
        &[
            "tetap t = T { x: 3, k: 1, l: benar }; tegas t.x == 3 dan t.l",
            "!tetap t = T { x: 3, k: 1, l: benar }; tegas t.x == 4",
            // Yang lain tetap saat satu medan berubah, sampai ke dalam.
            "ubah s = k(7); tetap a = s; s.t.x = 9; tegas s.t.x == 9 dan s.t.k == a.t.k dan s.w == a.w dan s.d == a.d",
            "!ubah s = k(7); tetap a = s; s.t.x = 9; tegas s.t == a.t",
            "ubah s = k(7); tetap a = s; s.d[1] = 5; tegas s.d[1] == 5 dan s.d[0] == a.d[0] dan s.t == a.t",
            "!ubah s = k(7); tetap a = s; s.d[1] = a.d[1] + 1 - 1; tegas s.d[0] == s.d[1]",
            // Nilai utuh dan medannya bertukar bolak-balik.
            "ubah s = k(1); tetap t = s.t; s.t = T { x: 2, k: t.k, l: t.l }; s.t = t; tegas s.t == t",
            "tetap a = k(1); tetap b = a; tegas a == b",
            "ubah a = [T { x: 1, k: 1, l: benar }; 2]; a[1].x = 6; tegas a[0].x == 1 dan a[1].x == 6 dan a[1].l",
            "!ubah a = [T { x: 1, k: 1, l: benar }; 2]; a[1].x = 6; tegas a[0].x == 6",
        ],
    );
    // Isinya muat di tipenya, juga bila asalnya tidak diketahui.
    terbukti(
        "muat",
        "fungsi f(k: K, a: [T; 4], e: E) -> bil jamin hasil >= 0 dan hasil <= 765
{ ubah n = cocok e { kasus Dua(t, _) { t.k sebagai bil } lainnya { 0 } }; n += k.t.k sebagai bil; kembali n + a[2].k sebagai bil }",
    );
}

#[test]
fn kesamaan_mengikuti_isinya() {
    if !ada_z3() {
        return;
    }
    badan(
        "sama",
        "fungsi e(n: bil) -> E { jika n > 0 { kembali E::Satu(n) } kembali E::Kosong }",
        &[
            "tegas E::Satu(3) == E::Satu(1 + 2) dan E::Satu(3) != E::Satu(4)",
            "tegas E::Satu(3) != E::Kosong dan E::Kosong == E::Kosong",
            "tegas E::Tiga(W::A, [1, 2]) == E::Tiga(W::A, [1, 2])",
            "tegas E::Tiga(W::A, [1, 2]) != E::Tiga(W::A, [1, 3])",
            "tegas E::Tiga(W::A, [1, 2]) != E::Tiga(W::B, [1, 2])",
            "!tegas E::Dua(T { x: 1, k: 1, l: benar }, 1) == E::Dua(T { x: 1, k: 2, l: benar }, 1)",
            "tetap x = e(1); tetap y = x; tegas x == y",
            "!tetap x = e(1); tetap y = e(2); tegas x == y",
            "tetap x = e(1); jika x == E::Satu(8) { cocok x { kasus Satu(n) { tegas n == 8 } lainnya { tegas salah } } }",
            "tegas Q::X(E::Satu(1), E::Kosong) != Q::X(E::Satu(2), E::Kosong)",
            "tetap p = P::Cabang(P::Daun, 1, P::Daun); tetap q = P::Cabang(P::Daun, 1, P::Daun); tegas p == q dan p != P::Daun",
            "!tetap p = P::Cabang(P::Daun, 1, P::Daun); tegas p == P::Cabang(P::Daun, 1, P::Cabang(P::Daun, 1, P::Daun))",
        ],
    );
}

#[test]
fn cocok_memecah_kasus() {
    if !ada_z3() {
        return;
    }
    terbukti(
        "kasus",
        "fungsi nilai(e: E) -> bil
    jamin cocok e { kasus Satu(n) { hasil == n } kasus Dua(t, _) { hasil == t.x } lainnya { hasil == 0 } }
{ cocok e { kasus Satu(n) { kembali n } kasus Dua(t, _) { kembali t.x } lainnya { } } kembali 0 }
fungsi tanda(e: E) -> bil jamin hasil >= 0 dan hasil <= 3
{ kembali cocok e { kasus Kosong { 0 } kasus Satu(_) { 1 } kasus Dua(_, _) { 2 } kasus Tiga(_, _) { 3 } } }",
    );
    badan(
        "pola",
        "fungsi e(n: bil) -> E { jika n > 0 { kembali E::Satu(n) } kembali E::Dua(T { x: n, k: 1, l: benar }, n) }
fungsi q(n: bil) -> Q { kembali Q::X(e(n), e(n)) }",
        &[
            // Nilai yang diketahui hanya menempuh satu kasus.
            "cocok E::Satu(4) { kasus Satu(n) { tegas n == 4 } lainnya { tegas salah } }",
            "!cocok e(1) { kasus Satu(n) { tegas n == 1 } lainnya { } }",
            // Kasus sebelumnya sudah tidak cocok.
            "tetap x = e(1); cocok x { kasus Satu(3) { } kasus Satu(n) { tegas n != 3 } lainnya { } }",
            "!tetap x = e(1); cocok x { kasus Satu(3) { } kasus Dua(_, n) { tegas n != 3 } lainnya { } }",
            "tetap x = q(1); cocok x { kasus X(Satu(3), Satu(4)) { } kasus X(Satu(3), Satu(n)) { tegas n != 4 } lainnya { } }",
            "!tetap x = q(1); cocok x { kasus X(Satu(3), Satu(4)) { } kasus X(Satu(m), Satu(n)) { tegas n != 4 } lainnya { } }",
            "tetap x = e(1); ubah y = 0; cocok x { kasus Satu(_) { y = 1 } kasus Dua(_, _) { y = 2 } lainnya { y = 3 } } tegas y >= 1 dan y <= 3",
            "!tetap x = e(1); ubah y = 0; cocok x { kasus Satu(_) { y = 1 } kasus Dua(_, _) { y = 2 } lainnya { y = 3 } } tegas y <= 2",
            // Cabang yang berhenti tidak ikut digabung.
            "tetap x = e(1); cocok x { kasus Satu(_) { } lainnya { gagal(\"x\") } } cocok x { kasus Satu(_) { } lainnya { tegas salah } }",
            "tetap n = cocok e(1) { kasus Satu(_) { 1 } lainnya { 0 } }; tegas n == 0 atau n == 1",
            "tetap b = [1, 2, 3]; tetap w = W::C; cocok w { kasus A { cetak(b[7]) } kasus C { cetak(b[2]) } lainnya { cetak(b[9]) } }",
            "cocok panjang(\"abc\") { kasus 3 { tegas benar } lainnya { tegas salah } }",
        ],
    );
}

#[test]
fn cocok_ubah_menulis_ke_tempatnya() {
    if !ada_z3() {
        return;
    }
    terbukti(
        "tulis",
        "fungsi f(q: Q) -> Q jamin cocok hasil { kasus X(Satu(a), Satu(b)) { a == 1 dan b == 2 } lainnya { benar } }
{ ubah r = q; cocok &ubah r { kasus X(p, s) { cocok p { kasus Satu(z) { z = 1 } lainnya { } } cocok &ubah s { kasus Satu(z) { z = 2 } lainnya { } } } kasus Y { } } kembali r }
fungsi g(e: E, n: bil) -> bil jamin cocok e { kasus Satu(m) { hasil == m } lainnya { hasil == n } }
{ ubah c = e; cocok &ubah c { kasus Satu(e) { tetap n = e; e = 5; kembali n } lainnya { } } kembali n }
fungsi h(n: bil) -> bil perlu n >= 0 dan n < 100 jamin hasil == n {
    ubah e = E::Satu(0);
    untuk i dalam 0..n invarian e == E::Satu(i) { cocok &ubah e { kasus Satu(m) { m += 1 } lainnya { } } }
    kembali cocok e { kasus Satu(m) { m } lainnya { 0 } }
}",
    );
    badan(
        "tempat",
        "fungsi e(n: bil) -> E { jika n > 0 { kembali E::Satu(n) } kembali E::Kosong }",
        &[
            "ubah x = E::Satu(1); cocok &ubah x { kasus Satu(n) { n = 2 } lainnya { } } tegas x == E::Satu(2)",
            "!ubah x = E::Satu(1); cocok &ubah x { kasus Satu(n) { n = 2 } lainnya { } } tegas x == E::Satu(1)",
            "ubah x = E::Dua(T { x: 1, k: 2, l: benar }, 3); cocok &ubah x { kasus Dua(t, _) { t.x = 7 } lainnya { } } tegas x == E::Dua(T { x: 7, k: 2, l: benar }, 3)",
            "ubah x = [E::Satu(1), E::Satu(2)]; cocok &ubah x[1] { kasus Satu(n) { n = 9 } lainnya { } } tegas x[0] == E::Satu(1) dan x[1] == E::Satu(9)",
            "ubah x = e(1); tetap y = x; cocok &ubah x { kasus Satu(n) { n = 9 } lainnya { } } jika y == E::Kosong { tegas x == y }",
            "!ubah x = e(1); tetap y = x; cocok &ubah x { kasus Satu(n) { n = 9 } lainnya { } } tegas x == y",
            // Yang lain tetap, walau badannya memakai nama yang sama.
            "ubah x = e(1); ubah n = 4; cocok &ubah x { kasus Satu(n) { n = 9 } lainnya { } } tegas n == 4",
            "ubah p = P::Cabang(P::Daun, 1, P::Daun); cocok &ubah p { kasus Cabang(a, _, _) { a = P::Cabang(P::Daun, 5, P::Daun) } lainnya { } } tegas p == P::Cabang(P::Cabang(P::Daun, 5, P::Daun), 1, P::Daun)",
        ],
    );
}

/// Rekursi atas pohon: anak selalu lebih kecil daripada induknya.
#[test]
fn induksi_atas_pohon() {
    if !ada_z3() {
        return;
    }
    const DASAR: &str = "fungsi cermin(p: &P) -> P
{ kembali cocok p { kasus Daun { P::Daun } kasus Cabang(a, n, b) { P::Cabang(cermin(b), n, cermin(a)) } } }
fungsi tinggi(p: &P) -> bil jamin hasil >= 0 dan hasil <= 9
{ cocok p { kasus Daun { kembali 0 } kasus Cabang(a, _, b) { tetap x = tinggi(a); tetap y = tinggi(b); tetap m = jika x > y { x } lain { y }; kembali jika m < 9 { m + 1 } lain { 9 } } } }
fungsi ada(p: &P, n: bil) -> log
{ kembali cocok p { kasus Daun { salah } kasus Cabang(a, m, b) { m == n atau ada(a, n) atau ada(b, n) } } }
";
    const PER_ANAK: &str = "cocok p { kasus Cabang(a, _, b) { l(a); l(b) } lainnya { } }";
    let lemma =
        |jamin: &str, badan: &str| format!("{DASAR}lemma l(p: &P) jamin {jamin}\n{{ {badan} }}");
    terbukti("dua_kali", &lemma("cermin(&cermin(p)) == p", PER_ANAK));
    terbukti(
        "tinggi",
        &lemma("tinggi(&cermin(p)) == tinggi(p)", PER_ANAK),
    );
    terbukti(
        "ada",
        &format!(
            "{DASAR}lemma l(p: &P, n: bil) jamin ada(&cermin(p), n) == ada(p, n)
{{ cocok p {{ kasus Cabang(a, _, b) {{ l(a, n); l(b, n) }} lainnya {{ }} }} }}"
        ),
    );
    // Parameternya boleh nilai, dan dipakai berkali-kali di kontrak.
    terbukti(
        "nilai",
        "fungsi balik(p: P) -> P
{ cocok p { kasus Daun { kembali P::Daun } kasus Cabang(a, n, b) { kembali P::Cabang(balik(b), n, balik(a)) } } }
lemma l(p: P) jamin balik(balik(p)) == p { cocok p { kasus Cabang(a, _, b) { l(a); l(b) } lainnya { } } }
fungsi f(p: P) -> P perlu p != P::Daun dan balik(p) == p jamin hasil == balik(hasil) { l(p); l(p); kembali p }",
    );
    let salah = |nama: &str, isi: &str, memuat: &str| {
        let k = bukti(nama, isi);
        assert!(k.contains("[!!] lemma l\n"), "{nama}: {isi}\n{k}");
        assert!(k.contains(memuat), "{nama}: {k}");
    };
    salah("salah", &lemma("cermin(p) == p", PER_ANAK), "TAK TERBUKTI");
    salah("tanpa_langkah", &lemma("salah", ""), "TAK TERBUKTI");
    let berputar = lemma("salah", "l(p)");
    salah("berputar", &berputar, "TAK TERBUKTI baris 14   rekursi `l`");
    // Pohon baru tidak lebih kecil hanya karena dibuat dari anaknya.
    let baru = lemma(
        "salah",
        "cocok p { kasus Cabang(a, _, _) { l(&cermin(a)) } lainnya { l(p) } }",
    );
    salah("anak_baru", &baru, "TAK TERBUKTI baris 14   rekursi `l`");
}

/// Yang diketahui di satu jalur tidak berlaku di jalur lain walau nilainya
/// ditulis sama, dan kontrak selalu tentang parameter, bukan bayangannya.
#[test]
fn fakta_tidak_bocor() {
    if !ada_z3() {
        return;
    }
    let gagal = [
        "(k: bil) { ubah q = Q::Y; jika k > 5 { q = Q::X(E::Satu(k), E::Kosong) } lain { q = Q::X(E::Satu(k), E::Kosong); cocok q { kasus X(Satu(n), _) { tegas n > 5 } lainnya { } } } }",
        "(k: bil) { ubah q = Q::Y; jika k > 5 { q = Q::X(E::Satu(k), E::Kosong) } lain { q = Q::X(E::Satu(k), E::Kosong) } cocok q { kasus X(Satu(n), _) { tegas n > 5 } lainnya { } } }",
        "(k: bil) { jika k > 5 { tetap a = [[T { x: k, k: 1, l: benar }; 2]; 2]; tegas a[0][0].x > 5 } tetap a = [[T { x: k, k: 1, l: benar }; 2]; 2]; tegas a[0][0].x > 5 }",
        "(e: E) { cocok e { kasus Satu(3) { } lainnya { } } cocok e { kasus Satu(n) { tegas n == 3 } lainnya { } } }",
        "(n: bil) -> bil jamin hasil == n { tetap n = 3; kembali n }",
        "(n: bil) -> bil jamin hasil == n { jika n > 3 { tetap n = 4; kembali n } kembali n }",
        "(e: E, n: bil) -> bil jamin hasil == n { cocok e { kasus Satu(n) { kembali n } lainnya { } } kembali n }",
        "(e: E) -> E jamin hasil == e { tetap e = E::Kosong; kembali e }",
    ];
    for f in gagal {
        let k = bukti("bocor", &format!("fungsi f{f}"));
        assert!(k.contains("[!!] f\n"), "{f}\n{k}");
    }
    terbukti(
        "bayangan",
        "fungsi f(n: bil) -> bil jamin hasil == 3 { tetap n = 3; kembali n }
fungsi g(e: E, n: bil) -> bil jamin hasil == n { tetap m = n; cocok e { kasus Satu(n) { jika n == m { kembali n } } lainnya { } } kembali m }
fungsi h(e: E) -> E jamin hasil == e { tetap lama = e; tetap e = E::Kosong; kembali jika lama == e { e } lain { lama } }",
    );
}

/// Struk yang memuat pohon, dan pohon yang memuat struk, diukur bersama.
#[test]
fn rekursi_lewat_struk_dan_larik() {
    if !ada_z3() {
        return;
    }
    terbukti(
        "campur",
        "struk Simpul { nilai: bil, anak: Mungkin }
enumerasi Mungkin { Tidak, Ada(Kotak) }
struk Kotak { isi: Rantai }
enumerasi Rantai { Ujung, Sambung(bil, Rantai) }
fungsi sama(r: &Rantai) -> Rantai jamin &hasil == r
{ kembali cocok r { kasus Ujung { Rantai::Ujung } kasus Sambung(n, s) { Rantai::Sambung(n, sama(s)) } } }
fungsi salin(s: &Simpul) -> Simpul jamin &hasil == s
{ kembali Simpul { nilai: s.nilai, anak: cocok &s.anak { kasus Tidak { Mungkin::Tidak } kasus Ada(k) { Mungkin::Ada(Kotak { isi: sama(&k.isi) }) } } } }",
    );
}

/// Contoh penyangkal menyebut varian dengan namanya, dan hanya muatan yang
/// ada.
#[test]
fn contoh_penyangkal_terbaca() {
    if !ada_z3() {
        return;
    }
    let contoh = |isi: &str| {
        let k = bukti("contoh", isi);
        let i = k.find("contoh penyangkal: ").expect(&k);
        k[i..].lines().next().unwrap().to_string()
    };
    let c = contoh("fungsi f(e: E) -> bil jamin hasil != 7 { cocok e { kasus Satu(n) { kembali n } lainnya { kembali 0 } } }");
    assert_eq!(c, "contoh penyangkal: e_1 = Satu, e_1.Satu.0 = 7");
    let c = contoh(
        "fungsi f(w: W) -> bil jamin hasil != 7 { kembali jika w == W::C { 7 } lain { 0 } }",
    );
    assert_eq!(c, "contoh penyangkal: w_1 = C");
    let c = contoh("fungsi f(s: teks, i: bil) perlu i > 0 { cetak(s[i]) }");
    assert!(c.contains("s_1_panjang_1 = "), "{c}");
    let c = contoh("fungsi f(t: T) jamin t.l { }");
    assert_eq!(c, "contoh penyangkal: t_1.l = salah");
    let c = contoh("fungsi f(a: [bil; 3]) -> bil jamin hasil != -7 { kembali a[1] }");
    assert!(
        c.starts_with("contoh penyangkal: a_1 = [") && c.contains(": -7"),
        "{c}"
    );
}

/// Kontrak hanya melihat nilainya: boleh meminjam nilai sementara dan
/// memakai nilai yang tidak dapat disalin berkali-kali. Di luar kontrak
/// aturannya tetap.
#[test]
fn kontrak_tidak_memindahkan() {
    let alat = "fungsi luas(p: &P) -> bil { kembali 1 }\nfungsi sendiri(p: P) -> P { kembali p }\n";
    let periksa = |isi: &str| {
        let f = tulis(
            KELOMPOK,
            "pindah",
            &format!("{TIPE}{alat}{isi}\nfungsi utama() {{ }}\n"),
        );
        let o = nusa(&["periksa", f.to_str().unwrap()]);
        (o.status.success(), teks(&o.stderr))
    };
    for isi in [
        "fungsi f(p: P) -> P perlu sendiri(p) == p dan p != P::Daun jamin luas(&hasil) == luas(&sendiri(hasil)) { kembali p }",
        "lemma l(p: P) jamin sendiri(p) == p { tetap a = p; tetap b = p; tegas sendiri(a) == a dan a == b; cocok a { kasus Cabang(x, _, y) { l(x); l(y) } lainnya { } } tegas a == p }",
        "lemma l(p: P) jamin p == p { } fungsi f(p: P) -> P { l(p); l(p); kembali p }",
    ] {
        let (sah, galat) = periksa(isi);
        assert!(sah, "{isi}\n{galat}");
    }
    for (isi, kode) in [
        (
            "fungsi f(p: P) -> log { tetap a = sendiri(p); kembali p == a }",
            "E0320",
        ),
        (
            "fungsi f(p: P) -> bil { kembali luas(&sendiri(p)) }",
            "E0301",
        ),
        (
            "fungsi f(p: P) -> bil { tetap a = p; tegas p == a; kembali 1 }",
            "E0320",
        ),
    ] {
        let (sah, galat) = periksa(isi);
        assert!(
            !sah && galat.matches("galat[").count() == 1,
            "{isi}\n{galat}"
        );
        assert!(galat.contains(kode), "{isi}\n{galat}");
    }
}

/// `Nama { medan: …` selalu literal struk, juga di ujung kontrak dan kondisi.
#[test]
fn literal_struk_di_kondisi() {
    let isi = "struk T { x: bil, l: log }
struk L { t: T }
fungsi f(t: T) -> T
    perlu t == T { x: 1, l: t.l }
    jamin hasil == T { x: 2, l: salah }
{ kembali T { x: 2, l: salah } }
fungsi utama() {
    ubah t = T { x: 1, l: benar }
    tetap l = L { t: t }
    ubah p = benar
    jika t == T { x: 1, l: benar } { cetak(\"satu\") }
    jika t == T { x: 2, l: benar } { cetak(\"salah\") } lain { cetak(\"dua\") }
    jika l == L { t: T { x: 1, l: benar } } { cetak(\"tiga\") }
    selama t != T { x: 3, l: benar } { t.x += 1 }
    jika p { p = salah }
    cocok T { x: 4, l: p }.x { kasus 4 { cetak(\"empat\") } lainnya { } }
    cetak(t.x, \" \", p)
}
";
    let f = tulis(KELOMPOK, "kondisi", isi);
    for m in semua_mesin(&f) {
        let o = m.jalan(b"");
        let harap = "satu\ndua\ntiga\nempat\n3 salah\n";
        assert_eq!(teks(&o.stdout), harap, "{}: {}", m.nama, teks(&o.stderr));
    }
}

/// `--bebas-jaga` hanya membuang penjaga program yang terbukti seluruhnya.
#[test]
fn bebas_jaga_dengan_struk_dan_enumerasi() {
    if !ada_z3() {
        return;
    }
    let program = |batas: &str| {
        format!(
            "{TIPE}fungsi pilih(e: &E, d: &[bil; 3]) -> bil
{{ kembali cocok e {{ kasus Satu(n) {{ jika n >= 0 dan n < {batas} {{ d[n] }} lain {{ 0 }} }} kasus Tiga(w, _) {{ d[jika w == W::C {{ 2 }} lain {{ 0 }}] }} lainnya {{ d[0] }} }} }}
fungsi utama() {{ tetap d = [4, 5, 6]; tetap e = E::Satu(1); tetap f = E::Tiga(W::C, [0, 0]); cetak(pilih(&e, &d), pilih(&f, &d)) }}
"
        )
    };
    for (nama, batas, sah) in [("bebas1", "3", true), ("bebas2", "4", false)] {
        let f = tulis(KELOMPOK, nama, &program(batas));
        let b = f.with_extension("bebas");
        let o = nusa(&[
            "bangun",
            "--bebas-jaga",
            f.to_str().unwrap(),
            "-o",
            b.to_str().unwrap(),
        ]);
        let galat = teks(&o.stderr);
        if !sah {
            assert!(!o.status.success(), "{galat}");
            continue;
        }
        if !o.status.success() && galat.contains("llc") {
            return;
        }
        assert!(o.status.success(), "{galat}");
        assert_eq!(teks(&jalankan(&b, &[], b"").stdout), "56\n");
    }
}
