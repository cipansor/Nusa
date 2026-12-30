//! Parameter `&ubah`, `lama(x)`, dan pinjaman lokal di `nusa bukti`.
//!
//! Setiap uji berpasangan: klaim yang benar harus terbukti, dan klaim yang
//! hampir sama tetapi salah (diawali `!`) harus ditolak. Fungsi acaknya ada di
//! `bentuk_acak.rs`.

#[path = "umum/mesin.rs"]
mod mesin;

use mesin::{nusa, teks, tulis};
use std::process::Command;

const KELOMPOK: &str = "ubah_bukti";

const ALAT: &str = "struk P { a: bil, b: bil }
struk Q { p: P, t: teks, l: [bil; 3] }
enumerasi D { X(bil), Y }
enumerasi E { N, V(bil, P), W(D) }
enumerasi R { Daun, Cabang(R, bil, R) }
fungsi naik(x: &ubah bil) -> bil perlu x < 1000 jamin x == lama(x) + 1 jamin hasil == lama(x) { x = x + 1; kembali x - 1 }
fungsi tukar(x: &ubah bil, y: &ubah bil) jamin x == lama(y) dan y == lama(x) { tetap t = x; x = y; y = t }
fungsi isi(l: &ubah [bil; 3], i: bil, v: bil) perlu i >= 0 dan i < 3 jamin l[i] == v { l[i] = v }
fungsi kosongkan(e: &ubah E) jamin e == E::N { e = E::N }
fungsi rahasia(x: &ubah bil) { x = 7 }
fungsi intip(x: &bil) -> bil jamin hasil == x { kembali x }
fungsi jumlah(l: &[bil; 3]) -> bil { kembali l[0] + l[1] + l[2] }
";

fn ada_z3() -> bool {
    Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn jalankan_bukti(nama: &str, isi: &str) -> String {
    let utama = match isi.contains("fungsi utama") {
        true => "",
        false => "\nfungsi utama() { }\n",
    };
    let f = tulis(KELOMPOK, nama, &format!("{ALAT}{isi}{utama}"));
    let o = nusa(&["bukti", f.to_str().unwrap()]);
    let keluar = teks(&o.stdout) + &teks(&o.stderr);
    assert!(keluar.contains("ringkasan:"), "{isi}\n{keluar}");
    assert!(!keluar.contains("(error"), "{isi}\n{keluar}");
    keluar
}

/// Bagian laporan untuk fungsi `nama`.
fn laporan(keluar: &str, nama: &str) -> String {
    let bagian = keluar.split("\n  [").find(|b| {
        let kepala = b.lines().next().unwrap_or("");
        kepala.trim_end().ends_with(&format!("] {nama}"))
            || kepala.contains(&format!("] {nama}:"))
            || kepala.contains(&format!("]    {nama}:"))
    });
    bagian.unwrap_or_else(|| panic!("{nama}: {keluar}")).into()
}

/// Setiap `isi` mendeklarasikan `fungsi f` yang diperiksa.
fn periksa(nama: &str, semua: &[&str]) {
    if !ada_z3() {
        return;
    }
    let mut keluhan = Vec::new();
    for (i, isi) in semua.iter().enumerate() {
        let (isi, harus) = match isi.strip_prefix('!') {
            Some(isi) => (isi, false),
            None => (*isi, true),
        };
        let k = jalankan_bukti(&format!("{nama}{i}"), isi);
        let f = laporan(&k, "f");
        if f.contains("[lewat]") || f.starts_with("lewat]") || !f.contains("baris") {
            keluhan.push(format!("tidak diperiksa: {isi}\n{f}"));
        } else if f.starts_with("ok]") != harus {
            let apa = if harus { "tidak terbukti" } else { "lolos" };
            keluhan.push(format!("{apa}: {isi}\n{f}"));
        }
    }
    assert!(keluhan.is_empty(), "{}", keluhan.join("\n"));
}

#[test]
fn isi_awal_dan_akhir() {
    periksa(
        "awal",
        &[
            "fungsi f(x: &ubah bil) perlu x < 5 jamin x == lama(x) + 1 { x = x + 1 }",
            "!fungsi f(x: &ubah bil) perlu x < 5 jamin x == lama(x) { x = x + 1 }",
            "!fungsi f(x: &ubah bil) perlu x < 5 jamin x < 5 { x = x + 1 }",
            "!fungsi f(x: &ubah bil) jamin x == lama(x) + 1 { x = x + 1 }",
            "fungsi f(x: &ubah bil) -> bil jamin hasil == lama(x) dan x == 0 { tetap h = x; x = 0; kembali h }",
            "!fungsi f(x: &ubah bil) -> bil jamin hasil == x { tetap h = x; x = 0; kembali h }",
            // Tanpa penugasan isinya tetap.
            "fungsi f(x: &ubah bil, y: &ubah P) jamin x == lama(x) dan y == lama(y) { cetak(x == y.a) } fungsi g() { }",
            "fungsi f(x: &ubah bil, y: &ubah bil) jamin x == lama(y) dan y == lama(x) { tetap t = x; x = y; y = t }",
            "!fungsi f(x: &ubah bil, y: &ubah bil) jamin x == lama(y) dan y == lama(x) { x = y; y = x }",
            // Hanya bagian yang ditulis yang berubah.
            "fungsi f(q: &ubah Q) jamin q.p.b == lama(q).p.b dan q.t == lama(q).t dan q.l == lama(q).l { q.p.a = 1 }",
            "!fungsi f(q: &ubah Q) jamin q.p.a == lama(q).p.a { q.p.a = 1 }",
            "fungsi f(q: &ubah Q, i: bil) perlu i == 1 atau i == 2 jamin q.l[0] == lama(q).l[0] { q.l[i] = 9 }",
            "!fungsi f(q: &ubah Q, i: bil) perlu i == 0 atau i == 2 jamin q.l[0] == lama(q).l[0] { q.l[i] = 9 }",
            "fungsi f(p: &ubah P) jamin p == P { a: lama(p).b, b: lama(p).a } { p = P { a: p.b, b: p.a } }",
            "!fungsi f(p: &ubah P) jamin p == lama(p) { p = P { a: p.b, b: p.a } }",
            "fungsi f(t: &ubah teks) jamin t.panjang() == lama(t).panjang() + 2 { t += \"ab\" }",
            "!fungsi f(t: &ubah teks) jamin t.panjang() == lama(t).panjang() + 1 { t += \"ab\" }",
            "fungsi f(l: &ubah [bil; 3]) perlu jumlah(&l) == 0 jamin l == [lama(l)[2], lama(l)[1], lama(l)[0]] { tetap t = l[0]; l[0] = l[2]; l[2] = t }",
            "!fungsi f(l: &ubah [bil; 3]) jamin l == lama(l) { tetap t = l[0]; l[0] = l[2]; l[2] = t }",
            "fungsi f(l: &ubah [bil; 3]) jamin jumlah(&l) == jumlah(&lama(l)) { tetap t = l[0]; l[0] = l[2]; l[2] = t }",
            "!fungsi f(l: &ubah [bil; 3]) jamin jumlah(&l) == jumlah(&lama(l)) { l[0] = l[2] }",
            "fungsi f(l: [bil; 3]) -> [bil; 3] jamin hasil == [l[1], l[2], l[0]] { kembali [l[1], l[2], l[0]] }",
            "!fungsi f(l: [bil; 3], k: log) -> bil jamin (jika k dan l[0] < 5 { [l[0] + 1] } lain { [0] })[0] != hasil - 1 { kembali 0 }",
            "!fungsi f(l: [bil; 3], x: bil) jamin [x + 1][0] == x + 1 { }",
            // Angka di luar batas di dalam kontrak tidak menjadi anggapan.
            "!fungsi f(x: bil, k: log) jamin [jika k { P { a: x + 1, b: 1 } } lain { P { a: x, b: 1 } }][0].b == 2 atau bukan k atau x < 9223372036854775807 { }",
            "!fungsi f(x: bil, k: log) jamin [jika k { E::V(x + 1, P { a: 1, b: 1 }) } lain { E::N }][0] == E::N atau bukan k atau x < 9223372036854775807 { }",
            "!fungsi f(p: &ubah P, k: log) jamin [jika k { P { a: p.a + 1, b: 1 } } lain { p }][0].b == 2 atau bukan k atau p.a < 9223372036854775807 { p.b = 3 }",
            // Isi `Daftar` tidak dilacak, tetapi fungsinya tetap diperiksa.
            "fungsi f(d: &ubah Daftar<bil>, x: &ubah bil) jamin x == 1 { d.tambah(x); x = 1 }",
            "!fungsi f(d: &ubah Daftar<bil>, x: &ubah bil) jamin d == lama(d) dan x == 1 { d.tambah(x); x = 1 }",
            "!fungsi f(d: &ubah Peta<bil, bil>, x: &ubah bil) jamin x == 2 { d[x] = x; x = 1 }",
        ],
    );
}

/// `jamin` melihat parameternya di setiap jalan keluar, juga bila namanya
/// sedang dibayangi atau isinya sedang dipinjam.
#[test]
fn keluar_di_tengah() {
    periksa(
        "keluar",
        &[
            "fungsi f(x: &ubah bil) jamin x == 4 atau x == 5 { jika x > 0 { x = 4; kembali } x = 5 }",
            "!fungsi f(x: &ubah bil) jamin x == 5 { jika x > 0 { x = 4; kembali } x = 5 }",
            "!fungsi f(x: &ubah bil) jamin x == 4 { jika x > 0 { x = 4; kembali } x = 5 }",
            "fungsi f(x: &ubah bil) jamin x == lama(x) { jika x > 0 { tetap x = 3; cetak(x); kembali } }",
            "!fungsi f(x: &ubah bil) jamin x == 3 { jika x > 0 { tetap x = 3; cetak(x); kembali } x = 3 }",
            "fungsi f(x: &ubah bil) jamin x == 3 { tetap r = &ubah x; { tetap x = 3; r = x; kembali } }",
            "!fungsi f(x: &ubah bil) jamin x == lama(x) { tetap r = &ubah x; { tetap x = 3; r = x; kembali } }",
            "fungsi f(x: &ubah bil, y: &ubah bil) jamin x == lama(x) dan y == 1 { tetap r = &ubah y; { tetap y = 2; { tetap x = y; cetak(x); r = 1; kembali } } }",
            "fungsi f(p: &ubah P) jamin p.a == 1 dan p.b == lama(p).b { tetap r = &ubah p; tetap s = &ubah r.a; s = 1; jika lama_a(p_ada()) { kembali } } fungsi p_ada() -> bil { kembali 1 } fungsi lama_a(n: bil) -> log { kembali n > 0 }",
            "fungsi f(e: &ubah E) jamin cocok e { kasus V(n, _) -> n == 1 lainnya -> e == lama(e) } { cocok e { kasus V(n, _) -> { n = 1; kembali } lainnya -> { } } }",
            "!fungsi f(e: &ubah E) jamin e == lama(e) { cocok e { kasus V(n, _) -> { n = 1; kembali } lainnya -> { } } }",
            "fungsi f(e: &ubah E) jamin cocok e { kasus V(n, p) -> n == 1 dan (cocok lama(e) { kasus V(_, q) -> p == q lainnya -> salah }) lainnya -> e == lama(e) }
             { cocok e { kasus V(n, _) -> { tetap r = &ubah n; { tetap n = 5; r = 1; jika n == 5 { kembali } } r = 2 } lainnya -> { } } }",
            "!fungsi f(e: &ubah E, k: bil) jamin cocok e { kasus V(n, _) -> n == 1 lainnya -> benar }
             { cocok e { kasus V(n, _) -> { tetap r = &ubah n; { tetap n = k; r = 1; jika n == 5 { kembali } } r = 2 } lainnya -> { } } }",
        ],
    );
}

/// `tetap r = &ubah tempat` nama lain untuk tempat itu.
#[test]
fn pinjaman_lokal_dilacak() {
    periksa(
        "lokal",
        &[
            "fungsi f() { ubah x = 1; jika x == 1 { tetap r = &ubah x; r = 3; r += r } tegas x == 6 }",
            "!fungsi f() { ubah x = 1; jika x == 1 { tetap r = &ubah x; r = 3; r += r } tegas x == 1 }",
            "!fungsi f() { ubah x = 1; jika x == 1 { tetap r = &ubah x; r = 3; r += r } tegas x == 3 }",
            // Indeksnya dihitung saat meminjam.
            "fungsi f() { ubah l = [1, 2, 3]; ubah i = 0; { tetap r = &ubah l[i]; i = 2; r = 9 } tegas l == [9, 2, 3] }",
            "!fungsi f() { ubah l = [1, 2, 3]; ubah i = 0; { tetap r = &ubah l[i]; i = 2; r = 9 } tegas l[2] == 9 }",
            "!fungsi f(l: &ubah [bil; 3], i: bil) { tetap r = &ubah l[i]; r = 9 }",
            "fungsi f() { ubah q = Q { p: P { a: 1, b: 2 }, t: \"x\", l: [1, 2, 3] }; { tetap r = &ubah q.p; tetap s = &ubah r.b; s = 5 } tegas q.p == P { a: 1, b: 5 } dan q.l[1] == 2 }",
            "fungsi f() { ubah q = Q { p: P { a: 1, b: 2 }, t: \"x\", l: [1, 2, 3] }; { tetap r = &ubah q; r.p = P { a: r.p.b, b: r.l[2] }; r.l[0] = 0 } tegas q.p == P { a: 2, b: 3 } dan q.l == [0, 2, 3] }",
            // Nama pemiliknya boleh dibayangi selagi dipinjam.
            "fungsi f() { ubah x = 1; { tetap r = &ubah x; tetap x = 10; r = x + 1 } tegas x == 11 }",
            "!fungsi f() { ubah x = 1; { tetap r = &ubah x; tetap x = 10; r = x + 1 } tegas x == 1 }",
            "fungsi f() { ubah x = 1; ubah y = 2; { tetap r = &ubah x; { tetap r = &ubah y; r = 5 } r = r + 1 } tegas x == 2 dan y == 5 }",
            "!fungsi f() { ubah x = 1; ubah y = 2; { tetap r = &ubah x; { tetap r = &ubah y; r = 5 } r = r + 1 } tegas x == 6 }",
            "fungsi f() { ubah x = 1; ubah y = 1; jika y == 1 { tetap y = &ubah x; y = 4 } tegas x == 4 dan y == 1 }",
            // Pinjaman di dalam nilai lain tidak dilacak, tetapi tidak menipu.
            "!fungsi f() { ubah x = 1; ubah y = 2; { tetap rs = [&ubah x, &ubah y]; rs[0] = 5 } tegas x == 1 }",
            "fungsi f(k: log) { ubah x = 1; { tetap r = &ubah x; jika k { r = 2 } lain { r = 3 } tegas r > 1 dan r < 4 } tegas x == 2 atau x == 3 }",
            "!fungsi f(k: log) { ubah x = 1; { tetap r = &ubah x; jika k { r = 2 } } tegas x == 2 }",
        ],
    );
}

/// Tempat yang terlalu dalam untuk dilacak dilupakan saat dipinjam.
#[test]
fn pinjaman_yang_dalam_tidak_menipu() {
    let mut alat = String::from("struk S0 { x: bil, b: bil }\n");
    for i in 0..140 {
        alat += &format!("struk S{} {{ s: S{i}, b: bil }}\n", i + 1);
    }
    let dalam = |n: usize| ".s".repeat(n);
    let f = |n: usize, klaim: String| {
        let sisa = dalam(140 - n);
        format!(
            "{alat}fungsi f(s: &ubah S140) jamin {klaim} {{ tetap r = &ubah s{}; r{sisa}.x = 1 }}",
            dalam(n)
        )
    };
    let isi = |s: &str| format!("{s}{}.x", dalam(140));
    let semua = [
        f(20, format!("{} == 1", isi("s"))),
        format!("!{}", f(20, format!("{} == 0", isi("s")))),
        format!("!{}", f(135, format!("{} == {}", isi("s"), isi("lama(s)")))),
        f(135, "s.s.b == lama(s).s.b".into()),
    ];
    periksa("dalam", &semua.iter().map(|s| &**s).collect::<Vec<_>>());
}

#[test]
fn ikatan_kasus_dilacak() {
    periksa(
        "kasus",
        &[
            "fungsi f() { ubah e = E::V(1, P { a: 2, b: 3 }); cocok &ubah e { kasus V(n, p) -> { n = p.b; p.a = 7; p.b += n } lainnya -> { } } tegas e == E::V(3, P { a: 7, b: 6 }) }",
            "!fungsi f() { ubah e = E::V(1, P { a: 2, b: 3 }); cocok &ubah e { kasus V(n, p) -> { n = p.b; p.a = 7; p.b += n } lainnya -> { } } tegas e == E::V(3, P { a: 2, b: 6 }) }",
            // Varian dan muatan yang tidak ditulis tetap.
            "fungsi f(e: &ubah E) jamin cocok e { kasus V(n, p) -> n == 0 dan (cocok lama(e) { kasus V(_, q) -> p == q lainnya -> salah }) lainnya -> e == lama(e) } { cocok e { kasus V(n, _) -> { n = 0 } lainnya -> { } } }",
            "!fungsi f(e: &ubah E) jamin cocok e { kasus V(n, p) -> n == 0 dan (cocok lama(e) { kasus V(_, q) -> p == q lainnya -> salah }) lainnya -> e == lama(e) } { cocok e { kasus V(n, p) -> { n = 0; p.b = 0 } lainnya -> { } } }",
            "fungsi f(e: &ubah E) jamin cocok e { kasus W(X(k)) -> k == 9 lainnya -> benar } { cocok e { kasus W(X(k)) -> { k = 9 } lainnya -> { } } }",
            "!fungsi f(e: &ubah E) jamin cocok e { kasus W(X(k)) -> k == 9 lainnya -> benar } { cocok e { kasus W(X(k)) -> { k = 8 } lainnya -> { } } }",
            "fungsi f(e: &ubah E, k: bil) jamin cocok e { kasus V(n, _) -> n == 1 atau n == 2 lainnya -> benar } { cocok e { kasus V(n, _) -> { jika k > 0 { n = 1 } lain { n = 2 } } lainnya -> { } } }",
            "!fungsi f(e: &ubah E, k: bil) jamin cocok e { kasus V(n, _) -> n == 1 atau n == 2 lainnya -> benar } { cocok e { kasus V(n, _) -> { jika k > 0 { n = 1 } lain jika k < 0 { n = 2 } } lainnya -> { } } }",
            // Kasus yang tidak mengubah apa pun tidak membuat isinya terlupakan.
            "fungsi f(e: &ubah E, k: &ubah bil) jamin e == lama(e) { cocok e { kasus V(n, p) -> { k = n; k = p.a } kasus W(X(n)) -> { k = n } lainnya -> { } } }",
            // Varian di dalam cabang tidak bocor ke luarnya.
            "!fungsi f(e: &ubah E) jamin cocok e { kasus V(_, _) -> benar lainnya -> salah } { cocok e { kasus V(n, _) -> { n = 0 } lainnya -> { } } }",
            "!fungsi f(e: &ubah E, k: log) -> log jamin hasil { cocok e { kasus V(n, _) -> { jika k { n = 0 } } lainnya -> { } } kembali cocok e { kasus V(_, _) -> benar lainnya -> salah } }",
            "fungsi f(r: &ubah R) jamin cocok r { kasus Cabang(Cabang(_, n, _), m, _) -> n == 1 atau m == 2 lainnya -> benar } { cocok r { kasus Cabang(Cabang(_, n, _), _, _) -> { n = 1 } kasus Cabang(_, m, _) -> { m = 2 } lainnya -> { } } }",
            "fungsi f(r: &ubah R) jamin cocok r { kasus Cabang(Daun, _, _) -> benar kasus Daun -> benar lainnya -> salah } { cocok r { kasus Cabang(a, _, _) -> { a = R::Daun } lainnya -> { } } }",
        ],
    );
}

#[test]
fn pemanggil_memakai_jamin() {
    periksa(
        "panggil",
        &[
            "fungsi f() { ubah x = 5; tetap h = naik(&ubah x); tegas x == 6 dan h == 5 }",
            "!fungsi f() { ubah x = 5; tetap h = naik(&ubah x); tegas x == 5 }",
            "!fungsi f() { ubah x = 1000; tetap _ = naik(&ubah x) }",
            "fungsi f() { ubah x = 5; tetap h = naik(&ubah x) + naik(&ubah x) * 10; tegas x == 7 dan h == 65 }",
            "fungsi f(x: &ubah bil) perlu x < 900 jamin x == lama(x) + 2 { tetap a = naik(x); tetap b = naik(x); tegas b == a + 1 }",
            "!fungsi f(x: &ubah bil) perlu x < 1000 jamin x == lama(x) + 2 { tetap a = naik(x); tetap b = naik(x); tegas b == a + 1 }",
            "fungsi f() { ubah p = P { a: 1, b: 2 }; tukar(&ubah p.a, &ubah p.b); tegas p == P { a: 2, b: 1 } }",
            "!fungsi f() { ubah p = P { a: 1, b: 2 }; tukar(&ubah p.a, &ubah p.b); tegas p == P { a: 1, b: 2 } }",
            // Hanya yang dijamin yang diketahui.
            "fungsi f() { ubah l = [1, 2, 3]; isi(&ubah l, 1, 9); tegas l[1] == 9 }",
            "!fungsi f() { ubah l = [1, 2, 3]; isi(&ubah l, 1, 9); tegas l[0] == 1 }",
            "!fungsi f() { ubah l = [1, 2, 3]; isi(&ubah l, 3, 9) }",
            "!fungsi f() { ubah x = 1; rahasia(&ubah x); tegas x == 1 }",
            "!fungsi f() { ubah x = 1; rahasia(&ubah x); tegas x == 7 }",
            // Juga bila fungsinya sendiri dilewati.
            "!fungsi g(x: &ubah bil) jamin x == 1 { selama benar { x = 9; henti } } fungsi f() { ubah x = 1; g(&ubah x); tegas x == 1 }",
            "!fungsi g(x: &ubah bil) { selama benar { x = 9; henti } } fungsi f(q: &ubah Q) jamin q.p == lama(q).p { g(&ubah q.p.a) }",
            "fungsi g(x: &ubah bil) { selama benar { x = 9; henti } } fungsi f(q: &ubah Q) jamin q.p.b == lama(q).p.b { g(&ubah q.p.a) }",
            // Yang dipinjam hanya sebagian: sisanya tetap.
            "fungsi f(q: &ubah Q) jamin q.p.b == lama(q).p.b dan q.l == lama(q).l { rahasia(&ubah q.p.a) }",
            "fungsi f(q: &ubah Q, i: bil) perlu i >= 0 dan i < 3 jamin i == 0 atau q.l[0] == lama(q).l[0] { rahasia(&ubah q.l[i]) }",
            "!fungsi f(q: &ubah Q, i: bil) perlu i >= 0 dan i < 3 jamin q.l[0] == lama(q).l[0] { rahasia(&ubah q.l[i]) }",
            // Nilai lamanya masih terbaca oleh argumen sesudahnya.
            "fungsi g(x: &ubah bil, n: bil) jamin x == n { x = n } fungsi f() { ubah x = 5; g(&ubah x, intip(&x) + 1); tegas x == 6 }",
            // Lewat pinjaman lokal, ikatan kasus, dan elemen.
            "fungsi f() { ubah x = 5; { tetap r = &ubah x; tetap a = naik(r); tetap b = naik(&ubah r); tegas a < b; tegas r == 7 } tegas x == 7 }",
            "fungsi f(e: &ubah E) perlu cocok e { kasus V(n, _) -> n < 9 lainnya -> benar } jamin cocok e { kasus V(n, _) -> n < 10 lainnya -> benar } { cocok e { kasus V(n, _) -> { tetap _ = naik(&ubah n) } lainnya -> { } } }",
            "!fungsi f(e: &ubah E) perlu cocok e { kasus V(n, _) -> n < 9 lainnya -> benar } jamin cocok e { kasus V(n, _) -> n < 9 lainnya -> benar } { cocok e { kasus V(n, _) -> { tetap _ = naik(&ubah n) } lainnya -> { } } }",
            "fungsi f(e: &ubah E) jamin e == E::N { kosongkan(e) }",
            "fungsi f() { ubah l = [1, 2, 3]; tetap _ = naik(&ubah l[2]); tegas l == [1, 2, 4] }",
            "fungsi f() { ubah l = [[1, 2, 3], [4, 5, 6]]; isi(&ubah l[1], 0, 7); tegas l[0] == [1, 2, 3] dan l[1][0] == 7 }",
            // Di sisi kanan `dan`, hanya bila dijalankan.
            "fungsi f(k: log) { ubah x = 1; jika k dan naik(&ubah x) == 1 { tegas x == 2 } lain { tegas x == 1 atau k } }",
            "!fungsi f(k: log) { ubah x = 1; jika k dan naik(&ubah x) == 1 { tegas x == 2 } lain { tegas x == 2 } }",
        ],
    );
}

/// Argumen, operand, dan indeks dihitung dari kiri ke kanan; yang ditulis di
/// tengahnya terlihat oleh yang sesudahnya.
#[test]
fn urutan_hitung() {
    let set = "fungsi set(x: &ubah bil, n: bil) -> bil jamin x == n dan hasil == lama(x) { tetap h = x; x = n; kembali h } fungsi f() ";
    let semua = [
        "{ ubah x = 5; tetap h = set(&ubah x, x + 1); tegas x == 6 dan h == 5 }",
        "{ ubah x = 1; ubah y = 2; tetap h = set(&ubah x, set(&ubah y, x)); tegas x == 2 dan y == 1 dan h == 1 }",
        "{ ubah x = 1; tetap r = &ubah x; tetap a = [set(r, 2), set(r, 3), r]; tegas a == [1, 2, 3] }",
        "{ ubah x = 1; tetap r = &ubah x; tetap a = r + set(r, 2) * 10 + r * 100; tegas a == 211 }",
        "!{ ubah x = 1; tetap r = &ubah x; tetap a = r + set(r, 2) * 10 + r * 100; tegas a == 111 }",
        "{ ubah p = P { a: 1, b: 2 }; p = P { a: naik(&ubah p.b), b: p.b }; tegas p == P { a: 2, b: 3 } }",
        "!{ ubah l = [1, 2, 3]; l[naik(&ubah l[0])] = l[0]; tegas l == [2, 2, 3] }",
        "{ ubah x = 1; x += set(&ubah x, 10); tegas x == 2 }",
        "!{ ubah x = 1; x += set(&ubah x, 10); tegas x == 11 }",
        "{ ubah i = 0; ubah x = 0; selama naik(&ubah x) < 5 invarian i == x dan x <= 5 { i += 1 } tegas x == 6 dan i == 5 }",
        "!{ ubah i = 0; ubah x = 0; selama naik(&ubah x) < 5 invarian i == x dan x <= 5 { i += 1 } tegas i == 6 }",
        "{ ubah x = 1; { tetap r = &ubah x; tetap k = set(&ubah r, 4) == 1 atau set(&ubah r, 5) == 1; tegas k } tegas x == 4 }",
        "!{ ubah x = 1; { tetap r = &ubah x; tetap k = set(&ubah r, 4) == 1 atau set(&ubah r, 5) == 1; tegas k } tegas x == 5 }",
        // `tetap s = r` menyalin isinya.
        "{ ubah p = P { a: 5, b: 6 }; { tetap r = &ubah p; ubah s = r; s.a = 1 } tegas p.a == 5 }",
        "!{ ubah p = P { a: 5, b: 6 }; { tetap r = &ubah p; ubah s = r; s.a = 1 } tegas p.a == 1 }",
        "{ ubah e = E::V(1, P { a: 5, b: 6 }); cocok &ubah e { kasus V(n, p) -> { tetap q = &ubah p; q.b = n; n = q.a } lainnya -> { } } tegas e == E::V(5, P { a: 5, b: 1 }) }",
        "{ ubah es = [E::N, E::V(1, P { a: 5, b: 6 })]; ubah i = 1; cocok &ubah es[i] { kasus V(n, _) -> { i = 0; n = 7 } lainnya -> { } } tegas es == [E::N, E::V(7, P { a: 5, b: 6 })] }",
    ];
    let semua = semua.map(|s| match s.strip_prefix('!') {
        Some(s) => format!("!{set}{s}"),
        None => format!("{set}{s}"),
    });
    periksa("urutan", &semua.iter().map(|s| &**s).collect::<Vec<_>>());
}

#[test]
fn loop_dan_rekursi() {
    periksa(
        "loop",
        &[
            "fungsi f(x: &ubah bil, n: bil) perlu n >= 0 dan n < 900 dan x == 0 jamin x == lama(x) + n { ubah i = 0; selama i < n invarian i >= 0 dan i <= n dan x == lama(x) + i { x += 1; i += 1 } }",
            "!fungsi f(x: &ubah bil, n: bil) perlu n >= 0 dan n < 900 dan x == 0 jamin x == lama(x) + n { ubah i = 0; selama i < n invarian i >= 0 dan i <= n { x += 1; i += 1 } }",
            "!fungsi f(x: &ubah bil, n: bil) perlu n >= 0 dan n < 900 dan x == 0 jamin x == lama(x) { untuk i dalam 0..n invarian x == lama(x) { x += 1 } }",
            "fungsi f(x: &ubah bil, n: bil) perlu n >= 0 dan n < 900 dan x == 0 jamin x == lama(x) + n { untuk i dalam 0..n invarian x == lama(x) + i { tetap _ = naik(x) } }",
            // Yang tidak ditulis loop tetap diketahui.
            "fungsi f(q: &ubah Q, n: bil) jamin q.p == lama(q).p { untuk i dalam 0..n { q.l[1] = i } }",
            "!fungsi f(q: &ubah Q, n: bil) jamin q.l == lama(q).l { untuk i dalam 0..n { q.l[1] = i } }",
            // Loop yang menulis lewat pinjaman dari luar dan dari dalamnya.
            "fungsi f(q: &ubah Q, n: bil) jamin q.p == lama(q).p dan q.l[0] == lama(q).l[0] { tetap r = &ubah q.l[1]; untuk i dalam 0..n { r = i } }",
            "!fungsi f(q: &ubah Q, n: bil) jamin q.l[1] == lama(q).l[1] { tetap r = &ubah q.l[1]; untuk i dalam 0..n { r = i } }",
            "!fungsi f(q: &ubah Q, n: bil) jamin q.p.a == lama(q).p.a { tetap r = &ubah q.p; untuk i dalam 0..n { r.a = i } }",
            "fungsi f(q: &ubah Q, n: bil) jamin q.p.b == lama(q).p.b { tetap r = &ubah q.p; untuk i dalam 0..n { r.a = i } }",
            "!fungsi f(q: &ubah Q, n: bil) jamin q.p.a == lama(q).p.a { untuk i dalam 0..n { tetap r = &ubah q.p; tetap s = &ubah r.a; s = i } }",
            "!fungsi f(x: &ubah bil, n: bil) jamin x == lama(x) { tetap r = &ubah x; { tetap x = 1; untuk i dalam 0..n { r = i + x - x } } }",
            "!fungsi f(e: &ubah E, k: bil) jamin e == lama(e) { cocok e { kasus V(n, _) -> { untuk i dalam 0..k { n = i } } lainnya -> { } } }",
            "fungsi f(e: &ubah E, k: bil) jamin cocok e { kasus V(_, p) -> (cocok lama(e) { kasus V(_, q) -> p == q lainnya -> salah }) lainnya -> e == lama(e) } { cocok e { kasus V(n, _) -> { untuk i dalam 0..k { n = i } } lainnya -> { } } }",
            "!fungsi f(x: &ubah bil, n: bil) jamin x == lama(x) { untuk i dalam 0..n { rahasia(x) } }",
            "fungsi f(x: &ubah bil, n: bil) jamin x == lama(x) { untuk i dalam 0..n { cetak(intip(&x) == 3) } }",
            // `cocok` di dalam loop: yang ditulis lewat ikatannya ikut berubah.
            "!fungsi f(e: &ubah E, k: bil) jamin e == lama(e) { untuk i dalam 0..k { cocok e { kasus V(n, _) -> { n = i } lainnya -> { } } } }",
            "!fungsi f(e: &ubah E, k: bil) jamin e == lama(e) { untuk i dalam 0..k { cocok e { kasus V(_, p) -> { tetap r = &ubah p; r.a = i } lainnya -> { } } } }",
            "!fungsi f(e: &ubah E, k: bil) jamin e == lama(e) { untuk i dalam 0..k { cocok e { kasus W(d) -> { cocok d { kasus X(m) -> { m = i } lainnya -> { } } } lainnya -> { } } } }",
            "!fungsi f(k: bil) { ubah e = E::V(1, P { a: 1, b: 1 }); untuk i dalam 0..k { cocok &ubah e { kasus V(n, _) -> { n = i } lainnya -> { } } } tegas e == E::V(1, P { a: 1, b: 1 }) }",
            "fungsi f(e: &ubah E, x: &ubah bil, k: bil) jamin e == lama(e) { untuk i dalam 0..k { cocok e { kasus V(n, _) -> { x = n } lainnya -> { } } } }",
            // Loop pendek yang dibuka.
            "fungsi f(x: &ubah bil) perlu x == 0 jamin x == 6 { tetap r = &ubah x; untuk i dalam 0..4 { r += i } }",
            "!fungsi f(x: &ubah bil) perlu x == 0 jamin x == 5 { tetap r = &ubah x; untuk i dalam 0..4 { r += i } }",
            // Rekursi memakai kontraknya sendiri.
            "fungsi f(x: &ubah bil, n: bil) perlu n >= 0 dan n < 900 dan x >= 0 dan x + n < 1000 jamin x == lama(x) + n { jika n > 0 { x += 1; f(x, n - 1) } }",
            "!fungsi f(x: &ubah bil, n: bil) perlu n >= 0 dan n < 900 dan x >= 0 dan x + n < 1000 jamin x == lama(x) + n { jika n > 0 { f(x, n - 1) } }",
            "!fungsi f(x: &ubah bil, n: bil) perlu n >= 0 dan n < 900 dan x >= 0 dan x + n < 1000 jamin x == lama(x) + n { jika n > 0 { x += 2; f(x, n - 1) } }",
            "fungsi f(r: &ubah R) { cocok r { kasus Cabang(a, n, b) -> { n = 0; f(a); f(b) } lainnya -> { } } tegas benar }",
            // `susut` atas isi saat dipanggil.
            "fungsi f(x: &ubah bil) susut x perlu x >= 0 jamin x == 0 { jika x > 0 { x -= 1; f(x) } }",
            "!fungsi f(x: &ubah bil) susut x perlu x >= 0 jamin x == 0 { jika x > 0 { f(x); x = 0 } }",
        ],
    );
}

/// Kontrak yang tidak benar dilaporkan di fungsinya, walau pemanggilnya
/// mempercayainya.
#[test]
fn kontrak_bohong_dilaporkan() {
    if !ada_z3() {
        return;
    }
    let isi = "fungsi f(x: &ubah bil) jamin salah { x = 100 } fungsi utama() { ubah x = 1; f(&ubah x); tegas x == 3 }";
    let k = jalankan_bukti("bohong", isi);
    assert!(laporan(&k, "f").starts_with("!!]"), "{k}");
    // Yang badannya tidak diverifikasi tidak menjanjikan apa-apa.
    let isi = "fungsi g(x: &ubah bil) jamin salah { selama benar { henti } } fungsi f() { ubah x = 1; g(&ubah x); tegas x == 3 }";
    let k = jalankan_bukti("lompat", isi);
    assert!(laporan(&k, "g").starts_with("lewat]"), "{k}");
    assert!(laporan(&k, "f").starts_with("!!]"), "{k}");
}

/// `isi` ditolak dengan tepat satu galat berkode `kode` yang memuat `pesan`.
fn ditolak(isi: &str, kode: &str, pesan: &str) {
    let f = tulis(
        KELOMPOK,
        "tolak",
        &format!("{ALAT}{isi}\nfungsi utama() {{ }}\n"),
    );
    let g = teks(&nusa(&["periksa", f.to_str().unwrap()]).stderr);
    assert_eq!(g.matches("galat[").count(), 1, "{isi}\n{g}");
    assert!(
        g.contains(&format!("galat[{kode}]")) && g.contains(pesan),
        "{isi}\n{g}"
    );
}

#[test]
fn salah_tulis_ditolak_dengan_satu_galat() {
    let l = "E0422";
    ditolak(
        "fungsi f(x: &ubah bil) perlu lama(x) == 1 { x = 1 }",
        l,
        "di sini `x` sudah berarti isinya saat fungsi dipanggil",
    );
    ditolak(
        "fungsi f(x: &ubah bil) { tegas lama(x) == 1 }",
        l,
        "simpan nilainya di awal fungsi",
    );
    ditolak(
        "fungsi f(x: bil) jamin lama(x) == x { }",
        l,
        "`x` bukan parameter `&ubah`, jadi isinya tidak pernah berubah",
    );
    ditolak(
        "fungsi f(p: &ubah P) jamin lama(p.a) == p.a { }",
        l,
        "`lama(p).x`",
    );
    ditolak(
        "fungsi f(p: &ubah P) jamin lama(p, p) == p { }",
        l,
        "satu nama parameter `&ubah`",
    );
    ditolak(
        "fungsi f(p: &ubah P) jamin lama(z) == p { }",
        "E0323",
        "`z`",
    );
    ditolak(
        "fungsi f() { ubah i = 0; selama i < 3 invarian lama(i) == 0 { i += 1 } }",
        l,
        "`i` bukan parameter `&ubah`",
    );
    let u = "E0423";
    ditolak(
        "fungsi f(x: &ubah bil) jamin naik(&ubah x) == 1 { }",
        u,
        "`naik` menerima `&ubah`",
    );
    ditolak(
        "fungsi f(x: &ubah bil) jamin naik(x) == 1 { }",
        u,
        "`naik` menerima `&ubah`",
    );
    ditolak(
        "fungsi f(e: &ubah E) jamin cocok &ubah e { kasus N -> benar lainnya -> salah } { }",
        u,
        "`&ubah` tidak dapat dipakai di dalam kontrak",
    );
    ditolak(
        "fungsi f(d: &ubah Daftar<bil>) jamin d.keluarkan() == 1 { }",
        u,
        "`keluarkan` mengubah isinya",
    );
    ditolak(
        "lemma l(x: &ubah bil) jamin x == x { }",
        u,
        "lemma tidak dapat menerima `&ubah bil`",
    );
}

/// `lama` bukan kata kunci: fungsi dan variabel buatan sendiri didahulukan.
#[test]
fn lama_nama_lunak() {
    let isi = "fungsi lama(x: bil) -> bil { kembali x + 1 }
fungsi f(x: &ubah bil) jamin x == lama(3) { ubah lama = 3; lama += 1; x = lama }";
    let f = tulis(
        KELOMPOK,
        "lunak",
        &format!("{ALAT}{isi}\nfungsi utama() {{ ubah x = 1; f(&ubah x); cetak(\"{{x}} {{lama(x)}}\") }}\n"),
    );
    let o = nusa(&["jalan", f.to_str().unwrap()]);
    assert_eq!(teks(&o.stdout).trim(), "4 5", "{}", teks(&o.stderr));
    if ada_z3() {
        let k = jalankan_bukti("lunak_bukti", isi);
        assert!(laporan(&k, "f").starts_with("ok]"), "{k}");
    }
}

/// Variabel bernama `lama` tidak mengubah arti `lama(x)` di kontrak, dan yang
/// berisi fungsi tetap dapat dipanggil.
#[test]
fn variabel_bernama_lama() {
    periksa(
        "variabel",
        &[
            "fungsi f(a: &ubah bil, b: &ubah bil) jamin a == lama(b) dan b == lama(a) { tetap lama = a; a = b; b = lama }",
            "fungsi f(x: &ubah bil, n: bil) perlu x == 0 dan n >= 0 dan n < 100 jamin x == lama(x) + n { tetap lama = 3; untuk i dalam 0..n invarian x == lama(x) + i { x += 1 } cetak(lama) }",
            "fungsi f(lama: &ubah bil) perlu lama < 9 jamin lama == lama(lama) + 1 { lama += 1 }",
            "!fungsi f(lama: &ubah bil) perlu lama < 9 jamin lama == lama(lama) { lama += 1 }",
        ],
    );
    let isi = "fungsi pakai(lama: &fungsi(bil) -> bil) -> bil { kembali lama(1) }
fungsi utama() { tetap lama = |x: bil| x + 1; cetak(\"{lama(3)} {pakai(lama)}\") }";
    let f = tulis(KELOMPOK, "closure", isi);
    let o = nusa(&["jalan", f.to_str().unwrap()]);
    assert_eq!(teks(&o.stdout).trim(), "4 2", "{}", teks(&o.stderr));
}

/// Lemma boleh menyebut isi lama, dan modul lain serta generik membawa
/// kontraknya.
#[test]
fn lemma_dan_generik() {
    periksa(
        "lemma",
        &[
            "fungsi jml(n: bil) -> bil perlu n >= 0 { jika n == 0 { kembali 0 } kembali jml(n - 1) + n }
             lemma naik_terus(a: bil, b: bil) perlu a >= 0 dan b == a + 1 jamin jml(b) == jml(a) + b { }
             fungsi f(x: &ubah bil) perlu x >= 0 dan x < 100 jamin jml(x) == jml(lama(x)) + x { x += 1; naik_terus(lama(x), x) }",
            "fungsi ganti<T>(x: &ubah T, y: T) -> T jamin x == y dan hasil == lama(x) { tetap h = x; x = y; kembali h }
             fungsi f() { ubah a = 1; tetap h = ganti(&ubah a, 5); tegas a == 5 dan h == 1; ubah p = P { a: 1, b: 2 }; tetap k = ganti(&ubah p, P { a: 3, b: 4 }); tegas p.b == 4 dan k.b == 2 }",
            "!fungsi ganti<T>(x: &ubah T, y: T) -> T jamin x == y dan hasil == lama(x) { tetap h = x; x = y; kembali h }
             fungsi f() { ubah a = 1; tetap h = ganti(&ubah a, 5); tegas a == 5 dan h == 5 }",
        ],
    );
}
