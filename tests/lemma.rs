//! Lemma, `susut`, invarian pada `untuk`, dan fungsi di dalam kontrak.
//!
//! `nusa bukti` harus dapat membuktikan pola induksi yang wajar, dan tidak
//! boleh menerima yang tidak berdasar: rekursi yang tidak mengecil, hipotesis
//! di luar `perlu`, atau kontrak yang saling mengandaikan. Lemma sendiri tidak
//! pernah dijalankan. Klaim acaknya ada di `lemma_acak.rs`.

#[path = "umum/mesin.rs"]
mod mesin;

use mesin::{jalankan, nusa, teks, tulis};
use std::process::Command;

const KELOMPOK: &str = "lemma";

fn ada_z3() -> bool {
    Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

/// Program tanpa `utama` dilengkapi dengan yang kosong.
fn lengkap(isi: &str) -> String {
    match isi.contains("fungsi utama") {
        true => isi.to_string(),
        false => format!("{isi}\nfungsi utama() {{ }}\n"),
    }
}

fn bukti(nama: &str, isi: &str) -> String {
    let f = tulis(KELOMPOK, nama, &lengkap(isi));
    let o = nusa(&["bukti", f.to_str().unwrap()]);
    let keluar = teks(&o.stdout) + &teks(&o.stderr);
    assert!(keluar.contains("ringkasan:"), "{nama}: {keluar}");
    keluar
}

/// Semua tugas program ini terbukti, tanpa fungsi yang dilewati.
fn terbukti(nama: &str, isi: &str) {
    let k = bukti(nama, isi);
    let penuh = "0 tak terbukti, 0 tidak diketahui, 0 fungsi dilewati";
    assert!(k.contains(penuh), "{nama}: {isi}\n{k}");
    assert!(!k.contains("ringkasan: 0 tugas"), "{nama}: {k}");
}

/// `apa` (nama fungsi, atau `lemma nama`) tidak terbukti, dan keluarannya
/// memuat semua `memuat`.
fn tak_terbukti(nama: &str, isi: &str, apa: &str, memuat: &[&str]) {
    let k = bukti(nama, isi);
    let kepala = format!("[!!] {apa}\n");
    assert!(k.contains(&kepala), "{nama}: {isi}\n{k}");
    for m in memuat {
        assert!(k.contains(m), "{nama}: `{m}` tidak ada di:\n{k}");
    }
}

/// Tepat satu galat berkode `kode` yang memuat `memuat`.
fn ditolak(nama: &str, isi: &str, kode: &str, memuat: &str) {
    let f = tulis(KELOMPOK, nama, &lengkap(isi));
    let o = nusa(&["periksa", f.to_str().unwrap()]);
    let galat = teks(&o.stderr);
    assert_eq!(o.status.code(), Some(1), "{nama}: {isi}\n{galat}");
    let banyak = galat.lines().filter(|l| l.starts_with("galat[")).count();
    assert_eq!(banyak, 1, "{nama}: {isi}\n{galat}");
    assert!(galat.contains(&format!("galat[{kode}]")), "{galat}");
    assert!(galat.contains(memuat), "{nama}: {galat}");
}

/// Fungsi rekursif membuktikan `jamin`-nya sendiri dengan induksi, tanpa
/// anotasi tambahan.
#[test]
fn rekursi_membuktikan_kontraknya() {
    if !ada_z3() {
        return;
    }
    terbukti(
        "gauss",
        "fungsi jumlah(n: bil) -> bil
    perlu n >= 0 dan n <= 1000000
    jamin hasil == n * (n + 1) / 2
{ jika n == 0 { kembali 0 } kembali n + jumlah(n - 1) }",
    );
    terbukti(
        "ganjil",
        "fungsi ganjil(n: bil) -> bil perlu n >= 0 dan n <= 1000 jamin hasil == n * n
{ jika n == 0 { kembali 0 } kembali ganjil(n - 1) + 2 * n - 1 }",
    );
    terbukti(
        "kuadrat",
        "fungsi kuadrat(n: bil) -> bil
    perlu n >= 0 dan n <= 1000
    jamin 6 * hasil == n * (n + 1) * (2 * n + 1)
{ jika n == 0 { kembali 0 } kembali kuadrat(n - 1) + n * n }",
    );
    // Seluruh masukannya sedikit, jadi nilainya dihitung: 20! muat di `bil`.
    terbukti(
        "faktorial",
        "fungsi fakt(n: bil) -> bil perlu n >= 0 dan n <= 20 jamin hasil >= 1
{ jika n <= 1 { kembali 1 } kembali n * fakt(n - 1) }",
    );
    terbukti(
        "fpb",
        "fungsi fpb(a: bil, b: bil) -> bil perlu a >= 0 dan b >= 0 jamin hasil >= 0
{ jika b == 0 { kembali a } kembali fpb(b, a % b) }",
    );
    terbukti(
        "bagi_dua",
        "fungsi langkah(n: bil) -> bil perlu n >= 1 jamin hasil >= 0 dan hasil < n
{ jika n == 1 { kembali 0 } kembali 1 + langkah(n / 2) }",
    );
    terbukti(
        "saling",
        "fungsi genap(n: bil) -> log perlu n >= 0 jamin hasil == (n % 2 == 0)
{ jika n == 0 { kembali benar } kembali ganjil(n - 1) }
fungsi ganjil(n: bil) -> log perlu n >= 0 jamin hasil == (n % 2 == 1)
{ jika n == 0 { kembali salah } kembali genap(n - 1) }",
    );
}

/// `susut` menyebut ukuran yang tidak dapat diduga: naik ke batas, atau
/// leksikografis. Juga untuk fungsi yang badannya bukan definisi.
#[test]
fn susut_tertulis() {
    if !ada_z3() {
        return;
    }
    terbukti(
        "naik",
        "fungsi naik(i: bil, n: bil) -> bil perlu i >= 0 dan i <= n susut n - i jamin hasil == n
{ jika i == n { kembali i } kembali naik(i + 1, n) }",
    );
    terbukti(
        "leksikografis",
        "fungsi f(m: bil, n: bil) -> bil
    perlu m >= 0 dan n >= 0 dan m <= 100 dan n <= 100
    jamin hasil == 0
    susut m, n
{
    jika m == 0 { kembali 0 }
    jika n == 0 { kembali f(m - 1, 100) }
    kembali f(m, n - 1)
}",
    );
    terbukti(
        "berloop",
        "fungsi f(n: bil) -> bil perlu n >= 0 susut n
{ ubah i = 0 selama i < 3 { i += 1 } jika n == 0 { kembali 0 } kembali f(n - 1) }",
    );
}

/// Kontrak menyebut fungsi lain: program berloop sama dengan definisi
/// rekursifnya.
#[test]
fn loop_sama_dengan_definisinya() {
    if !ada_z3() {
        return;
    }
    terbukti(
        "fakt_loop",
        "fungsi fakt(n: bil) -> bil perlu n >= 0 dan n <= 20
{ jika n == 0 { kembali 1 } kembali n * fakt(n - 1) }
fungsi fakt_loop(n: bil) -> bil perlu n >= 0 dan n <= 20 jamin hasil == fakt(n)
{
    ubah h = 1
    untuk i dalam 1..=n invarian h == fakt(i - 1) { h *= i }
    kembali h
}",
    );
    terbukti(
        "fib_loop",
        "fungsi fib(n: bil) -> bil perlu n >= 0 dan n <= 60
{ jika n < 2 { kembali n } kembali fib(n - 1) + fib(n - 2) }
fungsi fib_loop(n: bil) -> bil perlu n >= 0 dan n <= 60 jamin hasil == fib(n)
{
    ubah a = 0
    ubah b = 1
    untuk i dalam 0..n
        invarian a == fib(i)
        invarian i == 60 atau b == fib(i + 1)
    {
        tetap c = jika i < 59 { a + b } lain { 0 }
        a = b
        b = c
    }
    kembali a
}",
    );
    terbukti(
        "fpb_loop",
        "fungsi fpb(a: bil, b: bil) -> bil perlu a >= 0 dan b >= 0
{ jika b == 0 { kembali a } kembali fpb(b, a % b) }
fungsi fpb_loop(a: bil, b: bil) -> bil perlu a >= 0 dan b >= 0 jamin hasil == fpb(a, b)
{
    ubah x = a
    ubah y = b
    selama y > 0
        invarian x >= 0 dan y >= 0
        invarian fpb(x, y) == fpb(a, b)
    { tetap r = x % y x = y y = r }
    kembali x
}",
    );
    terbukti(
        "larik",
        "fungsi banyak(a: [bil], n: bil) -> bil
    perlu n >= 0 dan n <= panjang(a)
    jamin hasil >= 0 dan hasil <= n
{
    jika n == 0 { kembali 0 }
    kembali banyak(a, n - 1) + (jika a[n - 1] > 0 { 1 } lain { 0 })
}
fungsi hitung(a: [bil]) -> bil jamin hasil == banyak(a, panjang(a))
{
    ubah s = 0
    untuk i dalam 0..panjang(a) invarian s == banyak(a, i) { jika a[i] > 0 { s += 1 } }
    kembali s
}
fungsi utama() { cetak(hitung([1, 0 - 2, 3])) }",
    );
    terbukti(
        "tak_rekursif",
        "fungsi maks(a: bil, b: bil) -> bil { jika a > b { kembali a } kembali b }
fungsi f(x: bil, y: bil) -> bil jamin hasil == maks(x, y) { kembali maks(y, x) }",
    );
}

#[test]
fn lemma_dan_induksi() {
    if !ada_z3() {
        return;
    }
    // `susut n` saja: pernyataannya boleh dianggap benar untuk n - 1.
    terbukti(
        "hitung",
        "fungsi jumlah(n: bil) -> bil perlu n >= 0 dan n <= 1000000 jamin hasil >= 0 dan hasil <= n * n
{ jika n == 0 { kembali 0 } kembali n + jumlah(n - 1) }
lemma gauss(n: bil)
    perlu n >= 0 dan n <= 1000000
    jamin jumlah(n) == n * (n + 1) / 2
    susut n
{ }
fungsi hitung(n: bil) -> bil perlu n >= 0 dan n <= 1000000 jamin hasil == n * (n + 1) / 2
{ gauss(n) kembali jumlah(n) }",
    );
    // Rekursi tertulis, dua parameter.
    terbukti(
        "pangkat",
        "fungsi pangkat2(n: bil) -> bil perlu n >= 0 dan n <= 62 jamin hasil >= 1
{ jika n == 0 { kembali 1 } kembali 2 * pangkat2(n - 1) }
lemma naik(a: bil, b: bil)
    perlu a >= 0 dan a <= b dan b <= 62
    jamin pangkat2(a) <= pangkat2(b)
    susut b
{ jika a < b { naik(a, b - 1) } }
lemma jumlah_pangkat(m: bil, n: bil)
    perlu m >= 0 dan n >= 0 dan m + n <= 62
    jamin pangkat2(m + n) == pangkat2(m) * pangkat2(n)
{ jika m > 0 { jumlah_pangkat(m - 1, n) } }",
    );
    // `tegas` di dalam lemma: langkah yang dibuktikan, lalu dipakai.
    terbukti(
        "langkah",
        "lemma l(n: bil) perlu n >= 1 jamin n * n * n >= n
{ tegas n * n >= n tegas n * n * n >= n * n }
fungsi f(x: bil) -> bil perlu x >= 1 dan x < 1000 jamin hasil >= x { l(x) kembali x * x * x }",
    );
}

/// `untuk` dengan invarian: rentang biasa, inklusif, dan isi larik.
#[test]
fn invarian_pada_untuk() {
    if !ada_z3() {
        return;
    }
    terbukti(
        "untuk",
        "fungsi f(n: bil) -> bil perlu n >= 0 dan n <= 1000 jamin hasil == n * (n - 1) / 2
{ ubah s = 0 untuk i dalam 0..n invarian s == i * (i - 1) / 2 { s += i } kembali s }",
    );
    terbukti(
        "untuk_inklusif",
        "fungsi f(n: bil) -> bil perlu n >= 0 dan n <= 1000 jamin hasil == n * (n + 1) / 2
{ ubah s = 0 untuk i dalam 1..=n invarian s == (i - 1) * i / 2 { s += i } kembali s }",
    );
    terbukti(
        "untuk_sampai_maks",
        "fungsi f() jamin 1 == 1
{ ubah s = 0 untuk i dalam 9223372036854775800..=9223372036854775807 invarian s >= 0 dan s <= 8 { s = 1 } }",
    );
    terbukti(
        "untuk_isi",
        "fungsi f(a: [bil; 100]) -> bil jamin hasil >= 0 dan hasil <= 1000
{ ubah s = 0 untuk x dalam a invarian s >= 0 dan s <= 1000 { jika x > 0 dan s < 1000 { s += 1 } } kembali s }",
    );
    for (i, (isi, memuat)) in [
        // Salah di akhir.
        (
            "ubah s = 0 untuk i dalam 0..n invarian s == i { s += 1 } kembali s",
            "jamin",
        ),
        ("ubah s = 0 untuk i dalam 0..n invarian s == i { s += 2 } kembali n + 1", "dipertahankan"),
        ("ubah s = 1 untuk i dalam 0..n invarian s == i { s += 1 } kembali n + 1", "saat masuk"),
        // Rentang kosong: sesudahnya `i` tetap di awal, bukan di akhir.
        (
            "ubah s = 0 untuk i dalam 200..n invarian s == i - 200 { s += 1 } kembali s + 201 + n - n",
            "jamin",
        ),
        ("ubah s = 0 untuk x dalam [1, 2] invarian s >= 0 { s = n } kembali s", "jamin"),
    ]
    .into_iter()
    .enumerate()
    {
        tak_terbukti(
            &format!("untuk_salah{i}"),
            &format!("fungsi f(n: bil) -> bil perlu n >= 0 dan n < 100 jamin hasil == n + 1 {{ {isi} }}"),
            "f",
            &["TAK TERBUKTI", memuat],
        );
    }
}

/// Pembuktian yang berputar atau tidak berdasar.
#[test]
fn yang_tidak_berdasar_ditolak() {
    if !ada_z3() {
        return;
    }
    let mengecil = "mengecil menurut";
    for (i, (isi, apa, memuat)) in [
        // Rekursi yang tidak mengecil.
        (
            "lemma l(n: bil) jamin n == n + 1 { l(n) }",
            "lemma l",
            mengecil,
        ),
        (
            "lemma l(n: bil) jamin n == n + 1 susut n { l(n - 1) }",
            "lemma l",
            mengecil,
        ),
        (
            "lemma a(n: bil) perlu n >= 0 jamin n == n + 1 susut n { b(n) }
lemma b(n: bil) perlu n >= 0 jamin n == n + 1 susut n { a(n) }",
            "lemma a",
            mengecil,
        ),
        (
            "fungsi f(n: bil) -> bil perlu n >= 0 jamin hasil == 1 susut n { kembali f(n + 1) }",
            "f",
            mengecil,
        ),
        (
            "fungsi f(n: bil) -> bil perlu n >= 0 susut n
{ ubah i = 0 selama i < 3 { i += 1 } jika n == 0 { kembali 0 } kembali f(n) }",
            "f",
            mengecil,
        ),
        // Langkah induksinya benar, tetapi tidak ada kasus dasarnya.
        (
            "lemma l(n: bil) perlu n <= 10 jamin n > 20 susut n { }",
            "lemma l",
            "jamin lemma",
        ),
        // `tegas` dijalankan, jadi rekursi di dalamnya juga harus mengecil.
        (
            "fungsi f(n: bil) -> bil perlu n >= 0 susut n { tegas f(n) == 1 kembali 1 }",
            "f",
            mengecil,
        ),
        (
            "fungsi putar(n: bil) -> bil jamin hasil == 7 dan hasil == 8 { kembali putar(n) }
fungsi h() -> bil jamin putar(1) == 0 dan hasil == 1 { kembali 3 }",
            "putar",
            "tulis `susut <ukuran>`",
        ),
        // Dua `perlu` yang saling menyangkal lewat fungsinya sendiri.
        (
            "fungsi f(n: bil) -> bil
    perlu (n == 0 dan f(0) < f(1)) atau (n == 1 dan f(0) >= f(1))
    susut 0
{ jika n == 0 { kembali f(1) + 1 } kembali f(0) + 1 }
lemma l() jamin 1 == 2 { tetap a = f(0) }",
            "lemma l",
            "bergantung pada fungsi itu sendiri",
        ),
        (
            "fungsi f(n: bil) -> bil perlu n >= 0 susut f(n)
{ jika n == 0 { kembali 0 } kembali f(n - 1) }",
            "f",
            mengecil,
        ),
        // Hipotesis dan definisi hanya berlaku di dalam `perlu`-nya.
        (
            "fungsi f(n: bil) -> bil perlu n > 0 { kembali 5 }
lemma l(n: bil) jamin f(n) == 5 { }",
            "lemma l",
            "jamin lemma",
        ),
        (
            "fungsi f(n: bil) -> bil perlu n >= 0 { jika n == 0 { kembali 1 } kembali f(n - 1) }
lemma l(n: bil) perlu n >= 0 jamin f(n) == 2 susut n { }",
            "lemma l",
            "jamin lemma",
        ),
        (
            "lemma l(n: bil, m: bil) perlu n >= 0 jamin n * m == m susut n { }",
            "lemma l",
            "jamin lemma",
        ),
        // Lemma dan fungsi yang saling memakai.
        (
            "fungsi f(n: bil) -> bil perlu n >= 0 dan n < 100 { l(n) kembali 1 }
lemma l(n: bil) perlu n >= 0 dan n < 100 jamin f(n) == 2 { tetap x = f(n) }",
            "lemma l",
            "jamin lemma",
        ),
        // Prasyarat lemma, dan lemma di cabang lain.
        (
            "lemma l(n: bil) perlu n > 0 jamin n >= 1 { }
fungsi f(x: bil) -> bil jamin hasil >= 1 { l(x) kembali x }",
            "f",
            "prasyarat `l` saat dipanggil",
        ),
        (
            "lemma l(n: bil) perlu n > 0 jamin n >= 1 { }
fungsi f(x: bil) -> bil jamin hasil >= 1 { jika x > 0 { l(x) } kembali x }",
            "f",
            "jamin",
        ),
        (
            "lemma l(n: bil) jamin n > 0 { jika n <= 0 { kembali } }",
            "lemma l",
            "jamin lemma",
        ),
        // Bilangan di kontrak tidak terbatas.
        (
            "lemma l(n: bil) jamin n * n <= 9223372036854775807 { }",
            "lemma l",
            "jamin lemma",
        ),
        (
            "lemma l(n: bil) jamin (n * n) sebagai bil <= 9223372036854775807 { }",
            "lemma l",
            "jamin lemma",
        ),
        (
            "lemma l(n: bil) jamin n * n <= 9223372036854775807 { tegas [n * n][0] == n * n }",
            "lemma l",
            "`tegas` harus selalu benar",
        ),
        (
            "lemma l(n: bil) jamin n <= n { }
lemma m(k: bil) jamin k <= k { l(k * 2) }",
            "lemma m",
            "argumen `n` muat di `bil`",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        tak_terbukti(&format!("palsu{i}"), isi, apa, &["TAK TERBUKTI", memuat]);
    }
}

/// Yang tidak diketahui tentang sebuah fungsi dikatakan, bukan diandaikan.
#[test]
fn fungsi_tanpa_definisi_di_kontrak() {
    if !ada_z3() {
        return;
    }
    for (i, (isi, apa, memuat)) in [
        (
            "fungsi f(n: bil) -> bil jamin hasil == 3
{ ubah i = n selama i > 0 { i -= 1 } kembali 3 }
lemma l(n: bil) jamin f(n) == 3 { }",
            "lemma l",
            "isi `f` tidak diketahui di dalam kontrak: badannya memakai loop",
        ),
        // `jamin` hanya berlaku bila fungsinya selesai.
        (
            "fungsi f(n: bil) -> bil jamin hasil > 0 { jika n < 0 { gagal(\"neg\") } kembali 1 }
lemma l(n: bil) jamin f(n) > 0 { }",
            "lemma l",
            "jamin lemma",
        ),
        (
            "fungsi f() -> bil { kembali panjang(baca_baris()) }
fungsi g() jamin f() == f() { }",
            "g",
            "isi `f` tidak diketahui di dalam kontrak: hasilnya tidak hanya bergantung",
        ),
        (
            "fungsi f() -> bil { kembali panjang(baca_baris()) }
fungsi h() -> bil { kembali f() }
fungsi g() jamin h() == h() { }",
            "g",
            "isi `h` tidak diketahui",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        tak_terbukti(&format!("buta{i}"), isi, apa, &["TAK TERBUKTI", memuat]);
    }
    // Yang pasti tetap dapat dipakai: argumen sama memberi hasil sama.
    terbukti(
        "buta_tetap",
        "fungsi f(n: bil) -> bil jamin hasil == 3 { ubah i = n selama i > 0 { i -= 1 } kembali 3 }
fungsi g(n: bil) -> bil jamin hasil == f(n) dan hasil == 3 { kembali f(n) }",
    );
}

/// Dulu `jamin` fungsi tanpa hasil diandaikan pemanggilnya tanpa diperiksa.
#[test]
fn jamin_tanpa_hasil_diperiksa() {
    if !ada_z3() {
        return;
    }
    let akhir = "di akhir fungsi";
    tak_terbukti(
        "kosong1",
        "fungsi f(x: bil) jamin x == 5 { }",
        "f",
        &[akhir],
    );
    let isi = "fungsi f(x: bil) jamin x == 5 { jika x != 5 { kembali } }";
    tak_terbukti("kosong2", isi, "f", &[akhir]);
    let isi = "fungsi f(x: bil) jamin x == 5 { jika x != 5 { gagal(\"x\") } }";
    terbukti("kosong3", isi);
}

#[test]
fn salah_tulis_ditolak_dengan_satu_galat() {
    let l = "lemma l(x: bil) jamin x == x { }\n";
    for (i, (isi, kode, memuat)) in [
        (
            "lemma l<T>(x: T) jamin 1 == 1 { }".into(),
            "E0129",
            "parameter tipe",
        ),
        (
            "lemma l(x: bil) -> bil jamin 1 == 1 { }".into(),
            "E0129",
            "tidak mengembalikan nilai",
        ),
        (
            "lemma l(x: bil) { }".into(),
            "E0129",
            "tidak menyatakan apa pun",
        ),
        (
            "fungsi f(x: bil) -> bil susut x > 0 { kembali 1 }".into(),
            "E0419",
            "bukan `log`",
        ),
        (
            format!("{l}fungsi utama() {{ tetap a = l(1) }}"),
            "E0417",
            "`l(…);`",
        ),
        (
            format!("{l}fungsi utama() {{ tetap a = l }}"),
            "E0417",
            "tidak punya nilai",
        ),
        (
            format!("{l}fungsi utama() {{ cetak(l(1)) }}"),
            "E0417",
            "tidak punya nilai",
        ),
        (
            format!("{l}fungsi utama() {{ l() }}"),
            "E0354",
            "memerlukan 1 argumen",
        ),
        (
            format!("{l}fungsi utama() {{ l(\"a\") }}"),
            "E0355",
            "diharapkan `bil`",
        ),
        (format!("{l}fungsi l(x: bil) {{ }}"), "E0208", "dua kali"),
        (
            "lemma l(x: bil) jamin x == x { ubah a = 1 }".into(),
            "E0418",
            "variabel `ubah`",
        ),
        (
            "lemma l(x: bil) jamin x == x { x = 2 }".into(),
            "E0418",
            "penugasan",
        ),
        (
            "lemma l(x: bil) jamin x == x { selama x > 0 { } }".into(),
            "E0418",
            "loop",
        ),
        (
            "lemma l(x: bil) jamin x == x { untuk i dalam 0..3 { } }".into(),
            "E0418",
            "loop",
        ),
        (
            "lemma l(x: bil) jamin x == x { cetak(x) }".into(),
            "E0418",
            "pernyataan ini",
        ),
        (
            "lemma l(x: bil) jamin x == x { takaman { } }".into(),
            "E0418",
            "`takaman`",
        ),
        (
            "lemma l(x: bil) jamin x == x { kembali 1 }".into(),
            "E0314",
            "lemma `l`",
        ),
        (
            "lemma l(x: bil) jamin x == x { gagal(\"a\") }".into(),
            "E0399",
            "dibuktikan",
        ),
        (
            "lemma l(x: bil) jamin x == x { tetap a = jika x > 0 { gagal(\"a\") } lain { 1 } }"
                .into(),
            "E0399",
            "dibuktikan",
        ),
        (
            "fungsi f(x: bil) perlu (jika x == 3 { gagal(\"a\") } lain { benar }) { }".into(),
            "E0399",
            "dibuktikan",
        ),
        (
            "fungsi utama() { untuk x dalam 0..3 invarian x { } }".into(),
            "E0309",
            "`log`",
        ),
        (
            "fungsi utama() { untuk x dalam [1, 2] invarian x > 0 { } }".into(),
            "E0323",
            "`x`",
        ),
        (
            "fungsi utama() { selama benar susut 3 { } }".into(),
            "E0101",
            "`susut`",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        ditolak(&format!("tolak{i}"), &isi, kode, memuat);
    }
}

/// Lemma tidak dijalankan: yang ini tidak pernah selesai, argumennya di luar
/// batas, dan biner programnya sama persis dengan yang tanpa lemma.
#[test]
fn lemma_tidak_berbiaya() {
    let program = |isi: &str, panggil: &str, klausa: &str| {
        format!(
            "fungsi jumlah(n: bil) -> bil perlu n >= 0 {klausa}
{{ jika n == 0 {{ kembali 0 }} {panggil} kembali n + jumlah(n - 1) }}
{isi}
fungsi utama() {{
    tetap a = [1, 2]
    ubah s = 0
    untuk i dalam 0..4 {{ {panggil} s += jumlah(i) }}
    cetak(s, a[1])
}}
"
        )
    };
    let penuh = program(
        "lemma putar(n: bil) jamin n == n susut n { tegas 1 / 0 == 1 putar(n) }",
        "putar([1, 2][7] / 0);",
        "susut n",
    );
    mesin::berjalan(KELOMPOK, "biaya", &penuh, b"", "102\n");
    let ir = |nama: &str, isi: &str| {
        let f = tulis(KELOMPOK, nama, isi);
        let o = nusa(&["ir", f.to_str().unwrap()]);
        assert!(o.status.success(), "{}", teks(&o.stderr));
        teks(&o.stdout)
    };
    let tanpa = program("", "", "");
    let buang = |s: String| -> Vec<String> {
        // Baris asal (nomor kolom) boleh berbeda karena teksnya bergeser.
        (s.lines())
            .filter(|l| !l.contains("biaya"))
            .map(str::to_string)
            .collect()
    };
    let (a, b) = (ir("biaya", &penuh), ir("biaya_tanpa", &tanpa));
    assert!(!a.contains("putar"), "{a}");
    assert_eq!(buang(a).len(), buang(b).len());
}

/// Di mana pun pernyataan boleh ditulis, juga sebagai baris terakhir closure
/// tanpa hasil, sampai ke dalam cabangnya.
#[test]
fn lemma_di_cabang_dan_closure() {
    let isi = r#"
lemma l(n: bil) jamin n == n { }
fungsi g(c: bil) -> bil { kembali jika c > 0 { l(c / 0); c } lain { l(c / 0); 0 } }
fungsi j(f: &fungsi(bil)) { f(1) }
fungsi utama() {
    ubah c = 3
    tetap x = jika c > 0 { l(c / 0); 1 } lain { l(1); 2 }
    c = cocok x { kasus 1 -> { l(c / 0); 5 } lainnya { l(c / 0); 6 } }
    cetak(x, c, g(4), 1 + jika c > 0 { l(c / 0); 1 } lain { 2 })
    selama c > 0 { l(c / 0); jika c == 2 { l(c / 0); henti } c -= 1 }
    untuk i dalam 0..2 { l(i / 0) }
    tetap k = |a: bil| { l(a / 0); a + 1 }
    cetak(k(c))
    j(|c| { l(c / 0) })
    j(|c| l(c / 0))
    j(|c| { cetak(c); l(c / 0) })
    j(|c| cocok c { kasus 1 -> l(c / 0) lainnya { l(c); } })
    j(|c| jika c > 5 { l(c / 0) } lain { cetak("lain") })
    tetap f: fungsi(bil) = |c| { l(c / 0) }
    f(2)
    cetak("selesai")
}
"#;
    mesin::berjalan(KELOMPOK, "closure", isi, b"", "1542\n3\n1\nlain\nselesai\n");
}

/// `lemma` dan `susut` hanya bermakna khusus di tempatnya, jadi tetap boleh
/// menjadi nama biasa.
#[test]
fn bukan_kata_kunci() {
    mesin::berjalan(
        KELOMPOK,
        "nama",
        "struk S { susut: bil }
fungsi lemma(x: bil) -> bil { kembali x + 1 }
fungsi susut(lemma: bil) -> bil susut lemma { kembali lemma * 2 }
fungsi utama() {
    ubah susut2 = 1
    tetap lemma2 = lemma(2)
    tetap s = S { susut: 5 }
    susut2 += susut(lemma2)
    cetak(susut2, s.susut)
}",
        b"",
        "75\n",
    );
}

#[test]
fn lemma_di_modul_lain() {
    tulis(
        KELOMPOK,
        "ilmu",
        "fungsi jumlah(n: bil) -> bil perlu n >= 0 dan n <= 1000 jamin hasil >= 0 dan hasil <= 1000 * n
{ jika n == 0 { kembali 0 } kembali n + jumlah(n - 1) }
lemma gauss(n: bil) perlu n >= 0 dan n <= 1000 jamin jumlah(n) == n * (n + 1) / 2 susut n { }",
    );
    for (nama, impor, awalan) in [
        ("pakai1", "impor \"ilmu\"", "ilmu::"),
        ("pakai2", "impor gauss, jumlah dari \"ilmu\"", ""),
    ] {
        let isi = format!(
            "{impor}
fungsi f(n: bil) -> bil perlu n >= 0 dan n <= 1000 jamin hasil == n * (n + 1) / 2
{{ {awalan}gauss(n) kembali {awalan}jumlah(n) }}
fungsi utama() {{ cetak(f(4)) }}"
        );
        mesin::berjalan(KELOMPOK, nama, &isi, b"", "10\n");
        if ada_z3() {
            terbukti(nama, &isi);
        }
    }
    let kasus = [
        ("gauss(1)", "E0219", "lemma `gauss` milik modul `ilmu`"),
        ("tetap x = i::gauss(1)", "E0417", "adalah lemma"),
    ];
    for (i, (isi, kode, memuat)) in kasus.into_iter().enumerate() {
        let isi = format!("impor \"ilmu\" sebagai i\nfungsi utama() {{ {isi} }}");
        ditolak(&format!("modul{i}"), &isi, kode, memuat);
    }
}

#[test]
fn lemma_di_repl() {
    let masukan = "\
lemma l(n: bil) jamin n == n susut n { l(n) }
l(3)
cetak(4)
ubah y = 1
y += 1; l(y)
y
tetap x = l(3)
tetap lemma = 3
lemma
";
    let o = jalankan(
        env!("CARGO_BIN_EXE_nusa").as_ref(),
        &["repl"],
        masukan.as_bytes(),
    );
    let k = teks(&o.stdout);
    let galat = teks(&o.stderr);
    assert!(k.contains("ok: lemma `l`"), "{k}\n{galat}");
    let k: Vec<&str> = k.lines().filter(|b| !b.starts_with("ok: ")).collect();
    assert_eq!(k, ["4", "2", "3"], "{galat}");
    assert_eq!(galat.matches("E0417").count(), 1, "{galat}");
}

/// `--bebas-jaga` hanya membuang penjaga bila lemmanya juga terbukti.
#[test]
fn bebas_jaga_menunggu_lemma() {
    if !ada_z3() {
        return;
    }
    let program = |lemma: &str| {
        format!(
            "fungsi f(n: bil) -> bil perlu n >= 0 dan n <= 9 jamin hasil == n * n
{{ jika n == 0 {{ kembali 0 }} kembali f(n - 1) + 2 * n - 1 }}
{lemma}
fungsi utama() {{ tetap a = [7; 82] cetak(a[f(9)]) }}"
        )
    };
    for (nama, lemma, sah) in [
        (
            "bebas1",
            "lemma l(n: bil) perlu n >= 1 jamin n * n >= n { }",
            true,
        ),
        ("bebas2", "lemma l(n: bil) jamin n > 3 { }", false),
    ] {
        let f = tulis(KELOMPOK, nama, &program(lemma));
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
        assert_eq!(teks(&jalankan(&b, &[], b"").stdout), "7\n");
    }
}
