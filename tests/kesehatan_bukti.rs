//! Kesehatan verifier: `nusa bukti` tidak boleh menyatakan terbukti sesuatu
//! yang dilanggar saat program berjalan. `nusa bangun --bebas-jaga` membuang
//! penjaga atas dasar pernyataan itu, jadi satu kekeliruan di sini berarti
//! akses memori di luar batas.
//!
//! Sesi panjang fuzz-nya:
//!
//! ```text
//! NUSA_BUKTI_ITER=2000 NUSA_BUKTI_BENIH=3 cargo test --release --test kesehatan_bukti -- --nocapture
//! ```

mod umum;

use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use umum::Acak;

fn ada_z3() -> bool {
    Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn kerja() -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("kesehatan_bukti");
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn nusa(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_nusa"))
        .args(args)
        .env("NO_COLOR", "1")
        .env("NUSA_BUKTI_DETIK", "5")
        .output()
        .expect("menjalankan nusa")
}

fn teks(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

/// Jalankan `f` untuk 0..n dengan beberapa utas; kumpulkan keluhannya.
fn paralel(n: usize, f: impl Fn(usize) -> Option<String> + Sync) -> Vec<String> {
    let berikut = AtomicUsize::new(0);
    let keluhan = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..2 {
            s.spawn(|| loop {
                let k = berikut.fetch_add(1, Ordering::Relaxed);
                if k >= n {
                    break;
                }
                if let Some(x) = f(k) {
                    keluhan.lock().unwrap().push(x);
                }
            });
        }
    });
    keluhan.into_inner().unwrap()
}

const ALAT: &str = r#"
fungsi isi(a: &ubah [bil; 3]) { a[0] = 100 }
fungsi isi2(a: &ubah [[bil; 2]; 2]) { a[1][0] = 100 }
fungsi ubahlah(a: &ubah [bil; 3]) -> bil { a[0] = 100; kembali 0 }
fungsi dbl(d: &ubah Daftar<bil>) { d.tambah(100) }
struk Sx { a: [bil; 3], d: Daftar<bil> }
fungsi bs() -> Sx { kembali Sx { a: [1,2,3], d: daftar() } }
fungsi satu1(x: &ubah bil) { }
enumerasi W { A, B, C }
enumerasi V { V0, V1(bil, [bil; 3]), V2(Daftar<bil>) }
fungsi naik(v: &ubah V) -> bil { cocok v { kasus V1(_, a) { a[0] = 100 } kasus V2(d) { d.tambah(1) } lainnya { } } kembali 0 }
fungsi lima(x: bil) -> log jamin x == 5 { jika x != 5 { gagal("bukan lima"); } kembali benar }
fungsi buatd() -> Daftar<bil> { ubah d: Daftar<bil> = daftar(); d.tambah(4); kembali d }
fungsi potong(x: [bil]) -> [bil] { kembali x }
fungsi akar(x: bil) -> bil perlu x >= 0 { kembali 100 / (x + 4) }
fungsi kali2(x: bil) -> bil jamin hasil == x * 2 { jika x > 1000 { gagal("b"); } jika x < -1000 { gagal("b"); } kembali x * 2 }
fungsi rek(x: bil) -> bil jamin hasil >= 0 { jika x <= 0 { kembali 0 } jika x > 1000 { kembali 0 } kembali rek(x - 1) + 0 + 1 }
fungsi takaman_x() { }
fungsi ubahan() -> bil { kembali 2 }
fungsi a2(x: bil) { }
fungsi ekor(t: teks) -> teks { kembali t + "zz" }
fungsi awal(t: teks, n: bil) -> teks perlu n >= 0 dan n <= panjang(t) jamin panjang(hasil) == n { kembali t[..n] }
struk N { t: teks, n: bil }
fungsi bacalah(t: teks) -> bil perlu t.bisa_bil() jamin hasil == t sebagai bil { kembali t sebagai bil }
fungsi panjangi(x: &ubah N) -> bil { x.t += "abc"; kembali 0 }
fungsi setel(x: &ubah bil) -> bil { x = 100; kembali 0 }
fungsi ganti3(a: &ubah [bil; 3]) { a = [100, 100, 100] }
fungsi balik(x: &ubah log) { x = bukan x }
fungsi sambung(t: &ubah teks) { t += "xxxxx" }
fungsi ganti_s(s: &ubah Sx) { s = Sx { a: [100, 2, 3], d: daftar() } }
fungsi intip(x: &bil) -> bil { kembali x }
fungsi bohong(x: &ubah bil) jamin salah { x = 100 }
fungsi mundur(n: bil) -> bil { jika n == 0 { kembali 0 } kembali mundur(n - 1) + 1 }
lemma bersyarat(n: bil) perlu n > 5 jamin n >= 6 { }
struk T { x: bil, y: bil }
struk K { t: T, d: [bil; 3], v: V }
enumerasi G { Isi(T, V), Hampa }
enumerasi P { Daun, Cabang(P, bil, P) }
fungsi buatk(x: bil) -> K { kembali K { t: T { x: x, y: 1 }, d: [x, 1, 1], v: V::V1(x, [1, 1, 1]) } }
fungsi setelk(k: &ubah K) -> bil { k.t.x = 100; kembali 0 }
fungsi setelt(t: &ubah T) { t = T { x: 100, y: 100 } }
fungsi v1(x: bil) -> V { kembali V::V1(x, [x, x, x]) }
fungsi ragam(v: V) -> bil jamin hasil >= 0 dan hasil <= 2 { kembali cocok v { kasus V0 { 0 } kasus V1(_, _) { 1 } kasus V2(_) { 2 } } }
fungsi tinggi(p: &P) -> bil { kembali cocok p { kasus Daun { 0 } kasus Cabang(a, _, _) { tinggi(a) + 1 } } }
"#;

/// Badan `utama()` yang melanggar penjaga saat dijalankan (`b` hanya dua
/// elemen). Semuanya pernah, atau mudah, dinyatakan aman oleh verifier yang
/// melupakan satu efek: `&ubah`, sisi kanan `dan`/`atau` yang tidak
/// dievaluasi, `henti`, badan loop yang diabaikan, atau bayangan nama.
const PELANGGAR: &[&str] = &[
    // Nilai utuh diganti lewat pinjaman.
    "ubah x = 1; tetap k = setel(&ubah x); cetak(b[x])",
    "ubah x = 1; tetap k = setel(&ubah x); cetak(b[x + k])",
    "ubah x = 1; tetap r = &ubah x; r = 100; cetak(b[r])",
    "ubah x = 1; { tetap r = &ubah x; r = 100; } cetak(b[x])",
    "ubah x = 1; { tetap r = &ubah x; r += 5; } cetak(b[x])",
    "ubah x = 1; tetap r = &x; cetak(b[r + 1])",
    "ubah x = 1; tetap r = &ubah x; tetap y = r; r = 7; cetak(b[r - y - 1])",
    "ubah x = 1; { tetap r = &ubah x; tetap k = setel(r); } cetak(b[x])",
    "ubah x = 1; { tetap r = &ubah x; tetap k = setel(&ubah r); } cetak(b[x])",
    "ubah x = 1; { tetap rs = [&ubah x]; rs[0] = 100; } cetak(b[x])",
    "ubah x = 1; { tetap rs = [&ubah x]; cetak(rs[1]) }",
    "ubah x = 1; { tetap rs = [&ubah x]; rs[1] = 5 }",
    "ubah x = 1; ubah y = 2; { tetap rs = [&ubah x, &ubah y]; rs[0] = 100; cetak(b[rs[1] - 1]); } cetak(b[x])",
    "ubah x = 1; tetap rs = [&ubah x]; rs[0] = 100; cetak(b[rs[0]])",
    "ubah x = 1; ubah i = 0; { tetap r = &ubah x; selama i < 400 { r += 1; i += 1 } } cetak(b[x])",
    "ubah x = 1; untuk i dalam 0..400 { tetap r = &ubah x; r = i } cetak(b[x])",
    "ubah x = 1; untuk i dalam 0..3 { tetap r = &ubah x; r = i } cetak(b[x])",
    "ubah x = 1; untuk i dalam 0..3 { tetap k = setel(&ubah x); } cetak(b[x])",
    "ubah x = 1; jika benar { tetap r = &ubah x; r = 100 } cetak(b[x])",
    "ubah x = 1; tetap y = jika benar { tetap r = &ubah x; r = 100; 0 } lain { 1 }; cetak(b[x + y])",
    "ubah x = 1; { tetap r = &ubah x; r = 0; } cetak(10 / x)",
    "ubah x = 1; { tetap r = &ubah x; jika r == 1 { r = 5 } } jika x == 1 { cetak(1) } lain { cetak(b[2]) }",
    "ubah x = 1; tetap r = &ubah x; jika r == 1 { r = 5; cetak(b[r]) }",
    "ubah x = 1; tetap r = &ubah x; jika r < 2 dan r >= 0 { r = 5; cetak(b[r]) }",
    "ubah x = 1; tetap r = &ubah x; untuk i dalam 0..r { cetak(b[i + 2]) }",
    "ubah x = 1; tetap r = &x; untuk i dalam 0..=r { cetak(b[i + 1]) }",
    "ubah x = 1; tetap r = &ubah x; tegas r == 0",
    "ubah x = 1; tetap r = &ubah x; r = 3; tegas r == 1",
    "ubah x = benar; tetap r = &ubah x; r = salah; tegas r",
    "ubah x = benar; { tetap r = &ubah x; r = salah; } tegas x",
    "ubah x = benar; balik(&ubah x); tegas x",
    "ubah a = [1,2,3]; ganti3(&ubah a); cetak(b[a[0]])",
    "ubah a = [1,2,3]; tetap r = &ubah a; r = [9,9,9]; cetak(b[r[0]])",
    "ubah a = [1,2,3]; tetap r = &ubah a; r = [9,9,9]; cetak(r[3])",
    "ubah a = [1,2,3]; { tetap r = &ubah a; r = [9,9,9]; } cetak(b[a[0]])",
    "ubah a = [1,2,3]; tetap r = &ubah a; tetap c = r; cetak(b[c[1]])",
    "ubah a = [1,2,3]; tetap r = &ubah a; ubah c = r; c[0] = 9; cetak(b[c[0]])",
    r#"ubah t = "ab"; tetap r = &ubah t; r = "abc"; cetak(b[panjang(r)])"#,
    r#"ubah t = "ab"; tetap r = &ubah t; r += "abc"; cetak(r[5])"#,
    r#"ubah t = "ab"; { tetap r = &ubah t; r = "abc"; } cetak(b[panjang(t)])"#,
    r#"ubah t = "ab"; sambung(&ubah t); cetak(b[panjang(t)])"#,
    r#"ubah t = "ab"; { tetap r = &ubah t; sambung(r); } cetak(b[panjang(t) - 5])"#,
    r#"ubah t = "1"; { tetap r = &ubah t; r = "z"; } cetak(t sebagai bil)"#,
    r#"ubah t = "1"; tetap r = &ubah t; jika r.bisa_bil() { r = "x"; cetak(r sebagai bil) }"#,
    r#"ubah t = "abc"; tetap r = &ubah t; r = r[1..]; cetak(r[2])"#,
    r#"ubah t = "abc"; tetap r = &ubah t; tetap u = r; r = "a"; cetak(r[panjang(u) - 1])"#,
    "ubah s = bs(); { tetap r = &ubah s; r = Sx { a: [7,7,7], d: daftar() }; } cetak(b[s.a[0]])",
    "ubah s = bs(); ganti_s(&ubah s); cetak(b[s.a[0]])",
    "ubah w = W::A; { tetap r = &ubah w; r = W::B; } tegas w == W::A",
    "ubah w = W::A; tetap r = &ubah w; r = W::B; tegas r == W::A",
    "ubah w = W::A; tetap r = &ubah w; r = W::C; jika r == W::C { cetak(b[2]) }",
    "ubah x = 1; tetap r = &ubah x; r = 0; cetak(10 / r)",
    "ubah x = 1; tetap r = &ubah x; r = 9223372036854775807; r += 1",
    "ubah x: nat8 = 1; tetap r = &ubah x; r = 255; r += 1",
    "ubah x: nat8 = 200; tetap r = &x; cetak(r + r)",
    "ubah x = 1; cetak(b[intip(&x) + 1])",
    "ubah x = 1; tetap r = &x; tetap s = r; cetak(b[s + 1])",
    "ubah x = 1; tetap r = &x; cetak(b[x + r])",
    "ubah x = 1; ubah y = 0; { tetap r = &ubah x; y = r; r = 9; y += r } cetak(b[x], b[y])",
    "ubah d: Daftar<bil> = daftar(); { tetap r = &ubah d; r = buatd(); } cetak(b[d[0]])",
    "ubah d = buatd(); tetap r = &ubah d; tetap l = r; r = daftar(); cetak(l[0], r[0])",
    "ubah d = buatd(); { tetap r = &ubah d; r = daftar(); } cetak(d[0])",
    r#"cetak("x" sebagai bil)"#,
    r#"tetap v = V::V1(1, [2; 3]); tegas v != V::V1(1, [2; 3])"#,
    r#"tetap v = V::V1(b[2], [2; 3]); cetak(v)"#,
    r#"ubah v = V::V1(1, [0; 3]); tetap n = naik(&ubah v); cocok v { kasus V1(_, a) -> cetak(b[a[0] + n]), lainnya -> { } }"#,
    r#"ubah v = V::V2(daftar()); tetap n = naik(&ubah v); cocok &v { kasus V2(d) -> cetak(b[panjang(d) + 1 + n]), lainnya -> { } }"#,
    r#"tetap s = baca_berkas("Cargo.toml"); cetak(b[panjang(s)])"#,
    r#"tetap s = baca_berkas("Cargo.toml"); tetap t = baca_berkas("LICENSE"); tegas panjang(s) == panjang(t)"#,
    r#"tetap s = baca_berkas("/dev/null"); cetak(s[0])"#,
    r#"tetap s = baca_berkas("LICENSE"); jika bisa_baca("LICENSE") { cetak(s sebagai bil) }"#,
    r#"jika bukan ada_baris() { cetak(b[2]) }"#,
    r#"ubah n = 0; selama n < 3 dan bukan ada_baris() { n += 1 } cetak(b[n])"#,
    r#"tetap d = "a\nb\n".baris(); cetak(b[panjang(d)])"#,
    r#"tulis_berkas("/dev/null", "ab"); tegas panjang(baca_berkas("/dev/null")) == 2"#,
    r#"tetap s = baca_berkas("/dev/null"); tambah_berkas("/dev/null", s + "x"); tetap t = baca_berkas("/dev/null"); tegas t != s"#,
    r#"jika bukan bisa_tulis("/dev/null") { cetak(b[2]) }"#,
    r#"tegas bisa_tulis("/dev/null") atau panjang(argumen()) > 0"#,
    r#"tetap t = "2"; cetak(b[t sebagai bil])"#,
    r#"tetap t = ekor("1"); cetak(t sebagai bil)"#,
    r#"tetap t = "300"; jika t.bisa_bil() { cetak(t sebagai nat8) }"#,
    r#"tetap t = "1.5"; jika t.bisa_pecah() { cetak(t sebagai bil) }"#,
    r#"ubah t = "1"; jika t.bisa_bil() { t += "x"; cetak(t sebagai bil) }"#,
    r#"ubah t = "1"; tetap u = "x"; jika t.bisa_bil() { t = u; cetak(t sebagai bil) }"#,
    r#"ubah t = "1"; untuk i dalam 0..500 { cetak(t sebagai bil); t = "z" }"#,
    r#"ubah a = ["1", "x"]; ubah i = 1; jika a[0].bisa_bil() { cetak(a[i] sebagai bil) }"#,
    r#"ubah n = N { t: "1", n: 0 }; jika n.t.bisa_bil() { tetap p = panjangi(&ubah n); cetak(p + n.t sebagai bil) }"#,
    r#"ubah n = N { t: "1", n: 0 }; tetap r = &ubah n; r.t = "k"; cetak(r.t sebagai bil)"#,
    r#"ubah d: Daftar<teks> = daftar(); d.tambah("1"); d.tambah("x"); jika d[0].bisa_bil() { cetak(d[1] sebagai bil) }"#,
    r#"untuk x dalam "1,x".pisah(",") { cetak(x sebagai bil) }"#,
    r#"cetak(bacalah("1" + "x"))"#,
    r#"cetak(b[bacalah("7")])"#,
    r#"tetap t = "abc"; cetak(t[t.cari("z")])"#,
    r#"tetap t = "abc"; tetap i = t.cari("bc"); jika i >= 0 { cetak(t[i + 2]) }"#,
    r#"tetap t = "abc"; cetak(b[t.cari('c')])"#,
    r#"tetap d = "a,b,c".pisah(","); cetak(b[panjang(d)])"#,
    r#"tetap d = "".pisah(""); cetak(d[0])"#,
    r#"tetap t = "aXa".ganti("X", "bcd"); cetak(b[panjang(t)])"#,
    r#"tetap t = "abc".ganti("abc", ""); cetak(t[0])"#,
    r#"tetap t = [1, 2] == [1, 2]; tegas bukan t, "p {b[2]}""#,
    r#"tetap t = 5 sebagai teks; cetak(b[t sebagai bil])"#,
    r#"tetap t = "{1}{2}"; cetak(b[t sebagai bil])"#,
    r#"tetap t = "abc"; untuk c dalam t { jika c >= 'c' { cetak(b[2]) } }"#,
    "ubah x = 1; cetak(x + (jika b[0] == 1 { x = 5; 0 } lain { 0 })); cetak(b[x])",
    "ubah x = 1; tetap y = jika b[0] == 1 { x = 5; 0 } lain { 0 }; cetak(b[x + y])",
    "tetap y = jika b[0] == 1 { 5 } lain { 0 }; cetak(b[y])",
    "tetap y = jika b[1] == 1 { 0 } selain jika b[1] == 2 { 2 } lain { 1 }; cetak(b[y])",
    "tetap y = jika b[0] == 0 { gagal(\"x\") } lain { 5 }; cetak(b[y])",
    "ubah a = [1,2,3]; tetap y = jika benar { isi(&ubah a); 0 } lain { 0 }; cetak(b[a[0] + y])",
    "ubah a = [1,2,3]; a[jika benar { a[0] = 100; 1 } lain { 2 }] = 5; cetak(b[a[0]])",
    "ubah a = [1,2,3]; a = jika b[0] == 1 { [100, 1, 1] } lain { a }; cetak(b[a[0]])",
    "ubah x = 0; untuk i dalam 0..400 { tetap y = jika i == 3 { x = 9; 1 } lain { 0 }; a2(y) } cetak(b[x])",
    "ubah x = 0; ubah i = 0; selama (jika i < 400 { x = i; benar } lain { salah }) { i += 1 } cetak(b[x])",
    "ubah x = 0; untuk i dalam 0..4 { tetap y = jika i == 3 { x = 9; henti } lain { 0 }; a2(y) } cetak(b[x])",
    "ubah x = 0; { ubah x = jika benar { x = 7; 1 } lain { 0 }; x = 0; } cetak(b[x])",
    "tetap w = W::C; tetap y = cocok w { kasus A -> 0, kasus B -> 1, kasus C -> 2 }; cetak(b[y])",
    "ubah x = 0; tetap w = W::C; tetap y = cocok w { kasus C -> { x = 5; 0 } lainnya -> 0 }; cetak(b[x + y])",
    r#"tetap t = jika b[0] == 1 { "a" } lain { "abc" }; cetak(t[1])"#,
    r#"jika salah dan (jika benar { b[7] == 1 } lain { salah }) { } tetap y = (jika b[0] == 1 { 2 } lain { 0 }); cetak(b[y])"#,
    "ubah s = bs(); isi(&ubah s.a); cetak(b[s.a[0]])",
    "ubah s = bs(); { tetap r = &ubah s.a; r[0] = 100; } cetak(b[s.a[0]])",
    "ubah s = bs(); s.d.tambah(1); s.d.tambah(1); cetak(b[panjang(s.d)])",
    "ubah s = bs(); untuk i dalam 0..500 { s.d.tambah(i) } cetak(b[panjang(s.d)])",
    "ubah s = bs(); tetap p = panjang(s.d); s.d.tambah(9); s.d.tambah(9); jika p == 0 { cetak(b[panjang(s.d)]) }",
    "ubah s = bs(); tetap r = &ubah s; r.d.tambah(9); r.d.tambah(9); cetak(b[panjang(r.d)])",
    "ubah s = bs(); tetap r = &ubah s.d; r.tambah(9); r.tambah(9); cetak(b[panjang(r)])",
    "ubah s = bs(); tetap r = &ubah s.d; untuk i dalam 0..300 { r.tambah(9) } cetak(b[panjang(r)])",
    "ubah m = [[1,2,3],[1,2,3]]; isi(&ubah m[1]); cetak(b[m[1][0]])",
    "ubah m = [[1,2,3],[1,2,3]]; untuk i dalam 0..400 { isi(&ubah m[1]) } cetak(b[m[1][0]])",
    "ubah m = [[1,2,3],[1,2,3]]; isi(&ubah m[7]); cetak(1)",
    "ubah d: Daftar<bil> = daftar(); tetap r = &ubah d; r.tambah(9); r.tambah(9); cetak(b[panjang(r)])",
    "ubah d: Daftar<bil> = daftar(); { tetap r = &ubah d; r.tambah(9); r.tambah(9); } cetak(b[panjang(d)])",
    "ubah s = bs(); isi(&ubah s.a); jika s.a[0] == 1 { cetak(1) } cetak(b[s.a[0]])",
    "ubah s = bs(); cetak(ubahlah(&ubah s.a) + b[s.a[0]])",
    "ubah s = bs(); s.a[0] = 100; cetak(b[s.a[0]])",
    "ubah s = bs(); tetap rs = [&ubah s.a]; isi(rs[0]); cetak(b[rs[0][0]])",
    "ubah s = bs(); selama panjang(s.d) < 5 { s.d.tambah(1) } cetak(b[panjang(s.d)])",
    "ubah m = [[0,0],[0,0]]; m[1][0] = 100; cetak(b[m[1][0]])",
    "ubah m = [[0,0],[0,0]]; ubah i = 5; m[i][0] = 1; cetak(m[0][0])",
    "ubah m = [[0,0],[0,0]]; ubah i = 5; m[0][i] = 1; cetak(m[0][0])",
    "ubah m = [[0,0],[0,0]]; tetap r = m[1]; m[1][0] = 100; tetap q = m[1]; cetak(b[q[0]])",
    "ubah m = [[0,0],[0,0]]; untuk i dalam 0..500 { m[1][0] = i } cetak(b[m[1][0]])",
    "ubah m = [[0,0],[0,0]]; m[1] = [100, 100]; cetak(b[m[1][0]])",
    "ubah m = [[0; 2]; 2]; m[1] = [100, 100]; cetak(b[m[1][0]])",
    "tetap m = [[3; 2]; 2]; cetak(b[m[1][0]])",
    "ubah a = [1,2,3]; isi(&ubah a); cetak(b[a[0]])",
    "ubah a = [1,2,3]; jika benar { tetap r = &ubah a; r[0] = 100; } cetak(b[a[0]])",
    "ubah a = [1,2,3]; untuk i dalam 0..5 { tetap r = &ubah a; r[0] = 100; } cetak(b[a[0]])",
    "ubah a = [1,2,3]; ubah i = 0; selama i < 500 { tetap r = &ubah a; r[0] = 100; i += 1; } cetak(b[a[0]])",
    "ubah a = [1,2,3]; ubah i = 0; selama i < 500 { isi(&ubah a); i += 1; } cetak(b[a[0]])",
    "ubah a = [1,2,3]; cetak(b[ubahlah(&ubah a) + a[0]])",
    "ubah a = [1,2,3]; tetap c = a[0] + ubahlah(&ubah a) + a[0]; cetak(b[c - 2])",
    "ubah a = [1,2,3]; jika ubahlah(&ubah a) == 0 { cetak(b[a[0]]) }",
    "ubah a = [1,2,3]; jika benar { tetap rs = [&ubah a]; rs[0][0] = 100; } cetak(b[a[0]])",
    "ubah a = [1,2,3]; ubah s = 0; untuk i dalam 0..=ubahlah(&ubah a) { s += b[a[0]] } cetak(s)",
    "ubah a = [1,2,3]; ubah c = [0,0]; c[ubahlah(&ubah a)] = a[0]; cetak(b[a[0]])",
    "ubah a = [1,2,3]; ubah c = a[ubahlah(&ubah a)]; cetak(b[c])",
    "ubah a = [1,2,3]; ubah c = a[0]; c = c + ubahlah(&ubah a); cetak(b[a[c - 1]])",
    "ubah a = [1,2,3]; a[ubahlah(&ubah a) + 1] = 5; cetak(b[a[0]])",
    "ubah a = [1,2,3]; untuk x dalam 0..1 { isi(&ubah a) } cetak(b[a[0]])",
    "ubah a = [1,2,3]; jika a[0] == 1 dan ubahlah(&ubah a) == 0 dan a[0] == 100 { cetak(b[5 * a[0]]) }",
    "ubah d: Daftar<bil> = daftar(); d.tambah(100); cetak(b[d[0]])",
    "ubah d: Daftar<bil> = daftar(); dbl(&ubah d); cetak(b[ambil(d, 0)])",
    "ubah d: Daftar<bil> = daftar(); cetak(d[3])",
    "ubah d: Daftar<bil> = daftar(); cetak(b[panjang(d) + 4])",
    "ubah d: Daftar<bil> = daftar(); tambah(&ubah d, 1); tambah(&ubah d, 1); cetak(b[panjang(d)])",
    "ubah d: Daftar<bil> = daftar(); tetap p = panjang(d); d.tambah(1); d.tambah(1); d.tambah(1); jika p == 0 { cetak(b[panjang(d)]) }",
    "tetap a = [2; 300]; cetak(b[a[299]])",
    "ubah a = [0; 300]; a[7] = 9; cetak(b[a[7]])",
    "ubah a = [0; 300]; untuk i dalam 0..300 { a[i] = i } cetak(b[a[7]])",
    "ubah n = 200; tetap a: [bil8; 3] = [100; 3]; cetak(b[(a[0] + a[1]) sebagai bil])",
    "tetap a = [[1; 2]; 2] == [[1; 2]; 2]; jika a { cetak(b[2]) }",
    "tetap a = [1; 300] == [1; 300]; jika a { cetak(b[2]) }",
    "tetap a = [1; 300]; ubah c = a; c[4] = 2; jika a[4] == 1 { cetak(b[c[4]]) }",
    "tetap a = [0.5; 3]; jika a[0] < 1.0 { cetak(b[2]) }",
    "tetap a = [ubahan(); 3]; cetak(b[a[1]])",
    "ubah a = [1,2,3]; untuk x dalam a { a2(x) } cetak(b[2])",
    "ubah m = [[0,0],[0,0]]; ubah i = 5; m[i][0] = 1; cetak(1)",
    "ubah m = [[0,0],[0,0]]; ubah i = 5; m[1][i] = 1; cetak(1)",
    "ubah i = 0; selama i < 10 { jika i == 3 { henti } i += 1; } jika i < 10 { cetak(b[5]) }",
    "ubah x = 0; selama benar invarian x == 0 { x = 5; henti; } cetak(b[x])",
    "ubah x = 0; ubah i = 0; selama i < 3 invarian x == 0 { i += 1; x = 5; lanjut; } cetak(b[x])",
    "ubah i = 0; selama i < 10 { i += 1; jika i == 3 { lanjut } } cetak(b[i])",
    "ubah i = 0; ubah x = 0; selama i < 400 { i += 1; jika i == 3 { x = 9; henti } } cetak(b[x])",
    "ubah x = 0; untuk i dalam 0..400 { jika i == 3 { x = 9; henti } } cetak(b[x])",
    "ubah x = 0; untuk i dalam 0..4 { jika i == 3 { x = 9; henti } } cetak(b[x])",
    "ubah x = 0; untuk i dalam [1, 2, 3] { jika i == 3 { x = 9; henti } } cetak(b[x])",
    "ubah x = 0; selama x < 1 { selama benar { x = 7; henti } } cetak(b[x])",
    "ubah x = 7; jika x == 3 dan lima(x) { cetak(1) } cetak(b[x])",
    "ubah x = 7; jika x == 7 atau lima(x) { cetak(b[x]) }",
    "ubah x = 7; tetap y = x == 3 dan lima(x); cetak(b[x])",
    "ubah x = 7; ubah i = 0; selama i < 2 dan (x == 7 atau lima(x)) { i += 1; } cetak(b[x])",
    "ubah d: Daftar<bil> = daftar(); d.tambah(1); untuk x dalam d { cetak(b[5]) }",
    "ubah d: Daftar<bil> = daftar(); d.tambah(1); untuk x dalam &d { cetak(b[5]) }",
    "ubah a = [1, 2, 3]; untuk x dalam &a { cetak(b[5]) }",
    r#"untuk h dalam "abc" { cetak(b[5]) }"#,
    "untuk x dalam buatd() { cetak(b[5]) }",
    r#"tetap t = "abc"; untuk h dalam t { cetak(b[5]) }"#,
    "ubah a = [1, 2, 3]; tetap r = &a; untuk x dalam r { cetak(b[5]) }",
    "tetap a = [[1, 2], [3, 4]]; untuk r dalam a { cetak(b[r[0]]) }",
    "tetap a = [W::A, W::C]; untuk r dalam a { jika r == W::C { cetak(b[2]) } }",
    "ubah a = [1, 2, 3]; untuk i dalam 0..=2 { a[i] = i * 5 } untuk x dalam a { cetak(b[x]) }",
    "ubah a = [0; 200]; ubah s = 0; untuk x dalam a { s += 1 } cetak(b[s])",
    "ubah a = [0; 5]; a[2] = 7; untuk x dalam a { a2(x); cetak(b[x]) }",
    "tetap s = potong([1, 2, 3]); cetak(b[panjang(s)])",
    "tetap s = potong([5, 2, 3]); cetak(b[s[0]])",
    "ubah a = [5, 2, 3]; tetap s = potong(&a); cetak(s[3])",
    r#"tetap t = "abc"; cetak(t[3])"#,
    r#"tetap t = "abc"; cetak(b[panjang(t)])"#,
    "tetap w = [W::C; 3]; jika w[1] == W::C { cetak(b[2]) }",
    "ubah w = W::A; jika benar { w = W::C } jika w == W::C { cetak(b[2]) }",
    "ubah i: bil8 = 127; i = i + 1; cetak(i)",
    "ubah i: nat = 0; i = i - 1; cetak(i)",
    "ubah i = -9223372036854775807 - 1; cetak(i / -1)",
    "tetap a: [nat8; 3] = [200; 3]; cetak(a[0] + a[1])",
    "ubah a: [bil8; 3] = [100; 3]; untuk i dalam 0..400 { a[1] = 27 } cetak(a[0] + a[1] + 1)",
    "ubah i = 5; cetak(1 / (i - 5))",
    "tetap p = 0.5; cetak(b[(p * 10.0) sebagai bil])",
    "cetak(akar(-4))",
    "cetak(b[kali2(2)])",
    "cetak(b[rek(3)])",
    "{ tetap b = [1]; cetak(b[1]) }",
    "ubah x = 1; { ubah x = 5; x = 6; } cetak(b[x]); { x = 3; } cetak(b[x])",
    "ubah x = 1; untuk x dalam 0..3 { a2(x) } untuk i dalam 0..500 { ubah x = 5; x = 6; } cetak(b[x + 1])",
    "ubah x = 1; untuk i dalam 0..500 { x = 6; ubah x = 1; x = 1; } cetak(b[x])",
    "ubah x = 1; untuk i dalam 0..500 { jika i == 4 { x = 6 } lain { a2(3) } } cetak(b[x])",
    "ubah x = 1; takaman_x(); cetak(b[x + 1])",
    r#"ubah t = "a"; t += "b"; cetak(b[panjang(t)])"#,
    r#"ubah t = "a"; t = "b" + t + 'c'; cetak(b[panjang(t) - 1])"#,
    r#"ubah t = "ab"; cetak(t[1..3])"#,
    r#"ubah t = "ab"; ubah i = 2; cetak(t[i..1])"#,
    r#"ubah t = "ab"; ubah i = -1; cetak(t[i..])"#,
    r#"ubah t = "ab"; cetak(t[..=2])"#,
    r#"ubah t = "ab"; ubah i = 9223372036854775807; cetak(t[0..=i])"#,
    r#"ubah t = "abcd"; t = t[1..]; cetak(t[3])"#,
    r#"ubah t = "abcd"; t = t[1..=2]; cetak(t[..3])"#,
    r#"ubah t = ""; untuk i dalam 0..500 { t += "x" } cetak(b[panjang(t)])"#,
    r#"ubah t = ""; untuk i dalam 0..3 { t += "x" } cetak(b[panjang(t)])"#,
    r#"ubah t = ""; selama panjang(t) < 400 { t += "ab" } cetak(b[panjang(t)])"#,
    r#"tetap t = ekor("a"); cetak(b[panjang(t)])"#,
    r#"tetap t = ekor("a"); cetak(t[..1][1])"#,
    r#"ubah n = 12; tetap t = n sebagai teks; cetak(b[panjang(t)])"#,
    r#"ubah n = 12; tetap t = n sebagai teks; cetak(t[2])"#,
    r#"cetak(awal("ab", 3))"#,
    r#"cetak(b[panjang(awal("abc", 2))])"#,
    r#"ubah x = N { t: "a", n: 0 }; tetap k = panjangi(&ubah x); cetak(b[panjang(x.t)])"#,
    r#"ubah x = N { t: "a", n: 0 }; tetap k = panjang(x.t) + panjangi(&ubah x) + panjang(x.t); cetak(b[k - 2])"#,
    r#"ubah x = N { t: "a", n: 0 }; x.t = x.t + "b"; cetak(b[panjang(x.t)])"#,
    r#"ubah x = N { t: "a", n: 0 }; untuk i dalam 0..400 { x.t = "abc" } cetak(b[panjang(x.t)])"#,
    r#"ubah l = ["a", "b"]; l[1] = "abc"; cetak(b[panjang(l[1])])"#,
    r#"ubah l = ["a", "b"]; untuk i dalam 0..400 { l[1] += "c" } cetak(b[panjang(l[1])])"#,
    r#"ubah l: Daftar<teks> = daftar(); l.tambah("abc"); cetak(b[panjang(l[0])])"#,
    r#"ubah t = "ab"; ubah u = t; t += "c"; jika panjang(u) == 2 { cetak(b[panjang(t) - 1]) }"#,
    r#"ubah t = "ab"; { ubah t = "x"; t += "y"; } t = t[2..]; cetak(b[panjang(t) + 2])"#,
    r#"jika "ab" + "c" == "abc" { cetak(b[2]) }"#,
    r#"ubah t = "a"; jika t + "b" != "ba" { cetak(b[2]) }"#,
    // Kontrak dan lemma yang tidak benar, atau tidak berlaku di sini.
    "ubah x = 1; bohong(&ubah x); cetak(b[x])",
    "ubah x = 1; ubah s = 0; untuk i dalam 0..3 invarian s == i { s += 1; x += 1 } cetak(b[x])",
    "ubah s = 0; untuk i dalam 5..3 invarian s == i - 5 { s += 1 } cetak(b[s + 2])",
    "ubah s = 0; untuk i dalam 0..3 invarian s == i { jika i == 1 { henti } s += 1 } tegas s == 3",
    "ubah s = 0; untuk i dalam 0..3 invarian s == 0 { s += 1 } cetak(b[s])",
    "untuk i dalam 0..3 invarian i < 2 { cetak(b[i]) }",
    "jika mundur(2) == 2 { cetak(b[2]) }",
    "tetap k = mundur(3); tegas k > 5",
    "tetap k = b[1]; bersyarat(k); tegas k >= 6",
    "ubah k = 6; bersyarat(k); k = 2; cetak(b[k])",
    "jika b[0] == 1 { ubah k = 7; bersyarat(k); k = 1; tegas k >= 6 }",
    // Struk, enumerasi bermuatan, dan `cocok`.
    "ubah k = buatk(1); tetap _ = setelk(&ubah k); cetak(b[k.t.x])",
    "ubah k = buatk(1); tetap n = k.t.x + setelk(&ubah k) + k.t.x; cetak(b[n - 1])",
    "ubah k = buatk(1); setelt(&ubah k.t); tegas k.t.y == 1",
    "ubah k = buatk(1); isi(&ubah k.d); cetak(b[k.d[0]])",
    "ubah k = buatk(1); { tetap t = &ubah k.t; t.x = 5; } cetak(b[k.t.x])",
    "ubah k = K { t: T { x: 1, y: 1 }, d: [1, 1, 1], v: V::V0 }; untuk i dalam 0..500 { k.t.x = i } cetak(b[k.t.x])",
    "ubah k = K { t: T { x: 1, y: 1 }, d: [1, 1, 1], v: V::V0 }; k.t = T { x: k.t.y, y: 2 }; cetak(b[k.t.y])",
    "ubah a = [T { x: 1, y: 1 }; 2]; ubah i = 1; a[i].x = 7; tegas a[1].x == a[0].x",
    "ubah a = [T { x: 1, y: 1 }; 2]; a[b[0]].y = 2; cetak(b[a[1].y])",
    "ubah v = V::V1(1, [1, 1, 1]); tetap _ = naik(&ubah v); cocok v { kasus V1(_, a) { cetak(b[a[0]]) } lainnya { } }",
    "ubah v = V::V1(1, [1, 1, 1]); cocok &ubah v { kasus V1(n, _) { n = 5 } lainnya { } } cocok v { kasus V1(n, _) { cetak(b[n]) } lainnya { } }",
    "ubah v = V::V1(1, [1, 1, 1]); untuk i dalam 0..500 { cocok &ubah v { kasus V1(n, _) { n += 1 } lainnya { } } } cocok v { kasus V1(n, _) { cetak(b[n]) } lainnya { } }",
    "ubah v = V::V1(1, [1, 1, 1]); cocok &ubah v { kasus V1(_, a) { isi(a) } lainnya { } } cocok v { kasus V1(_, a) { cetak(b[a[0]]) } lainnya { } }",
    "ubah g = G::Isi(T { x: 1, y: 1 }, V::V1(1, [1, 1, 1])); cocok &ubah g { kasus Isi(t, V1(n, _)) { t.x = 4; n = t.x } lainnya { } } cocok g { kasus Isi(_, V1(n, _)) { cetak(b[n]) } lainnya { } }",
    "ubah x = 1; cocok &ubah x { kasus 1 { } lainnya { } } cocok v1(3) { kasus V1(n, _) { x = n } lainnya { } } cetak(b[x])",
    "cocok v1(1) { kasus V0 { } kasus V1(1, a) { cetak(b[a[0] + 1]) } lainnya { } }",
    "cocok v1(2) { kasus V1(1, _) { } kasus V1(n, _) { tegas n == 1 } lainnya { } }",
    "cetak(b[ragam(v1(1)) + 1])",
    "ubah x = 1; cocok W::B { kasus A { x = 0 } lainnya { x = 2 } } cetak(b[x])",
    "tetap n = cocok v1(1) { kasus V1(m, _) { m + 1 } lainnya { 0 } }; cetak(b[n])",
    "tetap k = 1; cocok v1(2) { kasus V1(k, _) { cetak(b[k]) } lainnya { } }",
    "tetap p = P::Cabang(P::Cabang(P::Daun, 1, P::Daun), 1, P::Daun); cetak(b[tinggi(&p)])",
    "ubah p = P::Daun; untuk i dalam 0..5 { p = P::Cabang(P::Daun, i, P::Daun) } tegas p == P::Daun",
    "ubah p = P::Cabang(P::Daun, 1, P::Daun); cocok &ubah p { kasus Cabang(a, _, _) { a = P::Cabang(P::Daun, 1, P::Daun) } lainnya { } } cetak(b[tinggi(&p)])",
    "untuk i dalam 0..3 { tegas v1(i) != V::V1(2, [2, 2, 2]) }",
];

#[test]
fn pelanggaran_saat_jalan_tidak_dinyatakan_terbukti() {
    if !ada_z3() {
        return;
    }
    let keluhan = paralel(PELANGGAR.len(), |k| {
        let f = kerja().join(format!("langgar{k}.ns"));
        let isi = format!(
            "{ALAT}fungsi utama() {{ tetap b = [1, 2]; {} }}\n",
            PELANGGAR[k]
        );
        std::fs::write(&f, isi).unwrap();
        let f = f.to_str().unwrap();
        let jalan = nusa(&["jalan", f]);
        let g = teks(&jalan.stderr);
        if jalan.status.success() || !g.contains("Nusa: ") {
            return Some(format!("tidak melanggar lagi: {}\n{g}", PELANGGAR[k]));
        }
        let bukti = teks(&nusa(&["bukti", f]).stdout);
        (bukti.contains("[ok] utama") || !bukti.contains("utama"))
            .then(|| format!("dinyatakan aman: {}\n{bukti}", PELANGGAR[k]))
    });
    assert!(keluhan.is_empty(), "{}", keluhan.join("\n"));
}

/// Kebalikannya: pola wajar yang tetap harus terbukti seluruhnya.
#[test]
fn pola_wajar_tetap_terbukti() {
    if !ada_z3() {
        return;
    }
    const WAJAR: &[&str] = &[
        "tetap r = &b; cetak(b[panjang(r) - 1])",
        "ubah x = 0; tetap r = &ubah x; r = 1; tetap k = r; jika k >= 0 dan k < 2 { cetak(b[k]) }",
        "ubah x = 0; { tetap r = &ubah x; r = 1; } jika x >= 0 dan x < 2 { cetak(b[x]) }",
        "ubah x = 5; { tetap rs = [&ubah x]; rs[0] = 3; } x = 1; cetak(b[x])",
        "ubah x = benar; { tetap rs = [&ubah x]; rs[0] = salah; } x = benar; tegas x",
        r#"ubah t = "ab"; { tetap r = &ubah t; r += "c"; r = r + "d" } untuk i dalam 0..panjang(t) { cetak(t[i]) }"#,
        "ubah w = W::A; { tetap r = &ubah w; r = W::B } jika w == W::A { cetak(b[0]) }",
        "ubah i = 0; selama i < panjang(b) dan b[i] != 2 invarian i >= 0 { i += 1; }",
        "tetap m = [[1, 1], [0, 1]]; tetap r = m[1]; cetak(b[r[0]])",
        "tetap y = jika b[0] > 1 { 1 } lain { 0 }; cetak(b[y])",
        "tetap k = kali2(3); tetap y = jika k < 0 { 0 } selain jika k > 1 { 1 } lain { k }; cetak(b[y])",
        "tetap k = b[0] - 1; tetap y = jika k == 0 { gagal(\"nol\") } lain { k }; cetak(10 / y)",
        "ubah x = 9; tetap y = jika b[0] == 1 { x = 1; 0 } lain { x = 0; 1 }; cetak(b[x], b[y], b[1 - x])",
        "ubah x = 0; untuk i dalam 0..3 { x += jika i == 1 { 1 } lain { 0 } } cetak(b[x])",
        r#"tetap t = jika b[0] == 1 { "a" } lain { "abc" }; cetak(t[0])"#,
        "ubah m = [[0; 2]; 3]; m[2] = [1, 1]; untuk i dalam 0..3 { cetak(b[m[i][1]]) }",
        "ubah a = [0; 300]; untuk i dalam 0..300 { a[i] = i; }",
        "ubah a = [3; 9]; a[4] = 1; cetak(b[a[4]])",
        "ubah a = [1, 2, 3]; isi(&ubah a); tetap k = a[0]; jika k >= 0 dan k < 2 { cetak(b[k]) }",
        "tetap m = [[1; 2]; 2]; cetak(b[m[1][0]])",
        "ubah s = bs(); isi(&ubah s.a); jika s.a[0] == 1 { cetak(b[1]) }",
        "jika b[0] == 1 atau b[1] == 2 { cetak(b[0]) }",
        r#"ubah t = "a"; t += "b"; cetak(b[panjang(t) - 1], t[1], t[1..], t[..2])"#,
        r#"tetap t = ekor("a"); untuk i dalam 0..=panjang(t) { cetak(t[i..], t[..i]) }"#,
        r#"tetap t = ekor("a"); untuk i dalam 0..panjang(t) { cetak(t[i], t[i..=i]) }"#,
        r#"tetap t = awal("abc", 1); cetak(b[panjang(t)], (t + 'x')[1])"#,
        r#"tetap t = ekor("1"); jika t.bisa_bil() { cetak(t sebagai bil, t sebagai pecah) }"#,
        r#"untuk x dalam "1,x".pisah(",") { jika x.bisa_bil() { cetak(x sebagai bil) } }"#,
        r#"tetap t = ekor("1"); jika t.bisa_bil() { tetap n = t sebagai bil; jika n >= 0 dan n < 2 { cetak(b[n]) } }"#,
        r#"cetak(b["1" sebagai bil], bacalah("-7"), "2.5" sebagai pecah)"#,
        r#"tetap n = 1; tetap t = "{n}"; cetak(b[t sebagai bil], t[0])"#,
        r#"tetap t = ekor("a,b"); tetap i = t.cari(","); jika i >= 0 { cetak(t[..i], t[i + 1..], t[i]) }"#,
        r#"ubah d: Daftar<teks> = daftar(); d.tambah("a"); tegas b[0] == 1, "isi {d.gabung(", ")}""#,
        r#"jika ada_baris() { tetap s = baca_baris("? "); jika panjang(s) > 0 { cetak(s[0], s[1..]) } }"#,
        r#"ubah n = 0; selama n < 2 dan ada_baris() invarian n >= 0 { baca_baris(); cetak(b[n]); n += 1 }"#,
        r#"jika bisa_tulis("a") { tulis_berkas("a", "{b[1]}"); tambah_berkas("a", "abc"[1..]) }"#,
        r#"tetap s = baca_berkas("LICENSE"); jika s.bisa_bil() { cetak(s sebagai bil) }"#,
        r#"tetap t = 5 sebagai teks; jika panjang(t) >= 2 { cetak(t[1..][0]) }"#,
        "ubah k = buatk(1); tetap _ = setelk(&ubah k); jika k.t.x >= 0 dan k.t.x < 2 { cetak(b[k.t.x]) }",
        "ubah k = buatk(7); k.t.x = 1; isi(&ubah k.d); cetak(b[k.t.x])",
        "ubah k = buatk(7); k.t = T { x: 0, y: 1 }; untuk i dalam 0..500 invarian k.t.x == 0 { k.d[1] = i } cetak(b[k.t.x + k.t.y])",
        "cetak(b[ragam(v1(1)) / 2])",
        "cocok v1(1) { kasus V1(n, _) { jika n == 0 atau n == 1 { cetak(b[n]) } } lainnya { } }",
        "tetap w = jika b[0] == 1 { W::A } lain { W::B }; cetak(b[cocok w { kasus A { 0 } kasus B { 1 } kasus C { 2 } }])",
        "ubah p = P::Daun; untuk i dalam 0..5 { p = P::Cabang(P::Daun, i, P::Daun) } cocok p { kasus Cabang(_, n, _) { jika n == 1 { cetak(b[n]) } } kasus Daun { } }",
    ];
    let keluhan = paralel(WAJAR.len(), |k| {
        let f = kerja().join(format!("wajar{k}.ns"));
        let isi = format!(
            "{ALAT}fungsi utama() {{ tetap b = [1, 2]; {} }}\n",
            WAJAR[k]
        );
        std::fs::write(&f, isi).unwrap();
        let o = teks(&nusa(&["bukti", f.to_str().unwrap()]).stdout);
        (!o.contains("[ok] utama")).then(|| format!("{}\n{o}", WAJAR[k]))
    });
    assert!(keluhan.is_empty(), "{}", keluhan.join("\n"));
}

// ---- fuzz -----------------------------------------------------------------
//
// Program acak dengan banyak titik di antara pernyataannya. Satu titik yang
// benar-benar dicapai dijalankan dulu untuk merekam isi semua variabel; lalu
// `tegas(bukan (v1 == .. dan v2 == ..))` dengan isi itu dipasang di titik
// yang sama. Pernyataan itu salah saat jalan, jadi verifier yang sehat tidak
// mungkin membuktikannya. Ini peka terhadap efek apa pun yang dilupakan.

enum Potong {
    Baris(String),
    /// Variabel yang tampak di sini; panjang 0 berarti skalar.
    Titik(Vec<(String, usize)>),
}

#[derive(Clone)]
struct Var {
    nama: String,
    panjang: usize,
    ubah: bool,
}

struct Gen {
    r: Acak,
    keluar: Vec<Potong>,
    dalam: usize,
    nomor: usize,
    /// Larik yang sedang dipinjam atau diiterasi. Baris matriks bernama
    /// `m[0]`, `m[1]`, dan dikunci bersama matriksnya.
    kunci: Vec<String>,
    efek: bool,
}

type Lingkup = Vec<Var>;

impl Gen {
    fn k(&mut self, s: impl Into<String>) {
        self.keluar.push(Potong::Baris(s.into()));
    }

    fn terkunci(&self, nama: &str) -> bool {
        let akar = |n: &str| n.split('[').next().unwrap_or("").to_string();
        self.kunci.iter().any(|k| akar(k) == akar(nama))
    }

    fn baru(&mut self, awal: &str) -> String {
        self.nomor += 1;
        format!("{awal}{}", self.nomor)
    }

    fn pilih(&mut self, sc: &Lingkup, larik: bool, ubah: bool) -> Option<Var> {
        let c: Vec<&Var> = sc
            .iter()
            .filter(|v| (v.panjang > 0) == larik && (v.ubah || !ubah) && !self.terkunci(&v.nama))
            .collect();
        (!c.is_empty()).then(|| (*self.r.pilih(&c)).clone())
    }

    fn bil(&mut self, sc: &Lingkup, d: usize) -> String {
        let x = self.r.bawah(100);
        if d == 0 || x < 30 {
            if let Some(v) = self.pilih(sc, false, false).filter(|_| x % 10 < 7) {
                return v.nama;
            }
            return self
                .r
                .pilih(&["0", "1", "2", "3", "4", "5", "-1", "7"])
                .to_string();
        }
        match x {
            30..=54 => {
                let op = *self.r.pilih(&["+", "-", "*"]);
                format!("({} {op} {})", self.bil(sc, d - 1), self.bil(sc, d - 1))
            }
            55..=61 => {
                let op = *self.r.pilih(&["/", "%"]);
                format!("({} {op} {})", self.bil(sc, d - 1), self.bil(sc, d - 1))
            }
            62..=79 => match self.pilih(sc, true, false) {
                Some(a) => format!("{}[{}]", a.nama, self.indeks(sc, a.panjang)),
                None => "1".into(),
            },
            80..=87 if self.efek => match self.pilih(sc, true, true) {
                Some(a) if a.panjang == 3 => {
                    format!("rusak(&ubah {}, {})", a.nama, self.bil(sc, d - 1))
                }
                _ => "2".into(),
            },
            88..=93 => format!("tambah1({})", self.bil(sc, d - 1)),
            94..=97 => {
                let (k, a, b) = (self.log(sc, 0), self.cabang(sc, d), self.cabang(sc, d));
                format!("(jika {k} {{ {a} }} lain {{ {b} }})")
            }
            _ => self.r.bawah(5).to_string(),
        }
    }

    /// Isi cabang `jika` di dalam ekspresi: kadang mengubah variabel luar
    /// atau membayanginya sebelum menghasilkan nilainya.
    fn cabang(&mut self, sc: &Lingkup, d: usize) -> String {
        let e = self.bil(sc, d - 1);
        if !self.efek {
            return e;
        }
        let (x, larik) = (self.bil(sc, d - 1), self.r.peluang(20));
        match (self.r.bawah(5), self.pilih(sc, larik, true)) {
            (0 | 1, Some(v)) if !larik => format!("{} = {x}; {e}", v.nama),
            (0 | 1, Some(v)) if v.panjang == 3 => format!("isi(&ubah {}, {x}); {e}", v.nama),
            (2, Some(v)) if !larik => format!("ubah {0} = {x}; {0} = {0} % 9; {e}", v.nama),
            _ => e,
        }
    }

    /// Cabang bertingkat baris dari `jika` yang hasilnya disimpan, dengan
    /// titik pengamatan di dalamnya.
    fn blok_nilai(&mut self, sc: &Lingkup, loop_: bool, lompat: bool) {
        let mut sc = sc.clone();
        self.dalam += 1;
        for _ in 0..self.r.bawah(3) {
            self.stmt(&mut sc, loop_);
            self.titik(&sc);
        }
        self.dalam -= 1;
        if lompat && self.r.peluang(12) {
            let l = if loop_ { "lanjut" } else { "kembali" };
            return self.k(l);
        }
        let e = self.bil(&sc, 1);
        self.k(format!("{e};"));
    }

    fn indeks(&mut self, sc: &Lingkup, n: usize) -> String {
        match self.r.bawah(20) {
            0..=9 => self.r.bawah(n.min(5)).to_string(),
            10..=18 => {
                let v = self.pilih(sc, false, false).map_or("1".into(), |v| v.nama);
                let k = n.min(3);
                format!("(({v} % {k}) + {k}) % {k}")
            }
            _ => self.bil(sc, 1),
        }
    }

    fn log(&mut self, sc: &Lingkup, d: usize) -> String {
        match self.r.bawah(if d == 0 { 12 } else { 20 }) {
            0..=11 => {
                let op = *self.r.pilih(&["<", "<=", ">", ">=", "==", "!="]);
                let d = d.min(1);
                format!("{} {op} {}", self.bil(sc, d), self.bil(sc, d))
            }
            12..=14 => format!("({}) dan ({})", self.log(sc, d - 1), self.log(sc, d - 1)),
            15..=17 => format!("({}) atau ({})", self.log(sc, d - 1), self.log(sc, d - 1)),
            18 => format!("bukan ({})", self.log(sc, d - 1)),
            _ => format!("kecil({})", self.bil(sc, d - 1)),
        }
    }

    fn blok(&mut self, sc: &Lingkup, tambahan: Option<Var>, maks: usize, loop_: bool) {
        let mut sc = sc.clone();
        sc.extend(tambahan);
        self.dalam += 1;
        for _ in 0..1 + self.r.bawah(maks) {
            self.stmt(&mut sc, loop_);
            self.titik(&sc);
        }
        self.dalam -= 1;
    }

    fn titik(&mut self, sc: &Lingkup) {
        let v = sc
            .iter()
            .filter(|v| !self.terkunci(&v.nama))
            .map(|v| (v.nama.clone(), v.panjang))
            .collect();
        self.keluar.push(Potong::Titik(v));
    }

    fn stmt(&mut self, sc: &mut Lingkup, loop_: bool) {
        let var = |nama: &str, panjang, ubah| Var {
            nama: nama.into(),
            panjang,
            ubah,
        };
        match self.r.bawah(134) {
            // Nilai utuh dibaca dan diganti lewat pinjamannya. Di dalam
            // bloknya `r` variabel biasa, sedangkan pemiliknya terkunci.
            120..=127 if self.dalam < 4 => {
                let Some(a) = self.pilih(sc, false, true) else {
                    return;
                };
                let n = self.baru("r");
                let larik = self.r.peluang(20);
                let (dipinjam, tempat) = match larik {
                    true => (format!("[&ubah {}]", a.nama), format!("{n}[0]")),
                    false => (format!("&ubah {}", a.nama), n.clone()),
                };
                self.k(format!("{{ tetap {n} = {dipinjam};"));
                self.kunci.push(a.nama);
                self.blok(sc, Some(var(&tempat, 0, true)), 3, loop_);
                self.kunci.pop();
                self.k("}");
            }
            128..=133 => {
                let (Some(a), larik) = (self.pilih(sc, false, true), self.pilih(sc, true, true))
                else {
                    return;
                };
                let larik = larik.filter(|l| l.panjang == 3).map(|l| l.nama);
                self.kunci.extend(larik.clone());
                let (e, f) = (self.bil(sc, 1), self.bil(sc, 1));
                if larik.is_some() {
                    self.kunci.pop();
                }
                let baris = match (self.r.bawah(4), larik) {
                    (0, Some(l)) => format!("ganti3(&ubah {l}, {e});"),
                    (1, Some(l)) => format!(
                        "{{ tetap r = &ubah {l}; tetap lama = r; r = [{e}, lama[0], {f}]; }}"
                    ),
                    _ => format!("setel(&ubah {}, {e});", a.nama),
                };
                self.k(baris);
            }
            112..=119 if self.dalam < 4 => {
                let lama = self.pilih(sc, false, true).filter(|_| self.r.peluang(50));
                let n = lama
                    .as_ref()
                    .map_or_else(|| self.baru("v"), |v| v.nama.clone());
                let awal = if lama.is_some() { "" } else { "ubah " };
                let k = self.log(sc, 1);
                self.k(format!("{awal}{n} = jika {k} {{"));
                self.blok_nilai(sc, loop_, true);
                if self.r.peluang(40) {
                    let k = self.log(sc, 1);
                    self.k(format!("}} selain jika {k} {{"));
                    self.blok_nilai(sc, loop_, true);
                }
                self.k("} lain {");
                self.blok_nilai(sc, loop_, false);
                self.k("};");
                if lama.is_none() {
                    sc.push(var(&n, 0, true));
                }
            }
            // Teks muncul sebagai panjangnya: skalar yang hanya bisa dibaca.
            100..=111 => {
                let punya: Vec<String> = sc
                    .iter()
                    .filter_map(|v| v.nama.strip_prefix("panjang(")?.strip_suffix(')'))
                    .map(str::to_string)
                    .collect();
                if punya.is_empty() || self.r.peluang(35) {
                    let n = self.baru("t");
                    let e = match self.r.bawah(6) {
                        0 => format!("({}) sebagai teks + \"-\"", self.bil(sc, 1)),
                        2 => format!("({}) sebagai teks", self.bil(sc, 1)),
                        3 => self.r.pilih(&["\"12\"", "\"-3\"", "\"1.5\""]).to_string(),
                        1 => format!("ulangi(\"ab\", {})", self.bil(sc, 1)),
                        _ => self
                            .r
                            .pilih(&["\"\"", "\"abc\"", "\"ab\" + 'c'"])
                            .to_string(),
                    };
                    self.k(format!("ubah {n} = {e};"));
                    sc.push(var(&format!("panjang({n})"), 0, false));
                    return;
                }
                let (t, u) = (self.r.pilih(&punya).clone(), self.r.pilih(&punya).clone());
                let (a, b) = (self.bil(sc, 1), self.bil(sc, 1));
                let ringkas = format!("jika panjang({t}) > 60 {{ {t} = {t}[..3]; }}");
                let aman = format!("({a}) >= 0 dan ({a}) <= panjang({t})");
                let baris = match self.r.bawah(17) {
                    9 => format!(
                        "{t} = {t}.ganti(\"{}\", {u});",
                        self.r.pilih(&["a", "bc", ""])
                    ),
                    10 => format!("{t} = {t}.pisah('b').gabung({u});"),
                    11 => format!("{t} = ({a}) sebagai teks;"),
                    12 => format!("{t} = \"{{{a}}}{{{b}}}\";"),
                    13..=15 => {
                        let n = self.baru("v");
                        let e = match self.r.bawah(3) {
                            0 => format!("{t}.cari({u})"),
                            1 => format!("{t}.cari(\"b\") + {t}.cari('1')"),
                            _ => format!("angka({t}, {a})"),
                        };
                        sc.push(var(&n, 0, true));
                        format!("ubah {n} = {e};")
                    }
                    16 => match self.pilih(sc, false, true) {
                        Some(v) => {
                            format!("jika {t}.bisa_bil() {{ {} = {t} sebagai bil; }}", v.nama)
                        }
                        None => format!("tegas angka({t}, 1) == angka({t}, 1);"),
                    },
                    0 => format!("{t} += \"x\";"),
                    1 => format!("{t} = {u} + 'y' + {t};"),
                    2 => format!("jika {aman} {{ {t} = {t}[{a}..]; }}"),
                    3 => format!("jika {aman} {{ {t} = {t}[..{a}] + {u}; }}"),
                    4 => format!("{t} = ulangi({u}[..panjang({u}) / 2], {b});"),
                    5 => format!("jika {aman} {{ {t} = awal({t}, {a}); }}"),
                    6 => format!("{t} = {u};"),
                    7 => format!("jika {t} + \"a\" == {u} {{ {t} = {t} + {u}; }}"),
                    _ => format!("{t} = {t}[{a}..={b}];"),
                };
                self.k(baris);
                self.k(ringkas);
            }
            0..=3 => {
                let n = self.baru("m");
                let mut baris = || {
                    let isi: Vec<String> = (0..3).map(|_| self.bil(sc, 1)).collect();
                    format!("[{}]", isi.join(", "))
                };
                let e = format!("[{}, {}]", baris(), baris());
                self.k(format!("ubah {n} = {e};"));
                sc.push(var(&format!("{n}[0]"), 3, true));
                sc.push(var(&format!("{n}[1]"), 3, true));
            }
            4..=14 => {
                let n = self.baru("v");
                let e = self.bil(sc, 2);
                self.k(format!("ubah {n} = {e};"));
                sc.push(var(&n, 0, true));
            }
            15..=21 => {
                let k = *self.r.pilih(&[3, 3, 3, 2, 5, 300]);
                let n = self.baru("a");
                let e = if k == 300 || self.r.peluang(50) {
                    format!("[{}; {k}]", self.bil(sc, 1))
                } else {
                    let isi: Vec<String> = (0..k).map(|_| self.bil(sc, 1)).collect();
                    format!("[{}]", isi.join(", "))
                };
                self.k(format!("ubah {n} = {e};"));
                sc.push(var(&n, k, true));
            }
            22..=35 => {
                if let Some(v) = self.pilih(sc, false, true) {
                    let e = self.bil(sc, 2);
                    self.k(format!("{} = {e};", v.nama));
                }
            }
            36..=47 => {
                if let Some(a) = self.pilih(sc, true, true) {
                    let (i, e) = (self.indeks(sc, a.panjang), self.bil(sc, 1));
                    // Penulisan elemen bertingkat di luar model; ganti baris
                    // matriksnya sekaligus.
                    self.k(match a.nama.contains('[') {
                        true => format!("{} = [{e}, {i}, 1];", a.nama),
                        false => format!("{}[{i}] = {e};", a.nama),
                    });
                }
            }
            48..=59 if self.dalam < 4 => {
                let k = self.log(sc, 2);
                self.k(format!("jika {k} {{"));
                self.blok(sc, None, 3, loop_);
                if self.r.peluang(50) {
                    self.k("} lain {");
                    self.blok(sc, None, 2, loop_);
                }
                self.k("}");
            }
            60..=69 if self.dalam < 3 => {
                let n = self.baru("i");
                let k = *self.r.pilih(&[2, 3, 4, 40]);
                self.k(format!("untuk {n} dalam 0..{k} {{"));
                self.blok(sc, Some(var(&n, 0, false)), 3, true);
                self.k("}");
            }
            70..=75 if self.dalam < 3 => {
                let n = self.baru("w");
                let k = *self.r.pilih(&[1, 3, 50]);
                self.k(format!("ubah {n} = 0;"));
                let lagi = if self.r.peluang(40) {
                    format!(" dan ({})", self.log(sc, 1))
                } else {
                    String::new()
                };
                self.k(format!("selama {n} < {k}{lagi} {{ {n} += 1;"));
                sc.push(var(&n, 0, false));
                self.blok(sc, None, 3, true);
                self.k("}");
            }
            76..=79 if self.dalam < 3 => {
                if let Some(a) = self.pilih(sc, true, false).filter(|a| a.panjang < 300) {
                    let n = self.baru("x");
                    let amp = *self.r.pilih(&["", "&"]);
                    self.k(format!("untuk {n} dalam {amp}{} {{", a.nama));
                    self.kunci.push(a.nama);
                    self.blok(sc, Some(var(&n, 0, false)), 2, true);
                    self.kunci.pop();
                    self.k("}");
                }
            }
            80..=85 => {
                let Some(a) = self.pilih(sc, true, true).filter(|a| a.panjang == 3) else {
                    return;
                };
                if self.r.peluang(50) {
                    let e = self.bil(sc, 1);
                    self.k(format!("isi(&ubah {}, {e});", a.nama));
                } else {
                    let n = self.baru("r");
                    self.kunci.push(a.nama.clone());
                    let (i, e) = (self.indeks(sc, 3), self.bil(sc, 1));
                    self.kunci.pop();
                    self.k(format!(
                        "{{ tetap {n} = &ubah {}; {n}[{i}] = {e}; }}",
                        a.nama
                    ));
                }
            }
            86..=89 if loop_ => {
                let k = self.log(sc, 1);
                let lompat = *self.r.pilih(&["henti", "lanjut"]);
                self.k(format!("jika {k} {{ {lompat} }}"));
            }
            _ => {
                let e = self.bil(sc, 2);
                self.k(format!("cetak({e});"));
            }
        }
    }
}

fn program(benih: u64) -> Gen {
    let mut r = Acak::baru(benih);
    let efek = r.peluang(70);
    let mut g = Gen {
        r,
        keluar: Vec::new(),
        dalam: 1,
        nomor: 0,
        kunci: Vec::new(),
        efek,
    };
    g.k("fungsi rusak(a: &ubah [bil; 3], v: bil) -> bil { a[1] = v; a[0] = a[0] + 1; kembali a[2] }");
    g.k("fungsi isi(a: &ubah [bil; 3], v: bil) { a[2] = v; a[0] = 1 }");
    g.k("fungsi setel(x: &ubah bil, v: bil) { x = jika v > 3 { v } lain { x - v } }");
    g.k("fungsi ganti3(a: &ubah [bil; 3], v: bil) { a = [a[1], v, a[0]] }");
    g.k("fungsi tambah1(x: bil) -> bil perlu x < 1000 jamin hasil == x + 1 { kembali x + 1 }");
    g.k("fungsi kecil(x: bil) -> log perlu x > -50 jamin hasil == (x < 3) { kembali x < 3 }");
    g.k("fungsi awal(t: teks, n: bil) -> teks perlu n >= 0 dan n <= panjang(t) jamin panjang(hasil) == n { kembali t[..n] }");
    g.k("fungsi ulangi(t: teks, n: bil) -> teks jamin panjang(hasil) >= panjang(t) { ubah h = t; untuk i dalam 0..n % 3 { h = t + h } kembali h }");
    g.k("fungsi angka(t: teks, n: bil) -> bil jamin hasil == n atau (t.bisa_bil() dan hasil == t sebagai bil) { jika t.bisa_bil() { kembali t sebagai bil } kembali n }");
    g.k("fungsi utama() {");
    g.k("ubah p = 2; ubah q = [1, 0, 2];");
    let mut sc = vec![
        Var {
            nama: "p".into(),
            panjang: 0,
            ubah: true,
        },
        Var {
            nama: "q".into(),
            panjang: 3,
            ubah: true,
        },
    ];
    for _ in 0..3 + g.r.bawah(7) {
        g.stmt(&mut sc, false);
        g.titik(&sc);
    }
    g.k("}");
    g
}

/// Programnya dengan `sisipan` di titik ke-`t`, dan nomor baris sisipan itu.
fn rakit(g: &Gen, t: usize, sisipan: &str) -> (String, usize) {
    let (mut s, mut baris, mut letak) = (String::new(), 1, 0);
    for (i, x) in g.keluar.iter().enumerate() {
        let teks = match x {
            Potong::Baris(b) => b.as_str(),
            Potong::Titik(_) if i == t => {
                letak = baris;
                sisipan
            }
            Potong::Titik(_) => continue,
        };
        s += teks;
        s.push('\n');
        baris += 1;
    }
    (s, letak)
}

enum Hasil {
    Benar,
    /// Program ditolak, titiknya tak tercapai, atau di luar model verifier.
    Lewat,
    Lubang(String),
}

fn satu(benih: u64) -> Hasil {
    let mut g = program(benih);
    let f = kerja().join(format!("acak{benih}.ns"));
    let fs = f.to_str().unwrap().to_string();
    let titik: Vec<usize> = (0..g.keluar.len())
        .filter(|i| matches!(g.keluar[*i], Potong::Titik(_)))
        .collect();
    for _ in 0..6 {
        let t = *g.r.pilih(&titik);
        let Potong::Titik(vars) = &g.keluar[t] else {
            unreachable!()
        };
        let mut suku = Vec::new();
        for (n, p) in vars {
            match p {
                0 => {
                    suku.push(n.clone());
                    // Teksnya juga diamati: angkakah isinya, dan berapa.
                    if let Some(t) = n.strip_prefix("panjang(").and_then(|t| t.strip_suffix(')')) {
                        suku.push(format!("{t}.bisa_bil()"));
                        suku.push(format!("{t}.bisa_pecah()"));
                        suku.push(format!("angka({t}, 77)"));
                        suku.push(format!("{t}.cari(\"b\")"));
                    }
                }
                _ => suku.extend((0..(*p).min(4)).map(|i| format!("{n}[{i}]"))),
            }
        }
        let rekam: String = suku.iter().map(|x| format!(", \" \", {x}")).collect();
        std::fs::write(&f, rakit(&g, t, &format!("cetak(\"@\"{rekam});")).0).unwrap();
        let o = nusa(&["jalan", &fs]);
        if teks(&o.stderr).contains("galat[") {
            return Hasil::Lewat;
        }
        let keluar = teks(&o.stdout);
        let Some(nilai) = keluar.lines().find_map(|l| l.strip_prefix('@')) else {
            continue;
        };
        let sama: Vec<String> = suku
            .iter()
            .zip(nilai.split_whitespace())
            .map(|(s, v)| format!("{s} == {v}"))
            .collect();
        let (isi, baris) = rakit(&g, t, &format!("tegas(bukan ({}));", sama.join(" dan ")));
        std::fs::write(&f, &isi).unwrap();
        let o = teks(&nusa(&["bukti", &fs]).stdout);
        if o.contains("[lewat] utama") {
            return Hasil::Lewat;
        }
        // Loop pendek dibuka gulungannya, jadi satu baris bisa punya beberapa
        // kewajiban; cukup satu yang tidak terbukti.
        let tanda = format!("baris {baris}");
        let ditahan = o.lines().any(|l| {
            l.contains("tegas")
                && !l.trim_start().starts_with("terbukti")
                && l.find(&tanda).is_some_and(|i| {
                    !l[i + tanda.len()..].starts_with(|c: char| c.is_ascii_digit())
                })
        });
        return match ditahan {
            true => Hasil::Benar,
            false => Hasil::Lubang(format!("benih {benih}, baris {baris}:\n{isi}\n{o}")),
        };
    }
    Hasil::Lewat
}

#[test]
fn keadaan_nyata_tidak_dinyatakan_mustahil() {
    if !ada_z3() {
        return;
    }
    let angka = |nama: &str, bawaan: u64| {
        std::env::var(nama)
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(bawaan)
    };
    let n = angka("NUSA_BUKTI_ITER", 60) as usize;
    let benih = angka("NUSA_BUKTI_BENIH", 2026).wrapping_mul(1 << 32);
    let benar = AtomicUsize::new(0);
    let keluhan = paralel(n, |k| match satu(benih + k as u64) {
        Hasil::Benar => {
            benar.fetch_add(1, Ordering::Relaxed);
            None
        }
        Hasil::Lewat => None,
        Hasil::Lubang(s) => Some(s),
    });
    let benar = benar.into_inner();
    eprintln!(
        "kesehatan bukti: {n} program, {benar} diperiksa penuh, {} lubang",
        keluhan.len()
    );
    assert!(
        keluhan.is_empty(),
        "{} keadaan nyata dinyatakan mustahil; contoh:\n{}",
        keluhan.len(),
        keluhan[0]
    );
    // Generator yang hampir selalu dilewati tidak menguji apa pun.
    assert!(benar * 4 >= n, "hanya {benar} dari {n} program terpakai");
}
