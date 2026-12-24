//! Masukan program: `baca_baris`, `ada_baris`, `baca_berkas`, `bisa_baca`, dan
//! `s.baris()`. Penafsir, biner, dan biner ASan harus sama untuk masukan apa
//! pun, termasuk yang dipotong tepat di batas penyangganya.

#[path = "umum/mesin.rs"]
mod mesin;

use mesin::{berjalan, biner, jalankan, nusa, teks, tulis};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const NUSA: &str = env!("CARGO_BIN_EXE_nusa");

/// Program yang sama di semua mesin: nama mesin, program, dan argumennya.
fn semua_mesin(f: &Path) -> Vec<(String, PathBuf, Vec<String>)> {
    let jalur = f.to_str().unwrap().to_string();
    let args = vec!["jalan".into(), "--boleh-takaman".into(), jalur];
    let mut semua = vec![("penafsir".to_string(), PathBuf::from(NUSA), args)];
    semua.extend(
        biner(f)
            .into_iter()
            .map(|b| (b.display().to_string(), b, Vec::new())),
    );
    semua
}

fn jalan_dengan(m: &(String, PathBuf, Vec<String>), masukan: &[u8]) -> Output {
    let args: Vec<&str> = m.2.iter().map(String::as_str).collect();
    jalankan(&m.1, &args, masukan)
}

/// Baris yang harus dilihat program: seperti `str::lines`, untuk byte.
fn baris_harap(masukan: &[u8]) -> Vec<Vec<u8>> {
    let mut hasil: Vec<Vec<u8>> = masukan.split(|c| *c == b'\n').map(<[u8]>::to_vec).collect();
    let n = hasil.len();
    for b in &mut hasil[..n - 1] {
        if b.last() == Some(&b'\r') {
            b.pop();
        }
    }
    if hasil.last().is_some_and(Vec::is_empty) {
        hasil.pop();
    }
    hasil
}

fn kasus_masukan() -> Vec<Vec<u8>> {
    let mut semua: Vec<Vec<u8>> = [
        &b""[..],
        b"\n",
        b"\n\n",
        b"a",
        b"a\n",
        b"a\nb",
        b"a\r\nb\r\n",
        b"a\r",
        b"\r\n",
        b"\r\r\n\r",
        b"nol\0di tengah\n\xff\xfe bukan utf8\n",
    ]
    .iter()
    .map(|m| m.to_vec())
    .collect();
    // Penyangganya 64 KiB: letakkan ujung baris di sekitar batas itu.
    for n in 65534..=65538usize {
        for ujung in [&b"\n"[..], b"\r\n", b""] {
            let mut m = vec![b'x'; n];
            m.extend_from_slice(ujung);
            semua.push(m.clone());
            m.extend_from_slice(b"ekor\r\nakhir");
            semua.push(m);
        }
    }
    semua.push(b"y".repeat(300_000));
    semua
}

#[test]
fn baris_dibaca_sama_di_semua_mesin() {
    let f = tulis(
        "masukan",
        "gema",
        "fungsi utama() { ubah n = 0; selama ada_baris() { tetap b = baca_baris(); n += 1; cetak(panjang(b), \":\", b) } cetak(n, ada_baris()) }\n",
    );
    let mesin = semua_mesin(&f);
    for m in kasus_masukan() {
        let mut harap = Vec::new();
        let baris = baris_harap(&m);
        for b in &baris {
            harap.extend_from_slice(format!("{}:", b.len()).as_bytes());
            harap.extend_from_slice(b);
            harap.push(b'\n');
        }
        harap.extend_from_slice(format!("{}salah\n", baris.len()).as_bytes());
        for x in &mesin {
            let o = jalan_dengan(x, &m);
            let ringkas = teks(&m[..m.len().min(20)]);
            assert!(
                o.stdout == harap && o.status.success(),
                "{}: {} byte {ringkas:?}: {}",
                x.0,
                m.len(),
                teks(&o.stderr)
            );
        }
    }
}

/// `s.baris()` atas isi berkas memberi baris yang sama dengan `baca_baris`.
#[test]
fn baris_dari_berkas() {
    let isi = tulis("masukan", "isi", "").with_extension("txt");
    let f = tulis(
        "masukan",
        "berkas",
        &format!(
            "fungsi utama() {{ tetap j = \"{}\"; tegas bisa_baca(j); tetap s = baca_berkas(j); cetak(panjang(s)); tetap d = s.baris(); untuk b dalam d {{ cetak(panjang(b), \":\", b) }} cetak(panjang(d)) }}\n",
            isi.display()
        ),
    );
    let mesin = semua_mesin(&f);
    for m in kasus_masukan() {
        std::fs::write(&isi, &m).unwrap();
        let mut harap = format!("{}\n", m.len()).into_bytes();
        let baris = baris_harap(&m);
        for b in &baris {
            harap.extend_from_slice(format!("{}:", b.len()).as_bytes());
            harap.extend_from_slice(b);
            harap.push(b'\n');
        }
        harap.extend_from_slice(format!("{}\n", baris.len()).as_bytes());
        for x in &mesin {
            let o = jalan_dengan(x, b"");
            assert!(
                o.stdout == harap && o.status.success(),
                "{}: {} byte: {}",
                x.0,
                m.len(),
                teks(&o.stderr)
            );
        }
    }
}

#[test]
fn urutan_dan_pemakaian_hasil() {
    berjalan(
        "masukan",
        "urutan",
        r#"
struk Catatan { judul: teks, isi: Daftar<teks> }
fungsi angka(tanya: teks) -> bil {
    selama benar {
        tetap s = baca_baris(tanya);
        jika s.bisa_bil() { kembali s sebagai bil }
        cetak("'{s}' bukan angka")
    }
    kembali 0
}
fungsi kumpulkan() -> Catatan {
    ubah c = Catatan { judul: baca_baris(), isi: daftar() };
    selama ada_baris() { tetap b = baca_baris(); jika b == "." { henti } c.isi.tambah(b + "!") }
    kembali c
}
fungsi utama() {
    baca_baris("judul dilewati ")
    tetap n = angka("? ") - angka("{1 + 1}? ")
    cetak(n, " ", baca_baris() + baca_baris() + '-' + baca_baris(), " ", [baca_baris(), baca_baris()].gabung("/"))
    tetap c = kumpulkan();
    cetak(c.judul, panjang(c.isi), c.isi.gabung(","))
    ubah s = baca_baris(); s += "x"; s = s + s; cetak(s, baca_baris('>')[1..], panjang(baca_baris()))
    jika ada_baris() dan baca_baris() == "ya" { cetak(baca_baris()[0]) }
    takaman { cetak(baca_baris(), ada_baris()) }
}
"#,
        b"judul\nx\n10\n7\na\nb\nc\nd\ne\nJ\n1\n2\n.\nab\n>cd\n\nya\nzz\nakhir",
        "judul dilewati ? 'x' bukan angka\n? 2? 3 ab-c d/e\nJ21!,2!\nabxabx>cd0\nz\nakhirsalah\n",
    );
}

/// Pertanyaan harus tampil sebelum program menunggu jawabannya, juga bila
/// stdout bukan terminal.
#[test]
fn keluaran_disiram_sebelum_menunggu() {
    let f = tulis(
        "masukan",
        "siram",
        "fungsi utama() { tulis(\"halo \"); tetap n = baca_baris(\"nama? \"); tulis(\"hai {n} \"); jika ada_baris() { cetak(baca_baris()) } }\n",
    );
    for (nama, program, args) in semua_mesin(&f) {
        let mut p = Command::new(program)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut masuk = p.stdin.take().unwrap();
        let mut keluar = p.stdout.take().unwrap();
        let (kirim, terima) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let mut b = [0u8; 256];
            while let Ok(n @ 1..) = keluar.read(&mut b) {
                if kirim.send(b[..n].to_vec()).is_err() {
                    break;
                }
            }
        });
        let mut tampil = Vec::new();
        for (tunggu, jawab) in [("halo nama? ", "Ani\n"), ("hai Ani ", "ya\n")] {
            while !tampil.ends_with(tunggu.as_bytes()) {
                match terima.recv_timeout(Duration::from_secs(20)) {
                    Ok(b) => tampil.extend(b),
                    Err(_) => {
                        let _ = p.kill();
                        panic!("{nama}: `{tunggu}` tidak tampil: {:?}", teks(&tampil));
                    }
                }
            }
            masuk.write_all(jawab.as_bytes()).unwrap();
        }
        drop(masuk);
        assert!(p.wait().unwrap().success(), "{nama}");
    }
}

#[test]
fn kegagalan_membaca_sama_di_semua_mesin() {
    let dir = tulis("masukan", "x", "").parent().unwrap().to_path_buf();
    let besar = dir.join("besar.bin");
    // Berlubang: hanya ukurannya yang besar.
    let b = std::fs::File::create(&besar).unwrap();
    b.set_len((1 << 30) + 1).unwrap();
    let d = dir.display();
    let panjang = "p".repeat(300);
    let kasus: Vec<(String, Vec<u8>, String)> = vec![
        ("baca_baris()".into(), b"".into(), "masukan habis".into()),
        (
            "baca_baris(\"? \") + baca_baris()".into(),
            b"satu\n".to_vec(),
            "masukan habis".into(),
        ),
        (
            format!("baca_berkas(\"{d}/tidak ada\")"),
            b"".into(),
            format!("berkas `{d}/tidak ada` tidak bisa dibaca (tidak ditemukan)"),
        ),
        (
            "baca_berkas(\"\")".into(),
            b"".into(),
            "berkas `` tidak bisa dibaca (tidak ditemukan)".into(),
        ),
        (
            format!("baca_berkas(\"{d}/x.ns\\0\")"),
            b"".into(),
            "tidak bisa dibaca (tidak ditemukan)".into(),
        ),
        (
            format!("baca_berkas(\"{d}/x.ns/y\")"),
            b"".into(),
            "tidak bisa dibaca (tidak ditemukan)".into(),
        ),
        (
            format!("baca_berkas(\"{d}\")"),
            b"".into(),
            "tidak bisa dibaca (itu direktori)".into(),
        ),
        (
            format!("baca_berkas(\"{}\")", besar.display()),
            b"".into(),
            "tidak bisa dibaca (lebih dari 1 GiB)".into(),
        ),
        (
            format!("baca_berkas(\"{panjang}\")"),
            b"".into(),
            format!(
                "berkas `{}` tidak bisa dibaca (nama terlalu panjang)",
                &panjang[..256]
            ),
        ),
        (
            format!("baca_berkas(\"{panjang}\".ganti(\"p\", \"{panjang}\"))"),
            b"".into(),
            "tidak bisa dibaca (nama terlalu panjang)".into(),
        ),
    ];
    for (i, (eks, masukan, pesan)) in kasus.iter().enumerate() {
        let isi =
            format!("fungsi utama() {{\n  cetak(\"mulai\")\n  takaman {{ cetak({eks}) }}\n}}\n");
        let f = tulis("masukan", &format!("gagal{i}"), &isi);
        for m in semua_mesin(&f) {
            let o = jalan_dengan(&m, masukan);
            let galat = teks(&o.stderr);
            assert!(!o.status.success(), "{}: {eks} lolos", m.0);
            assert!(teks(&o.stdout).starts_with("mulai\n"), "{}: {eks}", m.0);
            let baris = galat.lines().next().unwrap_or("");
            assert!(
                baris.starts_with("Nusa: ")
                    && baris.ends_with(&format!("{pesan} pada baris 3"))
                    && !galat.contains("AddressSanitizer: "),
                "{}: {eks}: {galat}",
                m.0
            );
        }
    }
    let _ = std::fs::remove_file(besar);
    berjalan(
        "masukan",
        "bisa_baca",
        &format!(
            "fungsi utama() {{ cetak(bisa_baca(\"{d}/x.ns\"), bisa_baca(\"{d}\"), bisa_baca(\"{d}/tidak ada\"), bisa_baca(\"\"), bisa_baca(\"{d}/x.ns\\0\"), bisa_baca(\"{panjang}\")) }}\n"
        ),
        b"",
        "benarsalahsalahsalahsalahsalah\n",
    );
}

#[test]
fn pemakaian_yang_salah_ditolak() {
    let mut salah = Vec::new();
    for (i, (kode, isi)) in [
        ("E0354", "fungsi f() { baca_baris(\"a\", \"b\") }"),
        ("E0354", "fungsi f() { cetak(ada_baris(1)) }"),
        ("E0354", "fungsi f() { cetak(baca_berkas()) }"),
        ("E0354", "fungsi f() { cetak(bisa_baca(\"a\", \"b\")) }"),
        ("E0355", "fungsi f() { cetak(baca_berkas(5)) }"),
        ("E0355", "fungsi f() { cetak(baca_baris(1.5)) }"),
        ("E0397", "fungsi f() { cetak(panjang(\"a\".baris(1))) }"),
        (
            "E0396",
            "fungsi f(d: Daftar<teks>) { cetak(panjang(d.baris())) }",
        ),
        ("E0209", "fungsi baca_baris() { }"),
        // Hanya `baca_baris` yang boleh dibuang hasilnya.
        ("E0317", "fungsi f() { ada_baris() }"),
        ("E0317", "fungsi f() { baca_berkas(\"x\") }"),
        // Kontrak dibuktikan, tidak dijalankan.
        ("E0399", "fungsi f() -> bil perlu ada_baris() { kembali 1 }"),
        (
            "E0399",
            "fungsi f() -> teks jamin hasil == baca_baris() { kembali \"\" }",
        ),
        (
            "E0399",
            "fungsi f() { ubah i = 0; selama i < 3 invarian bisa_baca(\"x\") { i += 1 } }",
        ),
        (
            "mungkin maksud Anda `baca_baris`",
            "fungsi f() { baca_bris() }",
        ),
    ]
    .iter()
    .enumerate()
    {
        let f = tulis(
            "masukan",
            &format!("tolak{i}"),
            &format!("{isi}\nfungsi utama() {{ }}\n"),
        );
        let o = nusa(&["periksa", f.to_str().unwrap()]);
        let g = teks(&o.stderr);
        if o.status.success() || !g.contains(kode) || g.matches("galat[").count() != 1 {
            salah.push(format!("{isi}: harap {kode}, dapat {g}"));
        }
    }
    assert!(salah.is_empty(), "{}", salah.join("\n"));
}

/// Galat runtime di REPL membuat riwayat diputar ulang. Pemutaran itu memakai
/// jawaban yang dulu: tidak meminta masukan lagi dan tidak menanyakan ulang.
#[test]
fn repl_tidak_meminta_masukan_dua_kali() {
    let isi = tulis("masukan", "repl", "").with_extension("txt");
    std::fs::write(&isi, "lama").unwrap();
    let jalur = isi.display();
    let sesi = format!(
        "tetap a = baca_baris(\"A? \")
jawab satu
ubah n = 0
selama n < 2 {{ tetap x = baca_baris(); cetak(\"x=\", x); n += 1 }}
dua
tiga
tetap s = baca_berkas(\"{jalur}\")
cetak(bisa_baca(\"{jalur}\"))
{{ tetap g = baca_baris(); cetak(g, 1 / 0) }}
terbuang
cetak(a, \" \", n, s)
cetak(1 / 0)
cetak(a, \" \", n, s, baca_baris())
empat
baca_baris()
lima
:bersih
cetak(1 / 0)
cetak(baca_baris())
enam
cetak(baca_baris())
"
    );
    let o = jalankan(NUSA.as_ref(), &["repl"], sesi.as_bytes());
    assert_eq!(
        teks(&o.stdout),
        "A? x=dua\nx=tiga\nbenar\nterbuangjawab satu 2lama\njawab satu 2lamaempat\n\"lima\"\nsesi dikosongkan.\nenam\n",
        "{}",
        teks(&o.stderr)
    );
    let g = teks(&o.stderr);
    assert_eq!(g.matches("pembagian dengan nol").count(), 3, "{g}");
    assert_eq!(g.matches("masukan habis").count(), 1, "{g}");
    assert!(!g.contains("galat["), "{g}");
    // Dengan `-e`, papan ketik sepenuhnya milik program.
    let o = jalankan(
        NUSA.as_ref(),
        &["-e", "cetak(baca_baris() + baca_baris())"],
        b"a\nb\nc\n",
    );
    assert_eq!(teks(&o.stdout), "ab\n", "{}", teks(&o.stderr));
}

#[test]
fn masukan_besar_linear() {
    let n = 1_000_000;
    let mut banyak = Vec::new();
    for i in 0..n {
        writeln!(banyak, "{i}").unwrap();
    }
    let sebaris = b"z".repeat(32 << 20);
    let kosong = b"\n".repeat(2 * n);
    let berkas = tulis("masukan", "besar", "").with_extension("txt");
    std::fs::write(&berkas, &banyak).unwrap();
    let jumlah = n * (n - 1) / 2;
    for (nama, badan, masukan, harap) in [
        (
            "banyak",
            "ubah t = 0; selama ada_baris() { t += baca_baris() sebagai bil } cetak(t)".to_string(),
            &banyak,
            jumlah.to_string(),
        ),
        (
            "gema",
            "selama ada_baris() { cetak(baca_baris()) }".into(),
            &banyak,
            teks(&banyak).trim_end().to_string(),
        ),
        (
            "sebaris",
            "tetap s = baca_baris(); cetak(panjang(s), ada_baris())".into(),
            &sebaris,
            format!("{}salah", 32 << 20),
        ),
        (
            "kosong",
            "ubah t = 0; selama ada_baris() { t += 1 + panjang(baca_baris()) } cetak(t)".into(),
            &kosong,
            (2 * n).to_string(),
        ),
        (
            "berkas",
            format!(
                "ubah t = 0; untuk b dalam baca_berkas(\"{}\").baris() {{ t += b sebagai bil }} cetak(t)",
                berkas.display()
            ),
            &Vec::new(),
            jumlah.to_string(),
        ),
    ] {
        let f = tulis(
            "masukan",
            &format!("besar_{nama}"),
            &format!("fungsi utama() {{ {badan} }}\n"),
        );
        for m in semua_mesin(&f) {
            let t = Instant::now();
            let o = jalan_dengan(&m, masukan);
            assert!(teks(&o.stdout).trim_end() == harap, "{nama} {}: {}", m.0, teks(&o.stderr));
            assert!(t.elapsed() < Duration::from_secs(30), "{nama} {}", m.0);
        }
    }
}
