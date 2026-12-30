//! Antarmuka baris perintah `nusa`.
//!
//! ```text
//! nusa berkas.ns            jalankan langsung (penafsir, tanpa alat luar)
//! nusa berkas.ns a b        sama, dengan `argumen()` berisi `a` dan `b`
//! nusa -e 'cetak(1 + 2)'    jalankan potongan kode seperti REPL
//! nusa bangun berkas.ns     kompilasi ke biner native lewat LLVM
//! nusa repl                 sesi interaktif
//! ```

pub mod argumen;

use crate::bukti;
use crate::diag;
use crate::kompilasi::{self, bangun, OpsiMuat, Program};
use crate::repl;
use crate::tafsir;
use argumen::{Opsi, Perintah};
use std::ffi::OsString;
use std::io::{IsTerminal, Write};
use std::path::PathBuf;
use std::process::Command;

/// Ukuran tumpukan utas utama. Pengurai, pemeriksa, dan penafsir bersifat
/// rekursif; batas kedalaman masing-masing dijaga jauh di bawah ukuran ini.
const TUMPUKAN: usize = 256 * 1024 * 1024;

/// Jalankan CLI di utas bertumpukan besar dan kembalikan kode keluar.
pub fn utama_dengan_tumpukan() -> i32 {
    let arg: Vec<OsString> = std::env::args_os().skip(1).collect();
    match std::thread::Builder::new()
        .name("nusa".into())
        .stack_size(TUMPUKAN)
        .spawn(move || utama(&arg))
    {
        Ok(h) => h.join().unwrap_or(101),
        Err(e) => {
            errln!("nusa: gagal membuat utas utama: {}", e);
            2
        }
    }
}

/// Titik masuk CLI dengan argumen yang sudah dipisahkan (tanpa nama program).
pub fn utama(arg: &[OsString]) -> i32 {
    if arg.is_empty() {
        if std::io::stdin().is_terminal() {
            return repl::jalankan();
        }
        bantuan(None);
        return 2;
    }
    let o = match argumen::urai(arg) {
        Ok(o) => o,
        Err(g) => {
            let (p, q) = warna();
            errln!("{}galat{}: {}", p, q, g.pesan);
            if let Some(s) = g.saran {
                errln!("  {}bantuan{}: {}", p, q, s);
            }
            match g.perintah {
                Some(c) => errln!("  lihat `nusa {} --bantuan`", c.nama()),
                None => errln!("  lihat `nusa bantuan`"),
            }
            return 2;
        }
    };
    match o.perintah {
        Perintah::Bantuan => {
            bantuan(o.berkas.as_deref());
            0
        }
        Perintah::Versi => {
            outln!("nusa {}", crate::VERSI);
            0
        }
        Perintah::Repl => repl::jalankan(),
        Perintah::Baru => baru(&o),
        Perintah::Jalan => match &o.eval {
            Some(kode) => repl::jalankan_teks(kode, &o.argumen),
            None => jalan(&o),
        },
        Perintah::Periksa => periksa(&o),
        Perintah::Ir => cetak_ir(&o),
        Perintah::Bukti => buktikan(&o),
        Perintah::Bangun => bangun_perintah(&o),
        Perintah::Jalankan => jalankan(&o),
    }
}

fn warna() -> (&'static str, &'static str) {
    if diag::warna_stderr() {
        ("\x1b[1;31m", "\x1b[0m")
    } else {
        ("", "")
    }
}

fn berkas(o: &Opsi) -> &str {
    o.berkas.as_deref().unwrap_or_default()
}

fn muat(o: &Opsi) -> Result<Program, i32> {
    let opsi = OpsiMuat {
        boleh_takaman: o.boleh_takaman,
        boleh_modul: matches!(o.perintah, Perintah::Periksa | Perintah::Bukti),
    };
    match kompilasi::muat(berkas(o), opsi) {
        Ok(p) => {
            p.laporkan_peringatan();
            Ok(p)
        }
        Err(g) => {
            g.laporkan();
            Err(g.kode_keluar())
        }
    }
}

fn jalan(o: &Opsi) -> i32 {
    let p = match muat(o) {
        Ok(p) => p,
        Err(k) => return k,
    };
    tafsir::jalan(&p.ast, &p.sema, &o.argumen)
}

fn periksa(o: &Opsi) -> i32 {
    match muat(o) {
        Ok(p) => {
            if !o.senyap {
                outln!(
                    "nusa: `{}` lolos pemeriksaan tipe, kepemilikan, dan peminjaman",
                    p.berkas
                );
                outln!(
                    "  {} fungsi, {} struk, {} enumerasi",
                    p.ast.fungsi.len(),
                    p.ast.struk.len(),
                    p.ast.enumerasi.len()
                );
                if !p.sema.sig.contains_key("utama") {
                    outln!("  modul tanpa `utama`: dapat diimpor, tidak dapat dijalankan sendiri");
                }
            }
            0
        }
        Err(k) => k,
    }
}

fn cetak_ir(o: &Opsi) -> i32 {
    match muat(o) {
        Ok(p) => {
            out!("{}", bangun::ir(&p, !o.bebas_jaga, o.opt));
            0
        }
        Err(k) => k,
    }
}

/// Pastikan z3 tersedia; tanpa z3 setiap tugas akan "tidak diketahui".
fn butuh_z3() -> bool {
    if kompilasi::alat::z3().is_some() {
        return true;
    }
    let (p, q) = warna();
    errln!(
        "{}galat{}: `z3` tidak ditemukan di PATH (atau setel NUSA_Z3)",
        p,
        q
    );
    errln!("  bantuan: pasang Z3, mis. `apt install z3` atau `brew install z3`");
    false
}

fn buktikan(o: &Opsi) -> i32 {
    let p = match muat(o) {
        Ok(p) => p,
        Err(k) => return k,
    };
    if !butuh_z3() {
        return 2;
    }
    let lap = bukti::periksa(&p.ast, &p.sema, &p.berkas);
    lap.cetak();
    if lap.semua_terbukti() {
        0
    } else {
        1
    }
}

/// Verifikasi untuk `--bebas-jaga`: penjaga hanya boleh dibuang bila semua
/// tugas terbukti dan tidak ada fungsi yang dilewati.
fn izinkan_bebas_jaga(p: &Program) -> Result<(), i32> {
    if !butuh_z3() {
        return Err(2);
    }
    let lap = bukti::periksa(&p.ast, &p.sema, &p.berkas);
    lap.cetak();
    if !lap.semua_terbukti() {
        errln!(
            "nusa: `--bebas-jaga` ditolak: masih ada tugas yang belum terbukti atau fungsi yang dilewati"
        );
        return Err(1);
    }
    Ok(())
}

fn bangun_ke(o: &Opsi, keluaran: PathBuf) -> Result<(Program, bangun::HasilBangun), i32> {
    let p = muat(o)?;
    if o.bebas_jaga {
        izinkan_bebas_jaga(&p)?;
    }
    let ob = bangun::OpsiBangun {
        keluaran,
        opt: o.opt,
        jaga: !o.bebas_jaga,
        simpan_ir: o.simpan_ir,
    };
    match bangun::bangun(&p, &ob) {
        Ok(h) => Ok((p, h)),
        Err(e) => {
            let (a, b) = warna();
            errln!("{}galat{}: {}", a, b, e);
            Err(2)
        }
    }
}

fn bangun_perintah(o: &Opsi) -> i32 {
    let keluaran = o
        .keluaran
        .clone()
        .map(PathBuf::from)
        .unwrap_or_else(|| bangun::keluaran_bawaan(berkas(o)));
    match bangun_ke(o, keluaran) {
        Ok((p, h)) => {
            if !o.senyap {
                let _ = std::io::stdout().flush();
                outln!(
                    "nusa: `{}` -> `{}` ({} fungsi, {:.1} KB, {} ms{})",
                    p.berkas,
                    h.keluaran.display(),
                    p.ast.fungsi.len(),
                    h.ukuran as f64 / 1024.0,
                    h.milidetik,
                    if o.bebas_jaga { ", tanpa jaga" } else { "" }
                );
            }
            0
        }
        Err(k) => k,
    }
}

fn jalankan(o: &Opsi) -> i32 {
    let dir = match kompilasi::tmp::TempDir::baru("nusa-jalankan") {
        Ok(d) => d,
        Err(e) => {
            errln!("nusa: gagal membuat direktori sementara: {}", e);
            return 2;
        }
    };
    let keluar = dir.path().join("program");
    if let Err(k) = bangun_ke(o, keluar.clone()) {
        return k;
    }
    let _ = std::io::stdout().flush();
    match Command::new(&keluar).args(&o.argumen).status() {
        Ok(s) => s.code().unwrap_or(1),
        Err(e) => {
            errln!("nusa: gagal menjalankan biner: {}", e);
            2
        }
    }
}

const TEMPLAT: &str = r#"// Program Nusa pertama Anda.
// Jalankan:   nusa {berkas}
// Kompilasi:  nusa bangun {berkas}

fungsi sapa(nama: teks) {
    cetak("Halo, {nama}!")
}

fungsi utama() -> bil {
    sapa("Nusantara")

    // Variabel: `ubah` boleh diubah, `tetap` tidak.
    ubah jumlah: bil = 0
    untuk i dalam 1..=10 {
        jumlah = jumlah + i
    }
    cetak("1 + 2 + ... + 10 = {jumlah}")
    kembali 0
}
"#;

fn baru(o: &Opsi) -> i32 {
    let nama = berkas(o);
    let (dir, jalur) = if nama.ends_with(".ns") {
        (None, PathBuf::from(nama))
    } else {
        let d = PathBuf::from(nama);
        (Some(d.clone()), d.join("utama.ns"))
    };
    if let Some(d) = &dir {
        if let Err(e) = std::fs::create_dir(d) {
            errln!(
                "nusa: tidak dapat membuat direktori `{}`: {}",
                d.display(),
                e
            );
            return 2;
        }
    }
    let tampil = jalur.display().to_string();
    let isi = TEMPLAT.replace(
        "{berkas}",
        jalur
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default()
            .as_str(),
    );
    let tulis = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&jalur)
        .and_then(|mut f| f.write_all(isi.as_bytes()));
    if let Err(e) = tulis {
        errln!("nusa: tidak dapat membuat `{}`: {}", tampil, e);
        return 2;
    }
    outln!("nusa: program baru dibuat di `{}`", tampil);
    match &dir {
        Some(d) => outln!("  coba:  cd {} && nusa utama.ns", d.display()),
        None => outln!("  coba:  nusa {}", tampil),
    }
    0
}

fn bantuan(topik: Option<&str>) {
    let rinci = topik.and_then(Perintah::dari_nama).map(|p| match p {
        Perintah::Jalan => {
            "nusa jalan <berkas.ns> [argumen program ...] [--boleh-takaman] [--senyap]
nusa <berkas.ns> [argumen program ...]
nusa -e '<kode>' [argumen program ...]

Tafsirkan program langsung tanpa membuat biner dan tanpa alat luar.
Penjaga runtime (batas indeks, luber, bagi nol) selalu menyala.
Kata sesudah nama berkas menjadi `argumen()` program. Yang berawalan `-` ditulis
sesudah `--`, supaya tidak dikira opsi nusa: nusa hitung.ns data.txt -- -v
Dengan -e, kode dijalankan seperti baris-baris REPL: tanpa `fungsi utama`,
dan nilai ekspresi terakhir dicetak. Contoh:
    nusa -e 'cetak(\"Halo\")'
    nusa -e 'ubah x = 6
x * 7'"
        }
        Perintah::Bangun => {
            "nusa bangun <berkas.ns> [-o keluar] [--opt N] [--simpan-ir] [--bebas-jaga]

Kompilasi ke biner native lewat LLVM (butuh llc atau clang, dan cc).
  -o, --keluaran <jalur>  nama biner (bawaan: nama berkas tanpa .ns)
  --opt N, -ON            tingkat optimasi LLVM 0..3 (bawaan 2)
  --simpan-ir             simpan IR sebagai <keluar>.ll
  --bebas-jaga            buang penjaga runtime, hanya bila semua tugas terbukti Z3
  --boleh-takaman         izinkan blok `takaman`
Variabel lingkungan: NUSA_LLC, NUSA_OPT, NUSA_CC (alat), NUSA_TANPA_CACHE=1 (matikan
cache runtime di ~/.cache/nusa)."
        }
        Perintah::Jalankan => {
            "nusa jalankan <berkas.ns> [argumen program ...] [--opt N] [--bebas-jaga]

Kompilasi ke biner sementara lalu jalankan; kode keluar program diteruskan.
Argumen program yang berawalan `-` ditulis sesudah `--`."
        }
        Perintah::Periksa => {
            "nusa periksa <berkas.ns>

Periksa tipe, kepemilikan, dan peminjaman tanpa menjalankan apa pun."
        }
        Perintah::Ir => {
            "nusa ir <berkas.ns> [--bebas-jaga]

Cetak LLVM IR tekstual ke stdout."
        }
        Perintah::Bukti => {
            "nusa bukti <berkas.ns>      (nama lain: nusa --smt)

Buktikan kontrak `perlu`/`jamin`/`invarian`/`tegas`, setiap `lemma`, dan
keamanan (indeks, luber, bagi nol) dengan Z3. Rekursi dibuktikan dengan
induksi; bila ukuran yang mengecil tidak ditemukan sendiri, tulis `susut`.
Keluar 0 hanya bila semua tugas terbukti.
Variabel lingkungan: NUSA_Z3 (jalur z3), NUSA_SMT=1 (cetak query)."
        }
        Perintah::Repl => {
            "nusa repl      (atau cukup `nusa` di terminal)

Sesi interaktif: tulis pernyataan atau ekspresi, lihat hasilnya langsung.
Ketik :bantuan di dalam REPL untuk daftar perintah."
        }
        Perintah::Baru => {
            "nusa baru <nama>        buat direktori <nama>/ berisi utama.ns
nusa baru <nama>.ns     buat satu berkas program

Templat berisi fungsi, interpolasi teks, variabel, dan perulangan."
        }
        Perintah::Bantuan | Perintah::Versi => {
            "nusa bantuan [perintah]   tampilkan bantuan
nusa versi                tampilkan versi"
        }
    });
    if let Some(r) = rinci {
        outln!("{}", r);
        return;
    }
    if let Some(t) = topik {
        errln!("nusa: tidak ada bantuan untuk `{}`\n", t);
    }
    outln!(
        "Nusa {} — bahasa pemrograman sistem berbahasa Indonesia

PEMAKAIAN:
    nusa <berkas.ns> [argumen]    jalankan program (penafsir, tanpa alat luar)
    nusa <perintah> [argumen] [opsi]

PERINTAH:
    jalan      tafsirkan program langsung (sama dengan `nusa <berkas.ns>`)
    bangun     kompilasi ke biner native lewat LLVM
    jalankan   kompilasi lalu jalankan binernya
    periksa    periksa tipe, kepemilikan, dan peminjaman (cepat)
    bukti      buktikan kontrak dengan Z3 (nama lain: --smt)
    ir         tampilkan LLVM IR
    repl       sesi interaktif (atau cukup `nusa`)
    baru       buat program baru dari templat
    bantuan    bantuan umum atau per perintah: `nusa bantuan bangun`
    versi      tampilkan versi

OPSI UMUM:
    -e <kode>         jalankan potongan kode seperti REPL
    -o <jalur>        nama biner keluaran (bangun)
    --opt N, -ON      tingkat optimasi LLVM 0..3 (bawaan 2)
    --simpan-ir       simpan berkas .ll di samping biner
    --bebas-jaga      buang penjaga runtime, hanya bila semua tugas terbukti
    --boleh-takaman   izinkan blok `takaman`
    -q, --senyap      jangan cetak pesan informasi
    -h, --bantuan     bantuan untuk perintah ini

CONTOH:
    nusa baru halo && cd halo && nusa utama.ns
    nusa -e 'cetak(\"Halo, {{2 + 3}}\")'
    nusa bangun contoh/pencarian.ns -o cari && ./cari
    nusa bukti contoh/pencarian.ns",
        crate::VERSI
    );
}
