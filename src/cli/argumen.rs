//! Pengurai argumen baris perintah: ketat (opsi asing ditolak dengan saran)
//! tetapi ramah (sinonim, `--opsi=nilai`, dan `--` untuk mengakhiri opsi).

use crate::analisis::saran_terdekat;
use std::ffi::OsString;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Perintah {
    /// Tafsirkan langsung, tanpa biner.
    Jalan,
    /// Kompilasi ke biner native.
    Bangun,
    /// Kompilasi lalu jalankan biner.
    Jalankan,
    /// Periksa tipe, kepemilikan, dan peminjaman saja.
    Periksa,
    /// Cetak LLVM IR.
    Ir,
    /// Buktikan kontrak dengan Z3.
    Bukti,
    /// Sesi interaktif.
    Repl,
    /// Buat program baru dari templat.
    Baru,
    Bantuan,
    Versi,
}

impl Perintah {
    pub fn nama(self) -> &'static str {
        match self {
            Perintah::Jalan => "jalan",
            Perintah::Bangun => "bangun",
            Perintah::Jalankan => "jalankan",
            Perintah::Periksa => "periksa",
            Perintah::Ir => "ir",
            Perintah::Bukti => "bukti",
            Perintah::Repl => "repl",
            Perintah::Baru => "baru",
            Perintah::Bantuan => "bantuan",
            Perintah::Versi => "versi",
        }
    }

    pub fn dari_nama(s: &str) -> Option<Perintah> {
        Some(match s {
            "jalan" | "tafsir" | "run" => Perintah::Jalan,
            "bangun" | "kompilasi" | "build" => Perintah::Bangun,
            "jalankan" => Perintah::Jalankan,
            "periksa" | "cek" | "check" => Perintah::Periksa,
            "ir" => Perintah::Ir,
            "bukti" | "--smt" | "smt" => Perintah::Bukti,
            "repl" => Perintah::Repl,
            "baru" | "new" => Perintah::Baru,
            "bantuan" | "-h" | "--bantuan" | "--help" | "help" => Perintah::Bantuan,
            "versi" | "-V" | "--versi" | "--version" => Perintah::Versi,
            _ => return None,
        })
    }

    pub const SEMUA: &'static [&'static str] = &[
        "jalan", "bangun", "jalankan", "periksa", "ir", "bukti", "repl", "baru", "bantuan", "versi",
    ];

    /// Opsi bernama yang berlaku untuk perintah ini.
    fn opsi_sah(self) -> &'static [&'static str] {
        const UMUM: &[&str] = &["--boleh-takaman", "--senyap"];
        match self {
            Perintah::Jalan => &["--boleh-takaman", "--senyap", "-e"],
            Perintah::Bangun => &[
                "--boleh-takaman",
                "--senyap",
                "-o",
                "--opt",
                "--simpan-ir",
                "--bebas-jaga",
            ],
            Perintah::Jalankan => &["--boleh-takaman", "--senyap", "--opt", "--bebas-jaga"],
            Perintah::Ir => &["--boleh-takaman", "--senyap", "--opt", "--bebas-jaga"],
            Perintah::Periksa | Perintah::Bukti => UMUM,
            Perintah::Repl | Perintah::Baru | Perintah::Bantuan | Perintah::Versi => &[],
        }
    }

    /// Menjalankan programnya, jadi kata sesudah nama berkas adalah argumen
    /// program itu.
    fn menjalankan(self) -> bool {
        matches!(self, Perintah::Jalan | Perintah::Jalankan)
    }

    /// Butuh satu argumen posisi (berkas atau nama).
    fn butuh_posisi(self) -> bool {
        !matches!(self, Perintah::Repl | Perintah::Bantuan | Perintah::Versi)
    }
}

/// Hasil penguraian argumen.
#[derive(Clone, Debug)]
pub struct Opsi {
    pub perintah: Perintah,
    /// Berkas sumber (atau nama program untuk `baru`, atau topik `bantuan`).
    pub berkas: Option<String>,
    /// Argumen untuk program yang dijalankan, apa adanya.
    pub argumen: Vec<OsString>,
    /// Kode sumber langsung (`-e`), dijalankan seperti REPL.
    pub eval: Option<String>,
    pub keluaran: Option<String>,
    pub opt: u8,
    pub bebas_jaga: bool,
    pub simpan_ir: bool,
    pub boleh_takaman: bool,
    pub senyap: bool,
}

impl Opsi {
    fn baru(perintah: Perintah) -> Opsi {
        Opsi {
            perintah,
            berkas: None,
            argumen: Vec::new(),
            eval: None,
            keluaran: None,
            opt: 2,
            bebas_jaga: false,
            simpan_ir: false,
            boleh_takaman: false,
            senyap: false,
        }
    }
}

/// Galat penguraian: pesan utama dan saran opsional.
#[derive(Debug)]
pub struct GalatArg {
    pub pesan: String,
    pub saran: Option<String>,
    pub perintah: Option<Perintah>,
}

fn galat(pesan: String, perintah: Option<Perintah>) -> GalatArg {
    GalatArg {
        pesan,
        saran: None,
        perintah,
    }
}

/// Kanonikkan sinonim opsi.
fn kanonik(nama: &str) -> &str {
    match nama {
        "--keluaran" | "--output" => "-o",
        "-O" => "--opt",
        "-q" | "--quiet" => "--senyap",
        "--eval" | "--kode" => "-e",
        lain => lain,
    }
}

const SEMUA_OPSI: &[&str] = &[
    "-o",
    "--keluaran",
    "--opt",
    "--simpan-ir",
    "--bebas-jaga",
    "--boleh-takaman",
    "--senyap",
    "-e",
    "--eval",
];

fn butuh_nilai(nama: &str) -> bool {
    matches!(nama, "-o" | "--opt" | "-e")
}

/// Uraikan argumen (tanpa nama program).
///
/// Untuk perintah yang menjalankan program, kata sesudah nama berkas adalah
/// argumen programnya. Opsi nusa tetap boleh ditulis di mana saja; semua yang
/// sesudah `--` tidak pernah dianggap opsi.
pub fn urai(arg: &[OsString]) -> Result<Opsi, GalatArg> {
    let Some(pertama) = arg.first() else {
        return Ok(Opsi::baru(Perintah::Repl));
    };
    let pertama = &*pertama.to_string_lossy();
    let (perintah, sisa) = match Perintah::dari_nama(pertama) {
        Some(p) => (p, &arg[1..]),
        None if pertama.starts_with('-') => (Perintah::Jalan, arg),
        None if pertama.ends_with(".ns") || std::path::Path::new(pertama).is_file() => {
            // `nusa berkas.ns` = jalankan langsung lewat penafsir.
            (Perintah::Jalan, arg)
        }
        None => {
            let mut g = galat(format!("perintah `{}` tidak dikenal", pertama), None);
            g.saran = saran_terdekat(pertama, Perintah::SEMUA.iter().copied())
                .map(|s| format!("mungkin maksud Anda `nusa {}`?", s));
            return Err(g);
        }
    };
    let mut o = Opsi::baru(perintah);
    let mut posisi: Vec<OsString> = Vec::new();
    let mut hanya_posisi = false;
    let mut i = 0;
    while i < sisa.len() {
        let mentah = &sisa[i];
        let a = &*mentah.to_string_lossy();
        i += 1;
        // Tidak ada opsi yang berawalan angka: `-5` pasti untuk programnya.
        let negatif = perintah.menjalankan()
            && a.starts_with('-')
            && a[1..].starts_with(|c: char| c.is_ascii_digit());
        if hanya_posisi || !a.starts_with('-') || a == "-" || negatif {
            posisi.push(mentah.clone());
            continue;
        }
        if a == "--" {
            hanya_posisi = true;
            continue;
        }
        if matches!(a, "-h" | "--bantuan" | "--help") {
            let topik = (perintah != Perintah::Bantuan).then(|| perintah.nama().to_string());
            let mut b = Opsi::baru(Perintah::Bantuan);
            b.berkas = topik;
            return Ok(b);
        }
        let (nama_mentah, nilai_sisip) = match a.split_once('=') {
            Some((n, v)) if n.starts_with("--") => (n, Some(v.to_string())),
            _ => (a, None),
        };
        let nama = kanonik(nama_mentah);
        if !SEMUA_OPSI.contains(&nama) && !nama.starts_with("-O") {
            let mut g = galat(
                format!("opsi `{}` tidak dikenal", nama_mentah),
                Some(perintah),
            );
            let dekat = saran_terdekat(nama_mentah, SEMUA_OPSI.iter().copied());
            g.saran = match dekat {
                Some(s) => Some(format!("mungkin maksud Anda `{}`?", s)),
                None if perintah.menjalankan() => Some(format!(
                    "bila `{}` argumen untuk program Anda, tulis sesudah `--`",
                    a
                )),
                None => None,
            };
            return Err(g);
        }
        // `-O2` gaya kompiler C.
        let (nama, nilai_sisip) = if let Some(n) = nama.strip_prefix("-O").filter(|n| !n.is_empty())
        {
            ("--opt", Some(n.to_string()))
        } else {
            (nama, nilai_sisip)
        };
        if !perintah.opsi_sah().contains(&nama) {
            return Err(galat(
                format!(
                    "opsi `{}` tidak berlaku untuk `nusa {}`",
                    nama_mentah,
                    perintah.nama()
                ),
                Some(perintah),
            ));
        }
        let nilai = if butuh_nilai(nama) {
            match nilai_sisip {
                Some(v) => Some(v),
                None => {
                    let Some(v) = sisa.get(i) else {
                        return Err(galat(
                            format!("opsi `{}` memerlukan nilai", nama_mentah),
                            Some(perintah),
                        ));
                    };
                    i += 1;
                    Some(v.to_string_lossy().into_owned())
                }
            }
        } else {
            if nilai_sisip.is_some() {
                return Err(galat(
                    format!("opsi `{}` tidak menerima nilai", nama_mentah),
                    Some(perintah),
                ));
            }
            None
        };
        match nama {
            "-o" => o.keluaran = nilai,
            "-e" => o.eval = nilai,
            "--opt" => {
                let v = nilai.unwrap_or_default();
                o.opt = match v.parse::<u8>() {
                    Ok(n) if n <= 3 => n,
                    _ => {
                        return Err(galat(
                            format!("tingkat optimasi `{}` tidak sah; pilih 0, 1, 2, atau 3", v),
                            Some(perintah),
                        ))
                    }
                };
            }
            "--simpan-ir" => o.simpan_ir = true,
            "--bebas-jaga" => o.bebas_jaga = true,
            "--boleh-takaman" => o.boleh_takaman = true,
            "--senyap" => o.senyap = true,
            _ => {}
        }
    }
    let teks = |p: OsString| p.to_string_lossy().into_owned();
    match perintah {
        Perintah::Bantuan => {
            if posisi.len() > 1 {
                return Err(galat(
                    "`bantuan` menerima paling banyak satu topik".into(),
                    None,
                ));
            }
            o.berkas = posisi.pop().map(teks);
        }
        _ if o.eval.is_some() => o.argumen = posisi,
        p if p.butuh_posisi() => {
            if posisi.len() > 1 && !p.menjalankan() {
                let semua: Vec<String> = posisi.into_iter().map(teks).collect();
                return Err(galat(
                    format!(
                        "terlalu banyak argumen: {} (hanya satu berkas)",
                        semua.join(" ")
                    ),
                    Some(perintah),
                ));
            }
            let mut posisi = posisi.into_iter();
            match posisi.next() {
                Some(b) => {
                    o.berkas = Some(teks(b));
                    o.argumen = posisi.collect();
                }
                None => {
                    let apa = if p == Perintah::Baru {
                        "sebutkan nama program, mis. `nusa baru halo`"
                    } else {
                        "sebutkan berkas .ns"
                    };
                    return Err(galat(apa.into(), Some(perintah)));
                }
            }
        }
        _ => {
            if let Some(a) = posisi.into_iter().next() {
                return Err(galat(
                    format!(
                        "`nusa {}` tidak menerima argumen `{}`",
                        perintah.nama(),
                        teks(a)
                    ),
                    Some(perintah),
                ));
            }
        }
    }
    Ok(o)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn u(a: &[&str]) -> Result<Opsi, GalatArg> {
        urai(&a.iter().map(OsString::from).collect::<Vec<_>>())
    }

    #[test]
    fn berkas_saja_berarti_jalan() {
        let o = u(&["x.ns"]).unwrap();
        assert_eq!(o.perintah, Perintah::Jalan);
        assert_eq!(o.berkas.as_deref(), Some("x.ns"));
    }

    #[test]
    fn opsi_bangun_lengkap() {
        let o = u(&["bangun", "a.ns", "-o", "keluar", "--opt=3", "--simpan-ir"]).unwrap();
        assert_eq!(o.perintah, Perintah::Bangun);
        assert_eq!(o.keluaran.as_deref(), Some("keluar"));
        assert_eq!(o.opt, 3);
        assert!(o.simpan_ir);
        assert_eq!(u(&["bangun", "a.ns", "-O1"]).unwrap().opt, 1);
        assert_eq!(u(&["bangun", "a.ns", "--opt", "0"]).unwrap().opt, 0);
    }

    #[test]
    fn opsi_asing_ditolak_dengan_saran() {
        let g = u(&["bangun", "a.ns", "--simpan-iir"]).unwrap_err();
        assert!(g.pesan.contains("tidak dikenal"), "{}", g.pesan);
        assert!(g.saran.unwrap().contains("--simpan-ir"));
        let g = u(&["bagun", "a.ns"]).unwrap_err();
        assert!(g.saran.unwrap().contains("bangun"));
    }

    #[test]
    fn opsi_tak_berlaku_dan_nilai_salah_ditolak() {
        assert!(u(&["periksa", "a.ns", "-o", "x"]).is_err());
        assert!(u(&["bangun", "a.ns", "--opt", "9"]).is_err());
        assert!(u(&["bangun", "a.ns", "-o"]).is_err());
        assert!(u(&["bangun", "a.ns", "b.ns"]).is_err());
        assert!(u(&["bangun"]).is_err());
        assert!(u(&["bangun", "a.ns", "--simpan-ir=ya"]).is_err());
    }

    #[test]
    fn eval_dan_bantuan() {
        let o = u(&["-e", "cetak(1)"]).unwrap();
        assert_eq!(o.perintah, Perintah::Jalan);
        assert_eq!(o.eval.as_deref(), Some("cetak(1)"));
        let o = u(&["jalan", "--bantuan"]).unwrap();
        assert_eq!(o.perintah, Perintah::Bantuan);
        assert_eq!(o.berkas.as_deref(), Some("jalan"));
        assert_eq!(u(&["--smt", "a.ns"]).unwrap().perintah, Perintah::Bukti);
        assert_eq!(u(&["--versi"]).unwrap().perintah, Perintah::Versi);
        assert_eq!(u(&[]).unwrap().perintah, Perintah::Repl);
    }

    #[test]
    fn tanda_hubung_ganda_mengakhiri_opsi() {
        let o = u(&["jalan", "--", "-aneh.ns"]).unwrap();
        assert_eq!(o.berkas.as_deref(), Some("-aneh.ns"));
        let o = u(&["jalan", "--", "-aneh.ns", "--senyap", "--"]).unwrap();
        assert_eq!(o.berkas.as_deref(), Some("-aneh.ns"));
        assert_eq!(o.argumen, ["--senyap", "--"]);
        assert!(!o.senyap);
    }

    #[test]
    fn argumen_untuk_program() {
        let o = u(&["x.ns", "a", "", "-5", "--senyap", "b c", "--", "-v", "-e"]).unwrap();
        assert_eq!(o.berkas.as_deref(), Some("x.ns"));
        assert_eq!(o.argumen, ["a", "", "-5", "b c", "-v", "-e"]);
        assert!(o.senyap && o.eval.is_none());
        let o = u(&["jalankan", "--opt", "0", "x.ns", "bangun", "y.ns"]).unwrap();
        assert_eq!((o.perintah, o.opt), (Perintah::Jalankan, 0));
        assert_eq!(o.argumen, ["bangun", "y.ns"]);
        let o = u(&["-e", "cetak(1)", "a", "b"]).unwrap();
        assert_eq!(o.argumen, ["a", "b"]);
        // Opsi asing: tunjukkan cara meneruskannya ke program.
        let g = u(&["x.ns", "--warna-warni"]).unwrap_err();
        assert!(g.saran.unwrap().contains("sesudah `--`"));
        // Perintah lain tetap hanya menerima satu berkas.
        for p in ["bangun", "periksa", "ir", "bukti", "baru"] {
            assert!(u(&[p, "x.ns", "a"]).is_err(), "{p}");
            assert!(u(&[p, "x.ns", "-5"]).is_err(), "{p}");
        }
    }
}
