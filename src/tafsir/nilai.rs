//! Model nilai penafsir.
//!
//! Semua bilangan bulat (termasuk `huruf`, `nat`, dan `log` hasil konversi)
//! disimpan sebagai pola bit `i64`; tipe statis dari pemeriksa yang
//! menentukan cara menafsirkannya. Wadah (`[T; N]`, `[T]`, `Daftar<T>`)
//! berbagi penyimpanan lewat `Rc<RefCell<..>>`; semantik salin larik tetap
//! diwujudkan oleh [`salin`] pada saat pengikatan, penugasan, dan
//! pemanggilan, persis seperti pada hasil kompilasi LLVM.

pub(crate) use super::teks::Teks;
use std::cell::RefCell;
use std::rc::Rc;

/// Sel variabel. Pinjaman `&x` menunjuk sel yang sama.
pub(crate) type Sel = Rc<RefCell<Nilai>>;

/// Penyimpanan elemen wadah.
pub(crate) type Wadah = Rc<RefCell<Vec<Nilai>>>;

/// `repr(u64)`: tag ditulis selebar kata mesin. Dengan tag satu byte, menyalin
/// nilai yang baru ditulis membaca lebih lebar daripada yang ditulis dan CPU
/// menunggu (panggilan fungsi terukur 40% lebih lambat).
#[derive(Clone)]
#[repr(u64)]
pub(crate) enum Nilai {
    Bulat(i64),
    Pecah(f64),
    Log(bool),
    Teks(Teks),
    Larik(Wadah),
    Irisan {
        data: Wadah,
        mulai: usize,
        panjang: usize,
    },
    Daftar(Wadah),
    /// Medan dibagi antarklon dan baru disalin saat ditulis (`Rc::make_mut`),
    /// sehingga membaca `s.x` tidak menyalin seluruh struk.
    Struk {
        nama: Rc<str>,
        medan: Rc<Vec<Nilai>>,
    },
    Varian {
        nama: Rc<str>,
        indeks: usize,
        /// Dibagi antarklon seperti `Struk::medan`.
        muatan: Option<Rc<Vec<Nilai>>>,
    },
    /// Pinjaman seluruh variabel.
    Ref(Sel),
    /// Pinjaman medan/elemen: akar beserta jalur proyeksinya.
    RefTempat(TempatRef),
    /// Hanya di slot bingkai: variabel yang sudah dipinjam hidup di sel
    /// bersama ini. Tidak pernah keluar sebagai nilai program.
    Kotak(Sel),
    Kosong,
}

#[derive(Clone)]
pub(crate) enum Proyeksi {
    Medan(usize),
    Indeks(i64),
    /// Muatan ke-sekian dari varian yang sedang tersimpan.
    Muatan(usize),
}

#[derive(Clone)]
pub(crate) struct TempatRef {
    pub akar: Sel,
    pub proyeksi: Vec<Proyeksi>,
}

pub(crate) fn sel(v: Nilai) -> Sel {
    Rc::new(RefCell::new(v))
}

pub(crate) fn wadah(v: Vec<Nilai>) -> Wadah {
    Rc::new(RefCell::new(v))
}

/// Larik tetap, struk, dan varian disalin dalam saat menjadi nilai baru.
/// Rujukan, irisan, dan daftar tetap berbagi (daftar berpindah pemilik,
/// irisan dan rujukan memang pandangan ke penyimpanan lain).
pub(crate) fn salin(v: &Nilai) -> Nilai {
    match v {
        Nilai::Larik(d) => Nilai::Larik(wadah(match d.try_borrow() {
            Ok(isi) => isi.iter().map(salin).collect(),
            Err(_) => Vec::new(),
        })),
        Nilai::Struk { nama, medan } => Nilai::Struk {
            nama: nama.clone(),
            medan: Rc::new(medan.iter().map(salin).collect()),
        },
        Nilai::Varian {
            nama,
            indeks,
            muatan,
        } => Nilai::Varian {
            nama: nama.clone(),
            indeks: *indeks,
            // Tanpa agregat di dalamnya, muatan cukup dibagi: isinya hanya
            // berubah lewat `Rc::make_mut`.
            muatan: muatan.as_ref().map(|m| match m.iter().any(agregat) {
                true => Rc::new(m.iter().map(salin).collect()),
                false => m.clone(),
            }),
        },
        lain => lain.clone(),
    }
}

/// Nilai yang dapat memuat larik, jadi salinannya harus disalin dalam.
fn agregat(v: &Nilai) -> bool {
    matches!(
        v,
        Nilai::Larik(_)
            | Nilai::Struk { .. }
            | Nilai::Varian {
                muatan: Some(_),
                ..
            }
    )
}

/// Jadikan `v` nilai baru yang tidak berbagi larik dengan nilai lain, seperti
/// [`salin`], tetapi tanpa menyalin larik/struk yang memang tidak dipegang
/// siapa pun lagi (literal, hasil fungsi).
pub(crate) fn miliki(v: &mut Nilai) {
    let sendiri = match v {
        Nilai::Larik(d) => match Rc::get_mut(d) {
            Some(isi) => {
                // Semua elemen bertipe sama: cukup lihat yang pertama.
                let isi = isi.get_mut();
                if isi.first().is_some_and(agregat) {
                    isi.iter_mut().for_each(miliki);
                }
                true
            }
            None => false,
        },
        Nilai::Struk { medan: isi, .. }
        | Nilai::Varian {
            muatan: Some(isi), ..
        } => match Rc::get_mut(isi) {
            Some(isi) => {
                isi.iter_mut().filter(|m| agregat(m)).for_each(miliki);
                true
            }
            None => false,
        },
        _ => true,
    };
    if !sendiri {
        *v = salin(v);
    }
}

/// Format `pecah` setara `printf("%g")` pada runtime C.
pub(crate) fn fmt_pecah(v: f64) -> String {
    if v == 0.0 {
        return if v.is_sign_negative() {
            "-0".into()
        } else {
            "0".into()
        };
    }
    if v.is_nan() {
        // Tanpa tanda: bit tanda NaN bergantung pada perangkat keras dan
        // pelipatan konstanta (lihat `nusa_tulis_pecah` di runtime).
        return "nan".into();
    }
    if v.is_infinite() {
        return if v > 0.0 { "inf".into() } else { "-inf".into() };
    }
    // %g: presisi 6 digit bermakna; eksponen ditentukan setelah pembulatan.
    let ilmiah = format!("{:.5e}", v);
    let (mantissa, eksp) = ilmiah.split_once('e').unwrap_or((&ilmiah, "0"));
    let pangkat: i32 = eksp.parse().unwrap_or(0);
    if !(-4..6).contains(&pangkat) {
        let m = mantissa.trim_end_matches('0').trim_end_matches('.');
        format!(
            "{}e{}{:02}",
            m,
            if pangkat < 0 { "-" } else { "+" },
            pangkat.abs()
        )
    } else {
        let desimal = (5 - pangkat).max(0) as usize;
        let s = format!("{:.*}", desimal, v);
        if s.contains('.') {
            s.trim_end_matches('0').trim_end_matches('.').to_string()
        } else {
            s
        }
    }
}

#[cfg(test)]
mod tests {
    use super::fmt_pecah;

    #[test]
    fn pecah_seperti_printf_g() {
        let kasus: &[(f64, &str)] = &[
            (12.0, "12"),
            (0.5, "0.5"),
            (1.23456789, "1.23457"),
            (1e6, "1e+06"),
            (123456.0, "123456"),
            (1234567.0, "1.23457e+06"),
            (999999.5, "1e+06"),
            (0.0001, "0.0001"),
            (0.00001234, "1.234e-05"),
            (-2.5, "-2.5"),
            (100.0, "100"),
            (9.9999999, "10"),
            (f64::INFINITY, "inf"),
            (-0.0, "-0"),
            (0.000099999999, "0.0001"),
            (1e-300, "1e-300"),
            (5e-324, "4.94066e-324"),
            (1.7976931348623157e308, "1.79769e+308"),
            (0.1 + 0.2, "0.3"),
            (2.0 / 3.0, "0.666667"),
            (1e5, "100000"),
            (99999.95, "99999.9"),
            (9.99995e-5, "9.99995e-05"),
        ];
        for (v, harap) in kasus {
            assert_eq!(fmt_pecah(*v), *harap, "untuk {}", v);
        }
    }
}
