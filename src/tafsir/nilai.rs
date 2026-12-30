//! Model nilai penafsir.
//!
//! Semua bilangan bulat (termasuk `huruf`, `nat`, dan `log` hasil konversi)
//! disimpan sebagai pola bit `i64`; tipe statis dari pemeriksa yang
//! menentukan cara menafsirkannya. Wadah (`[T; N]`, `[T]`, `Daftar<T>`)
//! berbagi penyimpanan lewat `Rc<RefCell<..>>`; semantik salin larik tetap
//! diwujudkan oleh [`salin`] pada saat pengikatan, penugasan, dan
//! pemanggilan, persis seperti pada hasil kompilasi LLVM.
//!
//! Muatan tipe rekursif disimpan sebagai [`Nilai::Kotak`], jadi memindahkan
//! atau merujuknya tidak bergantung pada besar strukturnya. [`Sel`] dan
//! [`Wadah`] dibongkar tanpa rekursi: senarai sejuta simpul tidak menghabiskan
//! tumpukan saat dilepas.

use super::kode::Kode;
use super::peta::Peta;
pub(crate) use super::teks::Teks;
use std::cell::RefCell;
use std::ops::Deref;
use std::rc::Rc;

/// Sel variabel. Pinjaman `&x` menunjuk sel yang sama.
#[derive(Clone)]
pub(crate) struct Sel(Rc<RefCell<Nilai>>);

/// Penyimpanan elemen wadah.
#[derive(Clone)]
pub(crate) struct Wadah(Rc<RefCell<Vec<Nilai>>>);

/// Nilai fungsi: kode dan tangkapannya, yang tidak pernah berubah. Salinannya
/// berbagi isi yang sama.
#[derive(Clone)]
pub(crate) struct NilaiFungsi(Rc<IsiFungsi>);

pub(crate) struct IsiFungsi {
    pub kode: Rc<Kode>,
    pub fungsi: u32,
    pub tangkapan: Box<[Nilai]>,
}

impl NilaiFungsi {
    pub fn baru(kode: Rc<Kode>, fungsi: u32, tangkapan: Box<[Nilai]>) -> NilaiFungsi {
        NilaiFungsi(Rc::new(IsiFungsi {
            kode,
            fungsi,
            tangkapan,
        }))
    }

    /// Tangkapannya, bila tidak ada pemegang lain.
    fn sendiri(&mut self) -> Option<&mut [Nilai]> {
        Rc::get_mut(&mut self.0).map(|f| &mut *f.tangkapan)
    }
}

impl Deref for NilaiFungsi {
    type Target = IsiFungsi;
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl Sel {
    /// Isinya, bila tidak ada pemegang lain.
    fn sendiri(&mut self) -> Option<&mut Nilai> {
        Rc::get_mut(&mut self.0).map(RefCell::get_mut)
    }
}

impl Wadah {
    /// Isinya, bila tidak ada pemegang lain.
    fn sendiri(&mut self) -> Option<&mut Vec<Nilai>> {
        Rc::get_mut(&mut self.0).map(RefCell::get_mut)
    }
}

impl Deref for Sel {
    type Target = RefCell<Nilai>;
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl Deref for Wadah {
    type Target = RefCell<Vec<Nilai>>;
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl Sel {
    #[inline(never)]
    fn pemegang_terakhir(&mut self) {
        if let Some(isi) = self.sendiri().filter(|v| berisi(v)) {
            bongkar(std::slice::from_mut(isi));
        }
    }
}

impl Wadah {
    #[inline(never)]
    fn pemegang_terakhir(&mut self) {
        if let Some(isi) = self.bertingkat() {
            bongkar(isi);
        }
    }

    /// Elemennya, bila tidak ada pemegang lain dan mungkin memegang nilai
    /// lain. Semuanya bertipe sama: cukup lihat yang pertama (`Kosong` hanya
    /// lubang di `Peta`).
    fn bertingkat(&mut self) -> Option<&mut [Nilai]> {
        let isi = self.sendiri().map(|v| v.as_mut_slice());
        isi.filter(|v| {
            let mut isi = v.iter().filter(|x| !matches!(x, Nilai::Kosong));
            isi.next().is_some_and(bukan_skalar)
        })
    }
}

// Pegangan dilepas di hampir setiap langkah penafsir, jadi yang bukan terakhir
// cukup satu perbandingan.
impl Drop for Sel {
    #[inline]
    fn drop(&mut self) {
        if Rc::strong_count(&self.0) == 1 {
            self.pemegang_terakhir();
        }
    }
}

impl Drop for Wadah {
    #[inline]
    fn drop(&mut self) {
        if Rc::strong_count(&self.0) == 1 {
            self.pemegang_terakhir();
        }
    }
}

impl Drop for NilaiFungsi {
    #[inline]
    fn drop(&mut self) {
        // Closure dapat menangkap closure lain, sepanjang apa pun rantainya.
        if let Some(isi) = self.sendiri() {
            if isi.iter().any(berisi) {
                bongkar(isi);
            }
        }
    }
}

/// Nilai yang memegang nilai lain.
fn berisi(v: &Nilai) -> bool {
    match v {
        Nilai::Fungsi(f) => !f.tangkapan.is_empty(),
        Nilai::Varian { muatan, .. } => muatan.is_some(),
        v => bukan_skalar(v),
    }
}

/// Tipenya mungkin memegang nilai lain (varian lain dari enumerasi yang sama
/// boleh bermuatan).
fn bukan_skalar(v: &Nilai) -> bool {
    !matches!(
        v,
        Nilai::Bulat(_) | Nilai::Pecah(_) | Nilai::Log(_) | Nilai::Teks(_) | Nilai::Kosong
    )
}

/// Lepaskan `isi` beserta semua yang hanya dipegang olehnya, sedalam apa pun,
/// tanpa rekursi: setiap nilai dikeluarkan dari pemegangnya sebelum
/// pemegangnya dilepas.
fn bongkar(isi: &mut [Nilai]) {
    let mut antre = Vec::new();
    for v in isi {
        keluarkan_isi(v, &mut antre);
    }
    while let Some(mut v) = antre.pop() {
        keluarkan_isi(&mut v, &mut antre);
    }
}

/// Pindahkan nilai-nilai di dalam `v` yang masih memegang nilai lain ke
/// `antre`.
fn keluarkan_isi(v: &mut Nilai, antre: &mut Vec<Nilai>) {
    let isi: Option<&mut [Nilai]> = match v {
        Nilai::Kotak(c) | Nilai::Ref(c) => c.sendiri().map(std::slice::from_mut),
        Nilai::RefTempat(t) => t.akar.sendiri().map(std::slice::from_mut),
        Nilai::Larik(d) | Nilai::Daftar(d) | Nilai::Irisan { data: d, .. } => d.bertingkat(),
        Nilai::Peta(p) => p.sendiri().and_then(Wadah::bertingkat),
        Nilai::Fungsi(f) => f.sendiri(),
        Nilai::Struk { medan: isi, .. }
        | Nilai::Varian {
            muatan: Some(isi), ..
        } => Rc::get_mut(isi).map(|v| v.as_mut_slice()),
        _ => None,
    };
    for x in isi.into_iter().flatten().filter(|x| berisi(x)) {
        antre.push(std::mem::replace(x, Nilai::Kosong));
    }
}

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
    /// `Peta<K, V>` atau `Himpunan<T>`.
    Peta(Peta),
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
    /// Penyimpanan tersendiri. Di slot bingkai: variabel yang sudah dipinjam.
    /// Di muatan varian: muatan yang dikotakkan
    /// ([`crate::analisis::Sema::dikotakkan`]). Tidak pernah keluar sebagai
    /// nilai program.
    Kotak(Sel),
    Fungsi(NilaiFungsi),
    Kosong,
}

#[derive(Clone)]
pub(crate) enum Proyeksi {
    Medan(usize),
    /// Elemen, atau nilai `Peta` di letak itu.
    Indeks(i64),
    /// Muatan ke-sekian dari varian yang sedang tersimpan.
    Muatan(usize),
}

#[derive(Clone)]
pub(crate) struct TempatRef {
    pub akar: Sel,
    pub proyeksi: Vec<Proyeksi>,
}

impl TempatRef {
    /// Tempat ini sebagai nilai pinjaman.
    pub fn rujukan(self) -> Nilai {
        match self.proyeksi.is_empty() {
            true => Nilai::Ref(self.akar),
            false => Nilai::RefTempat(self),
        }
    }
}

pub(crate) fn sel(v: Nilai) -> Sel {
    Sel(Rc::new(RefCell::new(v)))
}

pub(crate) fn wadah(v: Vec<Nilai>) -> Wadah {
    Wadah(Rc::new(RefCell::new(v)))
}

/// Larik tetap, struk, dan varian disalin dalam saat menjadi nilai baru.
/// Rujukan, irisan, daftar, dan muatan berkotak tetap berbagi (daftar dan
/// kotak berpindah pemilik, irisan dan rujukan memang pandangan ke
/// penyimpanan lain).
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
        Nilai::Larik(d) => match d.sendiri() {
            Some(isi) => {
                // Semua elemen bertipe sama: cukup lihat yang pertama.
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
