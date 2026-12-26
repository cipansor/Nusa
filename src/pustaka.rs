//! Pustaka teks: metode `teks` dan `Daftar<teks>` yang disediakan bahasa.
//!
//! Tabel di sini dipakai semua tahap, jadi pemeriksa, penafsir, biner, dan
//! verifier selalu sepakat soal nama, argumen, dan tipe hasilnya. Isinya
//! ditulis dua kali: di sini untuk penafsir dan di `runtime/nusa_rt.c` untuk
//! biner, dengan algoritma yang sama. Semuanya linear terhadap panjang
//! teksnya, apa pun isinya.

use crate::sintaks::ast::Ty;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pustaka {
    /// Posisi kemunculan pertama, atau -1.
    Cari,
    /// Bagian-bagian di antara pembatas.
    Pisah,
    /// Baris-baris tanpa `\n` atau `\r\n` penutupnya.
    Baris,
    /// Ganti semua kemunculan.
    Ganti,
    /// Sambung semua teks dengan sela di antaranya.
    Gabung,
    /// Apakah `s sebagai bil` akan berhasil.
    BisaBil,
    /// Apakah `s sebagai pecah` akan berhasil.
    BisaPecah,
}

impl Pustaka {
    pub const SEMUA: [Pustaka; 7] = [
        Pustaka::Cari,
        Pustaka::Pisah,
        Pustaka::Baris,
        Pustaka::Ganti,
        Pustaka::Gabung,
        Pustaka::BisaBil,
        Pustaka::BisaPecah,
    ];

    pub fn nama(self) -> &'static str {
        match self {
            Pustaka::Cari => "cari",
            Pustaka::Pisah => "pisah",
            Pustaka::Baris => "baris",
            Pustaka::Ganti => "ganti",
            Pustaka::Gabung => "gabung",
            Pustaka::BisaBil => "bisa_bil",
            Pustaka::BisaPecah => "bisa_pecah",
        }
    }

    pub fn dari_nama(nama: &str) -> Option<Pustaka> {
        Self::SEMUA.into_iter().find(|p| p.nama() == nama)
    }

    /// Nama argumen sesudah penerimanya. Semuanya `teks` (atau `huruf`).
    pub fn argumen(self) -> &'static [&'static str] {
        match self {
            Pustaka::Cari => &["isi"],
            Pustaka::Pisah => &["batas"],
            Pustaka::Ganti => &["lama", "baru"],
            Pustaka::Gabung => &["sela"],
            Pustaka::Baris | Pustaka::BisaBil | Pustaka::BisaPecah => &[],
        }
    }

    pub fn hasil(self) -> Ty {
        match self {
            Pustaka::Cari => Ty::Bil,
            Pustaka::Pisah | Pustaka::Baris => Ty::Daftar(Box::new(Ty::Teks)),
            Pustaka::Ganti | Pustaka::Gabung => Ty::Teks,
            Pustaka::BisaBil | Pustaka::BisaPecah => Ty::Log,
        }
    }

    /// `t` (tanpa rujukan) boleh menjadi penerimanya.
    pub fn menerima(self, t: &Ty) -> bool {
        match (self, t) {
            (Pustaka::Gabung, Ty::Daftar(d) | Ty::Array(d, _) | Ty::Irisan(d)) => **d == Ty::Teks,
            (Pustaka::Gabung, _) => false,
            (_, t) => *t == Ty::Teks,
        }
    }

    /// Contoh pemakaian untuk pesan galat, mis. `s.ganti(lama, baru)`.
    pub fn contoh(self) -> String {
        let penerima = if self == Pustaka::Gabung { "d" } else { "s" };
        format!(
            "{}.{}({})",
            penerima,
            self.nama(),
            self.argumen().join(", ")
        )
    }
}

/// Posisi byte `c` pertama di `h`. Dibandingkan per blok supaya kompiler
/// dapat memakai instruksi vektor.
pub(crate) fn posisi_byte(h: &[u8], c: u8) -> Option<usize> {
    const BLOK: usize = 32;
    let mut awal = 0;
    for blok in h.chunks(BLOK) {
        if blok.iter().fold(false, |ada, &b| ada | (b == c)) {
            return blok.iter().position(|&b| b == c).map(|i| awal + i);
        }
        awal += blok.len();
    }
    None
}

/// Pola yang siap dicari berkali-kali.
///
/// Algoritma *two-way* (Crochemore dan Perrin): waktu linear untuk pola dan
/// teks apa pun, tanpa memori tambahan. Pencarian naif memerlukan waktu
/// kuadratis untuk teks seperti `aaaa…a` dengan pola `aaa…ab`.
pub struct Pola<'a> {
    q: &'a [u8],
    /// Awal paruh kanan pada faktorisasi kritis.
    kanan: usize,
    /// Geseran setelah paruh kanan cocok tetapi paruh kirinya tidak.
    geser: usize,
    /// Awalan yang sudah pasti cocok setelah geseran itu (pola berperiode).
    ingat: usize,
}

impl<'a> Pola<'a> {
    /// `q` tidak boleh kosong.
    pub fn baru(q: &'a [u8]) -> Pola<'a> {
        let (k1, p1) = Self::akhiran_maks(q, false);
        let (k2, p2) = Self::akhiran_maks(q, true);
        let (kanan, periode) = if k2 > k1 { (k2, p2) } else { (k1, p1) };
        let berperiode = kanan + periode <= q.len() && q[..kanan] == q[periode..periode + kanan];
        let (geser, ingat) = if berperiode {
            (periode, q.len() - periode)
        } else {
            (kanan.max(q.len() - kanan + 1), 0)
        };
        Pola {
            q,
            kanan,
            geser,
            ingat,
        }
    }

    /// Awal akhiran terbesar menurut urutan byte (atau kebalikannya) beserta
    /// periodenya.
    fn akhiran_maks(q: &[u8], balik: bool) -> (usize, usize) {
        let (mut i, mut j, mut k, mut p) = (0usize, 1usize, 0usize, 1usize);
        while j + k < q.len() {
            let (a, b) = (q[i + k], q[j + k]);
            if a == b {
                if k + 1 == p {
                    j += p;
                    k = 0;
                } else {
                    k += 1;
                }
            } else if (a > b) != balik {
                j += k + 1;
                k = 0;
                p = j - i;
            } else {
                i = j;
                j += 1;
                k = 0;
                p = 1;
            }
        }
        (i, p)
    }

    pub fn panjang(&self) -> usize {
        self.q.len()
    }

    /// Kemunculan pertama di `h` yang mulai pada `dari` atau sesudahnya.
    pub fn cari(&self, h: &[u8], dari: usize) -> Option<usize> {
        let (q, m) = (self.q, self.q.len());
        let mut pos = dari;
        let mut ingat = 0;
        loop {
            if h.len() < pos + m {
                return None;
            }
            if ingat == 0 {
                // Lompat ke tempat byte pertama paruh kanan cocok.
                let ujung = h.len() - m + self.kanan + 1;
                pos += posisi_byte(&h[pos + self.kanan..ujung], q[self.kanan])?;
            }
            let mut k = self.kanan.max(ingat);
            while k < m && q[k] == h[pos + k] {
                k += 1;
            }
            if k < m {
                pos += k - self.kanan + 1;
                ingat = 0;
                continue;
            }
            k = self.kanan;
            while k > ingat && q[k - 1] == h[pos + k - 1] {
                k -= 1;
            }
            if k <= ingat {
                return Some(pos);
            }
            pos += self.geser;
            ingat = self.ingat;
        }
    }
}

/// Posisi `q` pertama di `h`; pola kosong selalu ditemukan di awal.
pub fn cari(h: &[u8], q: &[u8]) -> Option<usize> {
    if q.is_empty() {
        return Some(0);
    }
    Pola::baru(q).cari(h, 0)
}

/// Baca `[+-]?angka+`. Nilai yang tidak muat di `i128` dijepit: tetap jauh di
/// luar semua tipe bilangan Nusa.
pub fn baca_bulat(s: &[u8]) -> Option<i128> {
    let (negatif, angka) = match s {
        [b'-', sisa @ ..] => (true, sisa),
        [b'+', sisa @ ..] => (false, sisa),
        _ => (false, s),
    };
    if angka.is_empty() || !angka.iter().all(u8::is_ascii_digit) {
        return None;
    }
    let n = angka.iter().fold(0i128, |n, c| {
        n.saturating_mul(10).saturating_add((c - b'0') as i128)
    });
    Some(if negatif { -n } else { n })
}

/// Bagian-bagian `[+-]?angka+(.angka+)?([eE][+-]?angka+)?`.
struct Pecahan<'a> {
    negatif: bool,
    bulat: &'a [u8],
    pecahan: &'a [u8],
    pangkat_negatif: bool,
    pangkat: &'a [u8],
}

fn urai_pecah(s: &[u8]) -> Option<Pecahan<'_>> {
    fn tanda(s: &[u8]) -> (bool, &[u8]) {
        match s {
            [b'-', sisa @ ..] => (true, sisa),
            [b'+', sisa @ ..] => (false, sisa),
            _ => (false, s),
        }
    }
    /// Angka di depan (sedikitnya satu) dan sisanya.
    fn angka(s: &[u8]) -> Option<(&[u8], &[u8])> {
        let n = s.iter().take_while(|c| c.is_ascii_digit()).count();
        (n > 0).then(|| s.split_at(n))
    }
    let (negatif, s) = tanda(s);
    let (bulat, s) = angka(s)?;
    let (pecahan, s) = match s {
        [b'.', sisa @ ..] => angka(sisa)?,
        _ => (&[][..], s),
    };
    let (pangkat_negatif, pangkat, s) = match s {
        [b'e' | b'E', sisa @ ..] => {
            let (negatif, sisa) = tanda(sisa);
            let (pangkat, sisa) = angka(sisa)?;
            (negatif, pangkat, sisa)
        }
        _ => (false, &[][..], s),
    };
    s.is_empty().then_some(Pecahan {
        negatif,
        bulat,
        pecahan,
        pangkat_negatif,
        pangkat,
    })
}

/// Baca `[+-]?angka+(.angka+)?([eE][+-]?angka+)?`, dibulatkan ke `f64`
/// terdekat. `inf`, `nan`, dan bentuk lain ditolak.
///
/// Angka bermakna yang menentukan pembulatan tidak lebih dari 768; sisanya
/// cukup diwakili satu angka bukan nol. `str::parse` karena itu hanya melihat
/// teks pendek: versi panjangnya salah untuk pangkat di atas 65535 yang
/// diimbangi nol sebanyak itu.
pub fn baca_pecah(s: &[u8]) -> Option<f64> {
    const BERMAKNA: usize = 800;
    let p = urai_pecah(s)?;
    let mut angka = String::new();
    let mut pangkat = 0i64;
    let mut sisa = false;
    let bagian = [(p.bulat, false), (p.pecahan, true)];
    for (&c, pecahan) in bagian
        .iter()
        .flat_map(|(b, f)| b.iter().map(move |c| (c, *f)))
    {
        let depan = angka.is_empty() && c == b'0';
        if depan || angka.len() < BERMAKNA {
            pangkat -= i64::from(pecahan);
            if !depan {
                angka.push(char::from(c));
            }
        } else {
            sisa |= c != b'0';
            pangkat += i64::from(!pecahan);
        }
    }
    if sisa {
        angka.push('1');
        pangkat -= 1;
    }
    let e = p.pangkat.iter().fold(0i64, |e, c| match e {
        0..=1_000_000_000_000_000 => e * 10 + i64::from(c - b'0'),
        _ => e,
    });
    pangkat += if p.pangkat_negatif { -e } else { e };
    let v = match angka.is_empty() {
        true => 0.0,
        false => format!("{}e{}", angka, pangkat.clamp(-99_999, 99_999))
            .parse()
            .ok()?,
    };
    Some(if p.negatif { -v } else { v })
}

/// Seperti `baca_pecah(s).is_some()`, tanpa menghitung nilainya.
pub fn bisa_pecah(s: &[u8]) -> bool {
    urai_pecah(s).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn naif(h: &[u8], q: &[u8], dari: usize) -> Option<usize> {
        (dari..=h.len().checked_sub(q.len())?).find(|&i| &h[i..i + q.len()] == q)
    }

    /// Semua teks dan pola pendek atas dua huruf: di sinilah periode dan
    /// faktorisasi kritis paling sering salah.
    #[test]
    fn pencarian_sama_dengan_naif() {
        let kata = |n: usize, bit: u32| -> Vec<u8> {
            (0..n).map(|i| b'a' + ((bit >> i) & 1) as u8).collect()
        };
        for m in 1..=7usize {
            for q in 0..1u32 << m {
                let q = kata(m, q);
                let pola = Pola::baru(&q);
                for n in [m, 9, 12] {
                    for h in 0..1u32 << n {
                        let h = kata(n, h);
                        assert_eq!(pola.cari(&h, 0), naif(&h, &q, 0), "{:?} di {:?}", q, h);
                    }
                }
            }
        }
        let h = b"abcabcabcabcabx".repeat(5);
        for a in 0..h.len() {
            for b in a + 1..=h.len() {
                for dari in [0, 1, 7, a] {
                    let q = &h[a..b];
                    assert_eq!(Pola::baru(q).cari(&h, dari), naif(&h, q, dari));
                }
            }
        }
    }

    #[test]
    fn bilangan_dari_teks() {
        for (s, harap) in [
            ("0", Some(0)),
            ("-0", Some(0)),
            ("+42", Some(42)),
            ("-007", Some(-7)),
            ("9223372036854775808", Some(1 << 63)),
            ("", None),
            ("-", None),
            ("+-1", None),
            (" 1", None),
            ("1 ", None),
            ("1_000", None),
            ("0x10", None),
            ("1.0", None),
        ] {
            assert_eq!(baca_bulat(s.as_bytes()), harap, "{:?}", s);
        }
        let raksasa = "9".repeat(100);
        assert_eq!(baca_bulat(raksasa.as_bytes()), Some(i128::MAX));
        for (s, harap) in [
            ("1", Some(1.0)),
            ("-2.50", Some(-2.5)),
            ("+1e3", Some(1000.0)),
            ("12.5E-1", Some(1.25)),
            ("1e999", Some(f64::INFINITY)),
            (".5", None),
            ("5.", None),
            ("1e", None),
            ("1e+", None),
            ("inf", None),
            ("nan", None),
            ("1.5x", None),
            ("", None),
        ] {
            assert_eq!(baca_pecah(s.as_bytes()), harap, "{:?}", s);
            assert_eq!(bisa_pecah(s.as_bytes()), harap.is_some(), "{:?}", s);
        }
        let nol = "0".repeat(100_000);
        let panjang = format!("0.{}1e100000", nol);
        assert_eq!(baca_pecah(panjang.as_bytes()), Some(0.1));
        let panjang = format!("1{}e-100000", nol);
        assert_eq!(baca_pecah(panjang.as_bytes()), Some(1.0));
        assert_eq!(
            baca_pecah(b"-0").map(f64::to_bits),
            Some((-0.0f64).to_bits())
        );
    }

    /// Sama dengan `str::parse` untuk teks yang memang dibacanya dengan benar,
    /// termasuk yang tepat di tengah dua `f64`.
    #[test]
    fn pecah_sama_dengan_pustaka_baku() {
        let mut benih = 1u64;
        let mut acak = || {
            benih ^= benih << 13;
            benih ^= benih >> 7;
            benih ^= benih << 17;
            benih
        };
        for i in 0..3_000 {
            let v = f64::from_bits(acak());
            if !v.is_finite() {
                continue;
            }
            // Desimal persis dari titik tengah `v` dan tetangganya.
            let tengah = format!("{:.1100}", v.abs());
            let kasus = [
                format!("{:e}", v),
                format!("{:.17e}", v),
                format!("{}{}", tengah, i % 10),
                format!("{}.{}", acak(), acak()),
                format!("{}e{}", acak(), (acak() % 700) as i64 - 350),
            ];
            for s in kasus {
                let harap = s.parse::<f64>().ok().map(f64::to_bits);
                assert_eq!(baca_pecah(s.as_bytes()).map(f64::to_bits), harap, "{}", s);
            }
        }
    }
}
