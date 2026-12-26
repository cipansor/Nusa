//! Model `teks`: panjangnya, dan apakah isinya sebuah bilangan.
//!
//! Isi teks sendiri tidak dimodelkan. Sebagai gantinya setiap nilai teks
//! punya *identitas*, simbol bulat di `Nl::term`, yang ikut disalin bersama
//! nilainya. Tiga fungsi SMT tak tertafsir bekerja atas identitas itu, jadi
//! `jika s.bisa_bil() { s sebagai bil }` terbukti aman selama kedua `s` nilai
//! yang sama. Dua teks berbeda tidak boleh berbagi identitas; teks yang
//! asalnya tidak dikenal mendapat identitas segar.

use super::*;
use crate::pustaka::{self, Pustaka};

/// `[+-]?angka+`.
const BILANGAN: &str = "teks.bilangan";
/// Nilai matematis teks yang memenuhi [`BILANGAN`].
const NILAI: &str = "teks.nilai";
/// Dapat dibaca sebagai `pecah`; setiap [`BILANGAN`] juga dapat.
const PECAHAN: &str = "teks.pecahan";

impl Vc<'_> {
    /// Teks baru yang tidak dikenal isinya.
    pub(super) fn teks_nl(&mut self, panjang: String) -> Nl {
        Nl {
            term: self.segar("teks", &Ty::Teks),
            ty: Ty::Teks,
            panjang: Some(panjang),
            rentang: None,
        }
    }

    pub(super) fn literal_teks(&mut self, t: &str) -> Nl {
        let nl = self.teks_nl(t.len().to_string());
        if pustaka::bisa_pecah(t.as_bytes()) {
            self.deklarasi_teks();
            self.skrip
                .push_str(&format!("(assert ({} {}))\n", PECAHAN, nl.term));
        }
        // Nilai sebesar ini sudah di luar semua tipe; angkanya boleh terjepit.
        match pustaka::baca_bulat(t.as_bytes()) {
            Some(n) if n.unsigned_abs() < 1 << 100 => {
                self.skrip.push_str(&format!(
                    "(assert (and ({} {id}) (= ({} {id}) {})))\n",
                    BILANGAN,
                    NILAI,
                    num(n),
                    id = nl.term
                ));
            }
            _ => {}
        }
        nl
    }

    /// `<bilangan bulat> sebagai teks`: isinya bilangan itu, tidak kosong.
    pub(super) fn teks_dari_angka(&mut self, x: &Nl) -> Nl {
        self.deklarasi_teks();
        let panjang = self.segar("teks_panjang", &Ty::Bil);
        let nl = self.teks_nl(panjang.clone());
        self.skrip.push_str(&format!(
            "(assert (and (<= 1 {} 20) ({} {id}) (= ({} {id}) {})))\n",
            panjang,
            BILANGAN,
            NILAI,
            x.term,
            id = nl.term
        ));
        nl
    }

    fn deklarasi_teks(&mut self) {
        if self.fungsi_smt.insert(BILANGAN.into()) {
            for (f, hasil) in [(BILANGAN, "Bool"), (NILAI, "Int"), (PECAHAN, "Bool")] {
                self.skrip
                    .push_str(&format!("(declare-fun {} (Int) {})\n", f, hasil));
            }
        }
    }

    /// Identitas nilai teks. Lewat rujukan isinya tidak dilacak.
    fn identitas(&mut self, x: &Nl) -> String {
        self.deklarasi_teks();
        if x.ty == Ty::Teks {
            return x.term.clone();
        }
        self.segar("teks", &Ty::Teks)
    }

    fn syarat_bulat(id: &str, ty: &Ty) -> String {
        let (lo, hi) = batas128(ty);
        format!(
            "(and ({b} {id}) (<= {lo} ({n} {id})) (<= ({n} {id}) {hi}))",
            b = BILANGAN,
            n = NILAI,
            lo = num(lo),
            hi = num(hi)
        )
    }

    fn syarat_pecah(&mut self, id: &str) -> String {
        self.skrip.push_str(&format!(
            "(assert (=> ({BILANGAN} {id}) ({PECAHAN} {id})))\n"
        ));
        format!("({} {})", PECAHAN, id)
    }

    /// `teks sebagai <bilangan>`.
    pub(super) fn teks_ke_angka(&mut self, x: &Nl, ty: &Ty, baris: u32, j: &mut Jalur) -> Nl {
        let id = self.identitas(x);
        let syarat = match ty {
            Ty::Pecah => self.syarat_pecah(&id),
            _ => Self::syarat_bulat(&id, ty),
        };
        if !self.spek {
            let pc = j.pc.clone();
            self.tugas(
                format!(
                    "teks berisi bilangan yang muat saat `sebagai {}`",
                    ty.sebutan()
                ),
                baris,
                syarat.clone(),
                &pc,
            );
            // Selalu diperiksa saat jalan, jadi sesudahnya pasti benar.
            j.pc.push(syarat);
        }
        if *ty == Ty::Pecah {
            return self.buram("pecah", ty);
        }
        let nilai = format!("({} {})", NILAI, id);
        Nl {
            term: self.definisi("nilai_teks", ty, nilai),
            ty: ty.clone(),
            panjang: None,
            rentang: (!self.spek).then(|| batas128(ty)),
        }
    }

    pub(super) fn pustaka(&mut self, f: Pustaka, args: &[Expr], j: &mut Jalur) -> Nl {
        let mut nilai: Vec<Nl> = args.iter().map(|a| self.eks(a, j)).collect();
        match (f, nilai.as_mut_slice()) {
            (Pustaka::Cari, [s, q]) => {
                self.lengkapi_panjang(s, j);
                let (n, m) = (self.panj(s.clone()), self.panjang_bagian(q, j));
                let hasil = self.buram("cari", &Ty::Bil);
                j.pc.push(format!(
                    "(or (= {r} (- 1)) (and (<= 0 {r}) (<= (+ {r} {m}) {n})))",
                    r = hasil.term
                ));
                hasil
            }
            (Pustaka::BisaBil, [s]) => {
                let id = self.identitas(s);
                Self::logika(Self::syarat_bulat(&id, &Ty::Bil))
            }
            (Pustaka::BisaPecah, [s]) => {
                let id = self.identitas(s);
                Self::logika(self.syarat_pecah(&id))
            }
            _ => self.buram(f.nama(), &f.hasil()),
        }
    }

    fn logika(term: String) -> Nl {
        Nl {
            term,
            ty: Ty::Log,
            panjang: None,
            rentang: None,
        }
    }

    /// Panjang operan sambungan atau argumen pustaka: `huruf` satu byte.
    pub(super) fn panjang_bagian(&mut self, n: &Nl, j: &mut Jalur) -> String {
        if n.ty == Ty::Huruf {
            return "1".into();
        }
        let mut n = n.clone();
        self.lengkapi_panjang(&mut n, j);
        self.panj(n)
    }
}
