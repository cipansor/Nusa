//! Model `teks`: panjangnya, dan apakah isinya sebuah bilangan.
//!
//! Isi teks sendiri tidak dimodelkan. Sebagai gantinya setiap nilai teks
//! punya *identitas*, simbol bulat di `Nl::term`, yang ikut disalin bersama
//! nilainya. Tiga fungsi SMT tak tertafsir bekerja atas identitas itu, jadi
//! `jika s.bisa_bil() { s sebagai bil }` terbukti aman selama kedua `s` nilai
//! yang sama. Teks yang asalnya tidak dikenal mendapat identitas segar.
//!
//! Setiap fakta harus benar bila identitas diartikan sebagai nomor isinya:
//! dua teks beridentitas sama persis bila isinya sama. Karena itu `a == b`
//! adalah kesamaan identitasnya.

use super::*;
use crate::pustaka::{self, Pustaka};

/// `[+-]?angka+`.
const BILANGAN: &str = "teks.bilangan";
/// Nilai matematis teks yang memenuhi [`BILANGAN`].
const NILAI: &str = "teks.nilai";
/// Dapat dibaca sebagai `pecah`; setiap [`BILANGAN`] juga dapat.
const PECAHAN: &str = "teks.pecahan";
const PANJANG: &str = "teks.panjang";
/// Nomor literal; dua literal berbeda isinya berbeda.
const LITERAL: &str = "teks.literal";

impl<'a> Vc<'a> {
    /// Teks baru yang tidak dikenal isinya.
    pub(super) fn teks_nl(&mut self, panjang: String) -> Nl {
        Nl::baru(self.segar("teks", &Ty::Teks), Ty::Teks).berpanjang(Some(panjang))
    }

    /// `(teks.panjang id)`.
    pub(super) fn panjang_isi(&mut self, id: &str) -> String {
        let f = self.fungsi_smt(PANJANG.into(), &["Int"], "Int");
        format!("({f} {id})")
    }

    /// Catat bahwa panjang yang diketahui dari `n` adalah panjang isinya,
    /// supaya masih diketahui setelah `n` disimpan di dalam nilai lain.
    pub(super) fn tautkan_panjang(&mut self, n: &Nl) {
        let (Ty::Teks, Some(l)) = (&n.ty, &n.panjang) else {
            return;
        };
        let isi = self.panjang_isi(&n.term);
        if *l != isi && self.model.sekali(format!("{isi} {l}")) {
            self.skrip.push_str(&format!("(assert (= {isi} {l}))\n"));
        }
    }

    pub(super) fn literal_teks(&mut self, t: &str) -> Nl {
        let panjang = Some(t.len().to_string());
        // Suku SMT tidak pernah diawali kutip.
        let kunci = format!("\"{t}");
        if let Some(id) = self.atom_suku.get(&kunci) {
            return Nl::baru(id.clone(), Ty::Teks).berpanjang(panjang);
        }
        let nl = self.teks_nl(t.len().to_string());
        let nomor = self.atom_suku.len();
        self.atom_suku.insert(kunci, nl.term.clone());
        self.model.catat_pasti(&nl.term);
        let f = self.fungsi_smt(LITERAL.into(), &["Int"], "Int");
        self.skrip
            .push_str(&format!("(assert (= ({f} {}) {nomor}))\n", nl.term));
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
        let nilai = self.definisi("nilai_teks", ty, nilai);
        Nl::baru(nilai, ty.clone()).berentang(match self.spek {
            true => Some(TAK_BERBATAS),
            false => Some(batas128(ty)),
        })
    }

    pub(super) fn pustaka(&mut self, f: Pustaka, args: &'a [Expr], j: &mut Jalur) -> Nl {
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
        Nl::baru(term, Ty::Log)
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
