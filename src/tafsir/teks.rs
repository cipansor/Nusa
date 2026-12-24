//! Nilai `teks` penafsir: potongan dari penyangga byte bersama.
//!
//! Isi teks tidak pernah berubah, jadi salinan dan potongan cukup berbagi
//! penyangganya: `s[a..b]` O(1). Sambungan memakai ruang kosong di ujung
//! penyangga bila teksnya memang berakhir di sana; teks lain yang berbagi
//! penyangga itu tidak terpengaruh karena hanya melihat byte yang lebih awal.
//! Ruang kosong itu selalu sebanding panjang isinya, sehingga `n` kali
//! `s += x` (atau `s = x + s`) memakan waktu sebanding panjang hasilnya,
//! bukan kuadratnya. Runtime biner (`nusa_teks_sambung`) memakai aturan yang
//! sama.

use std::cell::{Ref, RefCell};
use std::rc::Rc;

/// Ruang tambahan terkecil penyangga baru, supaya teks pendek yang tumbuh
/// huruf demi huruf tidak dialokasikan ulang terus.
const RUANG_MIN: usize = 16;

struct Penyangga {
    /// Byte `awal..` adalah isi; `..awal` ruang kosong di depan.
    isi: Vec<u8>,
    awal: usize,
    /// Dibuat dengan ruang di depan/belakang: penyangga penggantinya juga.
    depan: bool,
    belakang: bool,
}

#[derive(Clone)]
pub(crate) struct Teks {
    buf: Rc<RefCell<Penyangga>>,
    mulai: usize,
    panjang: usize,
}

impl Teks {
    pub fn dari(isi: Vec<u8>) -> Teks {
        Teks {
            mulai: 0,
            panjang: isi.len(),
            buf: Rc::new(RefCell::new(Penyangga {
                isi,
                awal: 0,
                depan: false,
                belakang: false,
            })),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.panjang
    }

    pub fn byte(&self) -> Ref<'_, [u8]> {
        Ref::map(self.buf.borrow(), |p| {
            p.isi
                .get(self.mulai..self.mulai + self.panjang)
                .unwrap_or(&[])
        })
    }

    pub fn ke(&self, i: usize) -> u8 {
        self.byte().get(i).copied().unwrap_or(0)
    }

    /// Potongan `a..b`; pemanggil sudah memastikan `a <= b <= panjang`.
    pub fn potong(&self, a: usize, b: usize) -> Teks {
        Teks {
            buf: self.buf.clone(),
            mulai: self.mulai + a,
            panjang: b - a,
        }
    }

    /// `self + lain` beserta banyaknya byte yang disalin; `None` bila
    /// memori habis.
    pub fn sambung(&self, lain: &Teks) -> Option<(Teks, usize)> {
        if lain.panjang == 0 {
            return Some((self.clone(), 0));
        }
        if self.panjang == 0 {
            return Some((lain.clone(), 0));
        }
        let panjang = self.panjang.checked_add(lain.panjang)?;
        let sama = Rc::ptr_eq(&self.buf, &lain.buf);
        let akhir = self.mulai + self.panjang;
        {
            let mut p = self.buf.borrow_mut();
            if akhir == p.isi.len() && p.isi.capacity() - akhir >= lain.panjang {
                if sama {
                    p.isi
                        .extend_from_within(lain.mulai..lain.mulai + lain.panjang);
                } else {
                    p.isi.extend_from_slice(&lain.byte());
                }
                let t = Teks {
                    buf: self.buf.clone(),
                    mulai: self.mulai,
                    panjang,
                };
                return Some((t, lain.panjang));
            }
        }
        {
            let mut p = lain.buf.borrow_mut();
            if lain.mulai == p.awal && p.awal >= self.panjang {
                let mulai = p.awal - self.panjang;
                if sama {
                    p.isi.copy_within(self.mulai..akhir, mulai);
                } else {
                    p.isi[mulai..mulai + self.panjang].copy_from_slice(&self.byte());
                }
                p.awal = mulai;
                let t = Teks {
                    buf: lain.buf.clone(),
                    mulai,
                    panjang,
                };
                return Some((t, self.panjang));
            }
        }
        // Penyangga baru: ruang kosong di sisi teks yang lebih pendek, dan di
        // sisi lain bila teks yang panjang pernah tumbuh ke sana juga
        // (`s = "(" + s + ")"` tumbuh ke dua arah).
        let (depan, belakang) = if self.panjang >= lain.panjang {
            let p = self.buf.borrow();
            (p.depan && self.mulai == p.awal, true)
        } else {
            let p = lain.buf.borrow();
            (true, p.belakang && lain.mulai + lain.panjang == p.isi.len())
        };
        let ruang = panjang.max(RUANG_MIN);
        let awal = if depan { ruang } else { 0 };
        let total = awal
            .checked_add(panjang)?
            .checked_add(if belakang { ruang } else { 0 })?;
        let mut isi = Vec::new();
        isi.try_reserve_exact(total).ok()?;
        isi.resize(awal, 0);
        isi.extend_from_slice(&self.byte());
        isi.extend_from_slice(&lain.byte());
        let t = Teks {
            buf: Rc::new(RefCell::new(Penyangga {
                isi,
                awal,
                depan,
                belakang,
            })),
            mulai: awal,
            panjang,
        };
        Some((t, panjang))
    }
}

impl PartialEq for Teks {
    fn eq(&self, lain: &Teks) -> bool {
        self.panjang == lain.panjang && *self.byte() == *lain.byte()
    }
}

impl PartialOrd for Teks {
    fn partial_cmp(&self, lain: &Teks) -> Option<std::cmp::Ordering> {
        self.byte().partial_cmp(&*lain.byte())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn t(s: &str) -> Teks {
        Teks::dari(s.as_bytes().to_vec())
    }

    fn sambung(a: &Teks, b: &Teks) -> Teks {
        a.sambung(b).unwrap().0
    }

    #[test]
    fn teks_lain_tidak_terpengaruh_sambungan() {
        let a = sambung(&t("ab"), &t("cd"));
        let b = sambung(&a, &t("X"));
        let c = sambung(&a, &t("Y"));
        let d = sambung(&t("P"), &a);
        let e = sambung(&t("Q"), &a);
        for (x, harap) in [(&a, "abcd"), (&b, "abcdX"), (&c, "abcdY")] {
            assert_eq!(&*x.byte(), harap.as_bytes());
        }
        assert_eq!(&*d.byte(), b"Pabcd");
        assert_eq!(&*e.byte(), b"Qabcd");
        let p = b.potong(1, 4);
        let q = sambung(&p, &p);
        assert_eq!(&*q.byte(), b"bcdbcd");
        assert_eq!(&*b.byte(), b"abcdX");
    }

    /// Byte yang disalin sebanding panjang hasil, apa pun arah tumbuhnya.
    #[test]
    fn sambungan_berulang_linear() {
        let x = t("x");
        type Pola<'a> = &'a dyn Fn(&Teks) -> Vec<(Teks, usize)>;
        let pola: [Pola; 4] = [
            &|s| vec![s.sambung(&x).unwrap()],
            &|s| vec![x.sambung(s).unwrap()],
            &|s| {
                let a = x.sambung(s).unwrap();
                let b = a.0.sambung(&x).unwrap();
                vec![a, b]
            },
            &|s| {
                let a = s.sambung(&x).unwrap();
                let b = x.sambung(&a.0).unwrap();
                vec![a, b]
            },
        ];
        for (i, langkah) in pola.iter().enumerate() {
            let mut s = t("");
            let mut salin = 0;
            for _ in 0..20_000 {
                for (h, n) in langkah(&s) {
                    s = h;
                    salin += n;
                }
            }
            assert!(
                salin < 8 * s.len(),
                "pola {}: {} byte disalin untuk {} byte",
                i,
                salin,
                s.len()
            );
        }
    }
}
