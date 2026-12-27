//! Contoh penyangkal: jawaban Z3 dibaca, lalu ditulis dengan cara Nusa.

/// Nilai yang lebih panjang tidak akan dibaca siapa pun.
const MAKS_TEKS: usize = 2_000;
const MAKS_ISI: usize = 6;

/// Pasangan simbol dan nilainya di `((x_1 5) (y_2 (- 3)))`.
pub(super) fn baca(teks: &str) -> Vec<(&str, &str)> {
    let isi = teks.trim();
    let isi = isi
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or(isi);
    let mut pasangan = Vec::new();
    let mut tingkat = 0i32;
    let mut mulai = 0;
    for (i, c) in isi.char_indices() {
        match c {
            '(' => {
                if tingkat == 0 {
                    mulai = i + 1;
                }
                tingkat += 1;
            }
            ')' => {
                tingkat -= 1;
                if tingkat == 0 {
                    let p = isi[mulai..i].trim().split_once(char::is_whitespace);
                    pasangan.extend(p.map(|(nama, nilai)| (nama, nilai.trim())));
                }
            }
            _ => {}
        }
    }
    pasangan
}

/// `nilai` dari Z3 dalam bentuk yang terbaca: `-3`, `benar`, atau
/// `[0: 5, lainnya: 7]` untuk larik. `None` bila tidak ada artinya bagi
/// pembacanya, mis. nilai yang hanya dikenal Z3.
pub(super) fn tampilkan(nilai: &str) -> Option<String> {
    if nilai.len() > MAKS_TEKS {
        return None;
    }
    let renggang = nilai.replace('(', " ( ").replace(')', " ) ");
    let mut p = Pembaca {
        kata: renggang.split_whitespace(),
        nama: Vec::new(),
    };
    p.nilai().map(|n| n.tulis())
}

#[derive(Clone)]
enum Nilai {
    Satu(String),
    /// Elemen yang disebut, dan nilai semua elemen lainnya.
    Larik(Vec<(String, String)>, String),
}

impl Nilai {
    fn tulis(self) -> String {
        match self {
            Nilai::Satu(s) => s,
            Nilai::Larik(isi, lain) if isi.is_empty() => format!("[semua: {lain}]"),
            Nilai::Larik(mut isi, lain) => {
                isi.sort_by_key(|(i, _)| i.parse::<i128>().unwrap_or(i128::MAX));
                let banyak = isi.len();
                let mut s: Vec<String> = (isi.into_iter().take(MAKS_ISI))
                    .map(|(i, v)| format!("{i}: {v}"))
                    .collect();
                if banyak > MAKS_ISI {
                    s.push("…".into());
                }
                format!("[{}, lainnya: {lain}]", s.join(", "))
            }
        }
    }
}

struct Pembaca<'a> {
    kata: std::str::SplitWhitespace<'a>,
    /// Nilai yang diberi nama dengan `let`.
    nama: Vec<(&'a str, Nilai)>,
}

impl Pembaca<'_> {
    fn harap(&mut self, k: &str) -> Option<()> {
        (self.kata.next()? == k).then_some(())
    }

    fn nilai(&mut self) -> Option<Nilai> {
        let k = self.kata.next()?;
        if k != "(" {
            if let Some((_, n)) = self.nama.iter().rev().find(|(n, _)| *n == k) {
                return Some(n.clone());
            }
            return match k {
                "true" => Some(Nilai::Satu("benar".into())),
                "false" => Some(Nilai::Satu("salah".into())),
                _ if k.parse::<f64>().is_ok() => Some(Nilai::Satu(k.into())),
                _ => None,
            };
        }
        let hasil = match self.kata.next()? {
            "-" => Nilai::Satu(format!("-{}", self.nilai()?.tulis())),
            "store" => {
                let Nilai::Larik(mut isi, lain) = self.nilai()? else {
                    return None;
                };
                let (i, v) = (self.nilai()?.tulis(), self.nilai()?.tulis());
                isi.retain(|(j, _)| *j != i);
                isi.push((i, v));
                Nilai::Larik(isi, lain)
            }
            "let" => {
                self.harap("(")?;
                while self.kata.next()? == "(" {
                    let n = self.kata.next()?;
                    let v = self.nilai()?;
                    self.nama.push((n, v));
                    self.harap(")")?;
                }
                self.nilai()?
            }
            // `((as const <tipe>) nilai)`
            "(" => {
                self.harap("as")?;
                self.harap("const")?;
                let mut dalam = 1;
                while dalam > 0 {
                    match self.kata.next()? {
                        "(" => dalam += 1,
                        ")" => dalam -= 1,
                        _ => {}
                    }
                }
                Nilai::Larik(Vec::new(), self.nilai()?.tulis())
            }
            _ => return None,
        };
        self.harap(")")?;
        Some(hasil)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nilai_z3_ditulis_dengan_cara_nusa() {
        let larik = "((as const (Array Int Int)) 7)";
        for (z3, harap) in [
            ("5", Some("5")),
            ("(- 3)", Some("-3")),
            ("true", Some("benar")),
            (larik, Some("[semua: 7]")),
            (
                &format!("(store (store (store {larik} 1 (- 2)) 0 4) 1 9)"),
                Some("[0: 4, 1: 9, lainnya: 7]"),
            ),
            (
                &format!("(let ((a!1 (store {larik} 10 1))) (store a!1 2 3))"),
                Some("[2: 3, 10: 1, lainnya: 7]"),
            ),
            (
                &format!("((as const (Array Int (Array Int Int))) {larik})"),
                Some("[semua: [semua: 7]]"),
            ),
            ("T0.E!val!3", None),
            ("((as const (Array Int T0.E)) T0.E!val!0)", None),
            ("(lambda ((x Int)) x)", None),
            ("(store", None),
            (&"(- ".repeat(5_000), None),
        ] {
            assert_eq!(tampilkan(z3).as_deref(), harap, "{z3}");
        }
        assert_eq!(baca("((x_1 5) (y (- 3)))"), [("x_1", "5"), ("y", "(- 3)")]);
    }
}
