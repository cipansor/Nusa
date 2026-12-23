//! Algoritme graf bersama (siklus tipe, rekursi fungsi).

/// Simpul yang ikut dalam siklus, termasuk yang menunjuk dirinya sendiri.
/// Komponen terhubung kuat dicari dengan algoritme Tarjan iteratif: linear
/// terhadap simpul dan sisi, dan tidak bergantung tumpukan panggilan.
pub(crate) fn dalam_siklus(graf: &[Vec<usize>]) -> Vec<bool> {
    let n = graf.len();
    const BELUM: usize = usize::MAX;
    let mut indeks = vec![BELUM; n];
    let mut rendah = vec![0usize; n];
    let mut di_tumpukan = vec![false; n];
    let mut tumpukan: Vec<usize> = Vec::new();
    let mut dalam_siklus = vec![false; n];
    let mut nomor = 0usize;
    for akar in 0..n {
        if indeks[akar] != BELUM {
            continue;
        }
        indeks[akar] = nomor;
        rendah[akar] = nomor;
        nomor += 1;
        tumpukan.push(akar);
        di_tumpukan[akar] = true;
        // (simpul, posisi sisi berikutnya)
        let mut panggilan: Vec<(usize, usize)> = vec![(akar, 0)];
        while let Some(puncak) = panggilan.last_mut() {
            let v = puncak.0;
            if puncak.1 < graf[v].len() {
                let w = graf[v][puncak.1];
                puncak.1 += 1;
                if indeks[w] == BELUM {
                    indeks[w] = nomor;
                    rendah[w] = nomor;
                    nomor += 1;
                    tumpukan.push(w);
                    di_tumpukan[w] = true;
                    panggilan.push((w, 0));
                } else if di_tumpukan[w] {
                    rendah[v] = rendah[v].min(indeks[w]);
                }
                continue;
            }
            panggilan.pop();
            if let Some(&(u, _)) = panggilan.last() {
                rendah[u] = rendah[u].min(rendah[v]);
            }
            if rendah[v] == indeks[v] {
                let mut anggota = Vec::new();
                while let Some(w) = tumpukan.pop() {
                    di_tumpukan[w] = false;
                    anggota.push(w);
                    if w == v {
                        break;
                    }
                }
                if anggota.len() > 1 || graf[v].contains(&v) {
                    for w in anggota {
                        dalam_siklus[w] = true;
                    }
                }
            }
        }
    }
    dalam_siklus
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn siklus_dikenali_dan_dag_tidak() {
        // 0 -> 1 -> 2 -> 1; 3 -> 3; 4 -> 0.
        let g = vec![vec![1], vec![2], vec![1], vec![3], vec![0]];
        assert_eq!(dalam_siklus(&g), [false, true, true, true, false]);
    }

    #[test]
    fn rantai_panjang_tidak_memakai_tumpukan() {
        let n = 200_000;
        let g: Vec<Vec<usize>> = (0..n).map(|i| vec![(i + 1) % n]).collect();
        assert!(dalam_siklus(&g).iter().all(|&b| b));
    }
}
