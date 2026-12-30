//! `Peta<K, V>` dan `Himpunan<T>`: tipe kunci yang sah, `p[k]`, dan metodenya.
//!
//! `p[k] = v` menambah kunci baru atau mengganti nilainya. Di mana pun selain
//! itu `p[k]` menyebut nilai yang sudah ada, jadi program berhenti bila
//! kuncinya tidak ada. Selama kuncinya dihitung, wadahnya terkunci: tempat
//! yang sudah ditemukan tidak dapat berpindah.

use super::*;

/// Mengapa sebuah tipe tidak dapat menjadi kunci.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BukanKunci {
    Pecah,
    Fungsi,
    Pinjaman,
    Kosong,
    /// `Daftar`, `Peta`, `Himpunan`, atau enumerasi rekursif.
    Pindah,
}

impl BukanKunci {
    fn sebab(self) -> &'static str {
        match self {
            BukanKunci::Pecah => "`pecah` tidak dapat dibandingkan dengan pasti (`0.1 + 0.2` bukan `0.3`, dan NaN tidak sama dengan dirinya sendiri)",
            BukanKunci::Fungsi => "fungsi tidak dapat dibandingkan",
            BukanKunci::Pinjaman => "pinjaman dapat berakhir sebelum wadahnya",
            BukanKunci::Kosong => "`kosong` tidak punya nilai",
            BukanKunci::Pindah => "kunci harus dapat disalin, sedangkan nilai ini hanya dapat dipindahkan",
        }
    }
}

/// Apakah tipe `t` sendiri dapat menjadi kunci? `Ok` dengan nama tipe yang
/// isinya masih harus diperiksa, bila ada.
fn uji_kunci(t: &Ty) -> Result<Option<&str>, BukanKunci> {
    let mut t = t;
    while let Ty::Array(d, _) = t {
        t = d;
    }
    match t {
        Ty::Pecah => Err(BukanKunci::Pecah),
        Ty::Fungsi(_) => Err(BukanKunci::Fungsi),
        Ty::Ref { .. } | Ty::Irisan(_) => Err(BukanKunci::Pinjaman),
        Ty::Kosong => Err(BukanKunci::Kosong),
        Ty::Daftar(_) | Ty::Peta(..) | Ty::Himpunan(_) => Err(BukanKunci::Pindah),
        Ty::Nama(n) => Ok(Some(n)),
        _ => Ok(None),
    }
}

impl Sema {
    /// Mengapa `t` tidak dapat menjadi kunci (`None` = dapat). Dicatat per
    /// nama, dan ditelusuri dengan antrean: rantai struk boleh sangat panjang.
    pub(super) fn bukan_kunci(&self, t: &Ty) -> Option<BukanKunci> {
        let akar = match uji_kunci(t) {
            Err(b) => return Some(b),
            Ok(None) => return None,
            Ok(Some(n)) => n,
        };
        let mut memo = self.memo_kunci.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(b) = memo.get(akar) {
            return *b;
        }
        // Setiap simpul mencatat simpul yang pertama kali menemukannya.
        let mut simpul = vec![(akar, 0)];
        let mut dilihat = HashSet::from([akar]);
        let mut i = 0;
        while let Some((n, _)) = simpul.get(i).copied() {
            let mut sebab = self.berkotak(n).then_some(BukanKunci::Pindah);
            for t in self.isi_tipe(n) {
                sebab = sebab.or(match uji_kunci(t) {
                    Err(b) => Some(b),
                    Ok(Some(m)) => match memo.get(m) {
                        Some(b) => *b,
                        None => {
                            if dilihat.insert(m) {
                                simpul.push((m, i));
                            }
                            None
                        }
                    },
                    Ok(None) => None,
                });
            }
            if sebab.is_some() {
                let mut j = i;
                loop {
                    memo.insert(simpul[j].0.to_string(), sebab);
                    if j == 0 {
                        return sebab;
                    }
                    j = simpul[j].1;
                }
            }
            i += 1;
        }
        memo.extend(simpul.iter().map(|(n, _)| (n.to_string(), None)));
        None
    }

    /// Mengapa `Peta<K, V>` atau `Himpunan<K>` ini tidak dapat dipakai.
    pub(super) fn alasan_peta(&self, t: &Ty) -> Option<String> {
        let (k, v) = t.berkunci()?;
        if let Some(a) = self.alasan_tipe(k) {
            return Some(a);
        }
        if let Some(b) = self.bukan_kunci(k) {
            let k = k.sebutan();
            return Some(format!("`{k}` tidak dapat menjadi kunci: {}", b.sebab()));
        }
        let v = v?;
        if let Some(a) = self.alasan_tipe(v) {
            return Some(a);
        }
        if mengandung_pinjaman(v) {
            return Some(format!(
                "`Peta` menyimpan nilainya sendiri, sedangkan `{}` hanya meminjam",
                v.sebutan()
            ));
        }
        (*v == Ty::Kosong).then(|| {
            format!(
                "nilainya `kosong`; untuk kuncinya saja pakai `Himpunan<{}>`",
                k.sebutan()
            )
        })
    }
}

impl Pemeriksa<'_> {
    /// Periksa isi kurung `wadah[e]`: kunci bila `wadah` sebuah `Peta`, selain
    /// itu bilangan bulat.
    pub(super) fn isi_kurung(&mut self, wadah: &Ty, e: &Expr) {
        let simpan = std::mem::take(&mut self.ctx.sebagai_dasar);
        let wadah = tanpa_pinjaman(wadah);
        if let Ty::Peta(k, _) = wadah {
            self.kunci(k, e);
        } else {
            let t = self.eks(e, Some(&Ty::Bil));
            // `h[x]` dilaporkan sebagai wadah yang tidak dapat diindeks.
            if !self.bulat(&t) && !matches!(wadah, Ty::Himpunan(_)) {
                self.galat(
                    e.span,
                    format!("indeks harus bilangan bulat, bukan `{}`", t.sebutan()),
                    "E0335",
                );
            }
        }
        self.ctx.sebagai_dasar = simpan;
    }

    /// `e` dipakai sebagai kunci bertipe `k`.
    fn kunci(&mut self, k: &Ty, e: &Expr) {
        let t = self.eks_nilai(e, Some(k));
        if self.cocok(k, &t) {
            return;
        }
        let pesan = format!("kuncinya harus `{}`, bukan `{}`", k.sebutan(), t.sebutan());
        match (k, &t) {
            (Ty::Teks, t) if self.bulat(t) || matches!(t, Ty::Log | Ty::Huruf) => {
                let saran = "ubah dulu menjadi teks, mis. `x sebagai teks`".into();
                self.galat_saran(e.span, pesan, "E0420", saran);
            }
            _ => self.galat(e.span, pesan, "E0420"),
        }
    }

    /// `h.tambah(x)`, `p.hapus(k)`, dan `p.keluarkan(k)`; penerimanya sudah
    /// diperiksa dan terkunci.
    pub(super) fn metode_peta(&mut self, e: &Expr, args: &[Expr], nama: &str, wadah: &Ty) -> Ty {
        let Some((k, v)) = wadah.berkunci() else {
            return Ty::Galat;
        };
        let hasil = match (nama, v) {
            ("tambah", None) | ("hapus", _) => Ty::Kosong,
            ("keluarkan", Some(v)) => v.clone(),
            _ => {
                let pesan = format!("`{}` tidak punya metode `{nama}`", wadah.sebutan());
                let saran = match (nama, v) {
                    ("tambah", _) => "tulis `p[k] = v` untuk menambah atau mengganti",
                    ("keluarkan", _) => {
                        "elemennya masih Anda pegang; `h.hapus(x)` cukup membuangnya"
                    }
                    _ => "isinya menurut urutan ditambahkan; salin dulu ke `Daftar` untuk mengurutkannya",
                };
                self.galat_saran(e.span, pesan, "E0384", saran.into());
                self.buang(&args[1..]);
                return if nama == "keluarkan" {
                    Ty::Galat
                } else {
                    Ty::Kosong
                };
            }
        };
        match args.get(1) {
            Some(a) => self.kunci(k, a),
            None => {
                let pesan = "`keluarkan` pada `Peta` memerlukan kuncinya";
                let saran = "tulis `p.keluarkan(k)`".into();
                self.galat_saran(e.span, pesan.into(), "E0359", saran);
            }
        }
        hasil
    }

    /// `p.punya(k)` dan `p.ambil(k, bawaan)`; `wadah` tipe penerimanya, tanpa
    /// pinjaman.
    pub(super) fn baca_peta(&mut self, e: &Expr, nama: &str, wadah: &Ty, args: &[Expr]) -> Ty {
        let (sah, contoh) = match (nama, wadah) {
            ("punya", Ty::Peta(..)) => (args.len() == 2, "p.punya(k)"),
            ("punya", _) => (args.len() == 2, "h.punya(x)"),
            _ => (args.len() == 3, "p.ambil(k, bawaan)"),
        };
        let hasil = match (nama, wadah.berkunci()) {
            ("ambil", Some((_, Some(v)))) => v.clone(),
            _ => Ty::Log,
        };
        if !sah {
            let pesan = format!(
                "`{nama}` pada `{}` dipanggil dengan {} argumen",
                wadah.sebutan(),
                args.len().saturating_sub(1)
            );
            self.galat_saran(e.span, pesan, "E0364", format!("tulis `{contoh}`"));
            self.buang(args.get(1..).unwrap_or(&[]));
            return hasil;
        }
        let Some((k, v)) = wadah.berkunci() else {
            return Ty::Galat;
        };
        let terkunci = self.kunci_baca(&args[0]);
        self.kunci(k, &args[1]);
        if let (Some(v), Some(bawaan)) = (v, args.get(2)) {
            let t = self.eks_nilai(bawaan, Some(v));
            if !self.cocok(v, &t) {
                let pesan = format!(
                    "nilai bawaannya harus `{}`, bukan `{}`",
                    v.sebutan(),
                    t.sebutan()
                );
                self.galat(bawaan.span, pesan, "E0420");
            }
            if !self.s.boleh_salin(v) {
                let pesan = format!(
                    "`ambil` menyalin nilainya, sedangkan `{}` tidak dapat disalin",
                    v.sebutan()
                );
                let saran = "periksa dulu, lalu pinjam: `jika p.punya(k) { … &p[k] … }`".into();
                self.galat_saran(e.span, pesan, "E0421", saran);
            }
        }
        self.lepas_pinjam_baca(&terkunci.0, terkunci.1);
        hasil
    }
}

/// Isi yang dirujuk `t`, setelah semua pinjamannya ditembus.
pub(super) fn tanpa_pinjaman(t: &Ty) -> &Ty {
    match t {
        Ty::Ref { dalam, .. } => tanpa_pinjaman(dalam),
        t => t,
    }
}
