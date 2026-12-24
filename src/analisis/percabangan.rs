//! Percabangan `jika` dan `cocok`, sebagai pernyataan maupun sebagai nilai.
//!
//! Sebagai nilai, tiap cabang berakhir dengan ekspresi yang menjadi hasilnya.
//! Nilainya selalu diserahkan (disalin atau dipindah) ke pemakainya, seperti
//! hasil fungsi, jadi cabangnya tidak dapat menghasilkan pinjaman.

use super::*;

/// Cabang yang sedang diperiksa: bloknya dan ikatan muatannya.
type Cabang<'a> = (&'a Block, Option<(&'a str, Ty)>);

/// Hasil cabang-cabang satu `jika`/`cocok` yang dipakai sebagai nilai.
pub(super) struct NilaiCabang {
    /// Tipe yang diharapkan pemakainya, lalu tipe cabang pertama.
    harap: Option<Ty>,
    /// Tipe cabang pertama yang bernilai.
    tipe: Option<Ty>,
    /// Hasilnya langsung disimpan atau dikembalikan, jadi cabangnya boleh
    /// keluar lewat `kembali`, `henti`, atau `lanjut`.
    disimpan: bool,
    /// REPL hanya menampilkan hasilnya: kepemilikannya tidak berpindah.
    lihat: bool,
}

impl Pemeriksa<'_> {
    /// Ekspresi yang hasilnya langsung disimpan (`tetap x = …`, `x = …`) atau
    /// dikembalikan.
    pub(super) fn eks_simpan(&mut self, e: &Expr, harap: Option<&Ty>) -> Ty {
        self.ctx.disimpan = Some(e.id);
        let t = self.eks(e, harap);
        self.ctx.disimpan = None;
        t
    }

    pub(super) fn jika(
        &mut self,
        kond: &Expr,
        maka: &Block,
        lain: Option<&Block>,
        nilai: Option<&mut NilaiCabang>,
    ) {
        let t = self.eks(kond, Some(&Ty::Log));
        if t != Ty::Log {
            self.galat(
                kond.span,
                format!("kondisi `jika` harus `log`, bukan `{}`", t.sebutan()),
                "E0309",
            );
        }
        match lain {
            Some(l) => self.cabang_semua(&[(maka, None), (l, None)], true, nilai),
            None => self.cabang_semua(&[(maka, None)], false, nilai),
        }
    }

    pub(super) fn cocok_varian(
        &mut self,
        nilai: &Expr,
        kasus: &[Kasus],
        lainnya: Option<&Block>,
        span: Span,
        hasil: Option<&mut NilaiCabang>,
    ) {
        let t = self.eks(nilai, None);
        let info = nama_tipe(&t).and_then(|n| self.s.enumerasi.get(n).cloned());
        let Some(info) = info else {
            self.galat(
                nilai.span,
                format!("`cocok` memerlukan enumerasi, bukan `{}`", t.sebutan()),
                "E0379",
            );
            let semua: Vec<Cabang> = kasus
                .iter()
                .map(|k| &k.badan)
                .chain(lainnya)
                .map(|b| (b, None))
                .collect();
            self.cabang_semua(&semua, true, hasil);
            return;
        };
        let mut semua: Vec<Cabang> = Vec::with_capacity(kasus.len() + 1);
        let mut terlihat = HashSet::new();
        for k in kasus {
            let muatan = info.muatan.get(&k.varian);
            if info.posisi(&k.varian).is_none() {
                self.galat(
                    k.span,
                    format!(
                        "enumerasi `{}` tidak punya varian `{}` (varian: {})",
                        t.sebutan(),
                        k.varian,
                        daftar_ringkas(info.varian.iter().map(String::as_str))
                    ),
                    "E0380",
                );
            } else if !terlihat.insert(k.varian.clone()) {
                self.galat(
                    k.span,
                    format!(
                        "varian `{}` muncul lebih dari sekali pada `cocok`",
                        k.varian
                    ),
                    "E0381",
                );
            }
            let ikat = match (&k.ikat, muatan) {
                (Some(nama), Some(ty)) => Some((nama.as_str(), ty.clone())),
                (Some(_), None) => {
                    self.galat(
                        k.span,
                        format!("varian `{}` tidak punya muatan untuk diikat", k.varian),
                        "E0390",
                    );
                    None
                }
                (None, _) => None,
            };
            semua.push((&k.badan, ikat));
        }
        if lainnya.is_none() && terlihat.len() != info.varian.len() {
            // Pindai sampai beberapa varian kurang ditemukan saja.
            let total = info.varian.len() - terlihat.len();
            let mut kurang: Vec<&str> = info
                .varian
                .iter()
                .filter(|v| !terlihat.contains(*v))
                .map(String::as_str)
                .take(8)
                .collect();
            let sisa = format!("… ({} lagi)", total.saturating_sub(kurang.len()));
            if total > kurang.len() {
                kurang.push(&sisa);
            }
            self.galat(
                span,
                format!("`cocok` belum menangani varian: {}", kurang.join(", ")),
                "E0382",
            );
        }
        semua.extend(lainnya.map(|b| (b, None)));
        self.cabang_semua(&semua, true, hasil);
    }

    /// Periksa semua cabang dari keadaan yang sama, lalu gabungkan keadaan
    /// akhirnya. `lengkap`: salah satu cabang pasti dijalankan.
    fn cabang_semua(
        &mut self,
        semua: &[Cabang],
        lengkap: bool,
        mut nilai: Option<&mut NilaiCabang>,
    ) {
        let dasar = self.ctx.kd.tanda();
        let mut gabungan: Option<Delta> = None;
        // Literal dan `daftar()` mengikuti tipe cabang lain (`{ 0 } lain { x }`), jadi tanpa
        // tipe dari konteks cabang yang menentukan tipenya diperiksa dulu.
        // Urutannya bebas: setiap cabang mulai dari keadaan yang sama.
        let dahulu = match &nilai {
            Some(n) if n.harap.is_none() => {
                semua.iter().position(|(b, _)| !b.bebas_tipe()).unwrap_or(0)
            }
            _ => 0,
        };
        let sisanya = semua.iter().enumerate().filter(|(i, _)| *i != dahulu);
        for (b, ikat) in semua.get(dahulu).into_iter().chain(sisanya.map(|(_, c)| c)) {
            let ikat = ikat.as_ref().map(|(n, t)| (*n, t.clone()));
            self.cabang(&dasar, b, ikat, &mut gabungan, nilai.as_deref_mut());
        }
        if !lengkap {
            self.gabung_hasil(&mut gabungan, Delta::default());
        }
        if let Some(g) = gabungan {
            self.ctx.kd.terapkan(&g);
        }
    }

    /// `jika`/`cocok` di tempat yang memerlukan nilai.
    pub(super) fn percabangan_nilai(&mut self, e: &Expr, harap: Option<&Ty>) -> Ty {
        let mut n = NilaiCabang {
            harap: harap.cloned(),
            tipe: None,
            disimpan: self.ctx.disimpan.take() == Some(e.id),
            lihat: self.izinkan_ekspresi && self.ctx.jangan_pindah > 0,
        };
        // Isi cabangnya berdiri sendiri: konteks yang hanya melihat nilai
        // (`(jika … { d } lain { e }).panjang()`) tetap menerima nilai utuh,
        // seperti dari fungsi.
        let jangan = std::mem::take(&mut self.ctx.jangan_pindah);
        let luar = self.ctx.kd.masuk_ekspresi();
        match &e.kind {
            ExprKind::Jika(p) => self.jika(&p.kond, &p.maka, Some(&p.lain), Some(&mut n)),
            ExprKind::Cocok(p) => {
                self.cocok_varian(&p.nilai, &p.kasus, p.lainnya.as_ref(), p.span, Some(&mut n))
            }
            _ => {}
        }
        self.ctx.kd.keluar_ekspresi(luar);
        self.ctx.jangan_pindah = jangan;
        n.tipe.or(n.harap).unwrap_or(Ty::Bil)
    }

    /// Nilai cabang `b` setelah pernyataan-pernyataannya diperiksa. `jatuh`:
    /// pernyataan itu dapat selesai.
    pub(super) fn nilai_cabang(&mut self, b: &Block, jatuh: bool, n: &mut NilaiCabang) {
        if self.ctx.dalam_kontrak && !b.stmts.is_empty() {
            self.galat(
                b.span,
                "di dalam kontrak, cabang `jika`/`cocok` hanya boleh berisi satu nilai: kontrak dibuktikan, tidak dijalankan".into(),
                "E0399",
            );
        }
        let alur = alur_blok(b);
        if !n.disimpan && (alur.kembali || alur.henti || alur.lanjut) {
            self.galat_saran(
                b.span,
                "`kembali`, `henti`, dan `lanjut` tidak boleh meninggalkan ekspresi yang belum selesai dihitung".into(),
                "E0403",
                "simpan dulu hasilnya, mis. `tetap x = jika … { … } lain { … }`, lalu pakai `x`"
                    .into(),
            );
            // Sekali saja, bukan di setiap percabangan yang memuatnya.
            n.disimpan = true;
        }
        let Some(nilai) = &b.nilai else {
            if jatuh {
                self.galat_saran(
                    b.span,
                    "cabang ini tidak menghasilkan nilai".into(),
                    "E0400",
                    "akhiri dengan ekspresi, mis. `{ … 0 }`, atau dengan `kembali`/`gagal(…)`"
                        .into(),
                );
            }
            return;
        };
        self.ctx.disimpan = n.disimpan.then_some(nilai.id);
        self.ctx.jangan_pindah += u32::from(n.lihat);
        let galat = self.s.diag.len();
        let t = self.eks(nilai, n.harap.as_ref());
        self.ctx.jangan_pindah -= u32::from(n.lihat);
        self.ctx.disimpan = None;
        if t == Ty::Kosong {
            // Tidak dilaporkan lagi bila ekspresinya sendiri sudah galat.
            if self.s.diag.len() == galat {
                self.galat_saran(
                    nilai.span,
                    "cabang ini tidak menghasilkan nilai: ekspresi terakhirnya bertipe `kosong`"
                        .into(),
                    "E0400",
                    "akhiri dengan ekspresi yang bernilai, mis. `{ … 0 }`".into(),
                );
            }
            return;
        }
        if mengandung_pinjaman(&t) {
            self.galat(
                nilai.span,
                format!(
                    "cabang `jika`/`cocok` tidak dapat menghasilkan pinjaman `{}`; hasilkan nilainya, atau pinjam di dalam tiap cabang",
                    t.sebutan()
                ),
                "E0402",
            );
        }
        match &n.tipe {
            None => {
                n.harap = Some(t.clone());
                n.tipe = Some(t);
            }
            Some(lain) if *lain != t => {
                let saran = if self.angka(lain) && self.angka(&t) {
                    Some(format!("ubah dengan `sebagai {}`", lain.sebutan()))
                } else if *lain == Ty::Teks && self.dapat_diteks(&t) {
                    Some("jadikan teks, mis. `\"{nilai}\"`".to_string())
                } else {
                    None
                };
                let pesan = format!(
                    "semua cabang harus bertipe sama: cabang ini `{}`, sedangkan cabang lain `{}`",
                    t.sebutan(),
                    lain.sebutan()
                );
                match saran {
                    Some(s) => self.galat_saran(nilai.span, pesan, "E0401", s),
                    None => self.galat(nilai.span, pesan, "E0401"),
                }
            }
            Some(_) => {}
        }
    }
}
