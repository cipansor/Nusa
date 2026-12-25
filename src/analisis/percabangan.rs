//! Percabangan `jika` dan `cocok`, sebagai pernyataan maupun sebagai nilai.
//!
//! Sebagai nilai, tiap cabang berakhir dengan ekspresi yang menjadi hasilnya.
//! Nilainya selalu diserahkan (disalin atau dipindah) ke pemakainya, seperti
//! hasil fungsi, jadi cabangnya tidak dapat menghasilkan pinjaman.

use super::ekspresi::sebutan_muatan;
use super::*;

/// Cabang yang sedang diperiksa.
pub(super) struct Cabang<'a> {
    pub(super) blok: &'a Block,
    pub(super) span: Span,
    /// Nama dan tipe muatan yang diikat `kasus`.
    pub(super) ikat: Vec<(&'a str, Ty)>,
    /// Nilai yang muatannya berpindah ke ikatan itu.
    pub(super) pindah: Option<&'a Expr>,
    /// Tempat yang dirujuk ikatan itu, terpinjam (`&ubah`?) selama cabangnya.
    pub(super) pinjam: Option<(Tempat, bool, Span)>,
    /// Sebutan tempat yang dicocokkan, bila isinya boleh diubah.
    pub(super) sumber: Option<Rc<str>>,
}

impl<'a> Cabang<'a> {
    fn polos(blok: &'a Block) -> Self {
        Cabang {
            blok,
            span: blok.span,
            ikat: Vec::new(),
            pindah: None,
            pinjam: None,
            sumber: None,
        }
    }
}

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
            Some(l) => self.cabang_semua(&[Cabang::polos(maka), Cabang::polos(l)], true, nilai),
            None => self.cabang_semua(&[Cabang::polos(maka)], false, nilai),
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
        // Nilai di sebuah tempat hanya dilihat; muatannya baru berpindah di
        // cabang yang mengikatnya.
        let awal = self.ctx.kd.posisi_jurnal();
        let nilai = match &nilai.kind {
            ExprKind::Alamat { dasar, .. } if akar_tempat(dasar).is_none() => {
                self.galat_saran(
                    nilai.span,
                    "nilai sementara tidak dapat dipinjam".into(),
                    "E0301",
                    "hapus `&`: `cocok` memegang nilai sementara sampai semua cabangnya selesai"
                        .into(),
                );
                dasar
            }
            _ => nilai,
        };
        let galat = self.s.diag.len();
        let akar = akar_tempat(nilai).filter(|n| self.cari(n).is_some());
        let lihat = u32::from(akar.is_some());
        self.ctx.jangan_pindah += lihat;
        let t = self.eks(nilai, None);
        self.ctx.jangan_pindah -= lihat;
        let (t_enum, rujukan) = match &t {
            Ty::Ref { dalam, ubah } => (&**dalam, Some(*ubah)),
            lain => (lain, None),
        };
        let info = nama_tipe(t_enum).and_then(|n| self.s.enumerasi.get(n).cloned());
        let Some(info) = info else {
            // Tidak dilaporkan lagi bila nilainya sendiri sudah galat.
            if self.s.diag.len() == galat {
                self.galat(
                    nilai.span,
                    format!("`cocok` memerlukan enumerasi, bukan `{}`", t.sebutan()),
                    "E0379",
                );
            }
            // Cabang yang mengikat muatan dilewati: tipe muatannya tidak
            // diketahui.
            let semua: Vec<Cabang> = kasus
                .iter()
                .filter(|k| k.ikat.iter().all(Option::is_none))
                .map(|k| &k.badan)
                .chain(lainnya)
                .map(Cabang::polos)
                .collect();
            self.cabang_semua(&semua, true, hasil);
            return;
        };
        // `cocok &p` meminjam `p` hanya di cabang yang merujuk muatannya.
        let dirujuk = rujukan.and_then(|ubah| {
            let dasar = match &nilai.kind {
                ExprKind::Alamat { dasar, .. } => dasar,
                _ => nilai,
            };
            Some((self.tempat(dasar)?, ubah, nilai.span))
        });
        if dirujuk.is_some() {
            self.ctx.kd.lepas_sementara_sejak(awal);
        }
        let sumber = match &dirujuk {
            Some((t, true, _)) => Some(sebutan_tempat(&t.akar, &t.jalur)),
            Some(_) => None,
            None => self
                .tempat(nilai)
                .filter(|t| t.ubah)
                .map(|t| sebutan_tempat(&t.akar, &t.jalur)),
        };
        let sumber: Option<Rc<str>> = sumber.map(|s| match s.contains('[') {
            true => Rc::from("…"),
            false => Rc::from(s),
        });
        let mut semua: Vec<Cabang> = Vec::with_capacity(kasus.len() + 1);
        let mut terlihat = HashSet::new();
        for k in kasus {
            let muatan = info.muatan_varian(&k.varian);
            let dikenal = info.posisi(&k.varian).is_some();
            if !dikenal {
                self.galat(
                    k.span,
                    format!(
                        "enumerasi `{}` tidak punya varian `{}` (varian: {})",
                        t_enum.sebutan(),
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
            if dikenal && !k.ikat.is_empty() && muatan.len() != k.ikat.len() {
                self.galat(
                    k.span,
                    if muatan.is_empty() {
                        format!("varian `{}` tidak punya muatan untuk diikat", k.varian)
                    } else {
                        format!(
                            "varian `{}` punya {}, tetapi polanya menyebut {}; tulis `_` untuk muatan yang tidak dipakai",
                            k.varian,
                            sebutan_muatan(muatan),
                            k.ikat.len()
                        )
                    },
                    "E0390",
                );
            }
            // Nama tanpa muatan tetap dideklarasikan, supaya pemakaiannya
            // tidak dilaporkan lagi.
            let diikat: Vec<(&str, Option<&Ty>)> = k
                .ikat
                .iter()
                .enumerate()
                .filter_map(|(i, n)| Some((n.as_deref()?, muatan.get(i))))
                .collect();
            if rujukan.is_none()
                && diikat
                    .iter()
                    .any(|(_, t)| t.is_some_and(|t| !self.angka(t)))
                && akar.is_none_or(|a| !menyebut(&k.badan, a))
            {
                self.s.kasus_pandang.insert(k.id);
            }
            if rujukan == Some(true) && Penulisan::ada(&k.badan, diikat.iter().map(|(n, _)| *n)) {
                self.s.kasus_tulis.insert(k.id);
            }
            let mut c = Cabang::polos(&k.badan);
            c.span = k.span;
            c.sumber = sumber.clone();
            for (nama, ty) in diikat {
                let Some(ty) = ty else {
                    c.ikat.push((nama, Ty::Bil));
                    continue;
                };
                let cara = self.s.ikatan(&t, k.id, ty);
                match cara {
                    Ikatan::Pindah => c.pindah = Some(nilai),
                    Ikatan::Rujuk { .. } | Ikatan::Pandang => c.pinjam = dirujuk.clone(),
                    Ikatan::Salin => {}
                }
                let ty = match cara {
                    Ikatan::Rujuk { ubah } => Ty::Ref {
                        ubah,
                        dalam: Box::new(ty.clone()),
                    },
                    _ => ty.clone(),
                };
                c.ikat.push((nama, ty));
            }
            semua.push(c);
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
        semua.extend(lainnya.map(Cabang::polos));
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
                let tentu = semua.iter().position(|c| !c.blok.bebas_tipe());
                tentu.unwrap_or(0)
            }
            _ => 0,
        };
        let sisanya = semua.iter().enumerate().filter(|(i, _)| *i != dahulu);
        for c in semua.get(dahulu).into_iter().chain(sisanya.map(|(_, c)| c)) {
            self.cabang(&dasar, c, &mut gabungan, nilai.as_deref_mut());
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
        let t = self.eks_nilai(nilai, n.harap.as_ref());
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

/// Nama variabel di akar tempat `e` (`s.d[i]` → `s`).
fn akar_tempat(e: &Expr) -> Option<&str> {
    let mut e = e;
    loop {
        match &e.kind {
            ExprKind::Var(n) => return Some(n),
            ExprKind::Medan { dasar, .. } | ExprKind::Indeks { dasar, .. } => e = dasar,
            _ => return None,
        }
    }
}

/// Pencari penulisan ke salah satu `nama` (`n = …` atau `&ubah n`) yang tidak
/// dibayangi variabel lain.
struct Penulisan<'a> {
    nama: HashSet<&'a str>,
}

impl<'a> Penulisan<'a> {
    fn ada(b: &'a Block, nama: impl Iterator<Item = &'a str>) -> bool {
        let mut p = Penulisan {
            nama: nama.collect(),
        };
        !p.nama.is_empty() && p.blok(b)
    }

    fn blok(&mut self, b: &'a Block) -> bool {
        let mut dibayangi = Vec::new();
        let mut ada = false;
        for s in &b.stmts {
            ada = ada || self.stmt(s);
            if let Stmt::Ikat { nama, .. } = s {
                dibayangi.extend(self.nama.take(nama.as_str()));
            }
        }
        ada = ada || b.nilai.as_ref().is_some_and(|n| self.eks(n));
        self.nama.extend(dibayangi);
        ada
    }

    fn stmt(&mut self, s: &'a Stmt) -> bool {
        if let Stmt::Tugas { target, .. } = s {
            if self.salah_satu(target) {
                return true;
            }
        }
        let mut ada = false;
        s.ekspresi_langsung(&mut |x| ada = ada || self.eks(x));
        s.blok_langsung(&mut |b| ada = ada || self.blok(b));
        ada
    }

    fn eks(&mut self, e: &'a Expr) -> bool {
        let mut blok = Vec::new();
        let mut ada = false;
        e.telusuri_dangkal(
            &mut |x| {
                if let ExprKind::Alamat { ubah: true, dasar } = &x.kind {
                    ada = ada || self.salah_satu(dasar);
                }
            },
            &mut |b| blok.push(b),
        );
        ada || blok.into_iter().any(|b| self.blok(b))
    }

    fn salah_satu(&self, e: &Expr) -> bool {
        matches!(&e.kind, ExprKind::Var(n) if self.nama.contains(n.as_str()))
    }
}

/// Blok ini menyebut variabel `nama` (atau variabel lain yang senama).
fn menyebut(b: &Block, nama: &str) -> bool {
    let ada = std::cell::Cell::new(false);
    let mut antre = vec![b];
    while let Some(b) = antre.pop() {
        let mut e = |x: &Expr| {
            if matches!(&x.kind, ExprKind::Var(n) if n == nama) {
                ada.set(true);
            }
        };
        for s in &b.stmts {
            s.ekspresi_langsung(&mut |x| x.telusuri_dangkal(&mut e, &mut |b| antre.push(b)));
            s.blok_langsung(&mut |b| antre.push(b));
        }
        if let Some(n) = &b.nilai {
            n.telusuri_dangkal(&mut e, &mut |b| antre.push(b));
        }
        if ada.get() {
            return true;
        }
    }
    false
}
