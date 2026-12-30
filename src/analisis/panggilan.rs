//! Pemeriksaan panggilan: fungsi pengguna, bawaan, metode, pinjaman dua
//! fase, dan pinjaman ulang `&ubah`.

use super::*;

/// Metode yang mengubah `Daftar<T>` penerimanya.
const METODE_UBAH: &[&str] = &["tambah", "sisip", "hapus", "keluarkan", "tukar", "urutkan"];

/// Metode bawaan `nama` mengubah penerimanya.
pub(crate) fn metode_mengubah(nama: &str) -> bool {
    METODE_UBAH.contains(&nama)
}

impl Pemeriksa<'_> {
    /// `p.punya(k)` / `h.punya(x)`.
    fn punya(&mut self, e: &Expr, args: &[Expr]) -> Ty {
        if !self.probe_pindah {
            let bawaan = Panggilan::Bawaan("punya".into());
            self.s.panggil.insert(e.id, bawaan);
        }
        let Some(penerima) = args.first() else {
            return Ty::Log;
        };
        self.ctx.jangan_pindah += 1;
        let t = self.eks_wadah(penerima);
        self.ctx.jangan_pindah -= 1;
        let t = tanpa_pinjaman(&t);
        if t.berkunci().is_some() {
            return self.baca_peta(e, "punya", t, args);
        }
        if *t != Ty::Galat {
            let pesan = format!(
                "metode `punya` hanya untuk `Peta` dan `Himpunan`, bukan `{}`",
                t.sebutan()
            );
            match t {
                Ty::Teks => {
                    let saran = "untuk mencari teks, tulis `s.berisi(x)`".into();
                    self.galat_saran(penerima.span, pesan, "E0384", saran);
                }
                _ => self.galat(penerima.span, pesan, "E0384"),
            }
        }
        self.buang(&args[1..]);
        Ty::Log
    }

    pub(super) fn metode_ubah(&mut self, e: &Expr, args: &[Expr], nama: &str) -> Ty {
        if self.tolak_ubah(e.span, || {
            format!("`{nama}` mengubah isinya, jadi tidak dapat dipanggil")
        }) {
            self.buang(args);
            return Ty::Galat;
        }
        // Banyak argumen selain penerimanya.
        let (sedikit, banyak) = match nama {
            "tambah" | "hapus" => (1, 1),
            "keluarkan" | "urutkan" => (0, 1),
            _ => (2, 2),
        };
        let dapat = args.len().saturating_sub(1);
        if !(sedikit..=banyak).contains(&dapat) {
            let butuh = match sedikit == banyak {
                true => format!("{banyak}"),
                false => format!("paling banyak {banyak}"),
            };
            self.galat(
                e.span,
                format!("metode `{nama}` memerlukan {butuh} argumen, tetapi diberi {dapat}"),
                "E0359",
            );
            self.buang(args);
            return match nama {
                "keluarkan" => Ty::Galat,
                _ => Ty::Kosong,
            };
        }
        let tempat = match self.perlu_tempat(&args[0], "penerima metode") {
            Some(t) => t,
            None => return Ty::Galat,
        };
        if let Some(p) = self.cek_terpindah(&tempat.akar, &tempat.jalur) {
            self.galat(
                args[0].span,
                format!("`{}` tidak boleh dipakai: {}", tempat.akar, p),
                "E0320",
            );
        }
        // Penerima yang berupa pinjaman (`tetap r = &ubah d`, `rs[0]`) boleh
        // mengubah isinya menurut jenis pinjamannya, bukan deklarasinya.
        let boleh_ubah = match &tempat.ty {
            Ty::Ref { ubah, .. } => *ubah,
            _ => tempat.ubah,
        };
        if boleh_ubah {
            self.catat_ubah(&tempat.akar);
        } else if tempat.ty != Ty::Galat {
            let pesan = format!("metode `{}` memerlukan penerima `ubah`", nama);
            self.galat_tetap(args[0].span, &tempat.akar, pesan, "E0383");
        }
        if let Some(p) = self.pinjaman_aktif(tempat.id, &tempat.akar, &tempat.jalur, false) {
            self.galat(
                args[0].span,
                format!(
                    "tidak dapat mengubah `{}` selama ada {}",
                    sebutan_tempat(&tempat.akar, &tempat.jalur),
                    p
                ),
                "E0336",
            );
        }
        // Penerima dipesan (dua fase) selama argumen dievaluasi: boleh
        // dibaca, tetapi tidak boleh dipindah (`d.tambah(g(d))`).
        let pinjaman = Pinjaman {
            ubah: false,
            oleh: None,
            jalur: tempat.jalur.clone(),
            kedalaman: self.kedalaman(),
        };
        if let Some(pos) = self.dorong_pinjaman(tempat.id, &tempat.akar, pinjaman, args[0].span) {
            self.ctx
                .dua_fase
                .push((tempat.id, pos, args[0].span, tempat.akar.clone()));
        }
        let elemen = match tanpa_pinjaman(&tempat.ty) {
            Ty::Daftar(t) => (**t).clone(),
            t @ (Ty::Peta(..) | Ty::Himpunan(_)) => {
                if !self.probe_pindah {
                    self.s.metode.insert(e.id);
                }
                self.s
                    .panggil
                    .insert(e.id, Panggilan::Bawaan(nama.to_string()));
                return self.metode_peta(e, args, nama, t);
            }
            _ => {
                self.galat(
                    args[0].span,
                    format!(
                        "metode `{}` hanya berlaku untuk `Daftar<T>`, bukan `{}`",
                        nama,
                        tempat.ty.sebutan()
                    ),
                    "E0384",
                );
                Ty::Galat
            }
        };
        let wadah = Some(&tempat);
        if nama == "urutkan" {
            self.pembanding(e, args.get(1), &elemen);
        } else if nama == "tambah" {
            let t1 = self.elemen_masuk(&args[1], &elemen, wadah);
            if !self.cocok(&elemen, &t1) {
                self.galat(
                    args[1].span,
                    format!(
                        "`tambah` mengharapkan `{}`, tetapi diberi `{}`",
                        elemen.sebutan(),
                        t1.sebutan()
                    ),
                    "E0361",
                );
            }
        } else {
            let indeks = match nama {
                "tukar" => &args[1..],
                _ => args.get(1..2).unwrap_or(&[]),
            };
            for i in indeks {
                let ti = self.eks(i, Some(&Ty::Bil));
                if !self.bulat(&ti) {
                    self.galat(
                        i.span,
                        format!(
                            "indeks `{}` harus bilangan bulat, bukan `{}`",
                            nama,
                            ti.sebutan()
                        ),
                        "E0365",
                    );
                }
            }
            if nama == "sisip" {
                let tv = self.elemen_masuk(&args[2], &elemen, wadah);
                if !self.cocok(&elemen, &tv) {
                    self.galat(
                        args[2].span,
                        format!(
                            "`sisip` mengharapkan `{}`, tetapi diberi `{}`",
                            elemen.sebutan(),
                            tv.sebutan()
                        ),
                        "E0361",
                    );
                }
            }
        }
        if !self.probe_pindah {
            self.s.metode.insert(e.id);
        }
        self.s
            .panggil
            .insert(e.id, Panggilan::Bawaan(nama.to_string()));
        match nama {
            "keluarkan" => elemen,
            _ => Ty::Kosong,
        }
    }

    /// Argumen `d.urutkan(|a, b| …)`: benar bila `a` harus mendahului `b`.
    /// Tanpa itu elemennya diurutkan dari yang terkecil.
    fn pembanding(&mut self, e: &Expr, a: Option<&Expr>, elemen: &Ty) {
        let Some(a) = a else {
            if !self.angka(elemen) && !matches!(elemen, Ty::Teks | Ty::Huruf | Ty::Galat) {
                let pesan = format!(
                    "`urutkan()` tanpa pembanding hanya untuk angka, `huruf`, dan `teks`, bukan `{}`",
                    elemen.sebutan()
                );
                let saran = "sebutkan urutannya, mis. `d.urutkan(|a, b| a.nilai < b.nilai)`";
                self.galat_saran(e.span, pesan, "E0416", saran.into());
            }
            return;
        };
        let t = Ty::Fungsi(Box::new(self.s.tipe_pembanding(elemen)));
        self.argumen_semua("urutkan", std::slice::from_ref(a), &[t], &Ty::Kosong);
    }

    /// Tempat wadah pada argumen pertama `tambah(&ubah d, x)`.
    fn tempat_wadah(&mut self, a: &Expr) -> Option<Tempat> {
        match &a.kind {
            ExprKind::Alamat { dasar, .. } => self.tempat(dasar),
            _ => None,
        }
    }

    /// Periksa nilai yang dimasukkan ke `wadah` bertipe `Daftar<elemen>`.
    ///
    /// Bila elemennya memuat pinjaman, pemilik aslinya harus hidup selama
    /// wadahnya. Itu terjamin bila keduanya ada di blok yang sama (pinjaman
    /// lalu dicatat sebagai milik wadah, seperti `tetap r = &x`), atau bila
    /// nilainya disalin dari peminjam yang dideklarasikan tidak lebih dalam
    /// daripada wadahnya.
    fn elemen_masuk(&mut self, e: &Expr, elemen: &Ty, wadah: Option<&Tempat>) -> Ty {
        let awal = self.ctx.kd.posisi_jurnal();
        let t = self.eks(e, Some(elemen));
        if !mengandung_pinjaman(elemen) {
            return t;
        }
        // Umur wadah di luar closure tidak terlihat dari dalamnya.
        let langsung = wadah.filter(|w| {
            !w.lewat_ref && !matches!(w.ty, Ty::Ref { .. }) && !self.ditangkap(&w.akar)
        });
        let Some((akar, batas)) =
            langsung.and_then(|w| Some((w.akar.clone(), self.cari(&w.akar)?.kedalaman)))
        else {
            self.galat(
                e.span,
                "pinjaman tidak dapat dimasukkan ke daftar milik pemanggil: pemanggil tidak dapat melacak umurnya; kembalikan nilai salinannya atau isi daftar itu di pemiliknya".into(),
                "E0370",
            );
            return t;
        };
        if !self.umur_terjamin(e, awal, &akar, batas) {
            self.galat(
                e.span,
                format!(
                    "pinjaman ini tidak terjamin hidup selama `{}`; ikat dulu dengan `tetap r = &…` di blok tempat `{}` dideklarasikan, lalu masukkan `r`",
                    akar, akar
                ),
                "E0370",
            );
        }
        t
    }

    /// Pinjaman di nilai `e` (dievaluasi sejak posisi jurnal `awal`) hidup
    /// selama variabel `akar` yang dideklarasikan di `batas`.
    ///
    /// Di blok `akar` sendiri itu selalu benar: pinjaman barunya dicatat
    /// sebagai milik `akar`, seperti `tetap r = &x`. Di blok yang lebih dalam
    /// hanya salinan dari peminjam yang cukup lama yang boleh, karena
    /// pinjaman baru di sana berakhir bersama bloknya.
    pub(super) fn umur_terjamin(
        &mut self,
        e: &Expr,
        awal: usize,
        akar: &str,
        batas: usize,
    ) -> bool {
        if self.kedalaman() == batas {
            self.ctx.kd.simpan_sementara_sejak(awal, akar, batas);
            return true;
        }
        self.sumber_cukup_lama(e, batas)
    }

    fn sumber_cukup_lama(&self, e: &Expr, batas: usize) -> bool {
        match self.s.tipe.get(&e.id) {
            Some(t) if mengandung_pinjaman(t) => {}
            // Larik yang menjadi irisan disimpan di tempat sementara. Di
            // dalam loop, putaran berikutnya menulis ulang tempat itu,
            // kecuali isinya memang selalu sama.
            Some(Ty::Array(_, _)) => return literal_tetap(e),
            _ => return true,
        }
        match &e.kind {
            ExprKind::Var(_) | ExprKind::Medan { .. } | ExprKind::Indeks { .. } => {
                let mut akar = e;
                while let ExprKind::Medan { dasar, .. } | ExprKind::Indeks { dasar, .. } =
                    &akar.kind
                {
                    akar = dasar;
                }
                match &akar.kind {
                    ExprKind::Var(n) => self.cari(n).is_none_or(|v| v.kedalaman <= batas),
                    _ => self.sumber_cukup_lama(akar, batas),
                }
            }
            ExprKind::Ulang { nilai, .. } => self.sumber_cukup_lama(nilai, batas),
            ExprKind::ArrayLit(isi) | ExprKind::Panggil { args: isi, .. } => {
                isi.iter().all(|x| self.sumber_cukup_lama(x, batas))
            }
            _ => false,
        }
    }

    /// Pemeriksaan panggilan dengan aturan umur pinjaman argumen:
    ///
    /// * Dua fase: `&ubah x` sebagai argumen baru aktif setelah semua
    ///   argumen dievaluasi, jadi `tambah(&ubah d, panjang(d))` sah, tetapi
    ///   `f(&ubah d, &d)` dan `f(&ubah d, d)` tetap ditolak.
    /// * Fungsi tidak pernah mengembalikan pinjaman, sehingga pinjaman
    ///   sementara milik argumen berakhir bersama panggilannya
    ///   (`cetak(f(&ubah d), panjang(d))` sah).
    /// * Closure yang ditulis sebagai argumen boleh meminjam variabel di
    ///   sekitarnya karena alasan yang sama.
    pub(super) fn panggil(&mut self, isi: impl FnOnce(&mut Self) -> Ty) -> Ty {
        let awal = self.ctx.kd.posisi_jurnal();
        let fase = self.ctx.dua_fase.len();
        let t = isi(self);
        let pesanan: Vec<_> = self.ctx.dua_fase.drain(fase..).collect();
        for (id, pos, span, akar) in &pesanan {
            // Pesanan lain atas variabel yang sama sudah dilaporkan saat
            // dibuat (E0333), jadi tidak dihitung lagi di sini.
            let lain: Vec<usize> = pesanan
                .iter()
                .filter(|q| q.0 == *id && q.1 > *pos)
                .map(|q| q.1)
                .collect();
            self.aktifkan_ubah(*id, *pos, *span, akar, &lain);
        }
        if !mengandung_pinjaman(&t) && !matches!(t, Ty::Irisan(_)) {
            self.ctx.kd.lepas_sementara_sejak(awal);
        }
        t
    }

    /// Argumen `&ubah x` yang baru dievaluasi: turunkan pinjamannya menjadi
    /// baca selama argumen berikutnya dievaluasi.
    pub(super) fn tunda_ubah(&mut self, a: &Expr) {
        let ExprKind::Alamat { ubah: true, dasar } = &a.kind else {
            return;
        };
        let Some(t) = self.tempat(dasar) else {
            return;
        };
        let d = self.ctx.kd.pinjaman(t.id);
        if let Some(pos) = d.len().checked_sub(1) {
            if d[pos].ubah && d[pos].oleh.is_none() {
                self.ctx.kd.ganti(t.id, pos, |p| p.ubah = false);
                self.ctx.dua_fase.push((t.id, pos, a.span, t.akar));
            }
        }
    }

    /// Meneruskan pinjaman `&ubah` yang tersimpan (`f(r)` dengan
    /// `r: &ubah T`) adalah pinjaman ulang. Ia dicatat sebagai pinjaman
    /// sementara atas `r` selama pemanggilan, supaya `f(r, r)` atau
    /// `h(&r, r)` tidak membuat dua jalan ke data yang sama, terutama irisan
    /// yang menunjuk ke isi daftar yang sedang dapat ditumbuhkan.
    pub(super) fn pinjam_ulang_argumen(&mut self, a: &Expr, t: &Ty, p: &Ty) {
        if !mengandung_ref_ubah(t)
            || matches!(a.kind, ExprKind::Alamat { .. } | ExprKind::Closure(_))
        {
            return;
        }
        let Some(tp) = self.tempat(a) else {
            self.galat(
                a.span,
                "pinjaman `&ubah` dari ekspresi ini tidak dapat dilacak; tulis tempatnya langsung, mis. `rs[0]` alih-alih `ambil(rs, 0)`".into(),
                "E0370",
            );
            return;
        };
        let eksklusif = mengandung_ref_ubah(p);
        if eksklusif {
            self.catat_ubah(&tp.akar);
        }
        if let Some(lain) = self.pinjaman_aktif(tp.id, &tp.akar, &tp.jalur, !eksklusif) {
            let (bentuk, kode) = if eksklusif {
                ("&ubah", "E0333")
            } else {
                ("&", "E0334")
            };
            self.galat(
                a.span,
                format!(
                    "tidak dapat meneruskan `{}` sebagai `{}` karena sudah ada {}",
                    tp.akar, bentuk, lain
                ),
                kode,
            );
        }
        let pinjaman = Pinjaman {
            ubah: false,
            oleh: None,
            jalur: tp.jalur.clone(),
            kedalaman: self.kedalaman(),
        };
        let pos = self.dorong_pinjaman(tp.id, &tp.akar, pinjaman, a.span);
        if let (true, Some(pos)) = (eksklusif, pos) {
            // Dua fase, sama seperti `&ubah x`: argumen berikutnya masih
            // boleh membaca, tetapi tidak boleh menyimpan pinjaman lain.
            self.ctx.dua_fase.push((tp.id, pos, a.span, tp.akar));
        }
    }

    /// `&ubah` bersifat eksklusif: menyalinnya ke variabel atau elemen larik
    /// lain membuat dua jalan tulis yang tidak terlacak (mis. `g(r1, r2)`
    /// dengan `r2 = r1`). Meneruskannya langsung sebagai argumen tetap boleh
    /// karena dicatat sebagai pinjaman ulang.
    pub(super) fn larang_salin_ubah(&mut self, e: &Expr, t: &Ty) {
        if !mengandung_ref_ubah(t)
            || matches!(
                e.kind,
                ExprKind::Alamat { .. } | ExprKind::ArrayLit(_) | ExprKind::Ulang { .. }
            )
        {
            return;
        }
        self.galat(
            e.span,
            "pinjaman `&ubah` tidak dapat disalin ke tempat lain; pakai langsung, atau buat pinjaman baru dari pemiliknya dengan `&ubah`".into(),
            "E0370",
        );
    }

    pub(super) fn parameter_irisan(&self, e: &Expr) -> bool {
        let ExprKind::Var(n) = &e.kind else {
            return false;
        };
        self.cari(n)
            .is_some_and(|v| v.id <= self.ctx.jumlah_param && matches!(v.ty, Ty::Irisan(_)))
    }

    pub(super) fn aktifkan_ubah(
        &mut self,
        id: u64,
        pos: usize,
        span: Span,
        akar: &str,
        abaikan: &[usize],
    ) {
        if pos >= self.ctx.kd.pinjaman(id).len() {
            return;
        }
        self.ctx.kd.ganti(id, pos, |p| p.ubah = true);
        let d = self.ctx.kd.pinjaman(id);
        // Pinjaman lain atas variabel yang sama dari argumen sesudahnya
        // masih hidup saat fungsi dipanggil: dua jalan ke data yang sama.
        let berikut = (pos + 1..d.len())
            .find(|i| !abaikan.contains(i) && Self::jalur_bertumpuk(&d[*i].jalur, &d[pos].jalur));
        if let Some(p) = berikut.map(|i| &d[i]) {
            let lain = p.sebutan(akar);
            let tempat = sebutan_tempat(akar, &d[pos].jalur);
            self.galat(
                span,
                format!(
                    "tidak dapat meminjam `&ubah {}` karena sudah ada {}",
                    tempat, lain
                ),
                "E0333",
            );
        }
    }

    /// Papan ketik, berkas, dan argumen baris perintah.
    fn sistem(&mut self, e: &Expr, l: Sistem, args: &[Expr]) -> Ty {
        let nama = l.nama();
        let (sedikit, banyak) = l.banyak_argumen();
        if self.ctx.dalam_kontrak {
            self.galat(
                e.span,
                format!(
                    "`{}` tidak boleh dipakai di dalam kontrak: kontrak dibuktikan, tidak dijalankan",
                    nama
                ),
                "E0399",
            );
        }
        let pas = (sedikit..=banyak).contains(&args.len());
        if !pas {
            self.galat(
                e.span,
                format!(
                    "`{}` dipanggil dengan {} argumen; tulis misalnya `{}`",
                    nama,
                    args.len(),
                    l.contoh()
                ),
                "E0354",
            );
        }
        for a in args {
            let t = self.eks(a, Some(&Ty::Teks));
            if pas && !matches!(t, Ty::Teks | Ty::Huruf) {
                let pesan = format!("argumen `{}` harus `teks`, bukan `{}`", nama, t.sebutan());
                let saran = match &t {
                    Ty::Daftar(d) | Ty::Irisan(d) | Ty::Array(d, _) if **d == Ty::Teks => {
                        Some("gabungkan dulu, mis. `d.gabung(\"\\n\")`")
                    }
                    t if self.angka(t) || *t == Ty::Log => {
                        Some("sisipkan di dalam teks, mis. `\"{nilai}\"`")
                    }
                    _ => None,
                };
                match saran {
                    Some(s) => self.galat_saran(a.span, pesan, "E0355", s.into()),
                    None => self.galat(a.span, pesan, "E0355"),
                }
            }
        }
        l.hasil()
    }

    /// Metode pustaka teks, mis. `s.cari(x)`; `args[0]` penerimanya.
    fn pustaka(&mut self, e: &Expr, p: Pustaka, args: &[Expr]) -> Ty {
        self.s.panggil.insert(e.id, Panggilan::Pustaka(p));
        let (penerima, lain) = match args.split_first() {
            Some(v) => v,
            None => return p.hasil(),
        };
        self.ctx.jangan_pindah += 1;
        let t = self.eks_wadah(penerima);
        self.ctx.jangan_pindah -= 1;
        let t = match t {
            Ty::Ref { dalam, .. } => *dalam,
            lain => lain,
        };
        if !p.menerima(&t) {
            let untuk = match p {
                Pustaka::Gabung => "`Daftar<teks>`, `[teks]`, atau `[teks; N]`",
                _ => "`teks`",
            };
            self.galat(
                penerima.span,
                format!(
                    "metode `{}` hanya untuk {}, bukan `{}`",
                    p.nama(),
                    untuk,
                    t.sebutan()
                ),
                "E0396",
            );
        }
        let pas = lain.len() == p.argumen().len();
        if !pas {
            self.galat(
                e.span,
                format!(
                    "metode `{}` memerlukan {} argumen, tetapi diberi {}; tulis `{}`",
                    p.nama(),
                    p.argumen().len(),
                    lain.len(),
                    p.contoh()
                ),
                "E0397",
            );
        }
        // Wadahnya dibaca setelah argumennya dievaluasi, jadi tidak boleh
        // diubah di sana. `teks` sendiri tidak pernah berubah.
        let kunci = match p {
            Pustaka::Gabung => self.kunci_baca(penerima),
            _ => Default::default(),
        };
        for a in lain {
            let t = self.eks(a, Some(&Ty::Teks));
            if pas && !matches!(t, Ty::Teks | Ty::Huruf) {
                self.galat(
                    a.span,
                    format!(
                        "argumen `{}` harus `teks` atau `huruf`, bukan `{}`",
                        p.nama(),
                        t.sebutan()
                    ),
                    "E0398",
                );
            }
        }
        self.lepas_pinjam_baca(&kunci.0, kunci.1);
        p.hasil()
    }

    /// Periksa argumen panggilan yang sudah ditolak. Tidak ada yang berpindah,
    /// supaya kesalahannya tidak merembet ke pemakaian berikutnya.
    pub(super) fn buang(&mut self, args: &[Expr]) {
        self.ctx.jangan_pindah += 1;
        for a in args {
            self.eks(a, Some(&Ty::Galat));
        }
        self.ctx.jangan_pindah -= 1;
    }

    /// Argumen ke-`i` fungsi `nama`, bertipe `t`, untuk parameter bertipe `p`.
    /// `hasil` adalah tipe hasil fungsinya.
    pub(super) fn argumen_masuk(
        &mut self,
        nama: &str,
        i: usize,
        a: &Expr,
        t: &Ty,
        p: &Ty,
        hasil: &Ty,
    ) {
        self.tunda_ubah(a);
        self.pinjam_ulang_argumen(a, t, p);
        if matches!(hasil, Ty::Irisan(_)) && pinjaman_jadi_irisan(p, t) && pinjaman_daftar(t) {
            self.galat(
                a.span,
                format!(
                    "`{}` mengembalikan irisan, jadi argumen irisannya tidak boleh berasal dari `Daftar<T>`: isi daftar dapat berpindah saat ditumbuhkan",
                    nama
                ),
                "E0355",
            );
        }
        if self.cocok(p, t)
            || pinjaman_jadi_irisan(p, t)
            || diteruskan_sebagai_baca(a, p, t)
            || closure::fungsi_dipinjamkan(p, t)
        {
            return;
        }
        let pesan = format!(
            "argumen ke-{} `{}` bertipe `{}`, diharapkan `{}`",
            i + 1,
            nama,
            t.sebutan(),
            p.sebutan()
        );
        match (p, t) {
            (Ty::Fungsi(x), Ty::Fungsi(y)) if x.sebentuk(y) => self.galat_saran(
                a.span,
                pesan,
                "E0355",
                match x.pegang {
                    Pegang::Milik => "fungsi ini hanya dipinjam; terima juga sebagai `fungsi(…)` tanpa `&`, atau ubah parameter tujuannya menjadi `&fungsi(…)`",
                    _ => "fungsi ini dapat mengubah variabel lain; parameter tujuannya harus `&ubah fungsi(…)`",
                }
                .into(),
            ),
            (Ty::Fungsi(x), Ty::Ref { dalam, .. })
                if matches!(&**dalam, Ty::Fungsi(y) if x.sebentuk(y)) =>
            {
                let saran = "tulis nama fungsinya saja, tanpa `&`".into();
                self.galat_saran(a.span, pesan, "E0355", saran)
            }
            (Ty::Irisan(x), Ty::Daftar(y)) if x == y => self.galat_saran(
                a.span,
                pesan,
                "E0355",
                "pinjam daftarnya sebagai irisan dengan `&`, mis. `f(&d)`; tanpa `&` daftar akan dipindahkan".into(),
            ),
            (Ty::Irisan(x), Ty::Array(y, _)) if x == y => self.galat_saran(
                a.span,
                pesan,
                "E0355",
                "pinjam lariknya sebagai irisan dengan `&`, mis. `f(&a)`: isinya tidak dapat disalin".into(),
            ),
            _ => self.galat(a.span, pesan, "E0355"),
        }
    }

    /// Periksa argumen `nama(args)` untuk parameter bertipe `params`, menurut
    /// urutan mengevaluasinya. Banyaknya sudah diperiksa.
    pub(super) fn argumen_semua(&mut self, nama: &str, args: &[Expr], params: &[Ty], hasil: &Ty) {
        for i in urutan_nilai(args) {
            let a = &args[i];
            match params.get(i) {
                Some(p) => {
                    let simpan = std::mem::take(&mut self.ctx.jangan_pindah);
                    let t = self.eks_argumen(a, p);
                    self.ctx.jangan_pindah = simpan;
                    self.argumen_masuk(nama, i, a, &t, p, hasil);
                }
                None => {
                    self.eks(a, None);
                }
            }
        }
    }

    pub(super) fn panggil_dalam(
        &mut self,
        e: &Expr,
        nama_awal: &str,
        lokal: Option<&str>,
        args: &[Expr],
        harap: Option<&Ty>,
    ) -> Ty {
        let mut nama = nama_awal.to_string();
        let metode = nama.starts_with("__metode__");
        if metode {
            nama = nama.trim_start_matches("__metode__").to_string();
        }
        if metode || lokal.is_some() {
            let medan = metode.then_some(nama.as_str());
            if let Some(t) = self.panggil_lokal(e, lokal, medan, args) {
                return t;
            }
        }
        nama = bawaan_kanonik(&nama).to_string();
        if metode {
            if let Some(p) = Pustaka::dari_nama(&nama) {
                return self.pustaka(e, p, args);
            }
        }
        if metode && METODE_UBAH.contains(&nama.as_str()) {
            return self.metode_ubah(e, args, &nama);
        }
        if metode && nama == "punya" {
            return self.punya(e, args);
        }
        if metode && !nama_bawaan(&nama) {
            // `geometri.luas(x)`: titik hanya untuk metode sebuah nilai.
            if let Some(ExprKind::Var(m)) = args.first().map(|a| &a.kind) {
                if self.tipe_terlihat(m).is_none() && self.s.ruang.modul_dikenal(self.berkas, m) {
                    let pesan = format!("`{m}` adalah modul, bukan nilai");
                    let saran =
                        format!("titik hanya untuk metode sebuah nilai; tulis `{m}::{nama}(…)`");
                    self.galat_saran(e.span, pesan, "E0323", saran);
                    self.buang(&args[1..]);
                    return Ty::Galat;
                }
            }
            let semua = || {
                ["panjang", "ambil", "punya"]
                    .into_iter()
                    .chain(METODE_UBAH.iter().copied())
                    .chain(Pustaka::SEMUA.into_iter().map(Pustaka::nama))
            };
            let pesan = format!("tipe tidak punya metode `{}`", nama);
            // `buat().f(x)` dengan `f` medan berisi fungsi.
            self.buang(args);
            let penerima = args.first().and_then(|a| self.s.tipe.get(&a.id));
            let medan = penerima.and_then(|t| self.s.tipe_medan(t, &nama));
            if matches!(medan, Some(Ty::Fungsi(_))) {
                let saran = format!("untuk memanggil fungsi di medannya, tulis `(….{nama})(…)`");
                self.galat_saran(e.span, pesan, "E0352", saran);
                return Ty::Galat;
            }
            let saran = self
                .boleh_saran()
                .then(|| saran_terdekat(&nama, semua()))
                .flatten();
            let saran = match saran {
                Some(s) => format!("mungkin maksud Anda `{}`?", s),
                None => format!(
                    "metode yang ada: {}",
                    semua().collect::<Vec<_>>().join(", ")
                ),
            };
            self.galat_saran(e.span, pesan, "E0352", saran);
            return Ty::Galat;
        }
        if !nama_bawaan(&nama) {
            let sig = match self.s.sig.get(&nama).cloned() {
                Some(s) => s,
                None if lokal.is_some_and(|n| self.tipe_terlihat(n).is_some()) => {
                    let n = lokal.unwrap_or_default();
                    let t = self.tipe_terlihat(n).map(Ty::sebutan).unwrap_or_default();
                    let pesan = format!("`{n}` bertipe `{t}`, bukan fungsi");
                    self.galat(e.span, pesan, "E0110");
                    self.buang(args);
                    return Ty::Galat;
                }
                None => {
                    let pustaka = Pustaka::dari_nama(&nama).map(Pustaka::contoh);
                    let daftar = match nama.as_str() {
                        "keluarkan" => Some("d.keluarkan(i)"),
                        "tukar" => Some("d.tukar(i, j)"),
                        "urutkan" => Some("d.urutkan()"),
                        "punya" => Some("p.punya(k)"),
                        _ => None,
                    };
                    let contoh = pustaka.or(daftar.map(String::from));
                    let kosong = match nama.as_str() {
                        "peta" => Some("`peta()` kosong; isinya ditambahkan dengan `p[k] = v`"),
                        "himpunan" => {
                            Some("`himpunan()` kosong; isinya ditambahkan dengan `h.tambah(x)`")
                        }
                        _ => None,
                    };
                    let pustaka = contoh
                        .map(|c| format!("ini metode: tulis `{c}`"))
                        .or(kosong.map(String::from));
                    let saran = if pustaka.is_none() && self.boleh_saran() {
                        let terlihat = self.s.ruang.fungsi_terlihat(self.berkas);
                        saran_terdekat(&nama, terlihat.chain(BAWAAN.iter().copied()))
                    } else {
                        None
                    };
                    let saran = saran.map(|s| format!("mungkin maksud Anda `{}`?", s));
                    match pustaka.or(saran) {
                        Some(s) => self.galat_saran(
                            e.span,
                            format!("fungsi `{}` belum dideklarasikan", nama),
                            "E0353",
                            s,
                        ),
                        None => self.galat(
                            e.span,
                            format!("fungsi `{}` belum dideklarasikan", nama),
                            "E0353",
                        ),
                    }
                    self.buang(args);
                    return Ty::Galat;
                }
            };
            if sig.luar {
                self.galat(
                    e.span,
                    format!(
                        "`{}` dideklarasikan `luar fungsi`, dan memanggil fungsi dari luar Nusa belum didukung",
                        nama
                    ),
                    "E0404",
                );
            }
            if args.len() != sig.params.len() {
                self.galat(
                    e.span,
                    format!(
                        "`{}` memerlukan {} argumen, tetapi diberi {}",
                        nama,
                        sig.params.len(),
                        args.len()
                    ),
                    "E0354",
                );
            }
            if sig.lemma {
                return self.lemma(e, &nama, &sig, args);
            }
            let mengubah = |t: &Ty| matches!(t, Ty::Ref { ubah: true, .. });
            if sig.params.iter().any(mengubah)
                && self.tolak_ubah(e.span, || {
                    format!("`{nama}` menerima `&ubah`, jadi tidak dapat dipanggil")
                })
            {
                for a in args {
                    self.buang(std::slice::from_ref(match &a.kind {
                        ExprKind::Alamat { ubah: true, dasar } => dasar,
                        _ => a,
                    }));
                }
                return Ty::Galat;
            }
            if !sig.generik.is_empty() {
                if args.len() == sig.params.len() {
                    return self.panggil_generik(e, &nama, &sig, args, harap);
                }
                self.buang(args);
                return Ty::Galat;
            }
            self.argumen_semua(&nama, args, &sig.params, &sig.hasil);
            if !self.probe_pindah {
                self.s.panggil.insert(e.id, Panggilan::Fungsi(nama));
            }
            return sig.hasil;
        }
        if !self.probe_pindah {
            self.s.panggil.insert(e.id, Panggilan::Bawaan(nama.clone()));
        }
        if let Some(l) = Sistem::dari_nama(&nama) {
            return self.sistem(e, l, args);
        }
        match nama.as_str() {
            LAMA => self.lama(e, args),
            "cetak" | "tulis" => {
                for a in args {
                    let simpan = self.ctx.jangan_pindah;
                    self.ctx.jangan_pindah += 1;
                    let t = self.eks_nilai(a, None);
                    self.ctx.jangan_pindah = simpan;
                    let enum_sah = matches!(&t, Ty::Nama(n) if self.s.enumerasi.contains_key(n));
                    if !enum_sah
                        && !matches!(
                            t,
                            Ty::Param(_)
                                | Ty::Bil
                                | Ty::Bil32
                                | Ty::Bil8
                                | Ty::Nat
                                | Ty::Nat8
                                | Ty::Pecah
                                | Ty::Log
                                | Ty::Teks
                                | Ty::Huruf
                        )
                    {
                        let pesan =
                            format!("`{}` tidak dapat mencetak tipe `{}`", nama, t.sebutan());
                        match t {
                            Ty::Fungsi(_) => {
                                let saran = "yang dapat dicetak hasilnya: panggil dengan `(…)`";
                                self.galat_saran(a.span, pesan, "E0356", saran.into());
                            }
                            _ => self.galat(a.span, pesan, "E0356"),
                        }
                    }
                }
                Ty::Kosong
            }
            "daftar" => {
                if !args.is_empty() {
                    self.galat(e.span, "`daftar()` tidak menerima argumen".into(), "E0357");
                }
                match harap {
                    Some(Ty::Daftar(t)) => Ty::Daftar(t.clone()),
                    Some(Ty::Galat) => Ty::Galat,
                    _ => {
                        self.galat(e.span, "`daftar()` memerlukan anotasi tipe, mis. `ubah d: Daftar<bil> = daftar()`".into(), "E0358");
                        Ty::Daftar(Box::new(Ty::Bil))
                    }
                }
            }
            PETA_BARU | HIMPUNAN_BARU => match harap {
                Some(t @ Ty::Peta(..)) if nama == PETA_BARU => t.clone(),
                Some(t @ Ty::Himpunan(_)) if nama == HIMPUNAN_BARU => t.clone(),
                Some(Ty::Galat) => Ty::Galat,
                _ => {
                    let contoh = match nama == PETA_BARU {
                        true => "ubah p: Peta<teks, bil> = peta()",
                        false => "ubah h: Himpunan<teks> = himpunan()",
                    };
                    let pesan = format!("`{nama}` memerlukan anotasi tipe, mis. `{contoh}`");
                    self.galat(e.span, pesan, "E0358");
                    match nama == PETA_BARU {
                        true => Ty::Peta(Box::new(Ty::Bil), Box::new(Ty::Bil)),
                        false => Ty::Himpunan(Box::new(Ty::Bil)),
                    }
                }
            },
            "tambah" => {
                if args.len() != 2 {
                    self.galat(
                        e.span,
                        "`tambah` memerlukan 2 argumen: wadah dan nilai".into(),
                        "E0359",
                    );
                    self.buang(args);
                    return Ty::Kosong;
                }
                self.ctx.jangan_pindah += 1;
                let t0 = self.eks(&args[0], None);
                self.ctx.jangan_pindah -= 1;
                self.tunda_ubah(&args[0]);
                let elemen = match &t0 {
                    Ty::Ref { ubah: true, dalam } => match &**dalam {
                        Ty::Daftar(t) => (**t).clone(),
                        _ => {
                            self.galat(
                                args[0].span,
                                format!(
                                    "`tambah` memerlukan `&ubah Daftar<T>`, bukan `{}`",
                                    t0.sebutan()
                                ),
                                "E0360",
                            );
                            Ty::Galat
                        }
                    },
                    _ => {
                        self.galat(
                            args[0].span,
                            format!("`tambah` memerlukan `&ubah Daftar<T>`, bukan `{}` (tulis `tambah(&ubah d, x)`)", t0.sebutan()),
                            "E0360",
                        );
                        Ty::Galat
                    }
                };
                let wadah = self.tempat_wadah(&args[0]);
                let t1 = self.elemen_masuk(&args[1], &elemen, wadah.as_ref());
                if !self.cocok(&elemen, &t1) {
                    self.galat(
                        args[1].span,
                        format!(
                            "`tambah` mengharapkan `{}`, tetapi diberi `{}`",
                            elemen.sebutan(),
                            t1.sebutan()
                        ),
                        "E0361",
                    );
                }
                Ty::Kosong
            }
            "sisip" => {
                if args.len() != 3 {
                    self.galat(
                        e.span,
                        "`sisip` memerlukan 3 argumen: wadah, indeks, dan nilai".into(),
                        "E0359",
                    );
                    self.buang(args);
                    return Ty::Kosong;
                }
                self.ctx.jangan_pindah += 1;
                let t0 = self.eks(&args[0], None);
                self.ctx.jangan_pindah -= 1;
                self.tunda_ubah(&args[0]);
                let elemen = match &t0 {
                    Ty::Ref { ubah: true, dalam } => match &**dalam {
                        Ty::Daftar(t) => (**t).clone(),
                        _ => {
                            self.galat(
                                args[0].span,
                                format!(
                                    "`sisip` memerlukan `&ubah Daftar<T>`, bukan `{}`",
                                    t0.sebutan()
                                ),
                                "E0360",
                            );
                            Ty::Galat
                        }
                    },
                    _ => {
                        self.galat(
                            args[0].span,
                            format!("`sisip` memerlukan `&ubah Daftar<T>`, bukan `{}` (tulis `sisip(&ubah d, i, x)`)", t0.sebutan()),
                            "E0360",
                        );
                        Ty::Galat
                    }
                };
                let ti = self.eks(&args[1], Some(&Ty::Bil));
                if !self.bulat(&ti) {
                    self.galat(
                        args[1].span,
                        format!(
                            "indeks `sisip` harus bilangan bulat, bukan `{}`",
                            ti.sebutan()
                        ),
                        "E0365",
                    );
                }
                let wadah = self.tempat_wadah(&args[0]);
                let tv = self.elemen_masuk(&args[2], &elemen, wadah.as_ref());
                if !self.cocok(&elemen, &tv) {
                    self.galat(
                        args[2].span,
                        format!(
                            "`sisip` mengharapkan `{}`, tetapi diberi `{}`",
                            elemen.sebutan(),
                            tv.sebutan()
                        ),
                        "E0361",
                    );
                }
                Ty::Kosong
            }
            "hapus" => {
                if args.len() != 2 {
                    self.galat(
                        e.span,
                        "`hapus` memerlukan 2 argumen: wadah dan indeks".into(),
                        "E0359",
                    );
                    self.buang(args);
                    return Ty::Kosong;
                }
                self.ctx.jangan_pindah += 1;
                let t0 = self.eks(&args[0], None);
                self.ctx.jangan_pindah -= 1;
                self.tunda_ubah(&args[0]);
                let sah = matches!(
                    &t0,
                    Ty::Ref { ubah: true, dalam } if matches!(&**dalam, Ty::Daftar(_))
                );
                if !sah {
                    self.galat(
                        args[0].span,
                        format!("`hapus` memerlukan `&ubah Daftar<T>`, bukan `{}` (tulis `hapus(&ubah d, i)`)", t0.sebutan()),
                        "E0360",
                    );
                }
                let ti = self.eks(&args[1], Some(&Ty::Bil));
                if !self.bulat(&ti) {
                    self.galat(
                        args[1].span,
                        format!(
                            "indeks `hapus` harus bilangan bulat, bukan `{}`",
                            ti.sebutan()
                        ),
                        "E0365",
                    );
                }
                Ty::Kosong
            }
            "panjang" => {
                if args.len() != 1 {
                    self.galat(e.span, "`panjang` memerlukan 1 argumen".into(), "E0362");
                }
                let t = match args.first() {
                    Some(a) => {
                        self.ctx.jangan_pindah += 1;
                        let t = self.eks_wadah(a);
                        self.ctx.jangan_pindah -= 1;
                        t
                    }
                    None => Ty::Galat,
                };
                let t = match t {
                    Ty::Ref { dalam, .. } => *dalam,
                    lain => lain,
                };
                if !matches!(t, Ty::Teks | Ty::Irisan(_) | Ty::Array(_, _)) && !t.wadah() {
                    self.galat(
                        e.span,
                        format!("`panjang` tidak berlaku untuk `{}`", t.sebutan()),
                        "E0363",
                    );
                }
                Ty::Bil
            }
            "ambil" => {
                let peta = args.len() == 3;
                if args.len() != 2 && !peta {
                    self.galat(
                        e.span,
                        "`ambil` memerlukan 2 argumen: wadah dan indeks".into(),
                        "E0364",
                    );
                    self.buang(args);
                    return Ty::Galat;
                }
                self.ctx.jangan_pindah += 1;
                let t = self.eks_wadah(&args[0]);
                self.ctx.jangan_pindah -= 1;
                let t = match t {
                    Ty::Ref { dalam, .. } => *dalam,
                    lain => lain,
                };
                if matches!(t, Ty::Peta(..)) {
                    return self.baca_peta(e, "ambil", &t, args);
                }
                if peta {
                    if t != Ty::Galat {
                        let pesan = format!(
                            "`ambil` dengan nilai bawaan hanya untuk `Peta<K, V>`, bukan `{}`",
                            t.sebutan()
                        );
                        self.galat(e.span, pesan, "E0364");
                    }
                    self.buang(&args[1..]);
                    return Ty::Galat;
                }
                let (penerima, posisi_pinjaman) = self.pinjam_baca_indeks(&t, &args[0]);
                let ti = self.eks(&args[1], Some(&Ty::Bil));
                self.lepas_pinjam_baca(&penerima, posisi_pinjaman);
                if !self.bulat(&ti) {
                    self.galat(
                        args[1].span,
                        format!("indeks harus bilangan bulat, bukan `{}`", ti.sebutan()),
                        "E0365",
                    );
                }
                match &t {
                    Ty::Array(e2, _) | Ty::Irisan(e2) | Ty::Daftar(e2) => {
                        self.larang_pindah_elemen(e.span, &args[0], e2);
                        (**e2).clone()
                    }
                    Ty::Teks => Ty::Huruf,
                    _ => {
                        self.galat(
                            args[0].span,
                            format!("`ambil` tidak berlaku untuk `{}`", t.sebutan()),
                            "E0366",
                        );
                        Ty::Galat
                    }
                }
            }
            "gagal" => {
                if self.ctx.dalam_kontrak {
                    let pesan = "`gagal` tidak boleh dipakai di dalam kontrak: kontrak dibuktikan, tidak dijalankan";
                    self.galat(e.span, pesan.into(), "E0399");
                }
                if args.len() != 1 {
                    self.galat(e.span, "`gagal` memerlukan 1 argumen teks".into(), "E0368");
                }
                for a in args {
                    let t = self.eks(a, Some(&Ty::Teks));
                    if t != Ty::Teks {
                        self.galat(
                            a.span,
                            format!("`gagal` memerlukan `teks`, bukan `{}`", t.sebutan()),
                            "E0369",
                        );
                    }
                }
                Ty::Kosong
            }
            lain => {
                self.galat(
                    e.span,
                    format!("fungsi bawaan `{}` tidak dikenal", lain),
                    "E0367",
                );
                self.buang(args);
                Ty::Kosong
            }
        }
    }
}

/// Literal (atau larik literal) yang nilainya sama setiap kali dievaluasi.
fn literal_tetap(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Bil(_)
        | ExprKind::Huruf(_)
        | ExprKind::Pecah(_)
        | ExprKind::Teks(_)
        | ExprKind::Log(_) => true,
        ExprKind::Uner(UnOp::Neg, a) | ExprKind::Ulang { nilai: a, .. } => literal_tetap(a),
        ExprKind::ArrayLit(isi) => isi.iter().all(literal_tetap),
        _ => false,
    }
}

/// `f(x)` dengan `x: &ubah T` untuk parameter `&T`: pinjamannya diteruskan
/// hanya untuk dibaca.
pub(super) fn diteruskan_sebagai_baca(a: &Expr, harap: &Ty, dapat: &Ty) -> bool {
    let nama = matches!(a.kind, ExprKind::Var(_) | ExprKind::Indeks { .. });
    nama && matches!(
        (harap, dapat),
        (Ty::Ref { ubah: false, dalam: x }, Ty::Ref { ubah: true, dalam: y }) if x == y
    )
}
