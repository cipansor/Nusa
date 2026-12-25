//! Kepemilikan dan peminjaman: penggabungan keadaan pindah di loop dan
//! percabangan, pinjaman aktif, serta resolusi tempat (`a.b[i]`).

use super::*;

impl Pemeriksa<'_> {
    /// Periksa satu cabang dari keadaan `dasar`, lalu kembali ke `dasar`.
    /// Bila cabang dapat jatuh ke pernyataan berikutnya, keadaan akhirnya
    /// digabung ke `gabungan`.
    pub(super) fn cabang(
        &mut self,
        dasar: &Tanda,
        c: &Cabang,
        gabungan: &mut Option<Delta>,
        nilai: Option<&mut NilaiCabang>,
    ) {
        if let Some(e) = c.pindah {
            self.pindahkan_muatan(e);
        }
        self.masuk();
        if let Some((t, ubah, span)) = &c.pinjam {
            let pinjaman = Pinjaman {
                ubah: *ubah,
                oleh: Some("`cocok`".into()),
                jalur: t.jalur.clone(),
                kedalaman: self.kedalaman(),
            };
            self.dorong_pinjaman(t.id, &t.akar, pinjaman, *span);
        }
        for (nama, ty) in &c.ikat {
            if self.ctx.kd.ada_di_lingkup_ini(nama) {
                self.galat(
                    c.span,
                    format!("`{}` mengikat dua muatan pada pola yang sama", nama),
                    "E0305",
                );
            }
            self.deklarasi_var(nama, ty.clone(), false);
        }
        self.badan(c.blok, nilai);
        self.keluar();
        let akhir = alur_blok(c.blok).jatuh.then(|| self.ctx.kd.rekam(dasar));
        self.ctx.kd.kembali(dasar);
        if let Some(d) = akhir {
            self.gabung_hasil(gabungan, d);
        }
    }

    /// Muatan di tempat `e` berpindah ke ikatan `kasus`, jadi `e` tidak dapat
    /// dipakai lagi. Nilai sementara tidak perlu ditandai.
    fn pindahkan_muatan(&mut self, e: &Expr) {
        let Some(t) = self.tempat(e) else {
            return;
        };
        let sebutan = sebutan_tempat(&t.akar, &t.jalur);
        if t.lewat_ref {
            self.galat_saran(
                e.span,
                format!(
                    "muatan `{}` tidak dapat dipindahkan keluar dari pinjaman",
                    sebutan
                ),
                "E0377",
                format!("cocokkan rujukannya: `cocok &{} {{ … }}`", sebutan),
            );
            return;
        }
        if let Some(p) = self.pinjaman_aktif(t.id, &t.akar, &t.jalur, false) {
            self.galat(
                e.span,
                format!("tidak dapat memindahkan `{}` selama ada {}", sebutan, p),
                "E0331",
            );
        }
        self.tandai_pindah(&t.akar, &t.jalur, e.span);
    }

    /// Gabungkan keadaan akhir satu jalan alur. Keadaan sekarang harus
    /// keadaan dasar percabangan. Pinjaman diambil dari jalan pertama.
    pub(super) fn gabung_hasil(&self, hasil: &mut Option<Delta>, d: Delta) {
        match hasil {
            Some(g) => g.gabung(d.var(), &self.ctx.kd),
            None => *hasil = Some(d),
        }
    }

    pub(super) fn mulai_loop(&mut self) {
        let tanda = self.ctx.kd.tanda();
        let keluar = KeluarLoop {
            tanda,
            henti: self.ctx.kd.gabungan_baru(),
            lanjut: self.ctx.kd.gabungan_baru(),
        };
        self.ctx.keluar_loop.push(keluar);
    }

    pub(super) fn periksa_pindah_loop(&mut self, berikut: &Delta, p: &ProbeLoop) {
        if self.probe_pindah || !self.terjangkau {
            return;
        }
        let simpan_id = self.ctx.id_berikut;
        let simpan_jangan = self.ctx.jangan_pindah;
        let simpan_dasar = self.ctx.sebagai_dasar;
        let simpan_selama = self.ctx.dalam_selama;
        let simpan_jamin = self.ctx.dalam_jamin;
        let simpan_terjangkau = self.terjangkau;

        // Periksa badan sekali lagi dari keadaan akhir iterasi pertama. Ini
        // menangkap pemakaian nilai yang dipindahkan pada iterasi berikutnya,
        // tanpa menolak badan yang menginisialisasi ulang lebih dulu.
        let tanda = self.ctx.kd.tanda();
        self.ctx.kd.terapkan(berikut);
        self.probe_pindah = true;
        self.probe_pesan = None;
        self.terjangkau = true;
        self.masuk();
        if let Some((nama, ty)) = p.binder.clone() {
            self.deklarasi_var(nama, ty, false);
        }
        if let Some((id, jalur, oleh)) = p.loan.clone() {
            let pinjaman = Pinjaman {
                ubah: false,
                oleh: Some(oleh.clone()),
                jalur,
                kedalaman: self.kedalaman(),
            };
            self.dorong_pinjaman(id, &oleh, pinjaman, p.span);
        }
        if let Some(k) = p.kond {
            self.eks(k, Some(&Ty::Log));
        }
        for inv in p.invarian {
            self.eks(inv, Some(&Ty::Log));
        }
        self.ctx.dalam_selama += 1;
        self.badan_loop(p.badan);
        self.ctx.dalam_selama -= 1;
        self.keluar();
        let pesan = self.probe_pesan.take();
        self.probe_pindah = false;

        self.ctx.kd.kembali(&tanda);
        self.ctx.id_berikut = simpan_id;
        self.ctx.jangan_pindah = simpan_jangan;
        self.ctx.sebagai_dasar = simpan_dasar;
        self.ctx.dalam_selama = simpan_selama;
        self.ctx.dalam_jamin = simpan_jamin;
        self.terjangkau = simpan_terjangkau;

        if let Some(pesan) = pesan {
            if !self.s.diag.iter().any(|d| d.kode == "E0320") {
                self.galat(
                    p.span,
                    format!(
                        "iterasi berikutnya akan memakai nilai yang sudah dipindahkan: {}",
                        pesan
                    ),
                    "E0320",
                );
            }
        }
    }

    /// Dipanggil setelah badan loop diperiksa sekali (keadaan sekarang =
    /// akhir badan). Keadaan sesudah loop adalah gabungan keadaan awal, akhir
    /// badan, dan setiap `henti`/`lanjut`; awal iterasi kedua (untuk
    /// pemeriksaan ulang) adalah gabungan akhir badan dan setiap `lanjut`.
    pub(super) fn selesaikan_loop(&mut self, p: &ProbeLoop) {
        let Some(keluar) = self.ctx.keluar_loop.pop() else {
            return;
        };
        let tanda = keluar.tanda;
        let badan = alur_blok(p.badan).jatuh.then(|| self.ctx.kd.rekam(&tanda));
        self.ctx.kd.kembali(&tanda);
        let henti = self.ctx.kd.tuntaskan(keluar.henti);
        let lanjut = self.ctx.kd.tuntaskan(keluar.lanjut);

        let mut berikut = badan.clone();
        if let Some(l) = &lanjut {
            match &mut berikut {
                Some(b) => b.gabung(l, &self.ctx.kd),
                None => berikut = Some(Delta::dari_var(l.clone())),
            }
        }

        let mut sesudah = Delta::default();
        for v in [
            badan.as_ref().map(|b| b.var()),
            henti.as_ref(),
            lanjut.as_ref(),
        ]
        .into_iter()
        .flatten()
        {
            sesudah.gabung(v, &self.ctx.kd);
        }

        if let Some(b) = &berikut {
            self.periksa_pindah_loop(b, p);
        }
        self.ctx.kd.terapkan(&sesudah);
    }

    pub(super) fn id_var(&mut self) -> u64 {
        self.ctx.id_berikut += 1;
        self.ctx.id_berikut
    }

    /// Kedua jalur menunjuk ke memori yang (mungkin) sama: salah satunya
    /// awalan yang lain, dihitung per ruas (`d` dan `d[]` bertumpuk, `d` dan
    /// `data` tidak). Semua elemen satu wadah dianggap sama.
    pub(super) fn jalur_bertumpuk(a: &str, b: &str) -> bool {
        let (pendek, panjang) = if a.len() <= b.len() { (a, b) } else { (b, a) };
        panjang.strip_prefix(pendek).is_some_and(|sisa| {
            pendek.is_empty() || sisa.is_empty() || sisa.starts_with(['.', '['])
        })
    }

    pub(super) fn pinjaman_aktif(
        &self,
        id: u64,
        akar: &str,
        jalur: &str,
        ubah_saja: bool,
    ) -> Option<String> {
        {
            for p in self.ctx.kd.pinjaman(id) {
                if (!ubah_saja || p.ubah) && Self::jalur_bertumpuk(&p.jalur, jalur) {
                    return Some(p.sebutan(akar));
                }
            }
        }
        None
    }

    /// Pinjaman baca sementara selama indeks dievaluasi agar wadah daftar
    /// tidak dipindahkan; mutasi lewat rujukan yang sudah ada tetap boleh.
    pub(super) fn pinjam_baca_indeks(
        &mut self,
        t: &Ty,
        e: &Expr,
    ) -> (Option<Tempat>, Option<usize>) {
        if matches!(t, Ty::Daftar(_)) {
            self.kunci_baca(e)
        } else {
            (None, None)
        }
    }

    /// Pinjam `e` untuk dibaca sampai [`Self::lepas_pinjam_baca`].
    pub(super) fn kunci_baca(&mut self, e: &Expr) -> (Option<Tempat>, Option<usize>) {
        let penerima = match &e.kind {
            ExprKind::Alamat { dasar, .. } => self.tempat(dasar),
            _ => self.tempat(e),
        };
        let posisi = match &penerima {
            Some(p) => {
                let pinjaman = Pinjaman {
                    ubah: false,
                    oleh: None,
                    jalur: p.jalur.clone(),
                    kedalaman: self.kedalaman(),
                };
                self.dorong_pinjaman(p.id, &p.akar, pinjaman, e.span)
            }
            None => None,
        };
        (penerima, posisi)
    }

    pub(super) fn lepas_pinjam_baca(&mut self, penerima: &Option<Tempat>, posisi: Option<usize>) {
        if let (Some(p), Some(pos)) = (penerima, posisi) {
            self.ctx.kd.buang(p.id, pos);
        }
    }

    pub(super) fn tempat(&mut self, e: &Expr) -> Option<Tempat> {
        match &e.kind {
            ExprKind::Var(n) => {
                let v = self.cari(n)?;
                let (id, ty, ubah) = (v.id, v.ty.clone(), v.ubah);
                self.catat_tipe(e.id, ty.clone());
                Some(Tempat {
                    id,
                    ty,
                    ubah,
                    akar: n.clone(),
                    jalur: String::new(),
                    lewat_ref: false,
                })
            }
            ExprKind::Medan { dasar, nama } => {
                let d = self.tempat(dasar)?;
                let (ty_dasar, ubah, lewat_ref) = match &d.ty {
                    Ty::Ref { dalam, ubah } => ((**dalam).clone(), *ubah, true),
                    lain => (lain.clone(), d.ubah, d.lewat_ref),
                };
                let nama_struk = nama_tipe(&ty_dasar)?;
                let info = self.s.struk.get(nama_struk)?;
                let idx = *info.indeks.get(nama)?;
                let ty = info.medan[idx].1.clone();
                self.catat_tipe(e.id, ty.clone());
                let jalur = if d.jalur.is_empty() {
                    nama.clone()
                } else {
                    format!("{}.{}", d.jalur, nama)
                };
                Some(Tempat {
                    id: d.id,
                    ty,
                    ubah,
                    akar: d.akar,
                    jalur,
                    lewat_ref,
                })
            }
            ExprKind::Indeks { dasar, .. } => {
                let d = self.tempat(dasar)?;
                let (wadah, ubah, lewat_ref) = match &d.ty {
                    Ty::Ref { dalam, ubah } => (&**dalam, *ubah, true),
                    lain => (lain, d.ubah, d.lewat_ref),
                };
                let ty = match wadah {
                    Ty::Array(t, _) | Ty::Irisan(t) | Ty::Daftar(t) => (**t).clone(),
                    _ => return None,
                };
                self.catat_tipe(e.id, ty.clone());
                let jalur = format!("{}[]", d.jalur);
                Some(Tempat {
                    id: d.id,
                    ty,
                    ubah,
                    akar: d.akar,
                    jalur,
                    lewat_ref,
                })
            }
            _ => None,
        }
    }

    pub(super) fn tempat_tugas(&mut self, e: &Expr, konteks: &str) -> Option<Tempat> {
        let t = self.tempat(e);
        if t.is_none() {
            self.galat(
                e.span,
                format!(
                    "{} memerlukan variabel atau medan, bukan ekspresi sementara",
                    konteks
                ),
                "E0301",
            );
        }
        t
    }

    pub(super) fn perlu_tempat(&mut self, e: &Expr, konteks: &str) -> Option<Tempat> {
        let t = self.tempat_tugas(e, konteks);
        if t.is_some() {
            self.periksa_indeks_tempat(e, true);
        }
        t
    }

    /// Tempat yang boleh ditulis harus mengevaluasi indeksnya, supaya
    /// metadata panggilan (dan pemindahan argumen) tidak hilang.
    pub(super) fn periksa_indeks_tempat(&mut self, e: &Expr, cek_tujuan: bool) {
        match &e.kind {
            ExprKind::Indeks { dasar, indeks } => {
                self.periksa_indeks_tempat(dasar, false);
                let sebelum = if cek_tujuan { self.tempat(e) } else { None };
                let ti = self.eks(indeks, Some(&Ty::Bil));
                if !self.bulat(&ti) {
                    self.galat(
                        indeks.span,
                        format!("indeks harus bilangan bulat, bukan `{}`", ti.sebutan()),
                        "E0335",
                    );
                }
                if let Some(t) = sebelum {
                    if let Some(p) = self.cek_tempat_tujuan_terpindah(&t) {
                        self.galat(
                            e.span,
                            format!("tempat tujuan `{}` tidak lagi hidup: {}", t.akar, p),
                            "E0320",
                        );
                    }
                }
            }
            ExprKind::Medan { dasar, .. } => {
                let sebelum = if cek_tujuan { self.tempat(e) } else { None };
                self.periksa_indeks_tempat(dasar, false);
                if let Some(t) = sebelum {
                    if let Some(p) = self.cek_tempat_tujuan_terpindah(&t) {
                        self.galat(
                            e.span,
                            format!("tempat tujuan `{}` tidak lagi hidup: {}", t.akar, p),
                            "E0320",
                        );
                    }
                }
            }
            _ => {}
        }
    }

    /// Tempat tujuan harus tetap hidup setelah nilai dan indeks dievaluasi.
    /// Pemindahan tepat pada medan tujuan diperbolehkan karena penugasan
    /// mengisinya kembali; pemindahan leluhur/keturunannya tidak.
    pub(super) fn cek_tempat_tujuan_terpindah(&self, t: &Tempat) -> Option<String> {
        let v = self.cari(&t.akar)?;
        if v.dipindah {
            return Some("seluruh nilai".to_string());
        }
        if t.jalur.is_empty() {
            return None;
        }
        let dasar = t.jalur.split('[').next().unwrap_or(&t.jalur);
        for p in &v.dipindah_medan {
            if p == &t.jalur {
                continue;
            }
            let konflik = p == dasar
                || p.starts_with(&format!("{}.", dasar))
                || dasar.starts_with(&format!("{}.", p));
            if konflik {
                return Some(format!("medan `{}`", p));
            }
        }
        None
    }

    pub(super) fn periksa_tempat_tujuan(&mut self, t: &Tempat, span: Span) {
        if let Some(p) = self.cek_tempat_tujuan_terpindah(t) {
            self.galat(
                span,
                format!("tempat tujuan `{}` tidak lagi hidup: {}", t.akar, p),
                "E0320",
            );
        }
        if let Some(p) = self.pinjaman_aktif(t.id, &t.akar, &t.jalur, false) {
            if self.pinjaman_dari_lain(t.id) {
                self.galat(
                    span,
                    format!(
                        "tidak boleh menulis `{}` selama ada {}",
                        sebutan_tempat(&t.akar, &t.jalur),
                        p
                    ),
                    "E0307",
                );
            }
        }
    }

    /// `Some(jejak)` bila `akar.jalur` tidak boleh dipakai karena sudah
    /// dipindah (seluruhnya, leluhurnya, atau salah satu keturunannya).
    pub(super) fn cek_terpindah(&self, akar: &str, jalur: &str) -> Option<String> {
        let v = self.cari(akar)?;
        if v.dipindah {
            return Some("seluruh nilai".to_string());
        }
        if jalur.is_empty() {
            return v.dipindah_medan.first().map(|p| format!("medan `{}`", p));
        }
        for p in &v.dipindah_medan {
            let konflik = p == jalur
                || p.starts_with(&format!("{}.", jalur))
                || jalur.starts_with(&format!("{}.", p));
            if konflik {
                return Some(format!("medan `{}`", p));
            }
        }
        None
    }

    pub(super) fn tandai_pindah(&mut self, akar: &str, jalur: &str, span: Span) {
        if !self.ctx.kd.tandai_pindah(akar, jalur) {
            self.galat(
                span,
                format!(
                    "terlalu banyak medan `{}` yang dipindahkan satu per satu (batas {}); pindahkan seluruh nilainya",
                    akar,
                    keadaan::MAKS_MEDAN_PINDAH
                ),
                "E0393",
            );
        }
    }

    pub(super) fn bersihkan_pindah(&mut self, akar: &str, jalur: &str) {
        self.ctx.kd.bersihkan_pindah(akar, jalur);
    }
}
