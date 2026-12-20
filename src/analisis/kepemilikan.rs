//! Kepemilikan dan peminjaman: penggabungan keadaan pindah di loop dan
//! percabangan, pinjaman aktif, serta resolusi tempat (`a.b[i]`).

use super::*;

impl Pemeriksa<'_> {
    pub(super) fn gabung_pindah(akhir: &Kepemilikan, gabungan: &mut Kepemilikan) {
        for (i, lap) in akhir.lingkup.iter().enumerate() {
            let Some(gab) = gabungan.lingkup.get_mut(i) else {
                continue;
            };
            for (nama, a) in lap {
                let Some(g) = gab.get_mut(nama) else {
                    continue;
                };
                if g.id != a.id {
                    continue;
                }
                if a.dipindah {
                    g.dipindah = true;
                    g.dipindah_medan.clear();
                } else if !g.dipindah {
                    for p in &a.dipindah_medan {
                        if !g.dipindah_medan.contains(p) {
                            g.dipindah_medan.push(p.clone());
                        }
                    }
                }
            }
        }
    }

    pub(super) fn gabung_hasil(hasil: &mut Option<Kepemilikan>, state: &Kepemilikan) {
        if let Some(g) = hasil {
            Self::gabung_pindah(state, g);
        } else {
            *hasil = Some(state.clone());
        }
    }

    pub(super) fn cari_lingkup<'a>(k: &'a Kepemilikan, nama: &str) -> Option<&'a Var> {
        k.lingkup.iter().rev().find_map(|l| l.get(nama))
    }

    /// Buang pengikatan yang cakupannya berakhir bersama iterasi. Hanya
    /// pengikatan dengan id yang sama dengan keadaan masuk loop yang boleh
    /// membawa status pindah ke iterasi berikutnya.
    pub(super) fn proyeksi_loop(awal: &Kepemilikan, snap: &Kepemilikan) -> Kepemilikan {
        let mut hasil = awal.clone();
        for (i, lap) in awal.lingkup.iter().enumerate() {
            let Some(lap_snap) = snap.lingkup.get(i) else {
                continue;
            };
            for (nama, v) in lap {
                let Some(sv) = lap_snap.get(nama) else {
                    continue;
                };
                if sv.id != v.id {
                    continue;
                }
                if let Some(h) = hasil.lingkup.get_mut(i).and_then(|l| l.get_mut(nama)) {
                    h.dipindah = sv.dipindah;
                    h.dipindah_medan = sv.dipindah_medan.clone();
                }
            }
        }
        let mut pinjaman = awal.pinjaman.clone();
        for (id, daftar) in &snap.pinjaman {
            for p in daftar {
                let Some(oleh) = &p.oleh else {
                    continue;
                };
                let (Some(v_hasil), Some(v_snap)) = (
                    Self::cari_lingkup(&hasil, oleh),
                    Self::cari_lingkup(snap, oleh),
                ) else {
                    continue;
                };
                if v_hasil.id != v_snap.id {
                    continue;
                }
                let sudah = pinjaman.get(id).is_some_and(|d| {
                    d.iter()
                        .any(|q| q.ubah == p.ubah && q.oleh == p.oleh && q.kedalaman == p.kedalaman)
                });
                if !sudah {
                    pinjaman.entry(*id).or_default().push(p.clone());
                }
            }
        }
        hasil.pinjaman = pinjaman;
        hasil
    }

    pub(super) fn periksa_pindah_loop(&mut self, awal: &Kepemilikan, p: &ProbeLoop) {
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
        self.pulihkan_kepemilikan(awal);
        self.probe_pindah = true;
        self.probe_pesan = None;
        self.terjangkau = true;
        self.masuk();
        if let Some((nama, ty)) = p.binder.clone() {
            let k = self.ctx.kedalaman;
            let id = self.id_var();
            self.ctx.lingkup.last_mut().unwrap().insert(
                nama.to_string(),
                Var {
                    id,
                    ty,
                    ubah: false,
                    dipindah: false,
                    dipindah_medan: Vec::new(),
                    kedalaman: k,
                },
            );
        }
        if let Some((id, oleh)) = p.loan.clone() {
            self.ctx.pinjaman.entry(id).or_default().push(Pinjaman {
                ubah: false,
                oleh: Some(oleh),
                jalur: String::new(),
                kedalaman: self.ctx.kedalaman,
            });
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

        self.pulihkan_kepemilikan(awal);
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

    pub(super) fn selesaikan_loop(
        &mut self,
        awal: &Kepemilikan,
        p: &ProbeLoop,
        keluar: KeluarLoop,
    ) {
        let alur = alur_blok(p.badan);
        let akhir_badan = self.rekam_kepemilikan();
        let mut berikut = awal.clone();
        let mut ada_berikut = false;
        if alur.jatuh {
            berikut = akhir_badan.clone();
            ada_berikut = true;
        }
        for st in &keluar.lanjut {
            let proyeksi = Self::proyeksi_loop(awal, st);
            if ada_berikut {
                Self::gabung_pindah(&proyeksi, &mut berikut);
            } else {
                berikut = proyeksi;
                ada_berikut = true;
            }
        }

        let mut keluar_state = awal.clone();
        if alur.jatuh {
            Self::gabung_pindah(&akhir_badan, &mut keluar_state);
        }
        for st in keluar.henti.iter().chain(keluar.lanjut.iter()) {
            let proyeksi = Self::proyeksi_loop(awal, st);
            Self::gabung_pindah(&proyeksi, &mut keluar_state);
        }

        if ada_berikut {
            self.periksa_pindah_loop(&berikut, p);
        }
        self.pulihkan_kepemilikan(&keluar_state);
    }

    pub(super) fn id_var(&mut self) -> u64 {
        self.ctx.id_berikut += 1;
        self.ctx.id_berikut
    }

    pub(super) fn jalur_bertumpuk(a: &str, b: &str) -> bool {
        a.is_empty()
            || b.is_empty()
            || a == b
            || a.starts_with(&format!("{}.", b))
            || b.starts_with(&format!("{}.", a))
    }

    pub(super) fn pinjaman_aktif(
        &self,
        id: u64,
        akar: &str,
        jalur: &str,
        ubah_saja: bool,
    ) -> Option<String> {
        if let Some(d) = self.ctx.pinjaman.get(&id) {
            for p in d {
                if (!ubah_saja || p.ubah) && Self::jalur_bertumpuk(&p.jalur, jalur) {
                    return Some(match (&p.oleh, p.ubah) {
                        (Some(v), true) => format!("`&ubah {}` yang disimpan di `{}`", akar, v),
                        (Some(v), false) => format!("`&{}` yang disimpan di `{}`", akar, v),
                        (None, true) => format!("`&ubah {}` sementara", akar),
                        (None, false) => format!("`&{}` sementara", akar),
                    });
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
        let penerima = if matches!(t, Ty::Daftar(_)) {
            match &e.kind {
                ExprKind::Alamat { dasar, .. } => self.tempat(dasar),
                _ => self.tempat(e),
            }
        } else {
            None
        };
        let posisi = penerima
            .as_ref()
            .map(|p| self.ctx.pinjaman.entry(p.id).or_default().len());
        if let Some(p) = &penerima {
            let kedalaman = self.ctx.kedalaman;
            self.ctx.pinjaman.entry(p.id).or_default().push(Pinjaman {
                ubah: false,
                oleh: None,
                jalur: p.jalur.clone(),
                kedalaman,
            });
        }
        (penerima, posisi)
    }

    pub(super) fn lepas_pinjam_baca(&mut self, penerima: &Option<Tempat>, posisi: Option<usize>) {
        if let (Some(p), Some(pos)) = (penerima, posisi) {
            if let Some(d) = self.ctx.pinjaman.get_mut(&p.id) {
                if pos < d.len() {
                    d.remove(pos);
                }
            }
        }
    }

    pub(super) fn tempat(&mut self, e: &Expr) -> Option<Tempat> {
        match &e.kind {
            ExprKind::Var(n) => {
                let v = self.cari(n)?.clone();
                self.catat_tipe(e.id, v.ty.clone());
                Some(Tempat {
                    id: v.id,
                    ty: v.ty,
                    ubah: v.ubah,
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
                    format!("tidak boleh menulis `{}` selama ada {}", t.akar, p),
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

    pub(super) fn tandai_pindah(&mut self, akar: &str, jalur: &str) {
        if let Some(v) = self.cari_mut(akar) {
            if jalur.is_empty() {
                v.dipindah = true;
                v.dipindah_medan.clear();
            } else {
                v.dipindah_medan
                    .retain(|p| p != jalur && !p.starts_with(&format!("{}.", jalur)));
                v.dipindah_medan.push(jalur.to_string());
            }
        }
    }

    pub(super) fn bersihkan_pindah(&mut self, akar: &str, jalur: &str) {
        if let Some(v) = self.cari_mut(akar) {
            if jalur.is_empty() {
                v.dipindah = false;
                v.dipindah_medan.clear();
            } else {
                v.dipindah_medan
                    .retain(|p| p != jalur && !p.starts_with(&format!("{}.", jalur)));
            }
        }
    }
}
