//! Pemeriksaan pernyataan: deklarasi, penugasan, kendali alur, dan loop.

use super::panggilan::diteruskan_sebagai_baca;
use super::*;

impl Pemeriksa<'_> {
    pub(super) fn blok(&mut self, b: &Block) {
        self.masuk();
        self.badan(b, None);
        self.keluar_blok(b);
    }

    pub(super) fn badan_loop(&mut self, b: &Block) {
        self.badan(b, None);
    }

    /// Pernyataan-pernyataan `b`, lalu nilainya bila `b` cabang `jika`/`cocok`
    /// yang dipakai sebagai nilai.
    pub(super) fn badan(&mut self, b: &Block, nilai: Option<&mut NilaiCabang>) {
        self.isi_blok(b, |s, jatuh| {
            if let Some(n) = nilai {
                s.nilai_cabang(b, jatuh, n);
            }
        });
    }

    /// Pernyataan-pernyataan `b`, lalu `akhir`, yang diberi tahu apakah
    /// pernyataan itu dapat selesai.
    pub(super) fn isi_blok(&mut self, b: &Block, akhir: impl FnOnce(&mut Self, bool)) {
        let mut jatuh = self.terjangkau;
        // Efek pernyataan yang tidak terjangkau dibuang di akhir blok.
        let mut mati: Option<Tanda> = None;
        for st in &b.stmts {
            if !jatuh && mati.is_none() {
                mati = Some(self.ctx.kd.tanda());
            }
            let simpan = self.terjangkau;
            self.terjangkau = jatuh;
            self.stmt(st);
            self.akhir_pernyataan();
            self.terjangkau = simpan;
            jatuh = jatuh && alur_stmt(st).jatuh;
        }
        let simpan = std::mem::replace(&mut self.terjangkau, jatuh);
        akhir(self, jatuh);
        self.akhir_pernyataan();
        self.terjangkau = simpan;
        if let Some(t) = mati {
            self.ctx.kd.kembali(&t);
        }
    }

    pub(super) fn stmt(&mut self, st: &Stmt) {
        if self.stmt_lemma(st) {
            return;
        }
        match st {
            Stmt::Ikat {
                tetap,
                nama,
                ty,
                nilai,
                span,
            } => {
                if let Some(t) = ty {
                    if !self.s.tipe_sah(t) {
                        self.galat(*span, self.s.pesan_tipe("", t), "E0203");
                    }
                }
                let awal = self.ctx.kd.posisi_jurnal();
                // `tetap y = x` dengan `x: &T` nama lain untuk pinjaman yang
                // sama. `&ubah` tidak punya nama kedua dan variabel `ubah`
                // memerlukan nilainya sendiri, jadi di sana isinya yang diambil.
                let t_nilai = self.eks_simpan(nilai, ty.as_ref());
                let t_nilai = match &t_nilai {
                    Ty::Ref { ubah, .. } if ty.is_none() && (*ubah || !*tetap) => {
                        self.sebagai_nilai(nilai, t_nilai)
                    }
                    _ => t_nilai,
                };
                let diteruskan = ty
                    .as_ref()
                    .is_some_and(|t| diteruskan_sebagai_baca(nilai, t, &t_nilai));
                if diteruskan {
                    let nama = self.tempat(nilai).map_or("…".into(), |t| t.akar);
                    self.galat_saran(
                        nilai.span,
                        "pinjaman `&ubah` tidak dapat dipakai sebagai pinjaman baca begitu saja"
                            .into(),
                        "E0370",
                        format!("pinjam ulang isinya: `&{}`", nama),
                    );
                } else {
                    self.larang_salin_ubah(nilai, &t_nilai);
                }
                let peminjam = matches!(&t_nilai, Ty::Ref { .. })
                    || matches!(&t_nilai, Ty::Fungsi(f) if f.pegang != Pegang::Milik);
                if peminjam && !*tetap {
                    self.galat(
                        *span,
                        format!("variabel peminjam `{}` harus `tetap`", nama),
                        "E0302",
                    );
                }
                // Semua pinjaman yang dibuat untuk nilai ini (`&x`, `[&x, &y]`,
                // `f(&x)` yang mengembalikan irisan) kini dipegang `nama`.
                if mengandung_pinjaman(&t_nilai) {
                    let kedalaman = self.kedalaman();
                    self.ctx.kd.simpan_sementara_sejak(awal, nama, kedalaman);
                }
                let t_final = match ty {
                    Some(t) => {
                        if !diteruskan && !self.cocok(t, &t_nilai) {
                            let pesan = format!(
                                "variabel `{}` bertipe `{}` tetapi nilai bertipe `{}`",
                                nama,
                                t.sebutan(),
                                t_nilai.sebutan()
                            );
                            match closure::fungsi_dipinjamkan(t, &t_nilai) {
                                true => self.galat_saran(
                                    nilai.span,
                                    pesan,
                                    "E0303",
                                    "tulis tipenya `fungsi(…)` tanpa `&`: variabel ini memiliki fungsinya".into(),
                                ),
                                false => self.galat(nilai.span, pesan, "E0303"),
                            }
                        }
                        t.clone()
                    }
                    None => {
                        if matches!(t_nilai, Ty::Kosong) {
                            self.galat(
                                *span,
                                format!("variabel `{}` tidak boleh bertipe `kosong`", nama),
                                "E0304",
                            );
                        }
                        t_nilai.clone()
                    }
                };
                if self.ctx.kd.ada_di_lingkup_ini(nama) {
                    self.galat(
                        *span,
                        format!("`{}` sudah dideklarasikan pada blok ini", nama),
                        "E0305",
                    );
                }
                self.deklarasi_var(nama, t_final, !*tetap);
            }
            Stmt::Tugas {
                target,
                nilai,
                span,
            } => {
                // Nilai dievaluasi lebih dulu (sama seperti penafsir dan
                // codegen). Indeks tujuan baru dievaluasi setelahnya, agar
                // pembacaan nilai tidak salah dianggap terjadi setelah move.
                // `x = v` dengan `x` sebuah pinjaman mengganti isinya.
                let tempat = self
                    .tempat_tugas(target, "penugasan")
                    .map(|t| self.tembus(target, t));
                if let Some(t) = &tempat {
                    if t.ubah {
                        self.catat_ubah(&t.akar);
                    }
                    let ditangkap = self.ditangkap(&t.akar);
                    if !t.ubah && (self.takaman == 0 || ditangkap) && t.ty != Ty::Galat {
                        let kasus = self.ctx.ikatan_kasus.get(&t.id).cloned();
                        let kasus = kasus.filter(|_| !t.lewat_ref);
                        let pesan = if kasus.is_some() {
                            format!("`{}` adalah ikatan `kasus`, jadi bersifat tetap", t.akar)
                        } else if t.lewat_ref {
                            format!(
                                "tidak dapat menulis lewat pinjaman baca `{}`; pinjam dengan `&ubah` bila perlu diubah",
                                t.akar
                            )
                        } else {
                            format!(
                                "`{}` bersifat tetap; deklarasikan dengan `ubah` bila perlu diubah",
                                t.akar
                            )
                        };
                        match kasus {
                            Some(e) => {
                                let mut saran = format!("salin dulu: `ubah baru = {}`", t.akar);
                                if let Some(e) = e {
                                    saran += &format!(
                                        "; untuk mengubah muatannya di tempatnya, tulis `cocok &ubah {e} {{ … }}`"
                                    );
                                }
                                self.galat_saran(*span, pesan, "E0306", saran);
                            }
                            None => self.galat_tetap(*span, &t.akar, pesan, "E0306"),
                        }
                    }
                    if let Some(p) = self.pinjaman_aktif(t.id, &t.akar, &t.jalur, false) {
                        if self.pinjaman_dari_lain(t.id) {
                            self.galat(
                                *span,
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
                let t_target = tempat.as_ref().map_or(Ty::Galat, |t| t.ty.clone());
                let awal = self.ctx.kd.posisi_jurnal();
                let t_nilai = self.eks_simpan(nilai, Some(&t_target));
                if mengandung_pinjaman(&t_target) {
                    // Nilai barunya boleh menunjuk ke tempat lain; pemilik
                    // tempat itu harus hidup selama variabel tujuannya.
                    let pemegang = tempat
                        .as_ref()
                        .filter(|t| !t.lewat_ref && !self.ditangkap(&t.akar))
                        .and_then(|t| Some((t.akar.clone(), self.cari(&t.akar)?.kedalaman)));
                    let terjamin = match pemegang {
                        Some((akar, batas)) => self.umur_terjamin(nilai, awal, &akar, batas),
                        None => false,
                    };
                    if !terjamin {
                        self.galat(
                            nilai.span,
                            format!(
                                "nilai bertipe `{}` memuat pinjaman yang tidak terjamin hidup selama tujuannya; ikat ke variabel baru dengan `tetap`",
                                t_nilai.sebutan()
                            ),
                            "E0370",
                        );
                    }
                }
                if !self.cocok(&t_target, &t_nilai) {
                    self.galat(
                        nilai.span,
                        format!(
                            "tidak dapat menugaskan `{}` ke tempat bertipe `{}`",
                            t_nilai.sebutan(),
                            t_target.sebutan()
                        ),
                        "E0308",
                    );
                }
                if let Some(t) = &tempat {
                    if !matches!(target.kind, ExprKind::Var(_)) {
                        self.periksa_indeks_tempat(target, false);
                        self.periksa_tempat_tujuan(t, *span);
                    }
                    self.bersihkan_pindah(&t.akar, &t.jalur);
                }
            }
            Stmt::Jika {
                kond, maka, lain, ..
            } => {
                self.jika(kond, maka, lain.as_ref(), None);
            }
            Stmt::Selama {
                kond,
                invarian,
                badan,
                span,
            } => {
                let t = self.eks(kond, Some(&Ty::Log));
                if t != Ty::Log {
                    self.galat(
                        kond.span,
                        format!("kondisi `selama` harus `log`, bukan `{}`", t.sebutan()),
                        "E0309",
                    );
                }
                self.invarian(invarian);
                self.mulai_loop();
                self.ctx.dalam_selama += 1;
                self.blok(badan);
                self.ctx.dalam_selama -= 1;
                let probe = ProbeLoop {
                    badan,
                    span: *span,
                    kond: Some(kond),
                    invarian,
                    binder: Vec::new(),
                    loan: None,
                };
                self.selesaikan_loop(&probe);
            }
            Stmt::UntukRentang {
                nama,
                dari,
                sampai,
                invarian,
                badan,
                span,
                ..
            } => {
                let td = self.eks(dari, Some(&Ty::Bil));
                let ts = self.eks(sampai, Some(&Ty::Bil));
                if !self.bulat(&td) {
                    self.galat(
                        dari.span,
                        format!(
                            "batas `untuk` harus bilangan bulat, bukan `{}`",
                            td.sebutan()
                        ),
                        "E0310",
                    );
                }
                if !self.bulat(&ts) {
                    self.galat(
                        sampai.span,
                        format!(
                            "batas `untuk` harus bilangan bulat, bukan `{}`",
                            ts.sebutan()
                        ),
                        "E0311",
                    );
                }
                self.mulai_loop();
                self.masuk();
                self.ctx.dalam_selama += 1;
                self.deklarasi_var(nama, Ty::Bil, false);
                self.invarian(invarian);
                self.badan_loop(badan);
                self.ctx.dalam_selama -= 1;
                self.keluar_blok(badan);
                let probe = ProbeLoop {
                    badan,
                    span: *span,
                    kond: None,
                    invarian,
                    binder: vec![(nama.as_str(), Ty::Bil)],
                    loan: None,
                };
                self.selesaikan_loop(&probe);
            }
            Stmt::UntukIsi {
                nama,
                kedua,
                wadah,
                invarian,
                badan,
                span,
            } => {
                let awal = self.ctx.kd.posisi_jurnal();
                self.ctx.jangan_pindah += 1;
                let tw = self.eks_wadah(wadah);
                self.ctx.jangan_pindah -= 1;
                // Pinjam wadah selama badan loop. Tanpa ini, `tambah` di badan
                // bisa merealokasi buffer sementara kode native masih memakai
                // pointer lama (use-after-free).
                let wadah_tempat = self.tempat(wadah);
                // Rujukan ke wadah (`p: &[bil; 3]`) diiterasi seperti wadahnya.
                let tw = match tw {
                    Ty::Ref { dalam, .. } => *dalam,
                    lain => lain,
                };
                // `letak`: tipe variabel pertama bila ada dua.
                let (letak, elemen) = match (&tw, kedua) {
                    (Ty::Array(t, _) | Ty::Irisan(t) | Ty::Daftar(t), _) => {
                        (Ty::Bil, (**t).clone())
                    }
                    (Ty::Teks, _) => (Ty::Bil, Ty::Huruf),
                    (Ty::Peta(k, v), Some(_)) => ((**k).clone(), (**v).clone()),
                    (Ty::Peta(k, _) | Ty::Himpunan(k), None) => (Ty::Bil, (**k).clone()),
                    (Ty::Himpunan(k), Some(_)) => {
                        let pesan =
                            format!("`{}` hanya berisi satu nilai per putaran", tw.sebutan());
                        let saran = format!("tulis `untuk {nama} dalam …`");
                        self.galat_saran(wadah.span, pesan, "E0312", saran);
                        ((**k).clone(), Ty::Galat)
                    }
                    (lain, _) => {
                        self.galat(wadah.span, format!("`untuk ... dalam ...` memerlukan larik, irisan, `teks`, `Daftar`, `Peta`, atau `Himpunan`, bukan `{}`", lain.sebutan()), "E0312");
                        (Ty::Galat, Ty::Galat)
                    }
                };
                if kedua.as_ref().is_some_and(|k| k == nama && k != "_") {
                    let pesan = format!("kedua variabel `untuk` sama-sama bernama `{nama}`");
                    self.galat(*span, pesan, "E0305");
                }
                let loan = wadah_tempat
                    .as_ref()
                    .map(|t| (t.id, t.jalur.clone(), format!("iterasi `{}`", nama)));
                if !self.probe_pindah {
                    self.s.elemen_untuk.insert(wadah.id, elemen.clone());
                }
                // Elemen yang memiliki isinya dibaca di tempatnya.
                let elemen = match self.s.boleh_salin(&elemen) {
                    true => elemen,
                    false => Ty::Ref {
                        ubah: false,
                        dalam: Box::new(elemen),
                    },
                };
                let binder = match kedua {
                    Some(k) => vec![(nama.as_str(), letak), (k.as_str(), elemen)],
                    None => vec![(nama.as_str(), elemen)],
                };
                self.invarian(invarian);
                self.mulai_loop();
                self.masuk();
                self.ctx.dalam_selama += 1;
                // Pinjaman di ekspresi wadahnya (`&s.d`, `[&a, &b]`, `f(&a)`)
                // juga hidup selama loop, bukan hanya sampai pernyataan
                // pertama badannya selesai.
                let pemegang = format!("iterasi `{}`", nama);
                let kedalaman = self.kedalaman();
                self.ctx
                    .kd
                    .simpan_sementara_sejak(awal, &pemegang, kedalaman);
                if let Some(t) = wadah_tempat {
                    let p = Pinjaman {
                        ubah: false,
                        oleh: Some(pemegang),
                        jalur: t.jalur,
                        kedalaman: self.kedalaman(),
                    };
                    self.dorong_pinjaman(t.id, &t.akar, p, wadah.span);
                }
                for (nama, ty) in binder.clone() {
                    self.deklarasi_var(nama, ty, false);
                }
                self.badan_loop(badan);
                self.ctx.dalam_selama -= 1;
                self.keluar_blok(badan);
                let probe = ProbeLoop {
                    badan,
                    span: *span,
                    kond: None,
                    invarian,
                    binder,
                    loan,
                };
                self.selesaikan_loop(&probe);
            }
            Stmt::Kembali(nilai, span) => {
                match nilai {
                    _ if self.kembali_bebas(nilai.as_ref(), *span) => {}
                    Some(e) if self.ctx.hasil == Ty::Kosong => {
                        self.galat(
                            *span,
                            format!("{} tidak mengembalikan nilai", self.sebutan_fungsi()),
                            "E0314",
                        );
                        self.eks_simpan(e, None);
                    }
                    Some(e) => {
                        let harap = self.ctx.hasil.clone();
                        if matches!(harap, Ty::Irisan(_)) && !self.parameter_irisan(e) {
                            self.galat(
                            e.span,
                            "irisan yang dikembalikan harus salah satu parameter irisan fungsi ini; irisan lain dapat menunjuk ke memori lokal yang hilang saat fungsi selesai".into(),
                            "E0371",
                        );
                        }
                        let t = self.eks_simpan(e, Some(&harap));
                        if !self.cocok(&self.ctx.hasil, &t) {
                            self.galat(
                                e.span,
                                format!(
                                    "`kembali` mengharapkan `{}`, tetapi nilainya `{}`",
                                    self.ctx.hasil.sebutan(),
                                    t.sebutan()
                                ),
                                "E0315",
                            );
                        }
                    }
                    None => {
                        if self.ctx.hasil != Ty::Kosong {
                            self.galat(
                                *span,
                                format!(
                                    "{} harus mengembalikan `{}`",
                                    self.sebutan_fungsi(),
                                    self.ctx.hasil.sebutan()
                                ),
                                "E0316",
                            );
                        }
                    }
                }
                self.wajib_terisi(0, "fungsinya ditinggalkan `kembali`");
            }
            Stmt::Tegas { kond, pesan, .. } => {
                let t = self.eks(kond, Some(&Ty::Log));
                if t != Ty::Log {
                    self.galat(
                        kond.span,
                        format!("`tegas` memerlukan kondisi `log`, bukan `{}`", t.sebutan()),
                        "E0309",
                    );
                }
                if let Some(p) = pesan {
                    // Pesan hanya dievaluasi sesaat sebelum program berhenti,
                    // jadi apa pun yang dipindahkannya tidak berlaku sesudahnya.
                    let dasar = self.ctx.kd.tanda();
                    let t = self.eks(p, Some(&Ty::Teks));
                    self.ctx.kd.kembali(&dasar);
                    if t != Ty::Teks {
                        self.galat(
                            p.span,
                            format!(
                                "pesan `tegas` harus `teks`, bukan `{}`; tulis mis. `\"{{nilai}}\"`",
                                t.sebutan()
                            ),
                            "E0395",
                        );
                    }
                }
            }
            Stmt::Ekspresi(e) => {
                let galat = self.s.diag.len();
                self.ctx.pernyataan = Some(e.id);
                if self.izinkan_ekspresi {
                    // REPL hanya menampilkan nilai; jangan memindahkan kepemilikan.
                    self.ctx.jangan_pindah += 1;
                    self.eks(e, None);
                    self.ctx.jangan_pindah -= 1;
                } else {
                    let t = self.eks(e, None);
                    // Membaca satu baris sudah berguna tanpa hasilnya:
                    // menunggu Enter, atau melewati baris judul.
                    let lewati =
                        matches!(&e.kind, ExprKind::Panggil { nama, .. } if nama == "baca_baris");
                    if t != Ty::Kosong && !lewati {
                        let pesan = format!(
                            "ekspresi bertipe `{}` tidak dipakai; buang atau simpan ke variabel",
                            t.sebutan()
                        );
                        let bawaan = self.s.panggil.get(&e.id);
                        if matches!(bawaan, Some(Panggilan::Bawaan(n)) if n == "keluarkan") {
                            let berkunci = |e: &Expr| match self.s.tipe.get(&e.id) {
                                Some(Ty::Ref { dalam, .. }) => dalam.berkunci().is_some(),
                                t => t.is_some_and(|t| t.berkunci().is_some()),
                            };
                            let saran = match &e.kind {
                                ExprKind::Panggil { args, .. }
                                    if args.first().is_some_and(berkunci) =>
                                {
                                    "untuk membuang isinya, pakai `p.hapus(k)`"
                                }
                                _ => "untuk membuang elemennya, pakai `d.hapus(i)`",
                            };
                            let saran = saran.into();
                            self.galat_saran(e.span, pesan, "E0317", saran);
                        } else if let (ExprKind::Var(n), Ty::Fungsi(_)) = (&e.kind, &t) {
                            let saran = format!("untuk memanggilnya, tulis `{n}(…)`");
                            self.galat_saran(e.span, pesan, "E0317", saran);
                        } else {
                            self.galat(e.span, pesan, "E0317");
                        }
                    }
                }
                self.ekspresi_di_lemma(e, galat);
            }
            Stmt::Henti(span) => {
                if self.ctx.dalam_selama == 0 {
                    self.galat(
                        *span,
                        "`henti` hanya sah di dalam `selama` atau `untuk`".into(),
                        "E0318",
                    );
                } else if !self.probe_pindah && self.terjangkau {
                    if let Some(k) = self.ctx.keluar_loop.last() {
                        let luar = k.tanda.lingkup();
                        self.wajib_terisi(luar, "bloknya ditinggalkan `henti`");
                    }
                    if let Some(k) = self.ctx.keluar_loop.last_mut() {
                        self.ctx.kd.serap(&mut k.henti, &k.tanda);
                    }
                }
            }
            Stmt::Lanjut(span) => {
                if self.ctx.dalam_selama == 0 {
                    self.galat(
                        *span,
                        "`lanjut` hanya sah di dalam `selama` atau `untuk`".into(),
                        "E0318",
                    );
                } else if !self.probe_pindah && self.terjangkau {
                    if let Some(k) = self.ctx.keluar_loop.last() {
                        let luar = k.tanda.lingkup();
                        self.wajib_terisi(luar, "bloknya ditinggalkan `lanjut`");
                    }
                    if let Some(k) = self.ctx.keluar_loop.last_mut() {
                        self.ctx.kd.serap(&mut k.lanjut, &k.tanda);
                    }
                }
            }
            Stmt::Cocok {
                nilai,
                kasus,
                lainnya,
                span,
            } => {
                self.cocok_kasus(nilai, kasus, lainnya.as_ref(), *span, None);
            }
            Stmt::Blok(b) => self.blok(b),
            Stmt::Takaman(b) => {
                if !self.boleh_takaman {
                    self.galat(
                        b.span,
                        "blok `takaman` memerlukan opsi `--boleh-takaman`".into(),
                        "E0385",
                    );
                }
                self.takaman += 1;
                self.blok(b);
                self.takaman -= 1;
            }
        }
    }
}
