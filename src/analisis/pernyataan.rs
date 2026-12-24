//! Pemeriksaan pernyataan: deklarasi, penugasan, kendali alur, dan loop.

use super::*;

impl Pemeriksa<'_> {
    pub(super) fn blok(&mut self, b: &Block) {
        self.blok_ikat(b, None);
    }

    pub(super) fn badan_loop(&mut self, b: &Block) {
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
        if let Some(t) = mati {
            self.ctx.kd.kembali(&t);
        }
    }

    pub(super) fn blok_ikat(&mut self, b: &Block, ikat: Option<(&str, Ty)>) {
        self.masuk();
        if let Some((nama, ty)) = ikat {
            self.deklarasi_var(nama, ty, false);
        }
        self.badan_loop(b);
        self.keluar();
    }

    pub(super) fn stmt(&mut self, st: &Stmt) {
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
                let t_nilai = self.eks(nilai, ty.as_ref());
                self.larang_salin_ubah(nilai, &t_nilai);
                if matches!(t_nilai, Ty::Ref { .. }) && !*tetap {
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
                        if !self.cocok(t, &t_nilai) {
                            self.galat(
                                nilai.span,
                                format!(
                                    "variabel `{}` bertipe `{}` tetapi nilai bertipe `{}`",
                                    nama,
                                    t.sebutan(),
                                    t_nilai.sebutan()
                                ),
                                "E0303",
                            );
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
                let tempat = self.tempat_tugas(target, "penugasan");
                if let Some(t) = &tempat {
                    if !t.ubah && self.takaman == 0 {
                        let pesan = if t.lewat_ref {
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
                        self.galat(*span, pesan, "E0306");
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
                let t_target = tempat.as_ref().map(|t| t.ty.clone()).unwrap_or_else(|| {
                    self.ctx.jangan_pindah += 1;
                    let t = self.eks(target, None);
                    self.ctx.jangan_pindah -= 1;
                    t
                });
                if matches!(t_target, Ty::Ref { .. }) {
                    self.galat(*span, "pinjaman tidak dapat dipindahkan ke variabel lain; buat pinjaman baru dengan `&`".into(), "E0370");
                }
                let awal = self.ctx.kd.posisi_jurnal();
                let t_nilai = self.eks(nilai, Some(&t_target));
                if mengandung_pinjaman(&t_target) && !matches!(t_target, Ty::Ref { .. }) {
                    // Nilai barunya boleh menunjuk ke tempat lain; pemilik
                    // tempat itu harus hidup selama variabel tujuannya.
                    let pemegang = tempat
                        .as_ref()
                        .filter(|t| !t.lewat_ref)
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
                let t = self.eks(kond, Some(&Ty::Log));
                if t != Ty::Log {
                    self.galat(
                        kond.span,
                        format!("kondisi `jika` harus `log`, bukan `{}`", t.sebutan()),
                        "E0309",
                    );
                }
                let dasar = self.ctx.kd.tanda();
                let mut gabungan: Option<Delta> = None;
                self.cabang(&dasar, maka, None, &mut gabungan);
                match lain {
                    Some(l) => self.cabang(&dasar, l, None, &mut gabungan),
                    None => self.gabung_hasil(&mut gabungan, Delta::default()),
                }
                if let Some(g) = gabungan {
                    self.ctx.kd.terapkan(&g);
                }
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
                self.ctx.dalam_kontrak = true;
                for inv in invarian {
                    let t = self.eks(inv, Some(&Ty::Log));
                    if t != Ty::Log {
                        self.galat(
                            inv.span,
                            format!("invarian harus `log`, bukan `{}`", t.sebutan()),
                            "E0309",
                        );
                    }
                }
                self.ctx.dalam_kontrak = false;
                self.mulai_loop();
                self.ctx.dalam_selama += 1;
                self.blok(badan);
                self.ctx.dalam_selama -= 1;
                let probe = ProbeLoop {
                    badan,
                    span: *span,
                    kond: Some(kond),
                    invarian,
                    binder: None,
                    loan: None,
                };
                self.selesaikan_loop(&probe);
            }
            Stmt::UntukRentang {
                nama,
                dari,
                sampai,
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
                self.badan_loop(badan);
                self.ctx.dalam_selama -= 1;
                self.keluar();
                let probe = ProbeLoop {
                    badan,
                    span: *span,
                    kond: None,
                    invarian: &[],
                    binder: Some((nama.as_str(), Ty::Bil)),
                    loan: None,
                };
                self.selesaikan_loop(&probe);
            }
            Stmt::UntukIsi {
                nama,
                wadah,
                badan,
                span,
            } => {
                let awal = self.ctx.kd.posisi_jurnal();
                self.ctx.jangan_pindah += 1;
                let tw = self.eks(wadah, None);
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
                let elemen = match &tw {
                    Ty::Array(t, _) => (**t).clone(),
                    Ty::Irisan(t) => (**t).clone(),
                    Ty::Daftar(t) => (**t).clone(),
                    Ty::Teks => Ty::Huruf,
                    lain => {
                        self.galat(wadah.span, format!("`untuk ... dalam ...` memerlukan larik, irisan, `teks`, atau `Daftar`, bukan `{}`", lain.sebutan()), "E0312");
                        Ty::Bil
                    }
                };
                if !self.s.boleh_salin(&elemen) {
                    self.galat(
                        wadah.span,
                        format!(
                            "elemen `{}` tidak dapat disalin; iterasi dengan indeks lalu `ambil`",
                            elemen.sebutan()
                        ),
                        "E0313",
                    );
                }
                let elemen_probe = elemen.clone();
                let loan = wadah_tempat
                    .as_ref()
                    .map(|t| (t.id, t.jalur.clone(), format!("iterasi `{}`", nama)));
                if !self.probe_pindah {
                    self.s.elemen_untuk.insert(wadah.id, elemen.clone());
                }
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
                self.deklarasi_var(nama, elemen, false);
                self.badan_loop(badan);
                self.ctx.dalam_selama -= 1;
                self.keluar();
                let probe = ProbeLoop {
                    badan,
                    span: *span,
                    kond: None,
                    invarian: &[],
                    binder: Some((nama.as_str(), elemen_probe)),
                    loan,
                };
                self.selesaikan_loop(&probe);
            }
            Stmt::Kembali(nilai, span) => match nilai {
                Some(e) => {
                    if self.ctx.hasil == Ty::Kosong {
                        self.galat(
                            *span,
                            format!("fungsi `{}` tidak mengembalikan nilai", self.fungsi),
                            "E0314",
                        );
                    }
                    let harap = self.ctx.hasil.clone();
                    if matches!(harap, Ty::Irisan(_)) && !self.parameter_irisan(e) {
                        self.galat(
                            e.span,
                            "irisan yang dikembalikan harus salah satu parameter irisan fungsi ini; irisan lain dapat menunjuk ke memori lokal yang hilang saat fungsi selesai".into(),
                            "E0371",
                        );
                    }
                    let t = self.eks(e, Some(&harap));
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
                                "fungsi `{}` harus mengembalikan `{}`",
                                self.fungsi,
                                self.ctx.hasil.sebutan()
                            ),
                            "E0316",
                        );
                    }
                }
            },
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
                        self.galat(
                            e.span,
                            format!(
                                "ekspresi bertipe `{}` tidak dipakai; buang atau simpan ke variabel",
                                t.sebutan()
                            ),
                            "E0317",
                        );
                    }
                }
            }
            Stmt::Henti(span) => {
                if self.ctx.dalam_selama == 0 {
                    self.galat(
                        *span,
                        "`henti` hanya sah di dalam `selama` atau `untuk`".into(),
                        "E0318",
                    );
                } else if !self.probe_pindah && self.terjangkau {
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
                let t = self.eks(nilai, None);
                let dasar = self.ctx.kd.tanda();
                let mut gabungan: Option<Delta> = None;
                let info = match &t {
                    Ty::Nama(n) => match self.s.enumerasi.get(n).cloned() {
                        Some(i) => i,
                        None => {
                            self.galat(
                                nilai.span,
                                format!("`cocok` memerlukan enumerasi, bukan `{}`", t.sebutan()),
                                "E0379",
                            );
                            for k in kasus {
                                self.blok(&k.badan);
                            }
                            if let Some(b) = lainnya {
                                self.blok(b);
                            }
                            return;
                        }
                    },
                    _ => {
                        self.galat(
                            nilai.span,
                            format!("`cocok` memerlukan enumerasi, bukan `{}`", t.sebutan()),
                            "E0379",
                        );
                        for k in kasus {
                            self.blok(&k.badan);
                        }
                        if let Some(b) = lainnya {
                            self.blok(b);
                        }
                        return;
                    }
                };
                let mut terlihat = HashSet::new();
                for k in kasus {
                    let muatan = info.muatan.get(&k.varian).cloned();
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
                    let ikat = match (&k.ikat, &muatan) {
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
                    self.cabang(&dasar, &k.badan, ikat, &mut gabungan);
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
                        *span,
                        format!("`cocok` belum menangani varian: {}", kurang.join(", ")),
                        "E0382",
                    );
                }
                if let Some(b) = lainnya {
                    self.cabang(&dasar, b, None, &mut gabungan);
                }
                if let Some(g) = gabungan {
                    self.ctx.kd.terapkan(&g);
                }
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
