//! Pemeriksaan pernyataan: deklarasi, penugasan, kendali alur, dan loop.

use super::*;

impl Pemeriksa<'_> {
    pub(super) fn blok(&mut self, b: &Block) {
        self.blok_ikat(b, None);
    }

    pub(super) fn badan_loop(&mut self, b: &Block) {
        let mut jatuh = self.terjangkau;
        let mut mati: Option<Kepemilikan> = None;
        for st in &b.stmts {
            if !jatuh && mati.is_none() {
                mati = Some(self.rekam_kepemilikan());
            }
            let simpan = self.terjangkau;
            self.terjangkau = jatuh;
            self.stmt(st);
            self.akhir_pernyataan();
            self.terjangkau = simpan;
            jatuh = jatuh && alur_stmt(st).jatuh;
        }
        if let Some(k) = mati {
            self.pulihkan_kepemilikan(&k);
        }
    }

    pub(super) fn blok_ikat(&mut self, b: &Block, ikat: Option<(&str, Ty)>) {
        self.masuk();
        if let Some((nama, ty)) = ikat {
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
                let akar_awal = match &nilai.kind {
                    ExprKind::Alamat { dasar, .. } => self.tempat(dasar).map(|t| (t.id, t.akar)),
                    _ => None,
                };
                let t_nilai = self.eks(nilai, ty.as_ref());
                self.larang_salin_ubah(nilai, &t_nilai);
                if matches!(t_nilai, Ty::Ref { .. }) && !*tetap {
                    self.galat(
                        *span,
                        format!("variabel peminjam `{}` harus `tetap`", nama),
                        "E0302",
                    );
                }
                if let Some((id, _akar)) = akar_awal {
                    if let Some(daftar) = self.ctx.pinjaman.get_mut(&id) {
                        if let Some(last) = daftar.last_mut() {
                            last.oleh = Some(nama.clone());
                            last.kedalaman = self.ctx.kedalaman;
                        }
                    }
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
                if self.ctx.lingkup.last().unwrap().contains_key(nama) {
                    self.galat(
                        *span,
                        format!("`{}` sudah dideklarasikan pada blok ini", nama),
                        "E0305",
                    );
                }
                let k = self.ctx.kedalaman;
                let id = self.id_var();
                self.ctx.lingkup.last_mut().unwrap().insert(
                    nama.clone(),
                    Var {
                        id,
                        ty: t_final.clone(),
                        ubah: !*tetap,
                        dipindah: false,
                        dipindah_medan: Vec::new(),
                        kedalaman: k,
                    },
                );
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
                                format!("tidak boleh menulis `{}` selama ada {}", t.akar, p),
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
                let t_nilai = self.eks(nilai, Some(&t_target));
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
                let dasar = self.rekam_kepemilikan();
                let mut gabungan: Option<Kepemilikan> = None;
                self.pulihkan_kepemilikan(&dasar);
                self.blok(maka);
                if alur_blok(maka).jatuh {
                    let akhir = self.rekam_kepemilikan();
                    Self::gabung_hasil(&mut gabungan, &akhir);
                }
                if let Some(l) = lain {
                    self.pulihkan_kepemilikan(&dasar);
                    self.blok(l);
                    if alur_blok(l).jatuh {
                        let akhir = self.rekam_kepemilikan();
                        Self::gabung_hasil(&mut gabungan, &akhir);
                    }
                } else {
                    Self::gabung_hasil(&mut gabungan, &dasar);
                }
                match gabungan {
                    Some(g) => self.pulihkan_kepemilikan(&g),
                    None => self.pulihkan_kepemilikan(&dasar),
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
                let awal = self.rekam_kepemilikan();
                self.ctx.keluar_loop.push(KeluarLoop::default());
                self.ctx.dalam_selama += 1;
                self.blok(badan);
                self.ctx.dalam_selama -= 1;
                let keluar = self.ctx.keluar_loop.pop().unwrap_or_default();
                let probe = ProbeLoop {
                    badan,
                    span: *span,
                    kond: Some(kond),
                    invarian,
                    binder: None,
                    loan: None,
                };
                self.selesaikan_loop(&awal, &probe, keluar);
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
                let awal = self.rekam_kepemilikan();
                self.ctx.keluar_loop.push(KeluarLoop::default());
                self.masuk();
                self.ctx.dalam_selama += 1;
                let k = self.ctx.kedalaman;
                let id = self.id_var();
                self.ctx.lingkup.last_mut().unwrap().insert(
                    nama.clone(),
                    Var {
                        id,
                        ty: Ty::Bil,
                        ubah: false,
                        dipindah: false,
                        dipindah_medan: Vec::new(),
                        kedalaman: k,
                    },
                );
                self.badan_loop(badan);
                self.ctx.dalam_selama -= 1;
                self.keluar();
                let keluar = self.ctx.keluar_loop.pop().unwrap_or_default();
                let probe = ProbeLoop {
                    badan,
                    span: *span,
                    kond: None,
                    invarian: &[],
                    binder: Some((nama.as_str(), Ty::Bil)),
                    loan: None,
                };
                self.selesaikan_loop(&awal, &probe, keluar);
            }
            Stmt::UntukIsi {
                nama,
                wadah,
                badan,
                span,
            } => {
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
                let loan_id = wadah_tempat.as_ref().map(|t| t.id);
                if !self.probe_pindah {
                    self.s.elemen_untuk.insert(wadah.id, elemen.clone());
                }
                let awal = self.rekam_kepemilikan();
                self.ctx.keluar_loop.push(KeluarLoop::default());
                self.masuk();
                self.ctx.dalam_selama += 1;
                if let Some(t) = wadah_tempat {
                    self.ctx.pinjaman.entry(t.id).or_default().push(Pinjaman {
                        ubah: false,
                        oleh: Some(format!("iterasi `{}`", nama)),
                        jalur: String::new(),
                        kedalaman: self.ctx.kedalaman,
                    });
                }
                let k = self.ctx.kedalaman;
                let id = self.id_var();
                self.ctx.lingkup.last_mut().unwrap().insert(
                    nama.clone(),
                    Var {
                        id,
                        ty: elemen,
                        ubah: false,
                        dipindah: false,
                        dipindah_medan: Vec::new(),
                        kedalaman: k,
                    },
                );
                self.badan_loop(badan);
                self.ctx.dalam_selama -= 1;
                self.keluar();
                let keluar = self.ctx.keluar_loop.pop().unwrap_or_default();
                let probe = ProbeLoop {
                    badan,
                    span: *span,
                    kond: None,
                    invarian: &[],
                    binder: Some((nama.as_str(), elemen_probe)),
                    loan: loan_id.map(|id| (id, format!("iterasi `{}`", nama))),
                };
                self.selesaikan_loop(&awal, &probe, keluar);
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
            Stmt::Tegas { kond, .. } => {
                let t = self.eks(kond, Some(&Ty::Log));
                if t != Ty::Log {
                    self.galat(
                        kond.span,
                        format!("`tegas` memerlukan kondisi `log`, bukan `{}`", t.sebutan()),
                        "E0309",
                    );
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
                    if t != Ty::Kosong {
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
                    let snap = self.rekam_kepemilikan();
                    if let Some(k) = self.ctx.keluar_loop.last_mut() {
                        k.henti.push(snap);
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
                    let snap = self.rekam_kepemilikan();
                    if let Some(k) = self.ctx.keluar_loop.last_mut() {
                        k.lanjut.push(snap);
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
                let dasar = self.rekam_kepemilikan();
                let mut gabungan: Option<Kepemilikan> = None;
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
                    if !info.varian.iter().any(|x| x == &k.varian) {
                        self.galat(
                            k.span,
                            format!(
                                "enumerasi `{}` tidak punya varian `{}` (varian: {})",
                                t.sebutan(),
                                k.varian,
                                info.varian.join(", ")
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
                    self.pulihkan_kepemilikan(&dasar);
                    self.blok_ikat(&k.badan, ikat);
                    if alur_blok(&k.badan).jatuh {
                        let akhir = self.rekam_kepemilikan();
                        Self::gabung_hasil(&mut gabungan, &akhir);
                    }
                }
                if lainnya.is_none() && terlihat.len() != info.varian.len() {
                    let kurang: Vec<String> = info
                        .varian
                        .iter()
                        .filter(|v| !terlihat.contains(*v))
                        .cloned()
                        .collect();
                    self.galat(
                        *span,
                        format!("`cocok` belum menangani varian: {}", kurang.join(", ")),
                        "E0382",
                    );
                }
                if let Some(b) = lainnya {
                    self.pulihkan_kepemilikan(&dasar);
                    self.blok(b);
                    if alur_blok(b).jatuh {
                        let akhir = self.rekam_kepemilikan();
                        Self::gabung_hasil(&mut gabungan, &akhir);
                    }
                }
                match gabungan {
                    Some(g) => self.pulihkan_kepemilikan(&g),
                    None => self.pulihkan_kepemilikan(&dasar),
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
