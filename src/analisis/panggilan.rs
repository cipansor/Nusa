//! Pemeriksaan panggilan: fungsi pengguna, bawaan, metode, pinjaman dua
//! fase, dan pinjaman ulang `&ubah`.

use super::*;

impl Pemeriksa<'_> {
    pub(super) fn metode_ubah(&mut self, e: &Expr, args: &[Expr], nama: &str) -> Ty {
        let butuh = match nama {
            "tambah" | "hapus" => 2,
            _ => 3,
        };
        if args.len() != butuh {
            self.galat(
                e.span,
                format!("metode `{}` memerlukan {} argumen", nama, butuh),
                "E0359",
            );
            for a in args {
                self.eks(a, None);
            }
            return Ty::Kosong;
        }
        if matches!(
            args[0].kind,
            ExprKind::Medan { .. } | ExprKind::Indeks { .. }
        ) {
            self.galat(
                args[0].span,
                "metode pada medan/elemen belum didukung; salin wadah ke variabel lokal".into(),
                "E0375",
            );
            for a in args {
                self.eks(a, None);
            }
            return Ty::Kosong;
        }
        let tempat = match self.perlu_tempat(&args[0], "penerima metode") {
            Some(t) => t,
            None => return Ty::Kosong,
        };
        if let Some(p) = self.cek_terpindah(&tempat.akar, &tempat.jalur) {
            self.galat(
                args[0].span,
                format!("`{}` tidak boleh dipakai: {}", tempat.akar, p),
                "E0320",
            );
        }
        if !tempat.ubah {
            self.galat(
                args[0].span,
                format!("metode `{}` memerlukan penerima `ubah`", nama),
                "E0383",
            );
        }
        if let Some(p) = self.pinjaman_aktif(tempat.id, &tempat.akar, &tempat.jalur, false) {
            self.galat(
                args[0].span,
                format!("tidak dapat mengubah `{}` selama ada {}", tempat.akar, p),
                "E0336",
            );
        }
        // Penerima dipesan (dua fase) selama argumen dievaluasi: boleh
        // dibaca, tetapi tidak boleh dipindah (`d.tambah(g(d))`).
        let kedalaman = self.ctx.kedalaman;
        let daftar_pinjaman = self.ctx.pinjaman.entry(tempat.id).or_default();
        daftar_pinjaman.push(Pinjaman {
            ubah: false,
            oleh: None,
            jalur: String::new(),
            kedalaman,
        });
        let pos = daftar_pinjaman.len() - 1;
        self.ctx
            .dua_fase
            .push((tempat.id, pos, args[0].span, tempat.akar.clone()));
        let elemen = match &tempat.ty {
            Ty::Daftar(t) => (**t).clone(),
            Ty::Ref { ubah: true, dalam } => match &**dalam {
                Ty::Daftar(t) => (**t).clone(),
                _ => {
                    self.galat(
                        args[0].span,
                        format!("metode `{}` hanya berlaku untuk `Daftar<T>`", nama),
                        "E0384",
                    );
                    Ty::Bil
                }
            },
            _ => {
                self.galat(
                    args[0].span,
                    format!("metode `{}` hanya berlaku untuk `Daftar<T>`", nama),
                    "E0384",
                );
                Ty::Bil
            }
        };
        if nama == "tambah" {
            let t1 = self.eks(&args[1], Some(&elemen));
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
            let ti = self.eks(&args[1], Some(&Ty::Bil));
            if !self.bulat(&ti) {
                self.galat(
                    args[1].span,
                    format!(
                        "indeks `{}` harus bilangan bulat, bukan `{}`",
                        nama,
                        ti.sebutan()
                    ),
                    "E0365",
                );
            }
            if nama == "sisip" {
                let tv = self.eks(&args[2], Some(&elemen));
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
        Ty::Kosong
    }

    /// Pemeriksaan panggilan dengan aturan umur pinjaman argumen:
    ///
    /// * Dua fase: `&ubah x` sebagai argumen baru aktif setelah semua
    ///   argumen dievaluasi, jadi `tambah(&ubah d, panjang(d))` sah, tetapi
    ///   `f(&ubah d, &d)` dan `f(&ubah d, d)` tetap ditolak.
    /// * Fungsi tidak pernah mengembalikan pinjaman, sehingga pinjaman
    ///   sementara milik argumen berakhir bersama panggilannya
    ///   (`cetak(f(&ubah d), panjang(d))` sah).
    pub(super) fn panggil(
        &mut self,
        e: &Expr,
        nama: &str,
        args: &[Expr],
        harap: Option<&Ty>,
    ) -> Ty {
        let awal: HashMap<u64, usize> = self
            .ctx
            .pinjaman
            .iter()
            .map(|(id, d)| (*id, d.len()))
            .collect();
        let fase = self.ctx.dua_fase.len();
        let t = self.panggil_dalam(e, nama, args, harap);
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
            for (id, d) in self.ctx.pinjaman.iter_mut() {
                let batas = awal.get(id).copied().unwrap_or(0);
                let mut i = 0;
                d.retain(|p| {
                    i += 1;
                    i <= batas || p.oleh.is_some()
                });
            }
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
        if let Some(d) = self.ctx.pinjaman.get_mut(&t.id) {
            if let Some(pos) = d.len().checked_sub(1) {
                if d[pos].ubah && d[pos].oleh.is_none() {
                    d[pos].ubah = false;
                    self.ctx.dua_fase.push((t.id, pos, a.span, t.akar));
                }
            }
        }
    }

    /// Meneruskan pinjaman `&ubah` yang tersimpan (`f(r)` dengan
    /// `r: &ubah T`) adalah pinjaman ulang. Ia dicatat sebagai pinjaman
    /// sementara atas `r` selama pemanggilan, supaya `f(r, r)` atau
    /// `h(&r, r)` tidak membuat dua jalan ke data yang sama, terutama irisan
    /// yang menunjuk ke isi daftar yang sedang dapat ditumbuhkan.
    pub(super) fn pinjam_ulang_argumen(&mut self, a: &Expr, t: &Ty, p: &Ty) {
        if !mengandung_ref_ubah(t) || matches!(a.kind, ExprKind::Alamat { .. }) {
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
        let k = self.ctx.kedalaman;
        let d = self.ctx.pinjaman.entry(tp.id).or_default();
        d.push(Pinjaman {
            ubah: false,
            oleh: None,
            jalur: tp.jalur.clone(),
            kedalaman: k,
        });
        if eksklusif {
            // Dua fase, sama seperti `&ubah x`: argumen berikutnya masih
            // boleh membaca, tetapi tidak boleh menyimpan pinjaman lain.
            let pos = d.len() - 1;
            self.ctx.dua_fase.push((tp.id, pos, a.span, tp.akar));
        }
    }

    /// `&ubah` bersifat eksklusif: menyalinnya ke variabel atau elemen larik
    /// lain membuat dua jalan tulis yang tidak terlacak (mis. `g(r1, r2)`
    /// dengan `r2 = r1`). Meneruskannya langsung sebagai argumen tetap boleh
    /// karena dicatat sebagai pinjaman ulang.
    pub(super) fn larang_salin_ubah(&mut self, e: &Expr, t: &Ty) {
        if !mengandung_ref_ubah(t)
            || matches!(e.kind, ExprKind::Alamat { .. } | ExprKind::ArrayLit(_))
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
        let Some(d) = self.ctx.pinjaman.get_mut(&id) else {
            return;
        };
        if pos >= d.len() {
            return;
        }
        d[pos].ubah = true;
        // Pinjaman lain atas variabel yang sama dari argumen sesudahnya
        // masih hidup saat fungsi dipanggil: dua jalan ke data yang sama.
        let berikut = (pos + 1..d.len()).find(|i| !abaikan.contains(i));
        if let Some(p) = berikut.map(|i| &d[i]) {
            let lain = match (&p.oleh, p.ubah) {
                (Some(v), _) => format!("`&{}` yang disimpan di `{}`", akar, v),
                (None, true) => format!("`&ubah {}` sementara", akar),
                (None, false) => format!("`&{}` sementara", akar),
            };
            self.galat(
                span,
                format!(
                    "tidak dapat meminjam `&ubah {}` karena sudah ada {}",
                    akar, lain
                ),
                "E0333",
            );
        }
    }

    pub(super) fn panggil_dalam(
        &mut self,
        e: &Expr,
        nama_awal: &str,
        args: &[Expr],
        harap: Option<&Ty>,
    ) -> Ty {
        let mut nama = nama_awal.to_string();
        let metode = nama.starts_with("__metode__");
        if metode {
            nama = nama.trim_start_matches("__metode__").to_string();
        }
        nama = bawaan_kanonik(&nama).to_string();
        if metode && !self.s.baatan.iter().any(|b| b == &nama) {
            self.galat(e.span, format!("tipe tidak punya metode `{}` (v0.1 hanya punya metode bawaan: panjang, ambil, tambah, sisip, hapus)", nama), "E0352");
            for a in args {
                self.eks(a, None);
            }
            return Ty::Bil;
        }
        if !self.s.baatan.iter().any(|b| b == &nama) {
            let sig = match self.s.sig.get(&nama).cloned() {
                Some(s) => s,
                None => {
                    let kandidat: Vec<String> = self
                        .s
                        .sig
                        .keys()
                        .cloned()
                        .chain(self.s.baatan.iter().cloned())
                        .collect();
                    match saran_terdekat(&nama, kandidat.iter().map(|s| s.as_str())) {
                        Some(s) => self.galat_saran(
                            e.span,
                            format!("fungsi `{}` belum dideklarasikan", nama),
                            "E0353",
                            format!("mungkin maksud Anda `{}`?", s),
                        ),
                        None => self.galat(
                            e.span,
                            format!("fungsi `{}` belum dideklarasikan", nama),
                            "E0353",
                        ),
                    }
                    for a in args {
                        self.eks(a, None);
                    }
                    return Ty::Kosong;
                }
            };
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
            for (i, a) in args.iter().enumerate() {
                match sig.params.get(i) {
                    Some(p) => {
                        let simpan = self.ctx.jangan_pindah;
                        self.ctx.jangan_pindah = 0;
                        let t = self.eks(a, Some(p));
                        self.ctx.jangan_pindah = simpan;
                        self.tunda_ubah(a);
                        self.pinjam_ulang_argumen(a, &t, p);
                        if matches!(sig.hasil, Ty::Irisan(_))
                            && pinjaman_jadi_irisan(p, &t)
                            && pinjaman_daftar(&t)
                        {
                            self.galat(
                                a.span,
                                format!(
                                    "`{}` mengembalikan irisan, jadi argumen irisannya tidak boleh berasal dari `Daftar<T>`: isi daftar dapat berpindah saat ditumbuhkan",
                                    nama
                                ),
                                "E0355",
                            );
                        }
                        if !self.cocok(p, &t) && !pinjaman_jadi_irisan(p, &t) {
                            let pesan = format!(
                                "argumen ke-{} `{}` bertipe `{}`, diharapkan `{}`",
                                i + 1,
                                nama,
                                t.sebutan(),
                                p.sebutan()
                            );
                            match (p, &t) {
                                (Ty::Irisan(x), Ty::Daftar(y)) if x == y => self.galat_saran(
                                    a.span,
                                    pesan,
                                    "E0355",
                                    "pinjam daftarnya sebagai irisan dengan `&`, mis. `f(&d)`; tanpa `&` daftar akan dipindahkan".into(),
                                ),
                                _ => self.galat(a.span, pesan, "E0355"),
                            }
                        }
                    }
                    None => {
                        self.eks(a, None);
                    }
                }
            }
            if !self.probe_pindah {
                self.s.panggil.insert(e.id, Panggilan::Fungsi(nama));
            }
            return sig.hasil;
        }
        if metode && (nama == "tambah" || nama == "sisip" || nama == "hapus") {
            return self.metode_ubah(e, args, &nama);
        }
        if !self.probe_pindah {
            self.s.panggil.insert(e.id, Panggilan::Bawaan(nama.clone()));
        }
        match nama.as_str() {
            "cetak" | "tulis" => {
                for a in args {
                    let simpan = self.ctx.jangan_pindah;
                    self.ctx.jangan_pindah += 1;
                    let t = self.eks(a, None);
                    self.ctx.jangan_pindah = simpan;
                    let enum_sah = matches!(&t, Ty::Nama(n) if self.s.enumerasi.contains_key(n));
                    if !enum_sah
                        && !matches!(
                            t,
                            Ty::Bil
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
                        self.galat(
                            a.span,
                            format!("`{}` tidak dapat mencetak tipe `{}`", nama, t.sebutan()),
                            "E0356",
                        );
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
                    _ => {
                        self.galat(e.span, "`daftar()` memerlukan anotasi tipe, mis. `ubah d: Daftar<bil> = daftar()`".into(), "E0358");
                        Ty::Daftar(Box::new(Ty::Bil))
                    }
                }
            }
            "tambah" => {
                if args.len() != 2 {
                    self.galat(
                        e.span,
                        "`tambah` memerlukan 2 argumen: wadah dan nilai".into(),
                        "E0359",
                    );
                    for a in args {
                        self.eks(a, None);
                    }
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
                                "`tambah` memerlukan `&ubah Daftar<T>`".into(),
                                "E0360",
                            );
                            Ty::Bil
                        }
                    },
                    _ => {
                        self.galat(
                            args[0].span,
                            "`tambah` memerlukan `&ubah Daftar<T>` (tulis `tambah(&ubah d, x)`)"
                                .into(),
                            "E0360",
                        );
                        Ty::Bil
                    }
                };
                let t1 = self.eks(&args[1], Some(&elemen));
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
                    for a in args {
                        self.eks(a, None);
                    }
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
                                "`sisip` memerlukan `&ubah Daftar<T>`".into(),
                                "E0360",
                            );
                            Ty::Bil
                        }
                    },
                    _ => {
                        self.galat(
                            args[0].span,
                            "`sisip` memerlukan `&ubah Daftar<T>` (tulis `sisip(&ubah d, i, x)`)"
                                .into(),
                            "E0360",
                        );
                        Ty::Bil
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
                let tv = self.eks(&args[2], Some(&elemen));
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
                    for a in args {
                        self.eks(a, None);
                    }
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
                        "`hapus` memerlukan `&ubah Daftar<T>` (tulis `hapus(&ubah d, i)`)".into(),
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
                        let t = self.eks(a, None);
                        self.ctx.jangan_pindah -= 1;
                        t
                    }
                    None => Ty::Kosong,
                };
                let t = match t {
                    Ty::Ref { dalam, .. } => *dalam,
                    lain => lain,
                };
                if !matches!(
                    t,
                    Ty::Teks | Ty::Irisan(_) | Ty::Array(_, _) | Ty::Daftar(_)
                ) {
                    self.galat(
                        e.span,
                        format!("`panjang` tidak berlaku untuk `{}`", t.sebutan()),
                        "E0363",
                    );
                }
                Ty::Bil
            }
            "ambil" => {
                if args.len() != 2 {
                    self.galat(
                        e.span,
                        "`ambil` memerlukan 2 argumen: wadah dan indeks".into(),
                        "E0364",
                    );
                    for a in args {
                        self.eks(a, None);
                    }
                    return Ty::Kosong;
                }
                self.ctx.jangan_pindah += 1;
                let t = self.eks(&args[0], None);
                self.ctx.jangan_pindah -= 1;
                let t = match t {
                    Ty::Ref { dalam, .. } => *dalam,
                    lain => lain,
                };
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
                    Ty::Array(e2, _) | Ty::Irisan(e2) | Ty::Daftar(e2) => (**e2).clone(),
                    Ty::Teks => Ty::Huruf,
                    _ => {
                        self.galat(
                            args[0].span,
                            format!("`ambil` tidak berlaku untuk `{}`", t.sebutan()),
                            "E0366",
                        );
                        Ty::Bil
                    }
                }
            }
            "gagal" => {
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
                for a in args {
                    self.eks(a, None);
                }
                Ty::Kosong
            }
        }
    }
}
