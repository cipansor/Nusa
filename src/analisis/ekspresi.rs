//! Pemeriksaan ekspresi: tipe, operator, literal, proyeksi, dan pinjaman.

use super::*;

impl Pemeriksa<'_> {
    /// Tipe dua operan biner yang harus bertipe sama. Bila konteks tidak
    /// menentukan tipe dan operand kiri hanya literal (`0 - x`, `1 < n`),
    /// operand kanan dianalisis lebih dulu sehingga literal mengikuti
    /// tipenya (aman: literal tidak memindah atau meminjam apa pun).
    pub(super) fn dua_operan(&mut self, a: &Expr, b: &Expr, harap: Option<&Ty>) -> (Ty, Ty) {
        if harap.is_none() && literal_bulat(a) && !literal_bulat(b) {
            let tb = self.eks(b, None);
            let ta = self.eks(a, Some(&tb));
            (ta, tb)
        } else {
            let ta = self.eks(a, harap);
            let tb = self.eks(b, Some(&ta));
            (ta, tb)
        }
    }

    /// Operan `==`/`!=` hanya dilihat, tidak dipindahkan. Isi operan kiri
    /// dibaca setelah operan kanan dievaluasi, jadi selama itu ia dipinjam:
    /// `d == f(&ubah d)` ditolak, bukan membaca memori yang sudah berpindah.
    fn dua_dibandingkan(&mut self, a: &Expr, b: &Expr) -> (Ty, Ty) {
        self.ctx.jangan_pindah += 1;
        let hasil = if b.tanpa_panggilan() || literal_bulat(a) {
            self.dua_operan(a, b, None)
        } else {
            let ta = self.eks(a, None);
            let tempat = if self.s.boleh_salin(&ta) {
                None
            } else {
                self.tempat(a)
            };
            let posisi = tempat.as_ref().and_then(|t| {
                let p = Pinjaman {
                    ubah: false,
                    oleh: Some("perbandingan".into()),
                    jalur: t.jalur.clone(),
                    kedalaman: self.kedalaman(),
                };
                self.dorong_pinjaman(t.id, &t.akar, p, a.span)
            });
            let tb = self.eks(b, Some(&ta));
            self.lepas_pinjam_baca(&tempat, posisi);
            (ta, tb)
        };
        self.ctx.jangan_pindah -= 1;
        hasil
    }

    pub(super) fn eks(&mut self, e: &Expr, harap: Option<&Ty>) -> Ty {
        // Hanya rantai proyeksi (`a.b[i].c`) yang menyerahkan pemeriksaan
        // dasarnya ke simpul terluar. Ekspresi lain di dalamnya, mis. argumen
        // panggilan pada `f(s)[0]`, diperiksa penuh.
        let proyeksi = matches!(
            e.kind,
            ExprKind::Var(_) | ExprKind::Medan { .. } | ExprKind::Indeks { .. }
        );
        let simpan = self.ctx.sebagai_dasar;
        if !proyeksi {
            self.ctx.sebagai_dasar = 0;
        }
        let t = self.eks_dalam(e, harap);
        self.ctx.sebagai_dasar = simpan;
        self.catat_tipe(e.id, t.clone());
        t
    }

    /// Tipe yang punya bentuk teks (`x sebagai teks`): sama dengan yang dapat
    /// dicetak `cetak`, dengan keluaran yang sama pula.
    fn dapat_diteks(&self, t: &Ty) -> bool {
        match t {
            Ty::Nama(n) => self.s.enumerasi.contains_key(n),
            t => self.angka(t) || matches!(t, Ty::Log | Ty::Huruf | Ty::Teks),
        }
    }

    /// Indeks sebuah proyeksi adalah ekspresi mandiri.
    fn eks_indeks(&mut self, e: &Expr) -> Ty {
        let simpan = std::mem::take(&mut self.ctx.sebagai_dasar);
        let t = self.eks(e, Some(&Ty::Bil));
        self.ctx.sebagai_dasar = simpan;
        t
    }

    pub(super) fn eks_dalam(&mut self, e: &Expr, harap: Option<&Ty>) -> Ty {
        match &e.kind {
            ExprKind::Bil(v) => {
                let t = match harap {
                    Some(t @ (Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Nat | Ty::Nat8 | Ty::Huruf)) => {
                        t.clone()
                    }
                    _ => Ty::Bil,
                };
                if !nilai_muat(&t, *v) {
                    self.galat(
                        e.span,
                        format!("nilai {} tidak muat dalam tipe `{}`", v, t.sebutan()),
                        "E0319",
                    );
                }
                t
            }
            ExprKind::Huruf(_) => Ty::Huruf,
            ExprKind::Pecah(_) => Ty::Pecah,
            ExprKind::Teks(_) => Ty::Teks,
            ExprKind::Log(_) => Ty::Log,
            ExprKind::Var(n) => {
                if n == "hasil" && self.cari("hasil").is_none() {
                    if !self.ctx.dalam_jamin {
                        self.galat(
                            e.span,
                            "`hasil` hanya boleh dipakai pada klausa `jamin`".into(),
                            "E0374",
                        );
                    }
                    return self.ctx.hasil.clone();
                }
                match self.cari(n).map(|v| (v.id, v.ty.clone(), v.dipindah)) {
                    Some((v_id, v_ty, v_dipindah)) => {
                        let konflik = if self.ctx.jangan_pindah == 0 || self.ctx.sebagai_dasar == 0
                        {
                            self.cek_terpindah(n, "")
                        } else if v_dipindah {
                            Some("seluruh nilai".to_string())
                        } else {
                            None
                        };
                        if let Some(p) = konflik {
                            self.galat(e.span, format!("`{}` sudah dipindahkan (move): {}; nilai tidak boleh dipakai lagi", n, p), "E0320");
                        }
                        // Untuk `s.a`, simpul medannya yang memeriksa: `s.b`
                        // boleh sedang dipinjam.
                        let eksklusif = match self.ctx.sebagai_dasar {
                            0 => self.pinjaman_aktif(v_id, n, "", true),
                            _ => None,
                        };
                        if let Some(p) = eksklusif {
                            self.galat(
                                e.span,
                                format!("`{}` sedang dipinjam secara eksklusif oleh {}", n, p),
                                "E0321",
                            );
                        }
                        if !self.s.boleh_salin(&v_ty) && self.ctx.jangan_pindah == 0 {
                            if let Some(p) = self.pinjaman_aktif(v_id, n, "", false) {
                                self.galat(
                                    e.span,
                                    format!("tidak dapat memindahkan `{}` selama ada {}", n, p),
                                    "E0331",
                                );
                            }
                            self.tandai_pindah(n, "", e.span);
                            if !self.probe_pindah {
                                self.s.pindah.insert(e.id);
                            }
                        }
                        v_ty
                    }
                    None => {
                        if self.s.sig.contains_key(n) {
                            self.galat(
                                e.span,
                                format!("`{}` adalah fungsi; panggil dengan `{}()`", n, n),
                                "E0322",
                            );
                        } else {
                            let saran = if self.boleh_saran() {
                                saran_terdekat(n, self.ctx.kd.semua_nama())
                            } else {
                                None
                            };
                            match saran {
                                Some(s) => self.galat_saran(
                                    e.span,
                                    format!("nama `{}` belum dideklarasikan", n),
                                    "E0323",
                                    format!("mungkin maksud Anda `{}`?", s),
                                ),
                                None => self.galat(
                                    e.span,
                                    format!("nama `{}` belum dideklarasikan", n),
                                    "E0323",
                                ),
                            }
                        }
                        Ty::Bil
                    }
                }
            }
            ExprKind::Biner(op, a, b) => {
                match op {
                    BinOp::Dan | BinOp::Atau => {
                        let ta = self.eks(a, Some(&Ty::Log));
                        let tb = self.eks(b, Some(&Ty::Log));
                        if ta != Ty::Log || tb != Ty::Log {
                            self.galat(
                                e.span,
                                format!("operator `{}` memerlukan dua `log`", op.simbol()),
                                "E0324",
                            );
                        }
                        Ty::Log
                    }
                    BinOp::Sama | BinOp::TidakSama => {
                        let (ta, tb) = self.dua_dibandingkan(a, b);
                        let setara = ta == tb;
                        if !setara {
                            self.galat(
                                e.span,
                                format!(
                                    "tidak dapat membandingkan `{}` dengan `{}`",
                                    ta.sebutan(),
                                    tb.sebutan()
                                ),
                                "E0325",
                            );
                        }
                        if self.s.mengandung_enum_bermuatan(&ta) {
                            self.galat(
                                e.span,
                                "perbandingan `==`/`!=` untuk tipe yang mengandung enumerasi bermuatan belum didukung; gunakan `cocok` atau bandingkan medannya".into(),
                                "E0389",
                            );
                        }
                        Ty::Log
                    }
                    BinOp::Kecil | BinOp::KecilSama | BinOp::Besar | BinOp::BesarSama => {
                        let (ta, tb) = self.dua_operan(a, b, None);
                        if ta != tb || !(self.angka(&ta) || matches!(ta, Ty::Teks | Ty::Huruf)) {
                            self.galat(e.span, format!("operator `{}` memerlukan dua nilai bertipe sama (angka, huruf, atau teks)", op.simbol()), "E0326");
                        }
                        Ty::Log
                    }
                    BinOp::GeserKiri | BinOp::GeserKanan => {
                        // Seperti `+`: operan kiri literal mengikuti tipe
                        // yang diharapkan konteks (`ubah a: nat8 = 1 << 3`).
                        let h = harap.filter(|t| self.bulat(t)).cloned();
                        let ta = self.eks(a, h.as_ref());
                        let tb = self.eks(b, Some(&ta));
                        if !self.bulat(&ta) || !self.bulat(&tb) {
                            self.galat(
                                e.span,
                                format!(
                                    "operator `{}` hanya untuk bilangan bulat, bukan `{}` dan `{}`",
                                    op.simbol(),
                                    ta.sebutan(),
                                    tb.sebutan()
                                ),
                                "E0326",
                            );
                        } else if ta != tb {
                            self.galat(e.span, format!("operator `{}` memerlukan dua nilai bertipe sama, bukan `{}` dan `{}`", op.simbol(), ta.sebutan(), tb.sebutan()), "E0327");
                        }
                        ta
                    }
                    _ => {
                        let (ta, tb) = self.dua_operan(a, b, harap);
                        if *op == BinOp::Tambah && (ta == Ty::Teks || tb == Ty::Teks) {
                            let lain = |t: &Ty| !matches!(t, Ty::Teks | Ty::Huruf);
                            if let Some((x, t)) =
                                [(a, &ta), (b, &tb)].into_iter().find(|(_, t)| lain(t))
                            {
                                self.galat_saran(
                                    x.span,
                                    format!(
                                        "`+` pada teks hanya menyambung `teks` dan `huruf`, bukan `{}`",
                                        t.sebutan()
                                    ),
                                    "E0327",
                                    "ubah dulu dengan `sebagai teks`, mis. `\"n = \" + n sebagai teks`"
                                        .into(),
                                );
                            }
                            return Ty::Teks;
                        }
                        if ta != tb {
                            self.galat(
                                b.span,
                                format!(
                                    "`{}` memerlukan dua nilai bertipe sama, bukan `{}` dan `{}`",
                                    op.simbol(),
                                    ta.sebutan(),
                                    tb.sebutan()
                                ),
                                "E0327",
                            );
                        }
                        if !self.angka(&ta) {
                            self.galat(
                                e.span,
                                format!(
                                    "operator `{}` hanya untuk angka, bukan `{}`",
                                    op.simbol(),
                                    ta.sebutan()
                                ),
                                "E0328",
                            );
                        }
                        ta
                    }
                }
            }
            ExprKind::Uner(op, a) => match op {
                UnOp::Neg => {
                    let t = self.eks(a, harap);
                    if !matches!(t, Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Pecah) {
                        self.galat(
                            a.span,
                            format!("`-` hanya untuk bilangan bertanda, bukan `{}`", t.sebutan()),
                            "E0329",
                        );
                    }
                    t
                }
                UnOp::Bukan => {
                    let t = self.eks(a, Some(&Ty::Log));
                    if t != Ty::Log {
                        self.galat(
                            a.span,
                            format!("`bukan` memerlukan `log`, bukan `{}`", t.sebutan()),
                            "E0330",
                        );
                    }
                    Ty::Log
                }
            },
            ExprKind::Alamat { ubah, dasar } => {
                let t = match self.perlu_tempat(dasar, "peminjaman") {
                    Some(t) => t,
                    None => return Ty::Kosong,
                };
                if let Some(p) = self.cek_terpindah(&t.akar, &t.jalur) {
                    self.galat(
                        e.span,
                        format!(
                            "tidak dapat meminjam `{}` yang sudah dipindahkan: {}",
                            t.akar, p
                        ),
                        "E0331",
                    );
                }
                let sebutan = sebutan_tempat(&t.akar, &t.jalur);
                if *ubah {
                    if !t.ubah {
                        let syarat = if t.lewat_ref {
                            format!("pinjaman `&ubah`, sedangkan `{}` pinjaman baca", t.akar)
                        } else {
                            "variabel `ubah`".to_string()
                        };
                        self.galat(
                            e.span,
                            format!("`&ubah {}` memerlukan {}", sebutan, syarat),
                            "E0332",
                        );
                    }
                    if let Some(p) = self.pinjaman_aktif(t.id, &t.akar, &t.jalur, false) {
                        self.galat(
                            e.span,
                            format!(
                                "tidak dapat meminjam `&ubah {}` karena sudah ada {}",
                                sebutan, p
                            ),
                            "E0333",
                        );
                    }
                } else if let Some(p) = self.pinjaman_aktif(t.id, &t.akar, &t.jalur, true) {
                    self.galat(
                        e.span,
                        format!("tidak dapat meminjam `&{}` karena sudah ada {}", sebutan, p),
                        "E0334",
                    );
                }
                let pinjaman = Pinjaman {
                    ubah: *ubah,
                    oleh: None,
                    jalur: t.jalur,
                    kedalaman: self.kedalaman(),
                };
                self.dorong_pinjaman(t.id, &t.akar, pinjaman, e.span);
                let hasil = Ty::Ref {
                    ubah: *ubah,
                    dalam: Box::new(t.ty),
                };
                self.catat_tipe(e.id, hasil.clone());
                hasil
            }
            ExprKind::Indeks { dasar, indeks } => {
                self.ctx.jangan_pindah += 1;
                self.ctx.sebagai_dasar += 1;
                let td = self.eks(dasar, None);
                self.ctx.sebagai_dasar -= 1;
                self.ctx.jangan_pindah -= 1;
                let t_dalam = match &td {
                    Ty::Ref { dalam, .. } => &**dalam,
                    lain => lain,
                };
                let (penerima, posisi_pinjaman) = self.pinjam_baca_indeks(t_dalam, dasar);
                let ti = self.eks_indeks(indeks);
                self.lepas_pinjam_baca(&penerima, posisi_pinjaman);
                if !self.bulat(&ti) {
                    self.galat(
                        indeks.span,
                        format!("indeks harus bilangan bulat, bukan `{}`", ti.sebutan()),
                        "E0335",
                    );
                }
                if let Some(t) = self.tempat(dasar) {
                    if let Some(p) = self.pinjaman_aktif(t.id, &t.akar, &t.jalur, true) {
                        self.galat(
                            e.span,
                            format!(
                                "`{}` sedang dipinjam secara eksklusif oleh {}",
                                sebutan_tempat(&t.akar, &t.jalur),
                                p
                            ),
                            "E0336",
                        );
                    }
                }
                match td.clone() {
                    Ty::Array(t, _) | Ty::Irisan(t) | Ty::Daftar(t) => *t,
                    Ty::Teks => Ty::Huruf,
                    Ty::Ref { dalam, .. } => match (*dalam).clone() {
                        Ty::Array(t, _) | Ty::Irisan(t) | Ty::Daftar(t) => *t,
                        _ => {
                            self.galat(
                                dasar.span,
                                format!("tipe `{}` tidak dapat diindeks", td.sebutan()),
                                "E0337",
                            );
                            Ty::Bil
                        }
                    },
                    lain => {
                        self.galat(
                            dasar.span,
                            format!("tipe `{}` tidak dapat diindeks", lain.sebutan()),
                            "E0337",
                        );
                        Ty::Bil
                    }
                }
            }
            ExprKind::Potong {
                dasar,
                dari,
                sampai,
                ..
            } => {
                self.ctx.jangan_pindah += 1;
                let td = self.eks(dasar, None);
                self.ctx.jangan_pindah -= 1;
                if td != Ty::Teks {
                    self.galat(
                        dasar.span,
                        format!(
                            "potongan `[a..b]` hanya untuk `teks`, bukan `{}`",
                            td.sebutan()
                        ),
                        "E0394",
                    );
                }
                for x in dari.iter().chain(sampai) {
                    let t = self.eks_indeks(x);
                    if !self.bulat(&t) {
                        self.galat(
                            x.span,
                            format!(
                                "batas potongan harus bilangan bulat, bukan `{}`",
                                t.sebutan()
                            ),
                            "E0335",
                        );
                    }
                }
                Ty::Teks
            }
            ExprKind::Medan { dasar, nama } => {
                self.ctx.jangan_pindah += 1;
                self.ctx.sebagai_dasar += 1;
                let td = self.eks(dasar, None);
                self.ctx.sebagai_dasar -= 1;
                self.ctx.jangan_pindah -= 1;
                let tempat_dasar = self.tempat(dasar);
                let jalur_medan = tempat_dasar.as_ref().map(|t| {
                    if t.jalur.is_empty() {
                        nama.clone()
                    } else {
                        format!("{}.{}", t.jalur, nama)
                    }
                });
                if let Some(t) = &tempat_dasar {
                    if let Some(jalur) = &jalur_medan {
                        let eksklusif = match self.ctx.sebagai_dasar {
                            0 => self.pinjaman_aktif(t.id, &t.akar, jalur, true),
                            _ => None,
                        };
                        if let Some(p) = eksklusif {
                            self.galat(
                                e.span,
                                format!(
                                    "`{}` sedang dipinjam secara eksklusif oleh {}",
                                    sebutan_tempat(&t.akar, jalur),
                                    p
                                ),
                                "E0336",
                            );
                        }
                        if let Some(p) = self.cek_terpindah(&t.akar, jalur) {
                            let nama_penuh = format!("{}.{}", t.akar, jalur);
                            self.galat(
                                e.span,
                                format!("`{}` tidak boleh dipakai: {}", nama_penuh, p),
                                "E0320",
                            );
                        }
                    }
                }
                let nama_struk = match &td {
                    Ty::Nama(n) => Some(n.clone()),
                    Ty::Ref { dalam, .. } => match &**dalam {
                        Ty::Nama(n) => Some(n.clone()),
                        _ => None,
                    },
                    _ => None,
                };
                let ty_medan = match nama_struk
                    .and_then(|n| self.s.struk.get(&n).cloned().map(|s| (n, s)))
                {
                    Some((n, info)) => match info.indeks.get(nama) {
                        Some(i) => info.medan[*i].1.clone(),
                        None => {
                            let daftar = daftar_ringkas(info.medan.iter().map(|(m, _)| m.as_str()));
                            self.galat(
                                e.span,
                                format!(
                                    "struk `{}` tidak punya medan `{}` (medan: {})",
                                    n, nama, daftar
                                ),
                                "E0338",
                            );
                            Ty::Bil
                        }
                    },
                    None => {
                        self.galat(
                            e.span,
                            format!(
                                "`{}` bukan struk, jadi tidak punya medan `{}`",
                                td.sebutan(),
                                nama
                            ),
                            "E0339",
                        );
                        Ty::Bil
                    }
                };
                if !self.s.boleh_salin(&ty_medan) && self.ctx.jangan_pindah == 0 {
                    if matches!(td, Ty::Ref { .. }) {
                        self.galat(e.span, "tidak dapat memindahkan medan keluar dari pinjaman; salin dulu ke variabel lokal".into(), "E0377");
                    } else if let (Some(t), Some(jalur)) = (&tempat_dasar, &jalur_medan) {
                        if let Some(p) = self.pinjaman_aktif(t.id, &t.akar, jalur, false) {
                            self.galat(
                                e.span,
                                format!(
                                    "tidak dapat memindahkan `{}.{}` selama ada {}",
                                    t.akar, jalur, p
                                ),
                                "E0331",
                            );
                        }
                        self.tandai_pindah(&t.akar, jalur, e.span);
                    }
                    if !self.probe_pindah {
                        self.s.pindah.insert(e.id);
                    }
                }
                ty_medan
            }
            ExprKind::Sebagai { nilai, ty } => {
                // Bentuk teksnya hanya membaca nilainya, seperti `cetak`.
                let lihat = u32::from(*ty == Ty::Teks);
                self.ctx.jangan_pindah += lihat;
                let asal = self.eks(nilai, None);
                self.ctx.jangan_pindah -= lihat;
                if !self.s.tipe_sah(ty) {
                    self.galat(e.span, self.s.pesan_tipe("", ty), "E0203");
                }
                let sah =
                    self.angka(&asal) && self.angka(ty) && asal != Ty::Pecah && *ty != Ty::Pecah;
                let sah = sah
                    || (asal == Ty::Pecah && self.bulat(ty))
                    || (self.bulat(&asal) && *ty == Ty::Pecah)
                    || (asal == Ty::Huruf && self.bulat(ty))
                    || (self.bulat(&asal) && *ty == Ty::Huruf)
                    || (*ty == Ty::Teks && self.dapat_diteks(&asal))
                    || (asal == Ty::Teks && self.angka(ty))
                    || asal == *ty;
                if !sah {
                    self.galat(
                        e.span,
                        format!(
                            "konversi `sebagai` dari `{}` ke `{}` tidak diizinkan",
                            asal.sebutan(),
                            ty.sebutan()
                        ),
                        "E0340",
                    );
                }
                ty.clone()
            }
            ExprKind::StrukLit { nama, medan } => {
                let info = match self.s.struk.get(nama).cloned() {
                    Some(i) => i,
                    None => {
                        if self.s.enumerasi.contains_key(nama) {
                            self.galat(
                                e.span,
                                format!("`{}` adalah enumerasi; gunakan `{}::Varian`", nama, nama),
                                "E0341",
                            );
                        } else {
                            self.galat(
                                e.span,
                                format!("struk `{}` belum dideklarasikan", nama),
                                "E0342",
                            );
                        }
                        for (_, mv) in medan {
                            self.eks(mv, None);
                        }
                        return Ty::Kosong;
                    }
                };
                // Himpunan, bukan vektor sepanjang medan struk: biaya literal
                // sebanding dengan isinya, bukan dengan ukuran struknya.
                let mut dilihat: HashSet<usize> = HashSet::new();
                for (mn, mv) in medan {
                    match info.indeks.get(mn) {
                        Some(i) => {
                            if !dilihat.insert(*i) {
                                self.galat(
                                    mv.span,
                                    format!("medan `{}` diisi dua kali", mn),
                                    "E0343",
                                );
                            }
                            let harap_m = info.medan[*i].1.clone();
                            let tm = self.eks(mv, Some(&harap_m));
                            if !self.cocok(&harap_m, &tm) {
                                self.galat(
                                    mv.span,
                                    format!(
                                        "medan `{}` bertipe `{}`, tetapi diisi `{}`",
                                        mn,
                                        harap_m.sebutan(),
                                        tm.sebutan()
                                    ),
                                    "E0344",
                                );
                            }
                        }
                        None => {
                            let daftar = daftar_ringkas(info.medan.iter().map(|(m, _)| m.as_str()));
                            self.galat(
                                mv.span,
                                format!(
                                    "struk `{}` tidak punya medan `{}` (medan: {})",
                                    nama, mn, daftar
                                ),
                                "E0345",
                            );
                            self.eks(mv, None);
                        }
                    }
                }
                // Pemindaian berhenti setelah beberapa medan kurang ditemukan,
                // jadi biayanya sebanding dengan isi literal.
                const MAKS_KURANG: usize = 8;
                let kurang_total = info.medan.len().saturating_sub(dilihat.len());
                let kurang: Vec<&str> = info
                    .medan
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| !dilihat.contains(i))
                    .map(|(_, (m, _))| m.as_str())
                    .take(MAKS_KURANG)
                    .collect();
                for mn in &kurang {
                    self.galat(
                        e.span,
                        format!("medan `{}` belum diisi pada literal `{}`", mn, nama),
                        "E0346",
                    );
                }
                if kurang_total > kurang.len() {
                    self.galat(
                        e.span,
                        format!(
                            "{} medan lain belum diisi pada literal `{}`",
                            kurang_total - kurang.len(),
                            nama
                        ),
                        "E0346",
                    );
                }
                Ty::Nama(nama.clone())
            }
            ExprKind::Varian {
                enumerasi,
                varian,
                muatan,
            } => match self.s.enumerasi.get(enumerasi).cloned() {
                Some(info) => {
                    if !info.varian.contains(varian) {
                        self.galat(
                            e.span,
                            format!(
                                "enumerasi `{}` tidak punya varian `{}` (varian: {})",
                                enumerasi,
                                varian,
                                info.varian.join(", ")
                            ),
                            "E0347",
                        );
                        if let Some(m) = muatan {
                            self.eks(m, None);
                        }
                    } else {
                        match (info.muatan.get(varian), muatan) {
                            (Some(pt), Some(m)) => {
                                let t = self.eks(m, Some(pt));
                                if t != *pt {
                                    self.galat(
                                        m.span,
                                        format!(
                                            "muatan varian `{}` harus `{}`, bukan `{}`",
                                            varian,
                                            pt.sebutan(),
                                            t.sebutan()
                                        ),
                                        "E0303",
                                    );
                                }
                            }
                            (Some(pt), None) => self.galat(
                                e.span,
                                format!(
                                    "varian `{}` memerlukan muatan bertipe `{}`",
                                    varian,
                                    pt.sebutan()
                                ),
                                "E0387",
                            ),
                            (None, Some(m)) => {
                                self.eks(m, None);
                                self.galat(
                                    m.span,
                                    format!("varian `{}` tidak punya muatan", varian),
                                    "E0388",
                                );
                            }
                            (None, None) => {}
                        }
                    }
                    Ty::Nama(enumerasi.clone())
                }
                None => {
                    if let Some(m) = muatan {
                        self.eks(m, None);
                    }
                    self.galat(
                        e.span,
                        format!("enumerasi `{}` belum dideklarasikan", enumerasi),
                        "E0348",
                    );
                    Ty::Kosong
                }
            },
            ExprKind::ArrayLit(isi) => {
                let harap_elemen = match harap {
                    Some(Ty::Array(t, _)) => Some((**t).clone()),
                    Some(Ty::Irisan(t)) => Some((**t).clone()),
                    _ => None,
                };
                if isi.is_empty() {
                    self.galat(
                        e.span,
                        "larik kosong `[]` tidak dapat disimpulkan tipenya".into(),
                        "E0349",
                    );
                    return Ty::Array(Box::new(Ty::Bil), 0);
                }
                let t0 = self.eks(&isi[0], harap_elemen.as_ref());
                self.larang_salin_ubah(&isi[0], &t0);
                for x in &isi[1..] {
                    let tx = self.eks(x, Some(&t0));
                    self.larang_salin_ubah(x, &tx);
                    if !self.cocok(&t0, &tx) {
                        self.galat(
                            x.span,
                            format!(
                                "elemen larik bertipe `{}`, sebelumnya `{}`",
                                tx.sebutan(),
                                t0.sebutan()
                            ),
                            "E0350",
                        );
                    }
                }
                self.larik_literal(e, t0, isi.len(), harap_elemen)
            }
            ExprKind::Ulang { nilai, n } => {
                let harap_elemen = match harap {
                    Some(Ty::Array(t, _) | Ty::Irisan(t)) => Some((**t).clone()),
                    _ => None,
                };
                let t0 = self.eks(nilai, harap_elemen.as_ref());
                self.larang_salin_ubah(nilai, &t0);
                if *n > 1 && mengandung_ref_ubah(&t0) {
                    self.galat(
                        e.span,
                        "pinjaman `&ubah` tidak dapat digandakan dengan `[nilai; N]`".into(),
                        "E0370",
                    );
                }
                self.larik_literal(e, t0, *n, harap_elemen)
            }
            ExprKind::Panggil { nama, args } => self.panggil(e, nama, args, harap),
        }
    }
}

impl Pemeriksa<'_> {
    /// Tipe literal larik berisi `n` elemen `t0`, setelah aturan elemen dan
    /// ukurannya diperiksa.
    fn larik_literal(&mut self, e: &Expr, t0: Ty, n: usize, harap_elemen: Option<Ty>) -> Ty {
        if self.s.memuat_heap(&t0) || !self.s.boleh_salin(&t0) {
            self.galat(
                e.span,
                format!(
                    "larik tidak boleh berisi tipe `{}` yang memiliki memori heap atau tidak dapat disalin",
                    t0.sebutan()
                ),
                "E0203",
            );
        }
        if let Some(h) = harap_elemen {
            if !self.cocok(&h, &t0) {
                self.galat(
                    e.span,
                    format!(
                        "larik `{}` tidak cocok dengan `{}`",
                        t0.sebutan(),
                        h.sebutan()
                    ),
                    "E0351",
                );
            }
        }
        if t0 == Ty::Kosong {
            self.galat(
                e.span,
                "larik tidak boleh berisi nilai `kosong`".into(),
                "E0203",
            );
        }
        let t = Ty::Array(Box::new(t0), n);
        if let Some(a) = self.s.alasan_ukuran(&t) {
            self.galat(
                e.span,
                format!("larik `{}` tidak dapat dibuat: {}", t.sebutan(), a),
                "E0203",
            );
        }
        t
    }
}

/// Ekspresi yang hanya berisi literal bilangan bulat (`3`, `-1`, `2 * 8`):
/// tipenya bebas mengikuti operand lain.
pub(super) fn literal_bulat(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Bil(_) => true,
        ExprKind::Uner(UnOp::Neg, x) => literal_bulat(x),
        ExprKind::Biner(
            BinOp::Tambah
            | BinOp::Kurang
            | BinOp::Kali
            | BinOp::Bagi
            | BinOp::Sisa
            | BinOp::GeserKiri
            | BinOp::GeserKanan,
            a,
            b,
        ) => literal_bulat(a) && literal_bulat(b),
        _ => false,
    }
}

pub(super) fn nilai_muat(t: &Ty, v: i64) -> bool {
    match t {
        Ty::Bil => true,
        Ty::Bil32 => v >= i32::MIN as i64 && v <= i32::MAX as i64,
        Ty::Bil8 => v >= i8::MIN as i64 && v <= i8::MAX as i64,
        Ty::Nat => v >= 0,
        Ty::Nat8 => v >= 0 && v <= u8::MAX as i64,
        Ty::Huruf => v >= 0 && v <= u8::MAX as i64,
        _ => false,
    }
}
