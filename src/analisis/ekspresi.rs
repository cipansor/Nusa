//! Pemeriksaan ekspresi: tipe, operator, literal, proyeksi, dan pinjaman.

use super::*;

impl Pemeriksa<'_> {
    /// Tipe dua operan biner yang harus bertipe sama. Bila konteks tidak
    /// menentukan tipe dan operand kiri hanya literal (`0 - x`, `1 < n`),
    /// operand kanan dianalisis lebih dulu sehingga literal mengikuti
    /// tipenya (aman: literal tidak memindah atau meminjam apa pun).
    /// Kondisi `jika a { 1 } lain { 2 }` membaca variabel, jadi di sana
    /// operand kanannya harus tanpa panggilan yang bisa memindahkannya.
    pub(super) fn dua_operan(&mut self, a: &Expr, b: &Expr, harap: Option<&Ty>) -> (Ty, Ty) {
        if harap.is_none()
            && a.literal_bulat()
            && !b.literal_bulat()
            && (a.tanpa_panggilan() || b.tanpa_panggilan())
        {
            let tb = self.eks_nilai(b, None);
            let ta = self.eks(a, Some(&tb));
            (ta, tb)
        } else {
            // Cabang-cabang `a` hanya literal, tetapi berisi pernyataan, jadi
            // urutannya tetap: cukup lihat tipe `b`.
            let cabang = matches!(a.kind, ExprKind::Jika(_) | ExprKind::Cocok(_));
            let bebas = harap.is_none() && cabang && a.tipe_bebas();
            let lihat = bebas.then(|| self.sekilas(b)).flatten();
            let lihat = lihat.map(|t| self.s.terapkan(&t, &[], &[]));
            let ta = self.eks_nilai(a, harap.or(lihat.as_ref()));
            let tb = self.eks(b, Some(&ta));
            (ta, tb)
        }
    }

    /// Operan `==`/`!=` hanya dilihat, tidak dipindahkan. Isi operan kiri
    /// dibaca setelah operan kanan dievaluasi, jadi selama itu ia dipinjam:
    /// `d == f(&ubah d)` ditolak, bukan membaca memori yang sudah berpindah.
    fn dua_dibandingkan(&mut self, a: &Expr, b: &Expr) -> (Ty, Ty) {
        self.ctx.jangan_pindah += 1;
        // `r == &x`: pinjaman yang ditulis terang-terangan dibandingkan
        // dengan pinjaman, lewat isinya.
        let pinjaman = [a, b]
            .iter()
            .any(|x| matches!(x.kind, ExprKind::Alamat { .. }));
        let hasil = if !pinjaman && (b.tanpa_panggilan() || a.literal_bulat()) {
            self.dua_operan(a, b, None)
        } else {
            let ta = match pinjaman {
                true => self.eks(a, None),
                false => self.eks_nilai(a, None),
            };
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
        match harap {
            Some(h) if !matches!(h, Ty::Ref { .. } | Ty::Irisan(_)) => self.sebagai_nilai(e, t),
            _ => t,
        }
    }

    /// `e` di tempat yang memerlukan nilai, bukan pinjaman.
    pub(super) fn eks_nilai(&mut self, e: &Expr, harap: Option<&Ty>) -> Ty {
        let t = self.eks(e, harap);
        self.sebagai_nilai(e, t)
    }

    /// Wadah yang dibaca elemen atau panjangnya. `teks` lewat pinjaman dibaca
    /// nilainya; wadah lain dibaca di tempatnya.
    pub(super) fn eks_wadah(&mut self, e: &Expr) -> Ty {
        let t = self.eks(e, None);
        match &t {
            Ty::Ref { dalam, .. } if **dalam == Ty::Teks => self.sebagai_nilai(e, t),
            _ => t,
        }
    }

    /// Nama (atau elemen) bertipe pinjaman yang dipakai sebagai nilai berarti
    /// isinya: `x + 1` dengan `x: &bil`. Isi yang tidak dapat disalin
    /// berpindah keluar, lihat [`Self::pindahkan_isi`]. Pinjaman yang ditulis
    /// terang-terangan (`&x`) tetap pinjaman.
    pub(super) fn sebagai_nilai(&mut self, e: &Expr, t: Ty) -> Ty {
        if !matches!(e.kind, ExprKind::Var(_) | ExprKind::Indeks { .. }) {
            return t;
        }
        let Ty::Ref { dalam, ubah } = t else {
            return t;
        };
        self.pakai_isi(e, &dalam);
        if self.memindahkan() && !self.s.boleh_salin(&dalam) {
            self.pindahkan_isi(e, &dalam, ubah);
        }
        *dalam
    }

    /// Catat bahwa pinjaman `e` dipakai isinya, yang bertipe `isi`.
    pub(super) fn pakai_isi(&mut self, e: &Expr, isi: &Ty) {
        if !self.probe_pindah {
            self.s.baca_lewat.insert(e.id);
        }
        self.catat_tipe(e.id, isi.clone());
    }

    /// `Enumerasi::Varian(muatan, …)`.
    fn varian(
        &mut self,
        span: Span,
        enumerasi: &str,
        varian: &str,
        muatan: &[Expr],
        harap: Option<&Ty>,
    ) -> Ty {
        let info = self.s.enumerasi.get(enumerasi).cloned();
        let posisi = info.as_ref().and_then(|e| e.posisi(varian));
        let tipe: &[Ty] = match &info {
            Some(e) => e.muatan_varian(varian),
            None => &[],
        };
        match (&info, posisi) {
            (None, _) => {
                if enumerasi.starts_with(|c: char| c.is_ascii_lowercase()) {
                    let saran = format!(
                        "bila maksudnya modul, tulis `impor \"{enumerasi}\"` di berkas ini"
                    );
                    let pesan = format!("tidak ada enumerasi atau modul bernama `{enumerasi}`");
                    self.galat_saran(span, pesan, "E0348", saran);
                } else {
                    let pesan = format!("enumerasi `{enumerasi}` belum dideklarasikan");
                    self.galat(span, pesan, "E0348");
                }
            }
            (Some(e), None) => self.galat(
                span,
                format!(
                    "enumerasi `{}` tidak punya varian `{}` (varian: {})",
                    enumerasi,
                    varian,
                    daftar_ringkas(e.varian.iter().map(String::as_str))
                ),
                "E0347",
            ),
            _ if tipe.is_empty() && !muatan.is_empty() => self.galat(
                muatan[0].span,
                format!("varian `{}` tidak punya muatan", varian),
                "E0388",
            ),
            _ if tipe.len() != muatan.len() => self.galat(
                span,
                format!(
                    "varian `{}` memerlukan {}, {}",
                    varian,
                    sebutan_muatan(tipe),
                    match muatan.len() {
                        0 => "tetapi tidak diberi".to_string(),
                        n => format!("tetapi diberi {}", n),
                    }
                ),
                "E0387",
            ),
            _ => {}
        }
        let nilai = || muatan.iter().enumerate().map(|(i, m)| (m, tipe.get(i)));
        let mut tk = info.as_ref().and_then(|e| {
            let sendiri = self.s.tipe_sendiri(enumerasi, &e.generik)?;
            Some(self.taksiran(&e.generik, &sendiri, harap, nilai()))
        });
        let mut pas = posisi.is_some() && tipe.len() == muatan.len();
        for i in self.urutan(nilai()) {
            let (m, pola) = (&muatan[i], tipe.get(i));
            let (t, harap) = match (&mut tk, pola) {
                (Some(tk), Some(p)) => {
                    let (t, h) = self.taksir(m, p, tk);
                    (t, Some(h))
                }
                _ => (self.eks(m, pola), pola.cloned()),
            };
            if let Some(h) = harap.filter(|h| *h != t) {
                pas &= t == Ty::Galat;
                self.galat(
                    m.span,
                    format!(
                        "muatan varian `{}` harus `{}`, bukan `{}`",
                        varian,
                        h.sebutan(),
                        t.sebutan()
                    ),
                    "E0303",
                );
            }
        }
        match (info, tk) {
            (None, _) => Ty::Galat,
            (Some(_), None) => Ty::Nama(enumerasi.to_string()),
            (Some(_), Some(_)) if !pas => Ty::Galat,
            (Some(e), Some(tk)) => {
                let apa = format!("{enumerasi}::{varian}");
                let sendiri = self.s.tipe_sendiri(enumerasi, &e.generik);
                match self.simpulkan(span, &apa, (&sendiri.unwrap_or(Ty::Galat), &[]), tk) {
                    Some(isi) => self.tipe_terapan(span, enumerasi, &e.generik, &isi),
                    None => Ty::Galat,
                }
            }
        }
    }

    /// Tipe yang punya bentuk teks (`x sebagai teks`): sama dengan yang dapat
    /// dicetak `cetak`, dengan keluaran yang sama pula.
    pub(super) fn dapat_diteks(&self, t: &Ty) -> bool {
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
                    Some(
                        t @ (Ty::Bil
                        | Ty::Bil32
                        | Ty::Bil8
                        | Ty::Nat
                        | Ty::Nat8
                        | Ty::Huruf
                        | Ty::Param(_)),
                    ) => t.clone(),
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
                self.kenali(n, e.span);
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
                        if !self.s.boleh_salin(&v_ty)
                            && self.memindahkan()
                            && !self.tolak_pindah_tangkapan(e.span, n, n)
                        {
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
                            let harap = match harap {
                                None | Some(Ty::Param(_) | Ty::Galat) => None,
                                Some(Ty::Fungsi(f)) => Some(HarapFungsi::dari(f)),
                                Some(_) => {
                                    self.galat(
                                        e.span,
                                        format!("`{n}` adalah fungsi; panggil dengan `{n}()`"),
                                        "E0322",
                                    );
                                    return Ty::Galat;
                                }
                            };
                            return self.nilai_fungsi(e, n, harap);
                        } else {
                            let saran = if self.s.ruang.modul_dikenal(self.berkas, n) {
                                Some(format!("`{n}` adalah modul: tulis `{n}::nama`"))
                            } else if self.boleh_saran() {
                                saran_terdekat(n, self.semua_terlihat().into_iter())
                                    .map(|s| format!("mungkin maksud Anda `{s}`?"))
                            } else {
                                None
                            };
                            match saran {
                                Some(s) => self.galat_saran(
                                    e.span,
                                    format!("nama `{}` belum dideklarasikan", n),
                                    "E0323",
                                    s,
                                ),
                                None => self.galat(
                                    e.span,
                                    format!("nama `{}` belum dideklarasikan", n),
                                    "E0323",
                                ),
                            }
                        }
                        Ty::Galat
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
                                format!(
                                    "operator `{}` memerlukan dua `log`, bukan `{}` dan `{}`",
                                    op.simbol(),
                                    ta.sebutan(),
                                    tb.sebutan()
                                ),
                                "E0324",
                            );
                        }
                        Ty::Log
                    }
                    BinOp::Sama | BinOp::TidakSama => {
                        let (ta, tb) = self.dua_dibandingkan(a, b);
                        let setara = ta == tb;
                        if setara && self.s.memuat_fungsi(&ta) {
                            let pesan = match ta {
                                Ty::Fungsi(_) => "nilai fungsi tidak dapat dibandingkan".into(),
                                _ => format!(
                                    "`{}` memuat nilai fungsi, jadi tidak dapat dibandingkan",
                                    ta.sebutan()
                                ),
                            };
                            self.galat_saran(
                                e.span,
                                pesan,
                                "E0415",
                                "bandingkan hasil memanggilnya, atau bagian lain yang membedakannya"
                                    .into(),
                            );
                        } else if !setara {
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
                        Ty::Log
                    }
                    BinOp::Kecil | BinOp::KecilSama | BinOp::Besar | BinOp::BesarSama => {
                        let (ta, tb) = self.dua_operan(a, b, None);
                        if ta != tb || !(self.angka(&ta) || matches!(ta, Ty::Teks | Ty::Huruf)) {
                            self.galat(e.span, format!("operator `{}` memerlukan dua nilai bertipe sama (angka, huruf, atau teks), bukan `{}` dan `{}`", op.simbol(), ta.sebutan(), tb.sebutan()), "E0326");
                        }
                        Ty::Log
                    }
                    BinOp::GeserKiri | BinOp::GeserKanan => {
                        // Seperti `+`: operan kiri literal mengikuti tipe
                        // yang diharapkan konteks (`ubah a: nat8 = 1 << 3`).
                        let h = harap.filter(|t| self.bulat(t)).cloned();
                        let ta = self.eks_nilai(a, h.as_ref());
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
                        let bukan = [&ta, &tb].into_iter().find(|t| !self.angka(t)).cloned();
                        if let Some(t) = bukan {
                            self.galat(
                                e.span,
                                format!(
                                    "operator `{}` hanya untuk angka, bukan `{}`",
                                    op.simbol(),
                                    t.sebutan()
                                ),
                                "E0328",
                            );
                        } else if ta != tb {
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
                        ta
                    }
                }
            }
            ExprKind::Uner(op, a) => match op {
                UnOp::Neg => {
                    let t = self.eks_nilai(a, harap);
                    if !matches!(t, Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Pecah | Ty::Param(_)) {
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
            // Kontrak tidak dijalankan, jadi `&` hanya melihat nilainya. Di
            // sana `&hasil` dan `&f(x)` juga berarti.
            ExprKind::Alamat { ubah: false, dasar }
                if self.ctx.dalam_kontrak && self.tempat(dasar).is_none() =>
            {
                let harap = match harap {
                    Some(Ty::Ref { dalam, .. }) => Some(&**dalam),
                    _ => None,
                };
                self.ctx.jangan_pindah += 1;
                let t = self.eks(dasar, harap);
                self.ctx.jangan_pindah -= 1;
                match t {
                    Ty::Ref { .. } | Ty::Galat => t,
                    t => Ty::Ref {
                        ubah: false,
                        dalam: Box::new(t),
                    },
                }
            }
            ExprKind::Alamat { ubah, dasar } => {
                // `&x` dengan `x` sebuah pinjaman meminjam ulang isinya.
                let t = match self.perlu_tempat(dasar, "peminjaman") {
                    Some(t) => self.tembus(dasar, t),
                    None => return Ty::Galat,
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
                if matches!(&t.ty, Ty::Fungsi(f) if f.pegang != Pegang::Milik) {
                    self.galat_saran(
                        e.span,
                        format!("`{sebutan}` sendiri sudah pinjaman"),
                        "E0370",
                        format!("teruskan langsung: `{sebutan}`"),
                    );
                    return Ty::Galat;
                }
                let mut bentrok = false;
                if *ubah {
                    if t.ubah {
                        self.catat_ubah(&t.akar);
                    } else {
                        let syarat = if t.lewat_ref {
                            format!("pinjaman `&ubah`, sedangkan `{}` pinjaman baca", t.akar)
                        } else {
                            "variabel `ubah`".to_string()
                        };
                        let pesan = format!("`&ubah {}` memerlukan {}", sebutan, syarat);
                        self.galat_tetap(e.span, &t.akar, pesan, "E0332");
                    }
                    if let Some(p) = self.pinjaman_aktif(t.id, &t.akar, &t.jalur, false) {
                        bentrok = true;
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
                    bentrok = true;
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
                // Bentrokannya sudah dilaporkan; jangan ulangi dari sisi lain.
                if !bentrok {
                    self.dorong_pinjaman(t.id, &t.akar, pinjaman, e.span);
                }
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
                let td = self.eks_wadah(dasar);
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
                let elemen = match td.clone() {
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
                            Ty::Galat
                        }
                    },
                    lain => {
                        self.galat(
                            dasar.span,
                            format!("tipe `{}` tidak dapat diindeks", lain.sebutan()),
                            "E0337",
                        );
                        Ty::Galat
                    }
                };
                self.larang_pindah_elemen(e.span, dasar, &elemen);
                elemen
            }
            ExprKind::Potong {
                dasar,
                dari,
                sampai,
                ..
            } => {
                self.ctx.jangan_pindah += 1;
                let td = self.eks_wadah(dasar);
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
                        if let Some(p) = self.medan_terpindah(&t.akar, jalur) {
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
                            Ty::Galat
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
                        Ty::Galat
                    }
                };
                if !self.s.boleh_salin(&ty_medan) && self.memindahkan() {
                    // Jenis pinjaman yang dilewati, bila ada.
                    let lewat = match (&td, &tempat_dasar) {
                        (Ty::Ref { ubah, .. }, _) => Some(*ubah),
                        (_, Some(t)) if t.lewat_ref => Some(t.ubah),
                        _ => None,
                    };
                    let elemen = lewat_elemen(dasar);
                    let tangkapan = tempat_dasar.as_ref().filter(|_| lewat.is_none());
                    let tangkapan = tangkapan.map(|t| t.akar.clone());
                    if elemen || lewat.is_some() && (lewat == Some(false) || jalur_medan.is_none())
                    {
                        self.tolak_pindah_isi(e, &ty_medan, lewat != Some(false));
                    } else if tangkapan.is_some_and(|akar| {
                        let sebutan = sebutan_tempat(&akar, jalur_medan.as_deref().unwrap_or(""));
                        self.tolak_pindah_tangkapan(e.span, &akar, &sebutan)
                    }) {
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
                        if lewat.is_some() {
                            self.catat_kosong(&t.akar, e.span);
                        }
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
                let asal = self.eks_nilai(nilai, None);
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
                        return Ty::Galat;
                    }
                };
                // Himpunan, bukan vektor sepanjang medan struk: biaya literal
                // sebanding dengan isinya, bukan dengan ukuran struknya.
                let mut dilihat: HashSet<usize> = HashSet::new();
                let mut salah_tulis = false;
                let tipe_medan = |mn: &String| info.indeks.get(mn).map(|i| &info.medan[*i].1);
                let nilai = || medan.iter().map(|(mn, mv)| (mv, tipe_medan(mn)));
                let sendiri = self.s.tipe_sendiri(nama, &info.generik);
                let mut tk = sendiri.map(|t| self.taksiran(&info.generik, &t, harap, nilai()));
                for i in self.urutan(nilai()) {
                    let (mn, mv) = &medan[i];
                    match info.indeks.get(mn) {
                        Some(i) => {
                            if !dilihat.insert(*i) {
                                self.galat(
                                    mv.span,
                                    format!("medan `{}` diisi dua kali", mn),
                                    "E0343",
                                );
                            }
                            let pola = &info.medan[*i].1;
                            let (tm, harap_m) = match &mut tk {
                                Some(tk) => self.taksir(mv, pola, tk),
                                None => (self.eks(mv, Some(pola)), pola.clone()),
                            };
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
                            salah_tulis = true;
                            self.eks(mv, Some(&Ty::Galat));
                        }
                    }
                }
                // Pemindaian berhenti setelah beberapa medan kurang ditemukan,
                // jadi biayanya sebanding dengan isi literal.
                const MAKS_KURANG: usize = 8;
                let kurang_total = info.medan.len().saturating_sub(dilihat.len());
                // Medan yang salah tulis sudah dilaporkan sendiri.
                if kurang_total > 0 && !salah_tulis {
                    let kurang: Vec<String> = info
                        .medan
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| !dilihat.contains(i))
                        .map(|(_, (m, _))| format!("`{m}`"))
                        .take(MAKS_KURANG)
                        .collect();
                    let lain = match kurang_total - kurang.len() {
                        0 => String::new(),
                        n => format!(", dan {n} lainnya"),
                    };
                    let kurang = kurang.join(", ");
                    let pesan = format!("medan {kurang}{lain} belum diisi pada literal `{nama}`");
                    self.galat(e.span, pesan, "E0346");
                }
                let Some(tk) = tk else {
                    return Ty::Nama(nama.clone());
                };
                if kurang_total > 0 {
                    return Ty::Galat;
                }
                let sendiri = self.s.tipe_sendiri(nama, &info.generik);
                let sendiri = sendiri.unwrap_or(Ty::Galat);
                match self.simpulkan(e.span, &format!("{nama} {{ … }}"), (&sendiri, &[]), tk) {
                    Some(isi) => self.tipe_terapan(e.span, nama, &info.generik, &isi),
                    None => Ty::Galat,
                }
            }
            ExprKind::Varian {
                enumerasi,
                varian,
                muatan,
            } => self.varian(e.span, enumerasi, varian, muatan, harap),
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
                // `[r, &x]` larik pinjaman; bila ada elemen yang jelas nilai
                // (`[r, 1]`), `r` ikut dibaca isinya.
                let pinjaman = isi.iter().all(|x| {
                    matches!(
                        x.kind,
                        ExprKind::Alamat { .. } | ExprKind::Var(_) | ExprKind::Indeks { .. }
                    )
                });
                let t0 = self.eks(&isi[0], harap_elemen.as_ref());
                let t0 = match &t0 {
                    Ty::Ref { ubah, .. } if harap_elemen.is_none() && (*ubah || !pinjaman) => {
                        self.sebagai_nilai(&isi[0], t0)
                    }
                    _ => t0,
                };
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
                let t0 = match &t0 {
                    Ty::Ref { ubah: true, .. } if harap_elemen.is_none() => {
                        self.sebagai_nilai(nilai, t0)
                    }
                    _ => t0,
                };
                self.larang_salin_ubah(nilai, &t0);
                if *n > 1 && mengandung_ref_ubah(&t0) {
                    self.galat(
                        e.span,
                        "pinjaman `&ubah` tidak dapat digandakan dengan `[nilai; N]`".into(),
                        "E0370",
                    );
                } else if *n != 1 && !self.s.boleh_salin(&t0) {
                    self.galat_saran(
                        e.span,
                        format!(
                            "`[nilai; N]` menyalin nilainya, sedangkan `{}` tidak dapat disalin",
                            t0.sebutan()
                        ),
                        "E0373",
                        "tulis elemennya satu per satu, atau isi sebuah `Daftar<…>` di dalam loop"
                            .into(),
                    );
                }
                self.larik_literal(e, t0, *n, harap_elemen)
            }
            ExprKind::Panggil { nama, lokal, args } => {
                self.panggil(|s| s.panggil_dalam(e, nama, lokal.as_deref(), args, harap))
            }
            ExprKind::PanggilNilai { fungsi, args } => self.panggil(|s| {
                let (t, tipe) = s.panggil_nilai(e, fungsi, args);
                if let Some(tipe) = tipe {
                    s.catat_dipanggil(e, None, 0, tipe);
                }
                t
            }),
            ExprKind::Closure(c) => self.closure_milik(e, c, harap),
            ExprKind::Jika(_) | ExprKind::Cocok(_) => self.percabangan_nilai(e, harap),
        }
    }
}

impl Pemeriksa<'_> {
    /// Tipe literal larik berisi `n` elemen `t0`, setelah aturan elemen dan
    /// ukurannya diperiksa.
    fn larik_literal(&mut self, e: &Expr, t0: Ty, n: usize, harap_elemen: Option<Ty>) -> Ty {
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
        if let Some(a) = self.s.alasan_tipe(&t) {
            self.galat(
                e.span,
                format!("larik `{}` tidak dapat dibuat: {}", t.sebutan(), a),
                "E0203",
            );
        }
        t
    }
}

/// Tempat `e` berada di dalam elemen sebuah wadah.
fn lewat_elemen(e: &Expr) -> bool {
    let mut e = e;
    loop {
        match &e.kind {
            ExprKind::Medan { dasar, .. } => e = dasar,
            k => return matches!(k, ExprKind::Indeks { .. }),
        }
    }
}

pub(super) fn nilai_muat(t: &Ty, v: i64) -> bool {
    match t {
        Ty::Bil | Ty::Param(_) => true,
        Ty::Bil32 => v >= i32::MIN as i64 && v <= i32::MAX as i64,
        Ty::Bil8 => v >= i8::MIN as i64 && v <= i8::MAX as i64,
        Ty::Nat => v >= 0,
        Ty::Nat8 => v >= 0 && v <= u8::MAX as i64,
        Ty::Huruf => v >= 0 && v <= u8::MAX as i64,
        _ => false,
    }
}

/// "muatan `bil`" atau "2 muatan (`bil`, `teks`)" untuk pesan galat.
pub(super) fn sebutan_muatan(t: &[Ty]) -> String {
    let nama: Vec<String> = t.iter().map(|t| format!("`{}`", t.sebutan())).collect();
    let daftar = daftar_ringkas(nama.iter().map(String::as_str));
    match t.len() {
        1 => format!("muatan {}", daftar),
        n => format!("{} muatan ({})", n, daftar),
    }
}
