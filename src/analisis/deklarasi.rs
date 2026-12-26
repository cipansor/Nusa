//! Pendaftaran deklarasi (struk, enumerasi, fungsi) dan aturan tipe:
//! tipe mana yang sah, dapat disalin, atau memuat memori heap/pinjaman.

use super::generik::nama_param;
use super::*;

/// Ukuran terbesar satu nilai (larik/struk). Nilai hidup di tumpukan dan
/// disalin utuh, jadi data yang lebih besar harus memakai `Daftar<T>`.
const UKURAN_MAKS: u64 = 8 << 20;

impl Sema {
    /// Banyak kata 64-bit yang menampung muatan varian terbesar `nama`.
    pub fn kata_muatan(&self, nama: &str) -> u64 {
        (self.ukuran(&Ty::Nama(nama.to_string())).0 / 8).saturating_sub(1)
    }

    /// (ukuran, perataan) nilai-nilai yang disusun berurutan, sebelum
    /// dibulatkan ke perataannya.
    fn susun<'t>(&self, isi: impl Iterator<Item = &'t Ty>) -> (u64, u64) {
        isi.fold((0, 1), |(u, r), t| {
            let (mu, mr) = self.ukuran(t);
            let awal = u.div_ceil(mr).saturating_mul(mr);
            (awal.saturating_add(mu), r.max(mr))
        })
    }

    /// (ukuran, perataan) `t` dalam byte pada biner 64-bit, jenuh.
    pub fn ukuran(&self, t: &Ty) -> (u64, u64) {
        match t {
            Ty::Bil8 | Ty::Nat8 | Ty::Huruf | Ty::Log => (1, 1),
            Ty::Bil32 => (4, 4),
            Ty::Irisan(_) => (16, 8),
            Ty::Teks | Ty::Daftar(_) => (24, 8),
            Ty::Kosong | Ty::Galat => (0, 1),
            Ty::Bil | Ty::Nat | Ty::Pecah | Ty::Ref { .. } | Ty::Param(_) | Ty::Terap(..) => (8, 8),
            Ty::Array(d, n) => {
                // Elemen berukuran nol tetap memakan waktu dan, di penafsir,
                // memori.
                let (u, r) = self.ukuran(d);
                (u.max(1).saturating_mul(*n as u64), r)
            }
            Ty::Nama(n) => {
                if self.enumerasi.get(n).is_some_and(|e| !e.bermuatan) {
                    return (4, 4);
                }
                let mut memo = self.memo_ukuran.lock().unwrap_or_else(|e| e.into_inner());
                if let Some(&u) = memo.get(n) {
                    return u;
                }
                // Tipe yang memuat dirinya sendiri ditolak terpisah (E0204);
                // di sini cukup dipastikan penelusurannya berhenti.
                memo.insert(n.clone(), (0, 1));
                drop(memo);
                let hasil = if let Some(e) = self.enumerasi.get(n) {
                    // Nomor varian, lalu ruang untuk varian terbesar.
                    let muatan = e.muatan.iter().map(|m| self.susun(m.iter()).0);
                    let kata = muatan.max().unwrap_or(0).div_ceil(8);
                    (kata.saturating_add(1).saturating_mul(8), 8)
                } else {
                    let medan = self.struk.get(n).map(|s| s.medan.as_slice());
                    let isi = medan.unwrap_or_default().iter().map(|(_, t)| t);
                    let (u, r) = self.susun(isi);
                    (u.div_ceil(r).saturating_mul(r), r)
                };
                self.memo_ukuran
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .insert(n.clone(), hasil);
                hasil
            }
        }
    }

    /// Alasan penolakan bila satu nilai bertipe `t` terlalu besar.
    pub(super) fn alasan_ukuran(&self, t: &Ty) -> Option<String> {
        let (u, _) = self.ukuran(t);
        (u > UKURAN_MAKS).then(|| {
            format!(
                "ukurannya {} MiB, melebihi batas {} MiB per nilai; pakai `Daftar<T>` untuk data sebesar itu",
                u.div_ceil(1 << 20),
                UKURAN_MAKS >> 20
            )
        })
    }

    pub(super) fn galat(&mut self, berkas: &str, span: Span, pesan: String, kode: &str) {
        if self.pabrik.habis.is_some() {
            return;
        }
        // `t op= v` memeriksa `t` dua kali.
        let ulang = self.diag.last().is_some_and(|d| {
            d.span == span && d.pesan == pesan && d.kode == kode && d.berkas == berkas
        });
        let akibat = pesan.contains(SEBUTAN_GALAT);
        let galat = Diagnostik::galat(berkas, span, pesan, kode);
        if akibat {
            self.pabrik.akibat.get_or_insert(galat);
        } else if !ulang {
            self.diag.push(galat);
        }
    }

    pub(super) fn daftar_deklarasi(&mut self, prog: &Prog, berkas: &str) {
        self.enum_dikenal = prog.enumerasi.iter().map(|e| e.nama.clone()).collect();
        self.struk_dikenal = prog.struk.iter().map(|s| s.nama.clone()).collect();
        for st in &prog.struk {
            let berkas = asal(&st.berkas, berkas);
            if self.struk.contains_key(&st.nama) || self.enumerasi.contains_key(&st.nama) {
                self.galat(
                    berkas,
                    st.span,
                    format!("tipe `{}` dideklarasikan dua kali", st.nama),
                    "E0201",
                );
            }
            let mut medan = Vec::new();
            let mut indeks = HashMap::new();
            for (i, m) in st.medan.iter().enumerate() {
                if indeks.contains_key(&m.nama) {
                    self.galat(
                        berkas,
                        m.span,
                        format!("medan `{}` ganda pada struk `{}`", m.nama, st.nama),
                        "E0202",
                    );
                }
                if mengandung_pinjaman(&m.ty) {
                    self.galat(
                        berkas,
                        m.span,
                        format!(
                            "medan `{}` tidak boleh menyimpan pinjaman atau irisan pada Nusa v0.1",
                            m.nama
                        ),
                        "E0372",
                    );
                }
                indeks.insert(m.nama.clone(), i);
                medan.push((m.nama.clone(), m.ty.clone()));
            }
            let generik = nama_param(&st.generik);
            let info = StrukInfo {
                medan,
                indeks,
                generik,
            };
            self.struk.insert(st.nama.clone(), Arc::new(info));
            self.memo().clear();
            self.memo_ukuran
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .clear();
        }
        for e in &prog.enumerasi {
            let berkas = asal(&e.berkas, berkas);
            if self.enumerasi.contains_key(&e.nama) || self.struk.contains_key(&e.nama) {
                self.galat(
                    berkas,
                    e.span,
                    format!("tipe `{}` dideklarasikan dua kali", e.nama),
                    "E0201",
                );
            }
            if e.varian.is_empty() {
                self.galat(
                    berkas,
                    e.span,
                    format!("enumerasi `{}` harus punya minimal satu varian", e.nama),
                    "E0205",
                );
            }
            let mut indeks: HashMap<String, usize> = HashMap::new();
            for (i, v) in e.varian.iter().enumerate() {
                if indeks.contains_key(&v.nama) {
                    self.galat(
                        berkas,
                        v.span,
                        format!("varian `{}` ganda pada enumerasi `{}`", v.nama, e.nama),
                        "E0206",
                    );
                } else {
                    indeks.insert(v.nama.clone(), i);
                }
            }
            self.memo().clear();
            self.memo_ukuran
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .clear();
            self.enumerasi.insert(
                e.nama.clone(),
                Arc::new(EnumInfo {
                    varian: e.varian.iter().map(|v| v.nama.clone()).collect(),
                    indeks,
                    muatan: e.varian.iter().map(|v| v.muatan.clone()).collect(),
                    bermuatan: e.varian.iter().any(|v| !v.muatan.is_empty()),
                    generik: nama_param(&e.generik),
                }),
            );
        }
        let siklus = siklus_tipe(prog);
        self.pabrik.bersiklus = !siklus.is_empty();
        self.siapkan_generik(prog, berkas);
        // Semua struk dan enumerasi kini dikenal, jadi rujukan maju dan
        // kepemilikan medan dapat diperiksa dengan informasi lengkap.
        for st in &prog.struk {
            let berkas = asal(&st.berkas, berkas);
            if !st.generik.is_empty() {
                let medan = st.medan.iter();
                let medan: Vec<_> = medan.map(|m| (m.span, &m.nama, &m.ty)).collect();
                self.periksa_tipe_generik(
                    (berkas, st.span),
                    &st.nama,
                    &st.generik,
                    "medan",
                    &medan,
                );
                continue;
            }
            // Medan yang masing-masing sah dapat berjumlah terlalu besar.
            if st.medan.iter().all(|m| self.tipe_sah(&m.ty)) {
                if let Some(a) = self.alasan_ukuran(&Ty::Nama(st.nama.clone())) {
                    self.galat(
                        berkas,
                        st.span,
                        format!("struk `{}` tidak dapat dipakai: {}", st.nama, a),
                        "E0203",
                    );
                }
            }
            for m in &st.medan {
                if !self.tipe_sah(&m.ty) {
                    self.galat(
                        berkas,
                        m.span,
                        self.pesan_tipe(&format!("medan `{}`", m.nama), &m.ty),
                        "E0203",
                    );
                }
                if let Ty::Array(d, _) = &m.ty {
                    if !self.boleh_salin(d) {
                        self.galat(
                            berkas,
                            m.span,
                            format!("elemen larik `{}` harus bertipe yang dapat disalin", m.nama),
                            "E0373",
                        );
                    }
                }
            }
        }
        for e in &prog.enumerasi {
            let berkas = asal(&e.berkas, berkas);
            if e.generik.is_empty() {
                self.periksa_muatan(e, berkas);
                continue;
            }
            let varian = e.varian.iter();
            let muatan = varian.flat_map(|v| v.muatan.iter().map(move |t| (v.span, &v.nama, t)));
            let muatan: Vec<_> = muatan.collect();
            self.periksa_tipe_generik(
                (berkas, e.span),
                &e.nama,
                &e.generik,
                "muatan varian",
                &muatan,
            );
        }
        let mut dilapor: HashSet<&str> = HashSet::new();
        for t in siklus {
            if !dilapor.insert(t.nama) {
                continue;
            }
            self.galat(
                asal(t.berkas, berkas),
                t.span,
                format!(
                    "{} `{}` ikut dalam siklus tipe (rekursi tak berujung)",
                    t.jenis, t.nama
                ),
                "E0204",
            );
        }
        for f in &prog.fungsi {
            let berkas = asal(&f.berkas, berkas);
            if KATA_KUNCI.iter().any(|(k, _)| k == &f.nama) {
                self.galat(
                    berkas,
                    f.span,
                    format!(
                        "`{}` adalah kata kunci, tidak boleh menjadi nama fungsi",
                        f.nama
                    ),
                    "E0207",
                );
            }
            if self.sig.contains_key(&f.nama) {
                self.galat(
                    berkas,
                    f.span,
                    format!("fungsi `{}` dideklarasikan dua kali", f.nama),
                    "E0208",
                );
            }
            let nama = nama_akhir(&f.nama);
            if nama_bawaan(nama) {
                self.galat(
                    berkas,
                    f.span,
                    format!("`{nama}` adalah fungsi bawaan; pilih nama lain"),
                    "E0209",
                );
            }
            let (tipe_param, hasil) = self.tanda_tangan(f, berkas);
            for (i, p) in f.params.iter().enumerate() {
                let ty = &tipe_param[i];
                if !self.tipe_sah(ty) {
                    self.galat(
                        berkas,
                        p.span,
                        self.pesan_tipe(&format!("parameter `{}`", p.nama), ty),
                        "E0203",
                    );
                }
                if f.params[..i].iter().any(|q| q.nama == p.nama) {
                    self.galat(
                        berkas,
                        p.span,
                        format!("parameter `{}` ganda", p.nama),
                        "E0210",
                    );
                }
            }
            // Irisan boleh dikembalikan hanya bila fungsi menerima irisan
            // bertipe sama: yang dikembalikan harus parameter itu sendiri
            // (diperiksa di `kembali`), jadi menunjuk ke memori pemanggil.
            let irisan_param = matches!(hasil, Ty::Irisan(_)) && tipe_param.contains(&hasil);
            if mengandung_pinjaman(&hasil) && !irisan_param {
                self.galat(berkas, f.span, format!("fungsi `{}` tidak boleh mengembalikan pinjaman atau irisan pada Nusa v0.1 (hindari referensi menggantung); kembalikan larik, `Daftar<T>`, atau nilai salinan", f.nama), "E0371");
            }
            if !self.tipe_sah(&hasil) {
                self.galat(
                    berkas,
                    f.span,
                    self.pesan_tipe("hasil fungsi", &hasil),
                    "E0203",
                );
            }
            if hasil != Ty::Kosong && !f.luar && !selalu_kembali(&f.badan) {
                self.galat(berkas, f.span, format!("fungsi `{}` bertipe hasil `{}` tetapi tidak semua jalur berakhir dengan `kembali`", f.nama, hasil.sebutan()), "E0211");
            }
            self.sig.insert(
                f.nama.clone(),
                Sig {
                    params: f.params.iter().map(|p| p.ty.clone()).collect(),
                    hasil: f.hasil.clone(),
                    luar: f.luar,
                    generik: nama_param(&f.generik),
                },
            );
        }
        if !self.sig.contains_key("utama") {
            let pesan = "program tidak memiliki `fungsi utama()` sebagai titik masuk".into();
            let galat = Diagnostik::galat(berkas, Span::baru(1, 1, 1), pesan, "E0212");
            let saran = "bila ini modul, jalankan berkas yang mengimpornya; `nusa periksa` dapat memeriksanya sendirian";
            self.diag.push(galat.saran(saran));
        } else if let Some(s) = self.sig.get("utama") {
            let utama = prog.fungsi.iter().find(|f| f.nama == "utama");
            let span = utama.map_or(Span::baru(1, 1, 1), |f| f.span);
            if !s.params.is_empty() || !s.generik.is_empty() {
                self.diag.push(Diagnostik::galat(
                    berkas,
                    span,
                    "`utama` tidak boleh punya parameter".into(),
                    "E0213",
                ));
            }
            if !matches!(s.hasil, Ty::Kosong | Ty::Bil) {
                self.diag.push(Diagnostik::galat(
                    berkas,
                    span,
                    "`utama` harus mengembalikan `bil` (kode keluar) atau `kosong`".into(),
                    "E0214",
                ));
            }
        }
    }

    /// Tipe parameter dan hasil `f`, dengan parameter tipenya sendiri bila
    /// generik.
    fn tanda_tangan(&mut self, f: &Fungsi, berkas: &str) -> (Vec<Ty>, Ty) {
        let tipe = f.params.iter().map(|p| &p.ty);
        if f.generik.is_empty() {
            return (tipe.cloned().collect(), f.hasil.clone());
        }
        let semua: Vec<&Ty> = tipe.chain([&f.hasil]).collect();
        let di = format!("parameter maupun hasil `{}`", f.nama);
        if f.nama != "utama" {
            self.periksa_param_tipe(berkas, &f.nama, &f.generik, &semua, &di);
        }
        let span = f.params.iter().map(|p| p.span).chain([f.span]);
        let isi: Vec<_> = span.zip(semua).collect();
        let mut tipe = self.tipe_definisi(berkas, &f.nama, &f.generik, &isi);
        let hasil = tipe.pop().unwrap_or(Ty::Galat);
        (tipe, hasil)
    }

    /// Medan struk generik atau muatan enumerasi generik `nama`.
    fn periksa_tipe_generik(
        &mut self,
        (berkas, span): (&str, Span),
        nama: &str,
        param: &[ParamTipe],
        apa: &str,
        isi: &[(Span, &String, &Ty)],
    ) {
        let semua: Vec<&Ty> = isi.iter().map(|(_, _, t)| *t).collect();
        self.periksa_param_tipe(berkas, nama, param, &semua, &format!("`{nama}`"));
        let letak: Vec<_> = isi.iter().map(|(s, _, t)| (*s, *t)).collect();
        let tipe = self.tipe_definisi(berkas, nama, param, &letak);
        if self.pabrik.bersiklus {
            return;
        }
        let ukuran = tipe.iter().all(|t| self.tipe_sah(t));
        let sendiri = self.nama_sendiri(nama).filter(|_| ukuran);
        if let Some(a) = sendiri.and_then(|n| self.alasan_ukuran(&Ty::Nama(n))) {
            let pesan = format!("`{nama}` tidak dapat dipakai: {a}");
            self.galat(berkas, span, pesan, "E0203");
        }
        for ((span, n, _), t) in isi.iter().zip(&tipe) {
            let untuk = format!("{apa} `{n}`");
            if !self.tipe_sah(t) {
                self.galat(berkas, *span, self.pesan_tipe(&untuk, t), "E0203");
            } else if apa != "medan" && (mengandung_pinjaman(t) || *t == Ty::Kosong) {
                let pesan = format!(
                    "{untuk} tidak boleh bertipe `{}`: simpan nilainya sendiri",
                    t.sebutan()
                );
                self.galat(berkas, *span, pesan, "E0386");
            }
        }
    }

    /// Muatan boleh bertipe apa saja yang memiliki isinya sendiri.
    fn periksa_muatan(&mut self, e: &Enumerasi, berkas: &str) {
        let mut sah = true;
        for (v, t) in e
            .varian
            .iter()
            .flat_map(|v| v.muatan.iter().map(move |t| (v, t)))
        {
            if !self.tipe_sah(t) {
                let untuk = format!("muatan varian `{}`", v.nama);
                self.galat(berkas, v.span, self.pesan_tipe(&untuk, t), "E0203");
            } else if mengandung_pinjaman(t) || *t == Ty::Kosong {
                let alasan = if *t == Ty::Kosong {
                    "tidak punya nilai"
                } else {
                    "hanya meminjam; simpan nilainya sendiri, mis. `Daftar<T>`"
                };
                self.galat(
                    berkas,
                    v.span,
                    format!(
                        "muatan varian `{}` tidak boleh bertipe `{}`: tipe itu {}",
                        v.nama,
                        t.sebutan(),
                        alasan
                    ),
                    "E0386",
                );
            } else {
                continue;
            }
            sah = false;
        }
        if !sah {
            return;
        }
        if let Some(a) = self.alasan_ukuran(&Ty::Nama(e.nama.clone())) {
            self.galat(
                berkas,
                e.span,
                format!("enumerasi `{}` tidak dapat dipakai: {}", e.nama, a),
                "E0203",
            );
        }
    }

    /// Ada struk atau enumerasi bernama `n`.
    pub(super) fn dikenal(&self, n: &str) -> bool {
        self.struk.contains_key(n)
            || self.enumerasi.contains_key(n)
            || self.enum_dikenal.contains(n)
            || self.struk_dikenal.contains(n)
    }

    pub(super) fn tipe_sah(&self, t: &Ty) -> bool {
        self.alasan_tipe(t).is_none()
    }

    /// Mengapa sebuah tipe tidak dapat dipakai (`None` = sah). Satu sumber
    /// kebenaran untuk `tipe_sah` dan pesan galat E0203.
    pub(super) fn alasan_tipe(&self, t: &Ty) -> Option<String> {
        match t {
            Ty::Array(d, _) => self.alasan_tipe(d).or_else(|| {
                (!self.boleh_salin(d) || self.memuat_heap(d)).then(|| {
                    format!(
                        "larik tidak boleh berisi `{}` yang memiliki memori heap atau tidak dapat disalin",
                        d.sebutan()
                    )
                })
            }).or_else(|| self.alasan_ukuran(t)),
            Ty::Irisan(d) => self.alasan_tipe(d).or_else(|| {
                self.memuat_heap(d).then(|| {
                    format!(
                        "irisan tidak boleh berisi `{}` yang memiliki memori heap",
                        d.sebutan()
                    )
                })
            }),
            Ty::Ref { dalam, .. } if matches!(**dalam, Ty::Ref { .. }) => Some(
                "pinjaman atas pinjaman tidak diperlukan: `&` pada sebuah pinjaman meminjam isinya"
                    .into(),
            ),
            Ty::Ref { dalam, .. } => self.alasan_tipe(dalam),
            Ty::Daftar(d) => self.alasan_tipe(d).or_else(|| {
                if self.memuat_heap(d) {
                    Some(format!(
                        "`Daftar<T>` tidak boleh berisi `{}` yang memiliki memori heap (daftar bersarang belum didukung)",
                        d.sebutan()
                    ))
                } else if mengandung_irisan(d) {
                    Some("`Daftar<T>` tidak boleh berisi irisan: irisan tidak boleh hidup lebih lama dari pemiliknya".into())
                } else if mengandung_ref_ubah(d) {
                    // Isi daftar tidak punya nama tempat, jadi pinjaman
                    // `&ubah` di dalamnya tidak dapat dilacak keeksklusifannya.
                    Some("`Daftar<T>` tidak boleh berisi pinjaman `&ubah`: keeksklusifannya tidak dapat dilacak".into())
                } else {
                    None
                }
            }),
            Ty::Nama(n) => {
                let asing = || format!("tipe `{}` belum dideklarasikan", n);
                let asing = (!self.dikenal(n)).then(asing);
                asing.or_else(|| self.alasan_terapan(n))
            }
            _ => None,
        }
    }

    /// Pesan E0203 untuk tipe yang tidak sah; `untuk` menyebut letaknya,
    /// mis. "parameter `x`" (kosong bila jelas dari posisi galat).
    pub(super) fn pesan_tipe(&self, untuk: &str, t: &Ty) -> String {
        let alasan = self
            .alasan_tipe(t)
            .unwrap_or_else(|| "tipe belum dikenal".into());
        if untuk.is_empty() {
            format!("tipe `{}` tidak dapat dipakai: {}", t.sebutan(), alasan)
        } else {
            format!(
                "tipe `{}` untuk {} tidak dapat dipakai: {}",
                t.sebutan(),
                untuk,
                alasan
            )
        }
    }

    /// Tipe yang memiliki memori heap di dalamnya (butuh pembebasan).
    pub(super) fn memuat_heap(&self, t: &Ty) -> bool {
        self.memuat_heap_dalam(t, &mut HashSet::new())
    }

    pub(super) fn memuat_heap_dalam(&self, t: &Ty, dilihat: &mut HashSet<String>) -> bool {
        match t {
            Ty::Daftar(_) => true,
            Ty::Nama(n) => {
                if let Some(h) = self.sifat_tercatat(Sifat::Heap, n) {
                    return h;
                }
                if !dilihat.insert(n.clone()) {
                    return false;
                }
                let isi = self.isi_tipe(n);
                let hasil = isi.iter().any(|t| self.memuat_heap_dalam(t, dilihat));
                dilihat.remove(n);
                self.catat_sifat(Sifat::Heap, n, hasil);
                hasil
            }
            _ => false,
        }
    }

    pub(super) fn boleh_salin(&self, t: &Ty) -> bool {
        self.boleh_salin_dalam(t, &mut HashSet::new())
    }

    pub(super) fn boleh_salin_dalam(&self, t: &Ty, dilihat: &mut HashSet<String>) -> bool {
        match t {
            Ty::Nama(n) => {
                if let Some(h) = self.sifat_tercatat(Sifat::Salin, n) {
                    return h;
                }
                if !dilihat.insert(n.clone()) {
                    return true;
                }
                let isi = self.isi_tipe(n);
                let hasil = isi.iter().all(|t| self.boleh_salin_dalam(t, dilihat));
                dilihat.remove(n);
                self.catat_sifat(Sifat::Salin, n, hasil);
                hasil
            }
            Ty::Array(d, _) => self.boleh_salin_dalam(d, dilihat),
            _ => t.boleh_salin(),
        }
    }

    pub(super) fn periksa_fungsi(
        &mut self,
        f: &Fungsi,
        berkas: &str,
        boleh_takaman: bool,
        izinkan_ekspresi: bool,
    ) {
        let mut ctx = FungsiCtx {
            hasil: f.hasil.clone(),
            kd: Keadaan::baru(),
            id_berikut: 0,
            jangan_pindah: 0,
            sebagai_dasar: 0,
            dalam_selama: 0,
            dalam_jamin: false,
            dalam_kontrak: false,
            keluar_loop: Vec::new(),
            disimpan: None,
            kosong: Vec::new(),
            ada_terpindah: false,
            ikatan_kasus: HashMap::new(),
            dua_fase: Vec::new(),
            jumlah_param: f.params.len() as u64,
        };
        for p in &f.params {
            ctx.id_berikut += 1;
            ctx.kd.deklarasi(
                p.nama.clone(),
                Var {
                    id: ctx.id_berikut,
                    ty: p.ty.clone(),
                    ubah: p.ty.is_ubah_param(),
                    dipindah: false,
                    dipindah_medan: Vec::new(),
                    kedalaman: 0,
                },
            );
        }
        let mut cek = Pemeriksa {
            s: self,
            ctx: &mut ctx,
            berkas,
            fungsi: &f.nama,
            boleh_takaman,
            takaman: 0,
            izinkan_ekspresi,
            probe_pindah: false,
            probe_pesan: None,
            terjangkau: true,
        };
        cek.ctx.dalam_kontrak = true;
        for e in f.perlu.iter() {
            let t = cek.eks(e, Some(&Ty::Log));
            if t != Ty::Log {
                cek.s.galat(
                    berkas,
                    e.span,
                    format!("`perlu` harus bertipe `log`, bukan `{}`", t.sebutan()),
                    "E0300",
                );
            }
        }
        cek.ctx.dalam_jamin = true;
        for e in f.jamin.iter() {
            let t = cek.eks(e, Some(&f.hasil));
            if t != Ty::Log {
                cek.s.galat(
                    berkas,
                    e.span,
                    format!("`jamin` harus bertipe `log`, bukan `{}`", t.sebutan()),
                    "E0300",
                );
            }
        }
        cek.ctx.dalam_jamin = false;
        cek.ctx.dalam_kontrak = false;
        cek.blok(&f.badan);
        cek.akhir_pernyataan();
        cek.periksa_terisi(0, &f.badan);
    }
}

trait UbahParam {
    fn is_ubah_param(&self) -> bool;
}

impl UbahParam for Ty {
    fn is_ubah_param(&self) -> bool {
        matches!(self, Ty::Ref { ubah: true, .. })
    }
}

pub(super) fn nama_tipe(t: &Ty) -> Option<&str> {
    match t {
        Ty::Nama(n) => Some(n),
        _ => None,
    }
}

/// Nama tipe yang tersusun langsung (bukan lewat `Daftar`, `Irisan`, atau
/// referensi) di dalam sebuah tipe. Hanya tipe langsung yang membuat siklus
/// tata letak tak berujung.
///
/// Isi tipe generik dianggap langsung: `Kotak<A>` di dalam `A` hanya aman bila
/// `Kotak` menyimpannya di `Daftar`, dan itu pun ditolak karena `A` lalu
/// memiliki memori heap.
pub(super) fn kumpul_nama_langsung<'a>(
    t: &'a Ty,
    terapan: &HashMap<&str, &'a Terapan>,
    keluar: &mut Vec<&'a str>,
) {
    match t {
        Ty::Nama(n) => match terapan.get(n.as_str()) {
            Some(t) => {
                keluar.push(&t.dasar);
                for t in &t.isi {
                    kumpul_nama_langsung(t, terapan, keluar);
                }
            }
            None => keluar.push(n),
        },
        Ty::Terap(n, isi) => {
            keluar.push(n);
            for t in isi {
                kumpul_nama_langsung(t, terapan, keluar);
            }
        }
        Ty::Array(d, _) => kumpul_nama_langsung(d, terapan, keluar),
        _ => {}
    }
}

/// Struk atau enumerasi, untuk mencari siklus tipe.
#[derive(Clone, Copy)]
pub(super) struct TipeBernama<'a> {
    jenis: &'static str,
    nama: &'a str,
    berkas: &'a str,
    span: Span,
}

/// Struk dan enumerasi yang ikut dalam siklus tipe, sesuai urutan deklarasi.
pub(super) fn siklus_tipe(prog: &Prog) -> Vec<TipeBernama<'_>> {
    let mut tipe: Vec<TipeBernama> = Vec::with_capacity(prog.struk.len() + prog.enumerasi.len());
    let mut isi: Vec<Vec<&str>> = Vec::with_capacity(tipe.capacity());
    let terapan = prog.terapan.iter().map(|t| (t.nama.as_str(), t)).collect();
    for s in &prog.struk {
        tipe.push(TipeBernama {
            jenis: "struk",
            nama: &s.nama,
            berkas: &s.berkas,
            span: s.span,
        });
        let mut keluar = Vec::new();
        for m in &s.medan {
            kumpul_nama_langsung(&m.ty, &terapan, &mut keluar);
        }
        isi.push(keluar);
    }
    for e in &prog.enumerasi {
        tipe.push(TipeBernama {
            jenis: "enumerasi",
            nama: &e.nama,
            berkas: &e.berkas,
            span: e.span,
        });
        let mut keluar = Vec::new();
        for t in e.varian.iter().flat_map(|v| &v.muatan) {
            kumpul_nama_langsung(t, &terapan, &mut keluar);
        }
        isi.push(keluar);
    }
    let mut idx: HashMap<&str, usize> = HashMap::new();
    for (i, t) in tipe.iter().enumerate() {
        idx.insert(t.nama, i);
    }
    let graf: Vec<Vec<usize>> = isi
        .iter()
        .map(|k| k.iter().filter_map(|n| idx.get(n).copied()).collect())
        .collect();
    let dalam_siklus = crate::graf::dalam_siklus(&graf);
    let mut ikut = dalam_siklus.into_iter();
    tipe.retain(|_| ikut.next().unwrap_or(false));
    tipe
}

pub(super) fn mengandung_ref_ubah(t: &Ty) -> bool {
    match t {
        Ty::Ref { ubah: true, .. } => true,
        Ty::Array(d, _) => mengandung_ref_ubah(d),
        Ty::Terap(_, isi) => isi.iter().any(mengandung_ref_ubah),
        _ => false,
    }
}

pub(super) fn mengandung_irisan(t: &Ty) -> bool {
    match t {
        Ty::Irisan(_) => true,
        Ty::Array(d, _) | Ty::Daftar(d) | Ty::Ref { dalam: d, .. } => mengandung_irisan(d),
        Ty::Terap(_, isi) => isi.iter().any(mengandung_irisan),
        _ => false,
    }
}

/// Nilai yang menunjuk ke memori milik pihak lain: pinjaman `&`/`&ubah`
/// dan irisan `[T]`. Nilai seperti ini tidak boleh hidup lebih lama dari
/// pemiliknya, jadi tidak boleh disimpan di medan struk atau dikembalikan
/// (kecuali parameter irisan yang diteruskan kembali).
pub(super) fn mengandung_pinjaman(t: &Ty) -> bool {
    match t {
        Ty::Ref { .. } | Ty::Irisan(_) => true,
        Ty::Array(d, _) | Ty::Daftar(d) => mengandung_pinjaman(d),
        Ty::Terap(_, isi) => isi.iter().any(mengandung_pinjaman),
        _ => false,
    }
}
