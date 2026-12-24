//! Pendaftaran deklarasi (struk, enumerasi, fungsi) dan aturan tipe:
//! tipe mana yang sah, dapat disalin, atau memuat memori heap/pinjaman.

use super::*;

/// Ukuran terbesar satu nilai (larik/struk). Nilai hidup di tumpukan dan
/// disalin utuh, jadi data yang lebih besar harus memakai `Daftar<T>`.
const UKURAN_MAKS: u64 = 8 << 20;

impl Sema {
    /// (ukuran, perataan) `t` dalam byte pada biner 64-bit, jenuh.
    fn ukuran(&self, t: &Ty) -> (u64, u64) {
        match t {
            Ty::Bil8 | Ty::Nat8 | Ty::Huruf | Ty::Log => (1, 1),
            Ty::Bil32 => (4, 4),
            Ty::Irisan(_) => (16, 8),
            Ty::Teks | Ty::Daftar(_) => (24, 8),
            Ty::Kosong => (0, 1),
            Ty::Bil | Ty::Nat | Ty::Pecah | Ty::Ref { .. } => (8, 8),
            Ty::Array(d, n) => {
                // Elemen berukuran nol tetap memakan waktu dan, di penafsir,
                // memori.
                let (u, r) = self.ukuran(d);
                (u.max(1).saturating_mul(*n as u64), r)
            }
            Ty::Nama(n) => {
                if let Some(e) = self.enumerasi.get(n) {
                    return if e.muatan.is_empty() {
                        (4, 4)
                    } else if e.muatan.values().any(|t| *t == Ty::Teks) {
                        (32, 8)
                    } else {
                        (24, 8)
                    };
                }
                let mut memo = self.memo_ukuran.lock().unwrap_or_else(|e| e.into_inner());
                if let Some(&u) = memo.get(n) {
                    return u;
                }
                // Struk yang memuat dirinya sendiri ditolak terpisah (E0204);
                // di sini cukup dipastikan penelusurannya berhenti.
                memo.insert(n.clone(), (0, 1));
                drop(memo);
                let (mut u, mut r) = (0u64, 1u64);
                if let Some(st) = self.struk.get(n) {
                    for (_, m) in &st.medan {
                        let (mu, mr) = self.ukuran(m);
                        u = u.div_ceil(mr).saturating_mul(mr).saturating_add(mu);
                        r = r.max(mr);
                    }
                }
                let hasil = (u.div_ceil(r).saturating_mul(r), r);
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
        self.diag.push(Diagnostik::galat(berkas, span, pesan, kode));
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
            self.struk
                .insert(st.nama.clone(), Arc::new(StrukInfo { medan, indeks }));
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
                if indeks.contains_key(v) {
                    self.galat(
                        berkas,
                        e.span,
                        format!("varian `{}` ganda pada enumerasi `{}`", v, e.nama),
                        "E0206",
                    );
                } else {
                    indeks.insert(v.clone(), i);
                }
            }
            // Menurut urutan varian, supaya urutan galatnya tetap.
            for (i, v) in e.varian.iter().enumerate() {
                let Some(t) = e.muatan.get(v).filter(|_| indeks.get(v) == Some(&i)) else {
                    continue;
                };
                if !self.tipe_sah(t) {
                    self.galat(berkas, e.span, self.pesan_tipe("muatan varian", t), "E0203");
                } else if !Self::muatan_sah(t) {
                    self.galat(
                        berkas,
                        e.span,
                        format!(
                            "muatan varian `{}` bertipe `{}` belum didukung; gunakan bilangan, `pecah`, `log`, `huruf`, atau `teks`",
                            v,
                            t.sebutan()
                        ),
                        "E0386",
                    );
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
                    varian: e.varian.clone(),
                    indeks,
                    muatan: e.muatan.clone(),
                }),
            );
        }
        // Semua struk dan enumerasi kini dikenal, jadi rujukan maju dan
        // kepemilikan medan dapat diperiksa dengan informasi lengkap.
        for st in &prog.struk {
            let berkas = asal(&st.berkas, berkas);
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
        let mut dilapor: HashSet<String> = HashSet::new();
        let mut pertama: HashMap<&str, &Struk> = HashMap::new();
        for st in &prog.struk {
            pertama.entry(st.nama.as_str()).or_insert(st);
        }
        for nama in siklus_struk(prog) {
            if !dilapor.insert(nama.clone()) {
                continue;
            }
            let (span, berkas) = pertama
                .get(nama.as_str())
                .map(|s| (s.span, asal(&s.berkas, berkas)))
                .unwrap_or((Span::default(), berkas));
            self.galat(
                berkas,
                span,
                format!(
                    "struk `{}` ikut dalam siklus tipe (rekursi tak berujung)",
                    nama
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
            if self.baatan.iter().any(|b| b == &f.nama) {
                self.galat(
                    berkas,
                    f.span,
                    format!("`{}` adalah fungsi bawaan; pilih nama lain", f.nama),
                    "E0209",
                );
            }
            for (i, p) in f.params.iter().enumerate() {
                if !self.tipe_sah(&p.ty) {
                    self.galat(
                        berkas,
                        p.span,
                        self.pesan_tipe(&format!("parameter `{}`", p.nama), &p.ty),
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
            let irisan_param =
                matches!(f.hasil, Ty::Irisan(_)) && f.params.iter().any(|p| p.ty == f.hasil);
            if mengandung_pinjaman(&f.hasil) && !irisan_param {
                self.galat(berkas, f.span, format!("fungsi `{}` tidak boleh mengembalikan pinjaman atau irisan pada Nusa v0.1 (hindari referensi menggantung); kembalikan larik, `Daftar<T>`, atau nilai salinan", f.nama), "E0371");
            }
            if !self.tipe_sah(&f.hasil) {
                self.galat(
                    berkas,
                    f.span,
                    self.pesan_tipe("hasil fungsi", &f.hasil),
                    "E0203",
                );
            }
            if f.hasil != Ty::Kosong && !f.luar && !selalu_kembali(&f.badan) {
                self.galat(berkas, f.span, format!("fungsi `{}` bertipe hasil `{}` tetapi tidak semua jalur berakhir dengan `kembali`", f.nama, f.hasil.sebutan()), "E0211");
            }
            self.sig.insert(
                f.nama.clone(),
                Sig {
                    params: f.params.iter().map(|p| p.ty.clone()).collect(),
                    hasil: f.hasil.clone(),
                },
            );
        }
        if !self.sig.contains_key("utama") {
            self.diag.push(Diagnostik::galat(
                berkas,
                Span::baru(1, 1, 1),
                "program tidak memiliki `fungsi utama()` sebagai titik masuk".into(),
                "E0212",
            ));
        } else if let Some(s) = self.sig.get("utama") {
            if !s.params.is_empty() {
                self.diag.push(Diagnostik::galat(
                    berkas,
                    Span::baru(1, 1, 1),
                    "`utama` tidak boleh punya parameter".into(),
                    "E0213",
                ));
            }
            if !matches!(s.hasil, Ty::Kosong | Ty::Bil) {
                self.diag.push(Diagnostik::galat(
                    berkas,
                    Span::baru(1, 1, 1),
                    "`utama` harus mengembalikan `bil` (kode keluar) atau `kosong`".into(),
                    "E0214",
                ));
            }
        }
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
                let dikenal = self.struk.contains_key(n)
                    || self.enumerasi.contains_key(n)
                    || self.enum_dikenal.contains(n)
                    || self.struk_dikenal.contains(n);
                (!dikenal).then(|| format!("tipe `{}` belum dideklarasikan", n))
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

    /// Muatan enumerasi disimpan di dalam nilai enumerasi; hanya tipe salin
    /// berukuran tetap yang aman tanpa manajemen kepemilikan tambahan.
    pub(super) fn muatan_sah(t: &Ty) -> bool {
        matches!(
            t,
            Ty::Bil
                | Ty::Bil32
                | Ty::Bil8
                | Ty::Nat
                | Ty::Nat8
                | Ty::Pecah
                | Ty::Log
                | Ty::Huruf
                | Ty::Teks
        )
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
                let hasil = self
                    .struk
                    .get(n)
                    .map(|s| {
                        s.medan
                            .iter()
                            .any(|(_, m)| self.memuat_heap_dalam(m, dilihat))
                    })
                    .unwrap_or(false);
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
                if let Some(e) = self.enumerasi.get(n) {
                    return e.muatan.is_empty();
                }
                if let Some(h) = self.sifat_tercatat(Sifat::Salin, n) {
                    return h;
                }
                if !dilihat.insert(n.clone()) {
                    return true;
                }
                let hasil = match self.struk.get(n) {
                    Some(st) => st
                        .medan
                        .iter()
                        .all(|(_, m)| self.boleh_salin_dalam(m, dilihat)),
                    None => true,
                };
                dilihat.remove(n);
                self.catat_sifat(Sifat::Salin, n, hasil);
                hasil
            }
            Ty::Array(d, _) => self.boleh_salin_dalam(d, dilihat),
            _ => t.boleh_salin(),
        }
    }

    pub(super) fn mengandung_enum_bermuatan(&self, t: &Ty) -> bool {
        self.mengandung_enum_bermuatan_dalam(t, &mut HashSet::new())
    }

    pub(super) fn mengandung_enum_bermuatan_dalam(
        &self,
        t: &Ty,
        dilihat: &mut HashSet<String>,
    ) -> bool {
        match t {
            Ty::Nama(n) => {
                if let Some(h) = self.sifat_tercatat(Sifat::EnumBermuatan, n) {
                    return h;
                }
                if !dilihat.insert(n.clone()) {
                    return false;
                }
                let hasil = if let Some(e) = self.enumerasi.get(n) {
                    !e.muatan.is_empty()
                } else {
                    match self.struk.get(n) {
                        Some(st) => st
                            .medan
                            .iter()
                            .any(|(_, m)| self.mengandung_enum_bermuatan_dalam(m, dilihat)),
                        None => false,
                    }
                };
                dilihat.remove(n);
                self.catat_sifat(Sifat::EnumBermuatan, n, hasil);
                hasil
            }
            Ty::Array(d, _) | Ty::Irisan(d) | Ty::Daftar(d) => {
                self.mengandung_enum_bermuatan_dalam(d, dilihat)
            }
            Ty::Ref { dalam, .. } => self.mengandung_enum_bermuatan_dalam(dalam, dilihat),
            _ => false,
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
            let t = cek.eks(e, None);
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

/// Nama struk yang tersusun langsung (bukan lewat `Daftar`, `Irisan`, atau
/// referensi) di dalam sebuah tipe. Hanya tipe langsung yang membuat siklus
/// tata letak tak berujung.
pub(super) fn kumpul_nama_langsung<'a>(t: &'a Ty, keluar: &mut Vec<&'a str>) {
    match t {
        Ty::Nama(n) => keluar.push(n),
        Ty::Array(d, _) => kumpul_nama_langsung(d, keluar),
        _ => {}
    }
}

/// Nama struk yang ikut dalam siklus tipe (berurutan sesuai deklarasi).
pub(super) fn siklus_struk(prog: &Prog) -> Vec<String> {
    let n = prog.struk.len();
    let idx: HashMap<&str, usize> = prog
        .struk
        .iter()
        .enumerate()
        .map(|(i, s)| (s.nama.as_str(), i))
        .collect();
    let mut graf: Vec<Vec<usize>> = Vec::with_capacity(n);
    for st in &prog.struk {
        let mut keluar = Vec::new();
        for m in &st.medan {
            kumpul_nama_langsung(&m.ty, &mut keluar);
        }
        graf.push(
            keluar
                .into_iter()
                .filter_map(|k| idx.get(k).copied())
                .collect(),
        );
    }
    let dalam_siklus = crate::graf::dalam_siklus(&graf);
    prog.struk
        .iter()
        .enumerate()
        .filter(|(i, _)| dalam_siklus[*i])
        .map(|(_, s)| s.nama.clone())
        .collect()
}

pub(super) fn mengandung_ref_ubah(t: &Ty) -> bool {
    match t {
        Ty::Ref { ubah: true, .. } => true,
        Ty::Array(d, _) => mengandung_ref_ubah(d),
        _ => false,
    }
}

pub(super) fn mengandung_irisan(t: &Ty) -> bool {
    match t {
        Ty::Irisan(_) => true,
        Ty::Array(d, _) | Ty::Daftar(d) | Ty::Ref { dalam: d, .. } => mengandung_irisan(d),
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
        _ => false,
    }
}
