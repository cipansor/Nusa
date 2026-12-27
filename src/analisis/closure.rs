//! Nilai fungsi: closure, nama fungsi sebagai nilai, dan pemanggilannya.
//!
//! Badan closure diperiksa sebagai fungsi tersendiri, dengan keadaan
//! kepemilikan yang baru. Variabel di luarnya ditangkap saat pertama kali
//! disebut ([`Pemeriksa::kenali`]), dan caranya ditentukan tipe tujuannya:
//!
//! * `fungsi(…)` memiliki tangkapannya: yang dapat disalin disalin, yang tidak
//!   berpindah ke dalam closure. Isinya tidak pernah berubah, jadi nilainya
//!   boleh disalin, disimpan, dan dikembalikan.
//! * `&fungsi(…)` dan `&ubah fungsi(…)` meminjam tangkapannya selama satu
//!   panggilan: `saring(&d, |x| x > batas)`. Hanya closure yang ditulis
//!   langsung sebagai argumen yang seperti ini, jadi pinjamannya selalu
//!   berakhir bersama panggilannya.
//!
//! Badannya diperiksa tepat sekali, juga di dalam loop yang ditelusuri dua
//! kali: sesudah itu cukup tangkapannya yang diulang. Tanpa itu closure
//! bersarang diperiksa berlipat ganda di setiap tingkat.
//!
//! Closure yang menjadi argumen dibuat setelah argumen lainnya dievaluasi,
//! di sini dan saat program berjalan. Tipe parameternya lalu dapat mengikuti
//! argumen lain, dan `f(|| x += 1, x)` tidak bertabrakan.

use super::*;

/// Cara sebuah variabel masuk ke closure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cara {
    /// Nilainya disalin atau berpindah ke dalam closure, yang memilikinya.
    Milik,
    /// Closure menunjuk ke variabelnya.
    Pinjam,
    /// Nilainya disalin tanpa dimiliki: variabelnya terpinjam selama closure
    /// itu hidup, jadi nilainya tidak berubah.
    Lihat,
}

/// Satu variabel yang ditangkap closure.
#[derive(Debug)]
pub struct Tangkapan {
    pub nama: String,
    /// Tipe variabel itu di dalam closure.
    pub ty: Ty,
    pub cara: Cara,
    /// Yang dievaluasi saat closure dibuat: `x`, atau `&x` untuk
    /// [`Cara::Pinjam`].
    pub sumber: Expr,
}

/// Hasil pemeriksaan satu closure.
#[derive(Debug)]
pub struct InfoClosure {
    pub tipe: TipeFungsi,
    pub tangkapan: Vec<Tangkapan>,
    /// Bentuknya sesuai dengan tempat ia dipakai; bila tidak, sudah dilaporkan.
    sah: bool,
}

/// Panggilan lewat nilai fungsi.
#[derive(Debug)]
pub struct Dipanggil {
    /// Yang dipanggil di `f(x)` dan `s.f(x)`. `None` untuk
    /// [`ExprKind::PanggilNilai`], yang menyebutnya sendiri.
    pub fungsi: Option<Expr>,
    /// Banyaknya argumen di depan yang bukan argumen fungsinya: `s` pada
    /// `s.f(x)`.
    pub lewati: usize,
    pub tipe: TipeFungsi,
}

/// Bentuk closure sejauh diketahui dari tempat ia dipakai.
#[derive(Clone)]
pub(super) struct HarapFungsi {
    pub(super) pegang: Pegang,
    pub(super) params: Vec<Option<Ty>>,
    pub(super) hasil: Option<Ty>,
}

impl HarapFungsi {
    pub(super) fn dari(t: &TipeFungsi) -> HarapFungsi {
        HarapFungsi {
            pegang: t.pegang,
            params: t.params.iter().cloned().map(Some).collect(),
            hasil: Some(t.hasil.clone()),
        }
    }
}

/// Variabel yang ditangkap selama badan closure diperiksa.
struct Ditangkap {
    nama: String,
    luar: Ty,
    dalam: Ty,
    span: Span,
    /// Badannya mengubah variabel ini.
    diubah: bool,
}

/// Closure yang badannya sedang diperiksa.
pub(super) struct DiClosure {
    /// Keadaan fungsi atau closure yang memuatnya.
    luar: Box<FungsiCtx>,
    pegang: Pegang,
    urut: Vec<Ditangkap>,
    indeks: HashMap<String, usize>,
    /// Tipe hasilnya mengikuti `kembali` atau nilai pertama yang ditemui.
    hasil_bebas: bool,
}

/// Nilai kecil yang di dalam closure cukup disalin, walau hanya dipinjam.
fn cukup_disalin(t: &Ty) -> bool {
    match t {
        Ty::Fungsi(t) => t.pegang == Pegang::Milik,
        Ty::Array(..)
        | Ty::Daftar(_)
        | Ty::Peta(..)
        | Ty::Himpunan(_)
        | Ty::Nama(_)
        | Ty::Terap(..)
        | Ty::Ref { .. } => false,
        _ => true,
    }
}

/// Urutan mengevaluasi argumen, medan literal struk, atau muatan varian:
/// menurut urutan ditulis, dengan closure dibuat paling akhir.
pub fn urutan_nilai<'a>(nilai: impl IntoIterator<Item = &'a Expr>) -> Vec<usize> {
    let (mut urut, mut akhir) = (Vec::new(), Vec::new());
    for (i, e) in nilai.into_iter().enumerate() {
        match e.kind {
            ExprKind::Closure(_) => akhir.push(i),
            _ => urut.push(i),
        }
    }
    urut.append(&mut akhir);
    urut
}

/// Nilai fungsi `dapat` boleh menjadi argumen untuk parameter `harap`: yang
/// dimiliki boleh dipinjamkan, dan yang hanya membaca boleh dipakai di tempat
/// yang mengizinkan perubahan.
pub(super) fn fungsi_dipinjamkan(harap: &Ty, dapat: &Ty) -> bool {
    let (Ty::Fungsi(h), Ty::Fungsi(d)) = (harap, dapat) else {
        return false;
    };
    h.sebentuk(d)
        && match h.pegang {
            Pegang::Milik => d.pegang == Pegang::Milik,
            Pegang::Baca => d.pegang != Pegang::Ubah,
            Pegang::Ubah => true,
        }
}

impl Sema {
    /// Nilai bertipe `t` memuat fungsi, jadi tidak dapat dibandingkan.
    pub(super) fn memuat_fungsi(&self, t: &Ty) -> bool {
        match t {
            Ty::Fungsi(_) => true,
            // Kunci tidak pernah memuat fungsi, lihat `alasan_kunci`.
            Ty::Array(d, _)
            | Ty::Daftar(d)
            | Ty::Peta(_, d)
            | Ty::Irisan(d)
            | Ty::Ref { dalam: d, .. } => self.memuat_fungsi(d),
            Ty::Nama(n) => self.nama_memuat_fungsi(n),
            _ => false,
        }
    }

    fn nama_memuat_fungsi(&self, nama: &str) -> bool {
        if let Some(h) = self.sifat_tercatat(Sifat::Fungsi, nama) {
            return h;
        }
        // Tipe dapat memuat dirinya sendiri lewat `Daftar` atau kotak, jadi
        // semua yang terjangkau ditelusuri dengan antrean. Setiap simpul
        // mencatat simpul yang pertama kali menemukannya.
        let mut simpul = vec![(nama, 0)];
        let mut dilihat = HashSet::from([nama]);
        let mut i = 0;
        while let Some((n, _)) = simpul.get(i).copied() {
            for t in self.isi_tipe(n) {
                let mut t = t;
                while let Ty::Array(d, _) | Ty::Daftar(d) | Ty::Peta(_, d) = t {
                    t = d;
                }
                let ada = match t {
                    Ty::Fungsi(_) => true,
                    Ty::Nama(m) => match self.sifat_tercatat(Sifat::Fungsi, m) {
                        Some(ada) => ada,
                        None => {
                            if dilihat.insert(m) {
                                simpul.push((m, i));
                            }
                            false
                        }
                    },
                    _ => false,
                };
                if ada {
                    let mut j = i;
                    loop {
                        self.catat_sifat(Sifat::Fungsi, simpul[j].0, true);
                        if j == 0 {
                            return true;
                        }
                        j = simpul[j].1;
                    }
                }
            }
            i += 1;
        }
        for (n, _) in simpul {
            self.catat_sifat(Sifat::Fungsi, n, false);
        }
        false
    }

    /// Tipe medan `nama` dari `t`, sebuah struk atau pinjamannya.
    pub(super) fn tipe_medan(&self, t: &Ty, nama: &str) -> Option<&Ty> {
        let t = match t {
            Ty::Ref { dalam, .. } => &**dalam,
            t => t,
        };
        let info = self.struk.get(nama_tipe(t)?)?;
        Some(&info.medan[*info.indeks.get(nama)?].1)
    }

    /// Tipe pembanding untuk `Daftar<elemen>`. Yang tidak dapat disalin hanya
    /// dipinjamkan.
    pub fn tipe_pembanding(&self, elemen: &Ty) -> TipeFungsi {
        let satu = match self.boleh_salin(elemen) {
            true => elemen.clone(),
            false => Ty::Ref {
                ubah: false,
                dalam: Box::new(elemen.clone()),
            },
        };
        TipeFungsi {
            pegang: Pegang::Ubah,
            params: vec![satu.clone(), satu],
            hasil: Ty::Log,
        }
    }

    /// Nomor untuk ekspresi yang dibuat analisis, bukan ditulis di sumber.
    fn id_sintetis(&mut self) -> u32 {
        self.id_sintetis -= 1;
        self.id_sintetis
    }
}

impl Pemeriksa<'_> {
    /// Sebutan fungsi yang sedang diperiksa untuk pesan galat.
    pub(super) fn sebutan_fungsi(&self) -> String {
        match self.ctx.closure {
            Some(_) => "closure ini".into(),
            None if self.ctx.dalam_lemma => format!("lemma `{}`", self.fungsi),
            None => format!("fungsi `{}`", self.fungsi),
        }
    }

    /// Variabel `nama` ditangkap closure yang sedang diperiksa.
    pub(super) fn ditangkap(&self, nama: &str) -> bool {
        let c = self.ctx.closure.as_ref();
        c.is_some_and(|c| c.indeks.contains_key(nama))
            && self.cari(nama).is_some_and(|v| v.kedalaman == 0)
    }

    /// Closure yang sedang diperiksa mengubah `nama` atau meminjamnya `&ubah`.
    pub(super) fn catat_ubah(&mut self, nama: &str) {
        if self.ditangkap(nama) {
            if let Some(c) = &mut self.ctx.closure {
                if let Some(i) = c.indeks.get(nama) {
                    c.urut[*i].diubah = true;
                }
            }
        }
    }

    /// Mengapa tangkapan `nama` tidak dapat diubah, bila sebabnya closure-nya.
    pub(super) fn alasan_tetap(&self, nama: &str) -> Option<(String, String)> {
        let c = self.ctx.closure.as_ref().filter(|_| self.ditangkap(nama))?;
        match c.pegang {
            Pegang::Milik => Some((
                format!("`{nama}` di dalam closure ini salinannya sendiri, dan isinya tetap"),
                format!(
                    "untuk mengubah `{nama}` di luar, tulis closure-nya langsung sebagai argumen parameter bertipe `&ubah fungsi(…)`"
                ),
            )),
            Pegang::Baca => Some((
                format!("closure ini hanya boleh membaca `{nama}`"),
                "parameter penerimanya harus `&ubah fungsi(…)` supaya closure boleh mengubah variabel di luarnya".into(),
            )),
            Pegang::Ubah => None,
        }
    }

    /// Seperti [`Self::galat`] untuk perubahan `nama` yang tidak diizinkan,
    /// dengan alasan yang lebih tepat bila `nama` ditangkap closure.
    pub(super) fn galat_tetap(&mut self, span: Span, nama: &str, pesan: String, kode: &str) {
        match self.alasan_tetap(nama) {
            Some((pesan, saran)) => self.galat_saran(span, pesan, kode, saran),
            None => self.galat(span, pesan, kode),
        }
    }

    /// Tolak pemindahan `sebutan` keluar dari variabel `nama` yang ditangkap
    /// closure: closure dapat dipanggil lagi, dan isinya sudah tidak ada.
    pub(super) fn tolak_pindah_tangkapan(&mut self, span: Span, nama: &str, sebutan: &str) -> bool {
        if !self.ditangkap(nama) {
            return false;
        }
        self.galat_saran(
            span,
            format!("`{sebutan}` ditangkap closure, jadi tidak dapat dipindahkan keluar: closure dapat dipanggil lebih dari sekali"),
            "E0377",
            format!("pinjam dengan `&{sebutan}`, atau terima lewat parameter closure"),
        );
        true
    }

    /// Tipe variabel `nama`, juga yang ada di luar closure ini, tanpa
    /// menangkapnya.
    pub(super) fn tipe_terlihat(&self, nama: &str) -> Option<&Ty> {
        let mut ctx: &FungsiCtx = self.ctx;
        loop {
            if let Some(v) = ctx.kd.cari(nama) {
                return Some(&v.ty);
            }
            ctx = &ctx.closure.as_ref()?.luar;
        }
    }

    /// Nama semua variabel yang terlihat, untuk saran.
    pub(super) fn semua_terlihat(&self) -> Vec<&str> {
        let mut nama: Vec<&str> = Vec::new();
        let mut ctx: &FungsiCtx = self.ctx;
        loop {
            nama.extend(ctx.kd.semua_nama());
            match &ctx.closure {
                Some(c) => ctx = &c.luar,
                None => return nama,
            }
        }
    }

    /// Pastikan variabel `nama` dikenal di sini: yang ada di luar closure
    /// ditangkap. `span` adalah letak pemakaiannya.
    pub(super) fn kenali(&mut self, nama: &str, span: Span) {
        if self.ctx.closure.is_none() || self.tipe_terlihat(nama).is_none() {
            return;
        }
        // Kedalaman closure bersarang dibatasi pengurai.
        if self.cari(nama).is_some() {
            return;
        }
        let Some(mut c) = self.ctx.closure.take() else {
            return;
        };
        std::mem::swap(self.ctx, &mut c.luar);
        self.kenali(nama, span);
        let v = self.cari(nama).map(|v| (v.ty.clone(), v.ubah));
        std::mem::swap(self.ctx, &mut c.luar);
        let pegang = c.pegang;
        self.ctx.closure = Some(c);
        let Some((luar, ubah)) = v else {
            return;
        };
        let dalam = match self.tipe_tangkapan(pegang, &luar) {
            Ok(t) => t,
            Err((alasan, saran)) => {
                let pesan = format!(
                    "closure ini tidak dapat menangkap `{nama}` yang bertipe `{}`: {alasan}",
                    luar.sebutan()
                );
                self.galat_saran(span, pesan, "E0413", saran.into());
                Ty::Galat
            }
        };
        let id = self.id_var();
        self.ctx.kd.deklarasi_dasar(
            nama.to_string(),
            Var {
                id,
                ty: dalam.clone(),
                ubah: ubah && pegang == Pegang::Ubah,
                dipindah: false,
                dipindah_medan: Vec::new(),
                kedalaman: 0,
            },
        );
        if let Some(c) = &mut self.ctx.closure {
            c.indeks.insert(nama.to_string(), c.urut.len());
            c.urut.push(Ditangkap {
                nama: nama.to_string(),
                luar,
                dalam,
                span,
                diubah: false,
            });
        }
    }

    /// Tipe variabel bertipe `luar` di dalam closure, atau alasan dan saran
    /// bila tidak dapat ditangkap.
    fn tipe_tangkapan(
        &self,
        pegang: Pegang,
        luar: &Ty,
    ) -> Result<Ty, (&'static str, &'static str)> {
        match (pegang, luar) {
            (_, Ty::Galat) => Ok(Ty::Galat),
            (Pegang::Milik, Ty::Ref { dalam, .. })
                if self.s.boleh_salin(dalam) && !mengandung_pinjaman(dalam) =>
            {
                Ok((**dalam).clone())
            }
            (Pegang::Milik, t) if !mengandung_pinjaman(t) => Ok(t.clone()),
            (Pegang::Milik, Ty::Fungsi(_)) => Err((
                "closure yang disimpan harus memiliki isinya sendiri, sedangkan fungsi itu hanya dipinjam",
                "terima fungsinya sebagai `fungsi(…)` tanpa `&`; menyalinnya murah",
            )),
            (Pegang::Milik, _) => Err((
                "closure yang disimpan harus memiliki isinya sendiri, sedangkan nilai itu hanya dipinjam",
                "salin dulu bagian yang diperlukan ke variabel, atau tulis closure-nya langsung sebagai argumen parameter `&fungsi(…)`",
            )),
            (Pegang::Ubah, Ty::Array(..)) if mengandung_ref_ubah(luar) => Err((
                "pinjaman `&ubah` di dalam larik tidak dapat dibagi dengan closure",
                "ambil dulu pinjamannya, mis. `tetap r = &ubah …`, lalu pakai `r` di dalam closure",
            )),
            (Pegang::Baca, Ty::Ref { dalam, .. }) => Ok(Ty::Ref {
                ubah: false,
                dalam: dalam.clone(),
            }),
            (Pegang::Baca, t) if mengandung_ref_ubah(t) => Err((
                "memakainya dapat mengubah sesuatu, sedangkan closure ini hanya boleh membaca",
                "parameter penerimanya harus `&ubah fungsi(…)`",
            )),
            (_, t) => Ok(t.clone()),
        }
    }

    /// Closure `e` di tempat yang mengharapkan `harap`.
    pub(super) fn closure(&mut self, e: &Expr, c: &Closure, harap: Option<HarapFungsi>) -> Ty {
        // Badannya sudah diperiksa: loop di luarnya ditelusuri sekali lagi.
        let info = match self.s.closure.get(&e.id).cloned() {
            Some(i) => i,
            None => {
                if self.ctx.dalam_kontrak {
                    self.tolak_di_kontrak(e.span);
                }
                let i = Arc::new(self.badan_closure(e, c, harap));
                self.s.closure.insert(e.id, i.clone());
                i
            }
        };
        let jangan = std::mem::take(&mut self.ctx.jangan_pindah);
        let dasar = std::mem::take(&mut self.ctx.sebagai_dasar);
        for t in &info.tangkapan {
            self.tangkap(t);
        }
        self.ctx.jangan_pindah = jangan;
        self.ctx.sebagai_dasar = dasar;
        let t = match info.sah {
            true => Ty::Fungsi(Box::new(info.tipe.clone())),
            false => Ty::Galat,
        };
        self.catat_tipe(e.id, t.clone());
        t
    }

    fn tolak_di_kontrak(&mut self, span: Span) {
        let pesan = "nilai fungsi tidak boleh dipakai di dalam kontrak: kontrak dibuktikan, tidak dijalankan";
        self.galat(span, pesan.into(), "E0399");
    }

    /// Akibat menangkap `t` bagi variabelnya di luar closure.
    fn tangkap(&mut self, t: &Tangkapan) {
        let (e, nama) = (&t.sumber, &t.nama);
        match t.cara {
            Cara::Milik => {
                self.eks(e, Some(&t.ty));
            }
            Cara::Pinjam => {
                self.eks(e, None);
            }
            Cara::Lihat => {
                self.ctx.jangan_pindah += 1;
                self.eks(e, None);
                self.ctx.jangan_pindah -= 1;
                let eksklusif = mengandung_ref_ubah(&t.ty);
                self.kunci_fungsi(nama, eksklusif, e.span);
            }
        }
    }

    /// Pinjam variabel `nama` sampai panggilan ini selesai.
    fn kunci_fungsi(&mut self, nama: &str, eksklusif: bool, span: Span) {
        let Some(id) = self.cari(nama).map(|v| v.id) else {
            return;
        };
        if eksklusif {
            if let Some(p) = self.pinjaman_aktif(id, nama, "", false) {
                self.galat(
                    span,
                    format!("`{nama}` dapat mengubah variabel lain, jadi tidak dapat dipakai selama ada {p}"),
                    "E0333",
                );
            }
            self.catat_ubah(nama);
        }
        let pinjaman = Pinjaman {
            ubah: eksklusif,
            oleh: None,
            jalur: String::new(),
            kedalaman: self.kedalaman(),
        };
        self.dorong_pinjaman(id, nama, pinjaman, span);
    }

    fn badan_closure(&mut self, e: &Expr, c: &Closure, harap: Option<HarapFungsi>) -> InfoClosure {
        let pegang = harap.as_ref().map_or(Pegang::Milik, |h| h.pegang);
        let mut sah = true;
        if let Some(h) = harap.as_ref().filter(|h| h.params.len() != c.params.len()) {
            sah = false;
            self.galat(
                e.span,
                format!(
                    "closure ini menerima {} parameter, tetapi di sini diperlukan {}",
                    c.params.len(),
                    h.params.len()
                ),
                "E0354",
            );
        }
        let mut params = Vec::with_capacity(c.params.len());
        for (i, p) in c.params.iter().enumerate() {
            let konteks = match &harap {
                // Kelebihan parameter sudah dilaporkan.
                Some(h) => h.params.get(i).cloned().unwrap_or(Some(Ty::Galat)),
                None => None,
            };
            let (t, pas) = self.tipe_param(p, konteks);
            sah &= pas;
            params.push(t);
        }
        let hasil = match (&c.hasil, harap.and_then(|h| h.hasil)) {
            (Some(t), h) => {
                if !self.s.tipe_sah(t) {
                    let pesan = self.s.pesan_tipe("hasil closure", t);
                    self.galat(e.span, pesan, "E0203");
                } else if mengandung_pinjaman(t) {
                    self.tolak_hasil_pinjaman(e.span, t);
                } else if let Some(h) = h.filter(|h| h != t && *h != Ty::Galat) {
                    sah = false;
                    let pesan = format!(
                        "closure ini harus menghasilkan `{}`, bukan `{}`",
                        h.sebutan(),
                        t.sebutan()
                    );
                    self.galat(e.span, pesan, "E0315");
                }
                Some(t.clone())
            }
            (None, h) => h,
        };
        let mut baru = FungsiCtx::baru(hasil.clone().unwrap_or(Ty::Kosong), 0);
        std::mem::swap(self.ctx, &mut baru);
        self.ctx.closure = Some(DiClosure {
            luar: Box::new(baru),
            pegang,
            urut: Vec::new(),
            indeks: HashMap::new(),
            hasil_bebas: hasil.is_none(),
        });
        let takaman = std::mem::take(&mut self.takaman);
        let longgar = std::mem::take(&mut self.izinkan_ekspresi);
        let probe = std::mem::take(&mut self.probe_pindah);

        // Lingkup terluar untuk tangkapan, lalu parameter, lalu badannya.
        self.masuk();
        // `_` tidak mengikat nama, jadi boleh lebih dari satu.
        let bernama = c.params.iter().zip(&params).filter(|(p, _)| p.nama != "_");
        for (p, t) in bernama {
            if self.ctx.kd.ada_di_lingkup_ini(&p.nama) {
                self.galat(p.span, format!("parameter `{}` ganda", p.nama), "E0210");
            }
            let ubah = matches!(t, Ty::Ref { ubah: true, .. });
            self.deklarasi_var(&p.nama, t.clone(), ubah);
        }
        self.masuk();
        self.isi_blok(&c.badan, |s, jatuh| s.nilai_closure(&c.badan, jatuh));
        self.keluar_blok(&c.badan);
        self.periksa_terisi(0, &c.badan);

        self.takaman = takaman;
        self.izinkan_ekspresi = longgar;
        self.probe_pindah = probe;
        let hasil = std::mem::replace(&mut self.ctx.hasil, Ty::Kosong);
        let Some(mut di) = self.ctx.closure.take() else {
            unreachable!("closure yang baru saja dibuka")
        };
        std::mem::swap(self.ctx, &mut di.luar);
        let tangkapan = di.urut.into_iter().filter(|t| t.dalam != Ty::Galat);
        let tangkapan = tangkapan.map(|t| self.jadikan_tangkapan(pegang, t));
        let mut info = InfoClosure {
            tangkapan: tangkapan.collect(),
            tipe: TipeFungsi {
                pegang,
                params,
                hasil,
            },
            sah,
        };
        // `|| f` membungkus tipe `f`, jadi rantainya dapat terus membesar.
        if info.tipe.sebutan().len() > NAMA_TERAP_MAKS {
            let pesan = format!("tipe closure ini melebihi batas panjang {NAMA_TERAP_MAKS} huruf");
            let saran = "pakai struk untuk menyimpan fungsi yang bertipe sepanjang itu";
            self.galat_saran(e.span, pesan, "E0408", saran.into());
            info.sah = false;
        }
        info
    }

    /// Tipe parameter `p`, dan apakah sesuai dengan `konteks`-nya.
    fn tipe_param(&mut self, p: &ParamClosure, konteks: Option<Ty>) -> (Ty, bool) {
        let Some(t) = &p.ty else {
            return match konteks {
                Some(t) => (t, true),
                None => {
                    let pesan = format!("tipe parameter `{}` tidak dapat disimpulkan", p.nama);
                    let saran = format!("sebut tipenya, mis. `|{}: bil| …`", p.nama);
                    self.galat_saran(p.span, pesan, "E0414", saran);
                    (Ty::Galat, false)
                }
            };
        };
        if !self.s.tipe_sah(t) || *t == Ty::Kosong {
            let pesan = self.s.pesan_tipe(&format!("parameter `{}`", p.nama), t);
            self.galat(p.span, pesan, "E0203");
            return (Ty::Galat, false);
        }
        let lain = konteks.filter(|h| h != t && *h != Ty::Galat);
        if let Some(h) = &lain {
            self.galat(
                p.span,
                format!(
                    "parameter `{}` harus bertipe `{}`, bukan `{}`",
                    p.nama,
                    h.sebutan(),
                    t.sebutan()
                ),
                "E0355",
            );
        }
        (t.clone(), lain.is_none())
    }

    fn tolak_hasil_pinjaman(&mut self, span: Span, t: &Ty) {
        self.galat_saran(
            span,
            format!(
                "closure tidak dapat menghasilkan pinjaman `{}`: yang dipinjamnya dapat berakhir lebih dulu",
                t.sebutan()
            ),
            "E0371",
            "hasilkan nilainya sendiri".into(),
        );
    }

    fn jadikan_tangkapan(&mut self, pegang: Pegang, t: Ditangkap) -> Tangkapan {
        let var = Expr {
            id: self.s.id_sintetis(),
            span: t.span,
            kind: ExprKind::Var(t.nama.clone()),
        };
        // Pinjaman yang tersimpan di variabelnya diteruskan apa adanya.
        let diteruskan = matches!(t.dalam, Ty::Irisan(_))
            || matches!(&t.dalam, Ty::Fungsi(f) if f.pegang != Pegang::Milik);
        let cara = match pegang {
            Pegang::Milik => Cara::Milik,
            _ if diteruskan => Cara::Lihat,
            // `x: &bil` tetap pinjaman di dalamnya.
            _ if !t.diubah && cukup_disalin(&t.luar) => Cara::Lihat,
            _ => Cara::Pinjam,
        };
        let sumber = match cara {
            Cara::Milik | Cara::Lihat => var,
            Cara::Pinjam => Expr {
                id: self.s.id_sintetis(),
                span: t.span,
                kind: ExprKind::Alamat {
                    ubah: t.diubah || pegang == Pegang::Ubah && mengandung_ref_ubah(&t.luar),
                    dasar: Box::new(var),
                },
            },
        };
        Tangkapan {
            nama: t.nama,
            ty: t.dalam,
            cara,
            sumber,
        }
    }

    /// Tipe hasil closure ini belum diketahui: `t` menentukannya.
    fn tetapkan_hasil(&mut self, span: Span, t: Ty) {
        if mengandung_pinjaman(&t) {
            self.tolak_hasil_pinjaman(span, &t);
        }
        self.ctx.hasil = match mengandung_pinjaman(&t) {
            true => Ty::Galat,
            false => t,
        };
        if let Some(c) = &mut self.ctx.closure {
            c.hasil_bebas = false;
        }
    }

    fn hasil_bebas(&self) -> bool {
        self.ctx.closure.as_ref().is_some_and(|c| c.hasil_bebas)
    }

    /// `kembali` di dalam closure yang tipe hasilnya belum diketahui. `false`
    /// bila sudah diketahui, jadi diperiksa seperti di fungsi biasa.
    pub(super) fn kembali_bebas(&mut self, nilai: Option<&Expr>, span: Span) -> bool {
        if !self.hasil_bebas() {
            return false;
        }
        let t = match nilai {
            Some(e) => {
                let t = self.eks_simpan(e, None);
                self.sebagai_nilai(e, t)
            }
            None => Ty::Kosong,
        };
        self.tetapkan_hasil(nilai.map_or(span, |e| e.span), t);
        true
    }

    /// Nilai badan `b` sebuah closure setelah pernyataan-pernyataannya.
    /// `jatuh`: pernyataan itu dapat selesai.
    fn nilai_closure(&mut self, b: &Block, jatuh: bool) {
        let Some(n) = &b.nilai else {
            if self.hasil_bebas() {
                self.tetapkan_hasil(b.span, Ty::Kosong);
            } else if jatuh && !matches!(self.ctx.hasil, Ty::Kosong | Ty::Galat) {
                let hasil = self.ctx.hasil.sebutan();
                self.galat_saran(
                    b.span,
                    format!("closure ini harus menghasilkan `{hasil}`, tetapi tidak semua jalurnya berakhir dengan nilai"),
                    "E0211",
                    "akhiri dengan ekspresi, mis. `{ … x + 1 }`".into(),
                );
            }
            return;
        };
        let harap = self.ctx.hasil.clone();
        let harap = Some(harap).filter(|h| *h != Ty::Kosong && !self.hasil_bebas());
        self.ctx.boleh_kosong = Some(n.id);
        let t = self.eks_simpan(n, harap.as_ref());
        self.ctx.boleh_kosong = None;
        let jatuh = jatuh && alur_nilai(n).jatuh;
        // `kembali` di dalam `n` mungkin sudah menentukannya.
        if self.hasil_bebas() {
            let t = match t {
                _ if !jatuh => Ty::Kosong,
                t => self.sebagai_nilai(n, t),
            };
            return self.tetapkan_hasil(n.span, t);
        }
        let harap = self.ctx.hasil.clone();
        if !jatuh || harap == Ty::Galat || self.cocok(&harap, &t) {
            return;
        }
        if harap == Ty::Kosong {
            self.galat_saran(
                n.span,
                format!(
                    "closure ini tidak diharapkan menghasilkan nilai, tetapi menghasilkan `{}`",
                    t.sebutan()
                ),
                "E0315",
                "simpan nilainya ke variabel di dalam closure bila tidak diperlukan".into(),
            );
        } else {
            self.galat(
                n.span,
                format!(
                    "closure ini harus menghasilkan `{}`, tetapi nilainya `{}`",
                    harap.sebutan(),
                    t.sebutan()
                ),
                "E0315",
            );
        }
    }

    /// Argumen `a` untuk parameter bertipe `p`. Hanya di sini closure boleh
    /// meminjam variabel di sekitarnya.
    pub(super) fn eks_argumen(&mut self, a: &Expr, p: &Ty) -> Ty {
        match (&a.kind, p) {
            (ExprKind::Closure(c), Ty::Fungsi(t)) => self.closure(a, c, Some(HarapFungsi::dari(t))),
            _ => self.eks(a, Some(p)),
        }
    }

    /// Closure yang tidak ditulis sebagai argumen: ia memiliki tangkapannya.
    pub(super) fn closure_milik(&mut self, e: &Expr, c: &Closure, harap: Option<&Ty>) -> Ty {
        let harap = match harap {
            Some(Ty::Fungsi(t)) => Some(HarapFungsi {
                pegang: Pegang::Milik,
                ..HarapFungsi::dari(t)
            }),
            _ => None,
        };
        self.closure(e, c, harap)
    }

    /// `nama` menyebut fungsi generik, bukan variabel.
    pub(super) fn fungsi_generik(&self, nama: &str) -> bool {
        let sig = self.s.sig.get(nama);
        sig.is_some_and(|s| !s.generik.is_empty()) && self.tipe_terlihat(nama).is_none()
    }

    /// Nama fungsi `n` yang dipakai sebagai nilai.
    pub(super) fn nilai_fungsi(&mut self, e: &Expr, n: &str, harap: Option<HarapFungsi>) -> Ty {
        let Some(sig) = self.s.sig.get(n).cloned() else {
            return Ty::Galat;
        };
        if self.ctx.dalam_kontrak {
            self.tolak_di_kontrak(e.span);
        }
        if sig.lemma {
            self.lemma_bukan_nilai(e.span, n);
            return Ty::Galat;
        }
        if sig.luar {
            let pesan = format!("`{n}` dideklarasikan `luar fungsi`, dan memanggil fungsi dari luar Nusa belum didukung");
            self.galat(e.span, pesan, "E0404");
            return Ty::Galat;
        }
        if mengandung_pinjaman(&sig.hasil) {
            let pesan = format!(
                "`{n}` mengembalikan `{}`, jadi tidak dapat dipakai sebagai nilai: hasil nilai fungsi tidak boleh berupa pinjaman",
                sig.hasil.sebutan()
            );
            self.galat(e.span, pesan, "E0371");
            return Ty::Galat;
        }
        let (nama, params, hasil) = if sig.generik.is_empty() {
            (n.to_string(), sig.params, sig.hasil)
        } else {
            match self.salinan_nilai(e, n, &sig, harap) {
                Some(s) => s,
                None => return Ty::Galat,
            }
        };
        if !self.probe_pindah {
            self.s.fungsi_nilai.insert(e.id, nama);
        }
        Ty::Fungsi(Box::new(TipeFungsi {
            pegang: Pegang::Milik,
            params,
            hasil,
        }))
    }

    /// `f(x)`, `s.f(x)`, atau `(…)(x)` dengan fungsi berupa nilai.
    /// `dipanggil` adalah ekspresi fungsinya, dan `args` argumennya sendiri.
    pub(super) fn panggil_nilai(
        &mut self,
        e: &Expr,
        dipanggil: &Expr,
        args: &[Expr],
    ) -> (Ty, Option<TipeFungsi>) {
        if self.ctx.dalam_kontrak {
            self.tolak_di_kontrak(e.span);
        }
        let awal = self.s.diag.len();
        self.ctx.jangan_pindah += 1;
        let t = self.eks_nilai(dipanggil, None);
        self.ctx.jangan_pindah -= 1;
        let tempat = self.tempat(dipanggil);
        let sebutan = match &tempat {
            Some(t) => sebutan_tempat(&t.akar, &t.jalur),
            None => "nilai fungsi ini".into(),
        };
        let Ty::Fungsi(f) = t else {
            if t != Ty::Galat && self.s.diag.len() == awal {
                let apa = tempat.map_or("nilai ini".into(), |_| format!("`{sebutan}`"));
                let pesan = format!("{apa} bertipe `{}`, bukan fungsi", t.sebutan());
                self.galat(dipanggil.span, pesan, "E0110");
            }
            self.buang(args);
            return (Ty::Galat, None);
        };
        if args.len() != f.params.len() {
            let pesan = format!(
                "`{sebutan}` bertipe `{}`, jadi memerlukan {} argumen, tetapi diberi {}",
                f.sebutan(),
                f.params.len(),
                args.len()
            );
            self.galat(e.span, pesan, "E0354");
        }
        // Fungsinya dibaca lebih dulu, jadi tempatnya tidak boleh ditulis
        // sampai panggilannya selesai. Yang `&ubah` tidak pernah disalin ke
        // variabel lain, jadi cukup diperiksa setelah argumennya: `c(c(1))`.
        let eksklusif = f.pegang == Pegang::Ubah;
        if let Some(t) = tempat.as_ref().filter(|_| !eksklusif) {
            let pinjaman = Pinjaman {
                ubah: false,
                oleh: None,
                jalur: t.jalur.clone(),
                kedalaman: self.kedalaman(),
            };
            self.dorong_pinjaman(t.id, &t.akar, pinjaman, dipanggil.span);
        }
        self.argumen_semua(&sebutan, args, &f.params, &f.hasil);
        if let Some(t) = tempat.filter(|_| eksklusif) {
            self.kunci_fungsi(&t.akar, true, dipanggil.span);
        }
        (f.hasil.clone(), Some(*f))
    }

    /// Medan `nama` dari struk `penerima` bila berisi fungsi, untuk `s.f(x)`.
    fn medan_fungsi(&mut self, penerima: &Expr, nama: &str) -> Option<Expr> {
        let t = self.tempat(penerima)?;
        if !matches!(self.s.tipe_medan(&t.ty, nama)?, Ty::Fungsi(_)) {
            return None;
        }
        Some(Expr {
            id: self.s.id_sintetis(),
            span: penerima.span,
            kind: ExprKind::Medan {
                dasar: Box::new(penerima.salin_utuh()),
                nama: nama.to_string(),
            },
        })
    }

    /// Bila `nama(args)` memanggil nilai fungsi di variabel atau medan, periksa
    /// di sini. `metode` adalah nama di `s.nama(…)`.
    pub(super) fn panggil_lokal(
        &mut self,
        e: &Expr,
        lokal: Option<&str>,
        metode: Option<&str>,
        args: &[Expr],
    ) -> Option<Ty> {
        let lama = self.s.dipanggil.get(&e.id).cloned();
        let (fungsi, lewati) = match lama
            .as_ref()
            .and_then(|d| Some((d.fungsi.as_ref()?, d.lewati)))
        {
            Some((f, n)) => (f.salin_utuh(), n),
            None => match (lokal, metode) {
                (Some(n), _) => {
                    let t = self.tipe_terlihat(n)?;
                    let isi = match t {
                        Ty::Ref { dalam, .. } => dalam,
                        t => t,
                    };
                    if !matches!(isi, Ty::Fungsi(_)) {
                        return None;
                    }
                    let kind = ExprKind::Var(n.to_string());
                    let (id, span) = (self.s.id_sintetis(), e.span);
                    (Expr { id, span, kind }, 0)
                }
                (None, Some(m)) => (self.medan_fungsi(args.first()?, m)?, 1),
                (None, None) => return None,
            },
        };
        let (t, tipe) = self.panggil_nilai(e, &fungsi, &args[lewati..]);
        if let Some(tipe) = tipe {
            self.catat_dipanggil(e, Some(fungsi), lewati, tipe);
        }
        Some(t)
    }

    pub(super) fn catat_dipanggil(
        &mut self,
        e: &Expr,
        fungsi: Option<Expr>,
        lewati: usize,
        tipe: TipeFungsi,
    ) {
        self.s.panggil.insert(e.id, Panggilan::Nilai);
        self.s.dipanggil.entry(e.id).or_insert_with(|| {
            Arc::new(Dipanggil {
                fungsi,
                lewati,
                tipe,
            })
        });
    }
}

impl TipeFungsi {
    fn sebutan(&self) -> String {
        Ty::Fungsi(Box::new(self.clone())).sebutan()
    }
}
