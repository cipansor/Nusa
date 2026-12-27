//! Deklarasi generik: `struk Kotak<T>`, `enumerasi Mungkin<T>`, dan
//! `fungsi f<T>(…)`.
//!
//! Setiap susunan tipe yang dipakai mendapat salinannya sendiri, jadi tahap
//! sesudah analisis hanya mengenal tipe dan fungsi biasa bernama
//! `Kotak<bil>` dan `f<bil>`.
//!
//! * Definisinya diperiksa sekali dengan `T` sebagai tipe yang tidak dikenal
//!   ([`Ty::Param`]). Yang mungkin sah untuk suatu tipe (`a + b`, `a < b`)
//!   dibiarkan; yang salah untuk tipe apa pun langsung dilaporkan di sana.
//! * Setiap salinan lalu diperiksa seperti fungsi biasa. Galatnya dilaporkan
//!   sekali, di panggilan yang memintanya: definisinya sendiri sudah benar.
//!
//! Jumlah salinan dapat berlipat ganda (`f<T>` memanggil `g` dengan dua tipe
//! baru, dan seterusnya) atau tidak berujung (`f<T>` memanggil
//! `f<Kotak<T>>`). Karena itu panjang nama tipe dibatasi [`NAMA_TERAP_MAKS`],
//! dan jumlah seluruh salinan sebanding dengan panjang program
//! ([`Pabrik::anggaran`]).

use super::*;
use crate::sintaks::salin::Penyalin;
use std::collections::VecDeque;

/// Salinan yang selalu boleh dibuat, dalam banyaknya ekspresi dan medan.
const ANGGARAN_DASAR: u64 = 100_000;

/// Tambahan anggaran untuk setiap ekspresi dan medan di sumber.
const ANGGARAN_PER_SIMPUL: u64 = 16;

/// Tipe terbesar yang masih berguna sebagai petunjuk, lihat
/// [`Pemeriksa::sekilas`].
const SEKILAS_MAKS: u64 = 64;

/// Panggilan di fungsi biasa yang meminta sebuah salinan, langsung atau lewat
/// salinan lain.
pub(super) struct Asal {
    berkas: String,
    span: Span,
    /// Fungsi yang dipanggil di sana, dan isi parameternya.
    fungsi: String,
    isi: String,
}

/// Fungsi generik `dasar` yang diminta dengan `isi`.
struct Permintaan {
    nama: String,
    dasar: String,
    isi: Vec<Ty>,
    asal: Arc<Asal>,
}

/// Semua yang dibuat dari deklarasi generik.
#[derive(Default)]
pub(super) struct Pabrik {
    /// Tipe generik dan isi setiap tipe terapan, menurut namanya.
    terap: HashMap<String, (String, Vec<Ty>)>,
    /// Letak deklarasi generik, untuk galat anggaran.
    letak: HashMap<String, (String, Span)>,
    /// Mengapa sebuah tipe terapan tidak dapat dipakai.
    alasan: std::sync::Mutex<HashMap<String, Option<String>>>,
    antre: VecDeque<Permintaan>,
    /// Salinan fungsi yang pernah diminta, dan apakah tanda tangannya sah.
    diminta: HashMap<String, bool>,
    /// Fungsi generik yang definisinya sendiri sudah salah.
    rusak: HashSet<String>,
    /// Peminta salinan yang sedang diperiksa.
    asal: Option<Arc<Asal>>,
    /// Simpul yang masih boleh disalin.
    anggaran: u64,
    /// Galat bila anggarannya habis; galat sesudahnya hanya akibatnya.
    /// Disimpan terpisah dari `diag`, yang isinya dipindah-pindah selama
    /// salinan diperiksa, supaya tidak mungkin hilang.
    pub(super) habis: Option<Diagnostik>,
    /// Galat pertama yang dilewati karena hanya akibat galat lain. Ditampilkan
    /// bila ternyata tidak ada galat lain.
    pub(super) akibat: Option<Diagnostik>,
    /// Ada struk yang memuat dirinya sendiri (sudah dilaporkan).
    pub(super) bersiklus: bool,
}

/// Parameter tipe sebuah deklarasi sebagai isinya sendiri, untuk memeriksa
/// definisinya.
fn isi_sendiri(nama: &[String]) -> Vec<Ty> {
    nama.iter().cloned().map(Ty::Param).collect()
}

pub(super) fn nama_param(p: &[ParamTipe]) -> Vec<String> {
    p.iter().map(|p| p.nama.clone()).collect()
}

fn berparam(t: &Ty) -> bool {
    t.ada(&|t| matches!(t, Ty::Param(_)))
}

fn besar_tipe(t: &Ty) -> u64 {
    let n = std::cell::Cell::new(0);
    t.ada(&|_| {
        n.set(n.get() + 1);
        false
    });
    n.get()
}

/// `t` dengan parameter `nama` diganti `isi`, tanpa mendaftarkan tipe
/// terapannya. `None` bila terlalu besar untuk sebuah petunjuk.
fn ganti_sekilas(t: &Ty, nama: &[String], isi: &[Ty]) -> Option<Ty> {
    let dalam = |d: &Ty| Some(Box::new(ganti_sekilas(d, nama, isi)?));
    let hasil = match t {
        Ty::Param(n) => match nama.iter().position(|p| p == n) {
            Some(i) => isi[i].clone(),
            None => t.clone(),
        },
        Ty::Array(d, n) => Ty::Array(dalam(d)?, *n),
        Ty::Daftar(d) => Ty::Daftar(dalam(d)?),
        Ty::Himpunan(d) => Ty::Himpunan(dalam(d)?),
        Ty::Peta(k, v) => Ty::Peta(dalam(k)?, dalam(v)?),
        Ty::Terap(d, a) => {
            let a: Option<Vec<Ty>> = a.iter().map(|a| ganti_sekilas(a, nama, isi)).collect();
            Ty::Terap(d.clone(), a?)
        }
        Ty::Fungsi(f) => {
            let params: Option<Vec<Ty>> = f
                .params
                .iter()
                .map(|t| ganti_sekilas(t, nama, isi))
                .collect();
            Ty::Fungsi(Box::new(TipeFungsi {
                pegang: f.pegang,
                params: params?,
                hasil: ganti_sekilas(&f.hasil, nama, isi)?,
            }))
        }
        Ty::Irisan(_) | Ty::Ref { .. } => return None,
        _ => t.clone(),
    };
    (besar_tipe(&hasil) <= SEKILAS_MAKS).then_some(hasil)
}

/// "`A` = `bil`, `B` = `teks`" untuk pesan galat.
fn sebutan_isi(nama: &[String], isi: &[Ty]) -> String {
    let satu = |(n, t): (&String, &Ty)| format!("`{n}` = `{}`", t.sebutan());
    let semua: Vec<String> = nama.iter().zip(isi).map(satu).collect();
    semua.join(", ")
}

impl Sema {
    /// `t` dengan parameter `nama` diganti `isi`. [`Ty::Galat`] bila nama tipe
    /// hasilnya terlalu panjang.
    pub(super) fn terapkan(&mut self, t: &Ty, nama: &[String], isi: &[Ty]) -> Ty {
        let mut baru = Vec::new();
        let t = self.ganti(t, nama, isi, &mut baru);
        // Medan tipe baru dapat memuat tipe baru lagi. Rantainya sepanjang
        // jumlah deklarasi, jadi ditelusuri tanpa rekursi.
        while let Some(n) = baru.pop() {
            self.isi_terapan(n, &mut baru);
        }
        t
    }

    fn ganti(&mut self, t: &Ty, nama: &[String], isi: &[Ty], baru: &mut Vec<String>) -> Ty {
        let mut dalam = |d: &Ty| Box::new(self.ganti(d, nama, isi, baru));
        match t {
            Ty::Param(n) => match nama.iter().position(|p| p == n) {
                Some(i) => isi[i].clone(),
                None => t.clone(),
            },
            Ty::Array(d, n) => Ty::Array(dalam(d), *n),
            Ty::Irisan(d) => Ty::Irisan(dalam(d)),
            Ty::Daftar(d) => Ty::Daftar(dalam(d)),
            Ty::Himpunan(d) => Ty::Himpunan(dalam(d)),
            Ty::Peta(k, v) => Ty::Peta(dalam(k), dalam(v)),
            Ty::Ref { ubah, dalam: d } => Ty::Ref {
                ubah: *ubah,
                dalam: dalam(d),
            },
            Ty::Fungsi(f) => Ty::Fungsi(Box::new(TipeFungsi {
                pegang: f.pegang,
                params: f.params.iter().map(|t| *dalam(t)).collect(),
                hasil: *dalam(&f.hasil),
            })),
            Ty::Terap(dasar, args) => {
                let args: Vec<Ty> = args.iter().map(|a| *dalam(a)).collect();
                if args.contains(&Ty::Galat) {
                    return Ty::Galat;
                }
                let n = Ty::nama_terap(dasar, &args);
                if n.len() > NAMA_TERAP_MAKS {
                    return Ty::Galat;
                }
                self.catat_terapan(&n, dasar, args, baru);
                Ty::Nama(n)
            }
            _ => t.clone(),
        }
    }

    fn catat_terapan(&mut self, nama: &str, dasar: &str, isi: Vec<Ty>, baru: &mut Vec<String>) {
        if !self.pabrik.terap.contains_key(nama) {
            let isi = (dasar.to_string(), isi);
            self.pabrik.terap.insert(nama.to_string(), isi);
            baru.push(nama.to_string());
        }
    }

    /// Daftarkan medan atau varian tipe terapan `nama`.
    fn isi_terapan(&mut self, nama: String, baru: &mut Vec<String>) {
        let Some((dasar, isi)) = self.pabrik.terap.get(&nama).cloned() else {
            return;
        };
        if let Some(s) = self.struk.get(&dasar).cloned() {
            let biaya = s.medan.iter().map(|(_, t)| 1 + besar_tipe(t)).sum();
            let mut info = StrukInfo::default();
            if self.bayar(biaya, &dasar) {
                let medan = s.medan.iter();
                let medan = medan.map(|(n, t)| (n.clone(), self.ganti(t, &s.generik, &isi, baru)));
                info.medan = medan.collect();
                info.indeks = s.indeks.clone();
            }
            self.struk.insert(nama, Arc::new(info));
        } else if let Some(e) = self.enumerasi.get(&dasar).cloned() {
            let simpul = e.muatan.iter().flatten();
            let biaya = e.varian.len() as u64 + simpul.map(besar_tipe).sum::<u64>();
            let mut info = EnumInfo::default();
            if self.bayar(biaya, &dasar) {
                let mut satu = |m: &Vec<Ty>| {
                    let isi = m.iter().map(|t| self.ganti(t, &e.generik, &isi, baru));
                    isi.collect()
                };
                info.muatan = e.muatan.iter().map(&mut satu).collect();
                info.varian = e.varian.clone();
                info.indeks = e.indeks.clone();
                info.bermuatan = e.bermuatan;
            }
            self.enumerasi.insert(nama, Arc::new(info));
        }
    }

    /// Ambil `biaya` dari anggaran untuk salinan `dasar`.
    fn bayar(&mut self, biaya: u64, dasar: &str) -> bool {
        if self.pabrik.habis.is_some() {
            return false;
        }
        if let Some(sisa) = self.pabrik.anggaran.checked_sub(biaya) {
            self.pabrik.anggaran = sisa;
            return true;
        }
        let letak = self.pabrik.letak.get(dasar).cloned();
        let (berkas, span) = letak.unwrap_or((String::new(), Span::baru(1, 1, 1)));
        let pesan = format!(
            "salinan `{dasar}` dan deklarasi generik lainnya terlalu banyak untuk program sepanjang ini"
        );
        let galat = Diagnostik::galat(&berkas, span, pesan, "E0409");
        let saran =
            "setiap susunan tipe mendapat salinan sendiri; kurangi tipe berbeda yang saling membuat tipe baru";
        self.pabrik.habis = Some(galat.saran(saran));
        false
    }

    /// Siapkan anggaran dan tipe terapan yang ditulis di sumber. Semua tipe
    /// sudah terdaftar.
    pub(super) fn siapkan_generik(&mut self, prog: &Prog, berkas: &str) {
        let fungsi = prog.fungsi.iter();
        let simpul = fungsi
            .map(|f| u64::from(f.nomor.1 - f.nomor.0))
            .sum::<u64>()
            + prog.struk.iter().map(|s| s.medan.len()).sum::<usize>() as u64
            + prog.enumerasi.iter().map(|e| e.varian.len()).sum::<usize>() as u64;
        self.pabrik.anggaran = ANGGARAN_DASAR + ANGGARAN_PER_SIMPUL * simpul;
        let struk = prog.struk.iter();
        let struk = struk.map(|s| (&s.nama, &s.generik, &s.berkas, s.span));
        let enumerasi = prog.enumerasi.iter();
        let enumerasi = enumerasi.map(|e| (&e.nama, &e.generik, &e.berkas, e.span));
        let fungsi = prog.fungsi.iter();
        let fungsi = fungsi.map(|f| (&f.nama, &f.generik, &f.berkas, f.span));
        for (nama, generik, b, span) in struk.chain(enumerasi).chain(fungsi) {
            if !generik.is_empty() {
                let letak = (asal(b, berkas).to_string(), span);
                self.pabrik.letak.insert(nama.clone(), letak);
            }
        }
        let mut baru = Vec::new();
        let struk = prog.struk.iter().map(|s| (&s.nama, &s.generik));
        let enumerasi = prog.enumerasi.iter().map(|e| (&e.nama, &e.generik));
        for (nama, param) in struk.chain(enumerasi) {
            if !param.is_empty() {
                let isi = isi_sendiri(&nama_param(param));
                self.catat_terapan(&Ty::nama_terap(nama, &isi), nama, isi, &mut baru);
            }
        }
        for t in &prog.terapan {
            self.catat_terapan(&t.nama, &t.dasar, t.isi.clone(), &mut baru);
        }
        while let Some(n) = baru.pop() {
            self.isi_terapan(n, &mut baru);
        }
    }

    /// `Kotak<T>` di dalam deklarasi `Kotak` sendiri; `None` bila tidak
    /// generik.
    pub(super) fn tipe_sendiri(&self, nama: &str, param: &[String]) -> Option<Ty> {
        (!param.is_empty()).then(|| Ty::Terap(nama.to_string(), isi_sendiri(param)))
    }

    /// Tipe generik asal sebuah tipe terapan, atau namanya sendiri.
    pub(super) fn dasar_tipe<'a>(&'a self, nama: &'a str) -> &'a str {
        self.pabrik.terap.get(nama).map_or(nama, |(d, _)| d)
    }

    /// Mengapa tipe terapan `nama` tidak dapat dipakai.
    pub(super) fn alasan_terapan(&self, nama: &str) -> Option<String> {
        let (dasar, isi) = self.pabrik.terap.get(nama)?;
        if self.pabrik.bersiklus {
            return None;
        }
        let memo = || {
            let m = self.pabrik.alasan.lock();
            m.unwrap_or_else(|e| e.into_inner())
        };
        if let Some(a) = memo().get(nama) {
            return a.clone();
        }
        memo().insert(nama.to_string(), None);
        let alasan = isi.iter().find_map(|t| self.alasan_isi(t)).or_else(|| {
            let alasan = self.alasan_medan(nama, dasar)?;
            // Bila definisinya sendiri sudah salah, itu dilaporkan di sana.
            let sendiri = self.nama_sendiri(dasar);
            let definisi = nama == sendiri || self.alasan_terapan(&sendiri).is_some();
            Some(if definisi {
                SEBUTAN_GALAT.into()
            } else {
                alasan
            })
        });
        memo().insert(nama.to_string(), alasan.clone());
        alasan
    }

    /// Mengapa medan atau muatan tipe terapan `nama` membuatnya tidak dapat
    /// dipakai.
    fn alasan_medan(&self, nama: &str, dasar: &str) -> Option<String> {
        let salah = |(m, t): (String, &Ty)| {
            if t.ada(&|t| *t == Ty::Galat) {
                return Some(format!("{m} di `{dasar}` memuat tipe yang terus membesar"));
            }
            let sebab = self.alasan_tipe(t)?;
            // Hanya medan terdalam yang disebut. Rantai tipe dapat sangat
            // panjang, dan jalur ke sana tidak membantu.
            let akibat = |t: &Ty| matches!(t, Ty::Nama(n) if self.alasan_terapan(n).is_some());
            Some(match t.ada(&akibat) {
                true => sebab,
                false => format!("{m} di `{dasar}`: {sebab}"),
            })
        };
        let alasan = if let Some(s) = self.struk.get(nama) {
            let mut medan = s.medan.iter();
            medan.find_map(|(n, t)| salah((format!("medan `{n}`"), t)))
        } else {
            let e = self.enumerasi.get(nama)?;
            let muatan = e.varian.iter().zip(&e.muatan);
            let mut muatan = muatan.flat_map(|(v, m)| m.iter().map(move |t| (v, t)));
            muatan.find_map(|(v, t)| salah((format!("muatan varian `{v}`"), t)))
        };
        alasan.or_else(|| self.alasan_ukuran(&Ty::Nama(nama.to_string())))
    }

    /// Nama tipe generik `dasar` dengan parameternya sendiri sebagai isi, atau
    /// `dasar` sendiri bila tidak generik.
    pub(super) fn nama_sendiri(&self, dasar: &str) -> String {
        let struk = self.struk.get(dasar).map(|s| &s.generik);
        let param = struk.or_else(|| self.enumerasi.get(dasar).map(|e| &e.generik));
        match param {
            Some(p) if !p.is_empty() => Ty::nama_terap(dasar, &isi_sendiri(p)),
            _ => dasar.to_string(),
        }
    }

    /// Mengapa parameter tipe tidak dapat diisi `t`.
    fn alasan_isi(&self, t: &Ty) -> Option<String> {
        if mengandung_pinjaman(t) {
            return Some(format!(
                "parameter tipe tidak dapat diisi `{}`, karena nilainya hanya meminjam",
                t.sebutan()
            ));
        }
        if *t == Ty::Kosong {
            return Some("parameter tipe tidak dapat diisi `kosong`".into());
        }
        self.alasan_tipe(t)
    }

    /// Laporkan parameter tipe yang tidak pernah dapat disimpulkan karena tidak
    /// disebut di `pemakaian`.
    pub(super) fn periksa_param_tipe(
        &mut self,
        berkas: &str,
        nama: &str,
        param: &[ParamTipe],
        pemakaian: &[&Ty],
        di: &str,
    ) {
        // Nama yang salah tulis dilaporkan sendiri; isinya tidak ikut dibaca.
        let asing = |t: &Ty| matches!(t, Ty::Nama(n) if !self.dikenal(n));
        if pemakaian.iter().any(|t| t.ada(&asing)) {
            self.pabrik.rusak.insert(nama.to_string());
            return;
        }
        for p in param {
            let dipakai = |t: &&Ty| t.ada(&|t| matches!(t, Ty::Param(n) if *n == p.nama));
            if !pemakaian.iter().any(dipakai) {
                self.pabrik.rusak.insert(nama.to_string());
                self.galat(
                    berkas,
                    p.span,
                    format!("parameter tipe `{}` tidak dipakai di {di}", p.nama),
                    "E0410",
                );
            }
        }
    }

    /// Tipe-tipe di deklarasi generik `nama` dengan parameternya sendiri.
    pub(super) fn tipe_definisi(
        &mut self,
        berkas: &str,
        nama: &str,
        param: &[ParamTipe],
        tipe: &[(Span, &Ty)],
    ) -> Vec<Ty> {
        let param = nama_param(param);
        let isi = isi_sendiri(&param);
        let satu = |(span, t): &(Span, &Ty)| {
            let hasil = self.terapkan(t, &param, &isi);
            if hasil.ada(&|t| *t == Ty::Galat) && !self.pabrik.bersiklus {
                self.pabrik.rusak.insert(nama.to_string());
                let pesan = format!(
                    "tipe ini terlalu panjang (batas {NAMA_TERAP_MAKS} huruf beserta isinya)"
                );
                self.galat(berkas, *span, pesan, "E0408");
            }
            hasil
        };
        tipe.iter().map(satu).collect()
    }

    /// Periksa badan fungsi generik `f` untuk tipe apa pun.
    pub(super) fn periksa_definisi(&mut self, f: &Fungsi, berkas: &str, boleh_takaman: bool) {
        let nama = nama_param(&f.generik);
        let isi = isi_sendiri(&nama);
        let awal = self.diag.len();
        let salinan = f.salin_dengan(
            f.nama.clone(),
            &mut Salinan {
                s: self,
                nama: &nama,
                isi: &isi,
                geser: 0,
            },
        );
        self.periksa_fungsi(&salinan, berkas, boleh_takaman, false);
        if self.diag.len() > awal {
            self.pabrik.rusak.insert(f.nama.clone());
        }
        let baru = self.diag.iter_mut().skip(awal);
        for d in baru.filter(|d| d.saran.is_none() && d.pesan.contains(TANDA_PARAM)) {
            let saran = "parameter tipe dapat diisi tipe apa pun, jadi hanya dapat disalin, dibandingkan, dihitung, dan dicetak";
            d.saran = Some(saran.into());
        }
    }

    /// Buat dan periksa semua salinan fungsi yang diminta, termasuk yang
    /// diminta salinan lain.
    pub(super) fn buat_salinan(
        &mut self,
        fungsi: &[Fungsi],
        nama_berkas: &[String],
        berkas: &str,
        boleh_takaman: bool,
    ) -> Vec<Fungsi> {
        let mut hasil = Vec::new();
        let mut nomor = fungsi.iter().map(|f| f.nomor.1).max().unwrap_or(0);
        let mut indeks: HashMap<&str, usize> = HashMap::new();
        for (i, f) in fungsi.iter().enumerate() {
            if !f.generik.is_empty() {
                indeks.entry(&f.nama).or_insert(i);
            }
        }
        let mut dilapor: HashSet<(String, u32, u32)> = HashSet::new();
        while let Some(p) = self.pabrik.antre.pop_front() {
            let Some(f) = indeks.get(p.dasar.as_str()).map(|i| &fungsi[*i]) else {
                continue;
            };
            if self.pabrik.rusak.contains(&p.dasar) {
                continue;
            }
            let panjang = f.nomor.1 - f.nomor.0;
            if !self.bayar(u64::from(panjang) + 1, &p.dasar) {
                break;
            }
            let nama = nama_param(&f.generik);
            let salinan = f.salin_dengan(
                p.nama,
                &mut Salinan {
                    s: self,
                    nama: &nama,
                    isi: &p.isi,
                    geser: nomor - f.nomor.0,
                },
            );
            nomor += panjang;
            self.pabrik.asal = Some(p.asal.clone());
            let awal = self.diag.len();
            self.periksa_fungsi(&salinan, asal(&f.berkas, berkas), boleh_takaman, false);
            self.pabrik.asal = None;
            let galat = self.diag.split_off(awal.min(self.diag.len()));
            if self.pabrik.habis.is_some() {
                break;
            }
            let a = &p.asal;
            let letak = (a.berkas.clone(), a.span.baris, a.span.kol);
            if let Some(d) = galat.first().filter(|_| dilapor.insert(letak)) {
                let di = match nama_berkas.get(f.modul as usize) {
                    Some(b) if a.berkas != asal(&f.berkas, berkas) => format!(" ({b})"),
                    _ => String::new(),
                };
                let pesan = format!(
                    "`{}` tidak dapat dipakai untuk {}: {}",
                    a.fungsi, a.isi, d.pesan
                );
                let sebab = format!(
                    "sebabnya di baris {}{di}, di badan `{}`",
                    d.span.baris, p.dasar
                );
                let saran = match &d.saran {
                    Some(s) => format!("{sebab}; {s}"),
                    None => sebab,
                };
                self.diag
                    .push(Diagnostik::galat(&a.berkas, a.span, pesan, "E0412").saran(&saran));
            }
            hasil.push(salinan);
        }
        hasil
    }

    /// Fungsi generik yang tidak pernah dipanggil, dan pembersihan yang hanya
    /// perlu selama pemeriksaan.
    pub(super) fn tutup_generik(&mut self, prog: &Prog, fungsi: &[Fungsi]) {
        let dipakai: HashSet<&str> = {
            let nama = self
                .pabrik
                .diminta
                .keys()
                .filter(|n| !n.contains(TANDA_PARAM));
            nama.filter_map(|n| n.split('<').next()).collect()
        };
        let generik = fungsi.iter().filter(|f| !f.generik.is_empty());
        let sisa = generik.filter(|f| !dipakai.contains(f.nama.as_str()));
        self.generik_menganggur = sisa.map(|f| f.nama.clone()).collect();
        for s in prog.struk.iter().filter(|s| !s.generik.is_empty()) {
            self.struk.remove(&s.nama);
        }
        for e in prog.enumerasi.iter().filter(|e| !e.generik.is_empty()) {
            self.enumerasi.remove(&e.nama);
        }
        self.sig.retain(|_, s| s.generik.is_empty());
        self.struk.retain(|n, _| !n.contains(TANDA_PARAM));
        self.enumerasi.retain(|n, _| !n.contains(TANDA_PARAM));
        for d in &mut self.diag {
            for teks in std::iter::once(&mut d.pesan).chain(&mut d.saran) {
                if teks.contains(TANDA_PARAM) {
                    teks.retain(|c| c != TANDA_PARAM);
                }
            }
        }
    }
}

/// Menyalin fungsi generik dengan parameter tipe terisi.
struct Salinan<'a> {
    s: &'a mut Sema,
    nama: &'a [String],
    isi: &'a [Ty],
    /// Nomor ekspresi baru dikurangi nomor lamanya. Nomor yang sama (tujuan
    /// `t op= v`) tetap sama.
    geser: u32,
}

impl Penyalin for Salinan<'_> {
    fn nomor(&mut self, id: u32) -> u32 {
        id + self.geser
    }
    fn tipe(&mut self, t: &Ty) -> Ty {
        self.s.terapkan(t, self.nama, self.isi)
    }
    /// `0` yang di definisinya bertipe `T` mengikuti isi `T`, juga bila
    /// `pecah`: `ubah jumlah: T = 0` berlaku untuk semua angka.
    fn literal(&mut self, id: u32, v: i64) -> ExprKind {
        if let Some(Ty::Param(p)) = self.s.tipe.get(&id) {
            let i = self.nama.iter().position(|n| n == p);
            if i.is_some_and(|i| self.isi[i] == Ty::Pecah) {
                return ExprKind::Pecah(v as f64);
            }
        }
        ExprKind::Bil(v)
    }
}

/// Isi parameter tipe yang sedang disimpulkan di satu panggilan atau literal.
pub(super) struct Taksiran {
    nama: Vec<String>,
    isi: Vec<Option<Ty>>,
    /// Dari nilai lain yang tipenya terlihat, lalu dari tipe yang diharapkan
    /// konteksnya. Hanya petunjuk: yang memutuskan tipe nilainya sendiri.
    harap: Vec<Option<Ty>>,
    /// Ada nilai yang tidak cocok atau sudah salah, jadi parameter yang tetap
    /// kosong tidak perlu dilaporkan.
    meleset: bool,
    /// Argumen yang menentukan tiap parameter.
    oleh: Vec<Option<usize>>,
}

impl Taksiran {
    /// Tandai parameter yang baru terisi sebagai milik argumen `i`.
    fn tandai(&mut self, i: usize) {
        for (o, t) in self.oleh.iter_mut().zip(&self.isi) {
            if t.is_some() {
                o.get_or_insert(i);
            }
        }
    }

    /// "`T` = `bil` menurut argumen ke-1" untuk parameter di `pola` yang sudah
    /// diisi argumen lain.
    fn sebab(&self, pola: &Ty, i: usize) -> Option<String> {
        let mut semua = self.nama.iter().zip(&self.isi).zip(&self.oleh);
        semua.find_map(|((n, t), oleh)| {
            let oleh = oleh.filter(|o| *o != i)?;
            let ada = pola.ada(&|t| matches!(t, Ty::Param(p) if p == n));
            let t = t.as_ref().filter(|_| ada)?;
            let ke = oleh + 1;
            Some(format!("`{n}` = `{}` menurut argumen ke-{ke}", t.sebutan()))
        })
    }

    /// Isi semua parameter, dari `isi` lalu dari petunjuk bila `boleh_harap`.
    fn untuk(&self, t: &Ty, boleh_harap: bool) -> Option<Vec<Ty>> {
        let mut lengkap = true;
        let isi = (0..self.nama.len()).map(|i| {
            let ada = self.isi[i].as_ref();
            let ada = ada.or(self.harap[i].as_ref().filter(|_| boleh_harap));
            ada.cloned().unwrap_or_else(|| {
                let ini = |t: &Ty| matches!(t, Ty::Param(n) if *n == self.nama[i]);
                lengkap &= !t.ada(&ini);
                Ty::Param(self.nama[i].clone())
            })
        });
        let isi = isi.collect();
        lengkap.then_some(isi)
    }

    /// Isi yang sudah diketahui; sisanya tetap disebut `T`.
    fn sejauh_ini(&self) -> Vec<Ty> {
        let satu = |(t, n): (&Option<Ty>, &String)| match t {
            Some(t) => t.clone(),
            None => Ty::Param(n.clone()),
        };
        self.isi.iter().zip(&self.nama).map(satu).collect()
    }
}

/// Tipe `a` ditentukan konteksnya, dan memeriksanya tidak memindahkan atau
/// meminjam apa pun: boleh diperiksa setelah argumen lain.
fn bebas(a: &Expr) -> bool {
    match &a.kind {
        ExprKind::Panggil { nama, args, .. } => {
            args.is_empty() && !nama_bawaan(nama) || a.ikut_konteks()
        }
        ExprKind::Varian { muatan: isi, .. } | ExprKind::ArrayLit(isi) => isi.iter().all(bebas),
        ExprKind::StrukLit { medan, .. } => medan.iter().all(|(_, m)| bebas(m)),
        ExprKind::Ulang { nilai, .. } => bebas(nilai),
        _ => a.literal_bulat(),
    }
}

impl Pemeriksa<'_> {
    /// Urutan memeriksa nilai: yang tipenya pasti dulu, menurut urutan
    /// ditulis; lalu yang mengikuti konteks; lalu nama fungsi generik, yang
    /// mengikuti tipe nilai lain. Closure paling akhir, juga saat berjalan,
    /// lihat [`urutan_nilai`].
    pub(super) fn urutan<'a>(
        &self,
        nilai: impl Iterator<Item = (&'a Expr, Option<&'a Ty>)>,
    ) -> Vec<usize> {
        let mut urut = [vec![], vec![], vec![], vec![]];
        for (i, (a, t)) in nilai.enumerate() {
            let k = match &a.kind {
                ExprKind::Closure(_) => 3,
                ExprKind::Var(n) if self.fungsi_generik(n) => 2,
                _ => (t.is_some_and(berparam) && bebas(a)) as usize,
            };
            urut[k].push(i);
        }
        urut.concat()
    }

    /// Mulai menyimpulkan parameter `nama` sebuah deklarasi yang memberi
    /// `hasil` dari `nilai`, di tempat yang mengharapkan `harap`.
    pub(super) fn taksiran<'a>(
        &mut self,
        nama: &[String],
        hasil: &Ty,
        harap: Option<&Ty>,
        nilai: impl Iterator<Item = (&'a Expr, Option<&'a Ty>)>,
    ) -> Taksiran {
        let mut petunjuk = self.petunjuk(nama, nilai);
        for t in petunjuk.iter_mut().flatten() {
            *t = self.s.terapkan(t, &[], &[]);
        }
        if let Some(h) = harap {
            self.cocokkan(hasil, h, nama, &mut petunjuk);
        }
        for p in &mut petunjuk {
            *p = p.take().filter(|t| !mengandung_pinjaman(t));
        }
        Taksiran {
            nama: nama.to_vec(),
            isi: vec![None; nama.len()],
            harap: petunjuk,
            meleset: false,
            oleh: vec![None; nama.len()],
        }
    }

    /// Tipe `e` sejauh terlihat tanpa memeriksanya, dengan pinjaman dibaca
    /// isinya. Hanya petunjuk untuk nilai lain yang tipenya bebas, mis. `1` di
    /// `maks(jika k { 1 } lain { 2 }, x)`.
    pub(super) fn sekilas(&self, e: &Expr) -> Option<Ty> {
        Some(match &e.kind {
            ExprKind::Pecah(_) => Ty::Pecah,
            ExprKind::Var(n) => match self.tipe_terlihat(n)? {
                Ty::Ref { dalam, .. } => (**dalam).clone(),
                t => t.clone(),
            },
            ExprKind::Sebagai { ty, .. } => ty.clone(),
            ExprKind::Uner(UnOp::Neg, a) => self.sekilas(a)?,
            ExprKind::Biner(
                BinOp::Tambah | BinOp::Kurang | BinOp::Kali | BinOp::Bagi | BinOp::Sisa,
                a,
                b,
            ) => self.sekilas(a).or_else(|| self.sekilas(b))?,
            ExprKind::Medan { dasar, nama } => {
                let t = self.sekilas(dasar)?;
                let (Ty::Nama(n) | Ty::Terap(n, _)) = &t else {
                    return None;
                };
                let s = self.s.struk.get(n)?;
                let medan = &s.medan[*s.indeks.get(nama)?].1;
                match t {
                    Ty::Terap(_, isi) => ganti_sekilas(medan, &s.generik, &isi)?,
                    _ => medan.clone(),
                }
            }
            ExprKind::ArrayLit(isi) => {
                let elemen = isi.iter().find_map(|x| self.sekilas(x))?;
                Ty::Array(Box::new(elemen), isi.len())
            }
            ExprKind::Ulang { nilai, n } => Ty::Array(Box::new(self.sekilas(nilai)?), *n),
            ExprKind::Panggil { nama, args, lokal } => {
                let lokal = lokal.as_deref().and_then(|n| self.tipe_terlihat(n));
                if let Some(Ty::Fungsi(f)) = lokal {
                    return Some(f.hasil.clone());
                }
                let sig = self.s.sig.get(nama)?;
                let nilai = args.iter().zip(sig.params.iter().map(Some));
                self.sekilas_terap(&sig.generik, &sig.hasil, nilai)?
            }
            ExprKind::StrukLit { nama, medan } => {
                let s = self.s.struk.get(nama)?;
                let tipe = |mn: &String| s.indeks.get(mn).map(|i| &s.medan[*i].1);
                let nilai = medan.iter().map(|(mn, mv)| (mv, tipe(mn)));
                let sendiri = self.s.tipe_sendiri(nama, &s.generik);
                let hasil = sendiri.unwrap_or(Ty::Nama(nama.clone()));
                self.sekilas_terap(&s.generik, &hasil, nilai)?
            }
            _ => return None,
        })
    }

    /// Seperti [`Self::sekilas`], untuk nilai bertipe `hasil` yang parameter
    /// tipenya mengikuti `nilai`. Tipe terapannya belum terdaftar.
    fn sekilas_terap<'a>(
        &self,
        param: &[String],
        hasil: &Ty,
        nilai: impl Iterator<Item = (&'a Expr, Option<&'a Ty>)>,
    ) -> Option<Ty> {
        if param.is_empty() {
            return Some(hasil.clone());
        }
        let isi = self.petunjuk(param, nilai);
        ganti_sekilas(hasil, param, &isi.into_iter().collect::<Option<Vec<_>>>()?)
    }

    /// Isi parameter `nama` sejauh terlihat dari `nilai`.
    fn petunjuk<'a>(
        &self,
        nama: &[String],
        nilai: impl Iterator<Item = (&'a Expr, Option<&'a Ty>)>,
    ) -> Vec<Option<Ty>> {
        let mut isi = vec![None; nama.len()];
        for (a, pola) in nilai {
            if let Some(p) = pola.filter(|p| berparam(p)) {
                if let Some(t) = self.sekilas(a) {
                    self.cocokkan(p, &t, nama, &mut isi);
                }
            }
        }
        isi
    }

    /// Isi parameter yang masih kosong supaya `pola` menjadi `nyata`.
    fn cocokkan(&self, pola: &Ty, nyata: &Ty, nama: &[String], isi: &mut [Option<Ty>]) -> bool {
        match (pola, nyata) {
            (_, Ty::Galat) => false,
            (Ty::Param(p), t) => match nama.iter().position(|n| n == p) {
                Some(i) => {
                    isi[i].get_or_insert_with(|| t.clone());
                    true
                }
                None => pola == nyata,
            },
            (Ty::Terap(d, a), Ty::Nama(n)) => match self.s.pabrik.terap.get(n) {
                Some((dasar, b)) if dasar == d => {
                    a.iter().zip(b).all(|(a, b)| self.cocokkan(a, b, nama, isi))
                }
                _ => false,
            },
            (Ty::Terap(d, a), Ty::Terap(e, b)) if d == e => {
                a.iter().zip(b).all(|(a, b)| self.cocokkan(a, b, nama, isi))
            }
            (Ty::Irisan(a), Ty::Irisan(b) | Ty::Array(b, _))
            | (Ty::Array(a, _), Ty::Array(b, _))
            | (Ty::Daftar(a), Ty::Daftar(b))
            | (Ty::Himpunan(a), Ty::Himpunan(b))
            | (Ty::Ref { dalam: a, .. }, Ty::Ref { dalam: b, .. }) => {
                self.cocokkan(a, b, nama, isi)
            }
            (Ty::Peta(ka, va), Ty::Peta(kb, vb)) => {
                self.cocokkan(ka, kb, nama, isi) && self.cocokkan(va, vb, nama, isi)
            }
            (Ty::Fungsi(a), Ty::Fungsi(b)) if a.params.len() == b.params.len() => {
                let isi_a = a.params.iter().chain([&a.hasil]);
                let isi_b = b.params.iter().chain([&b.hasil]);
                let mut pasangan = isi_a.zip(isi_b);
                pasangan.all(|(a, b)| self.cocokkan(a, b, nama, isi))
            }
            // `&d` untuk parameter irisan, lihat `pinjaman_jadi_irisan`.
            (Ty::Irisan(a), Ty::Ref { dalam, .. }) => match &**dalam {
                Ty::Daftar(b) | Ty::Irisan(b) | Ty::Array(b, _) => self.cocokkan(a, b, nama, isi),
                _ => false,
            },
            _ => pola == nyata,
        }
    }

    /// Periksa `a` untuk tempat bertipe `pola`, sambil menyimpulkan
    /// parameternya. Kembaliannya tipe `a` dan tipe tempat itu.
    pub(super) fn taksir(&mut self, a: &Expr, pola: &Ty, tk: &mut Taksiran) -> (Ty, Ty) {
        let fungsi = match pola {
            Ty::Fungsi(f) => self.taksir_fungsi(a, f, tk),
            _ => None,
        };
        let t = match tk.untuk(pola, true) {
            _ if fungsi.is_some() => fungsi.unwrap_or(Ty::Galat),
            Some(isi) => {
                let harap = self.s.terapkan(pola, &tk.nama, &isi);
                self.eks(a, Some(&harap))
            }
            // Tidak ada yang dapat dipelajari dari `daftar()`; bila tidak
            // tertolong argumen lain, `simpulkan` yang melaporkannya.
            None if a.wadah_kosong() => Ty::Galat,
            None => match self.eks(a, None) {
                t if matches!(pola, Ty::Ref { .. } | Ty::Irisan(_)) => t,
                t => self.sebagai_nilai(a, t),
            },
        };
        let nama = std::mem::take(&mut tk.nama);
        let kosong = a.wadah_kosong();
        tk.meleset |= !self.cocokkan(pola, &t, &nama, &mut tk.isi) && !kosong;
        tk.nama = nama;
        let isi = tk.sejauh_ini();
        (t, self.s.terapkan(pola, &tk.nama, &isi))
    }

    /// Isi semua parameter setelah semua nilai diperiksa. `None` bila ada yang
    /// tidak dapat ditentukan (sudah dilaporkan). `hasil` adalah tipe nilai
    /// yang dibuat dan `nilai` tipe bagian-bagiannya, untuk contoh di pesan
    /// galatnya.
    pub(super) fn simpulkan(
        &mut self,
        span: Span,
        apa: &str,
        (hasil, nilai): (&Ty, &[Ty]),
        tk: Taksiran,
    ) -> Option<Vec<Ty>> {
        let mut isi = Vec::with_capacity(tk.nama.len());
        for (i, n) in tk.nama.iter().enumerate() {
            match tk.isi[i].as_ref().or(tk.harap[i].as_ref()) {
                Some(Ty::Galat) => return None,
                Some(t) => isi.push(t.clone()),
                None => {
                    if !tk.meleset {
                        let pesan = format!("`{n}` pada `{apa}` tidak dapat disimpulkan");
                        let ini = |t: &Ty| matches!(t, Ty::Param(p) if p == n);
                        let (awal, tipe) = match nilai.iter().find(|t| t.ada(&ini)) {
                            Some(t) if !hasil.ada(&ini) => ("simpan argumennya dulu", t),
                            _ => ("sebut tipenya", hasil),
                        };
                        let contoh = |t: &Option<Ty>| t.clone().unwrap_or(Ty::Bil);
                        let contoh: Vec<Ty> = tk.isi.iter().map(contoh).collect();
                        let contoh = self.s.terapkan(tipe, &tk.nama, &contoh).sebutan();
                        let saran = format!("{awal}, mis. `tetap x: {contoh} = …`");
                        self.galat_saran(span, pesan, "E0411", saran);
                    }
                    return None;
                }
            }
        }
        Some(isi)
    }

    /// Tipe terapan `dasar<isi>` untuk nilai yang dibuat di `span`.
    pub(super) fn tipe_terapan(
        &mut self,
        span: Span,
        dasar: &str,
        nama: &[String],
        isi: &[Ty],
    ) -> Ty {
        let t = Ty::Terap(dasar.to_string(), isi_sendiri(nama));
        let hasil = self.s.terapkan(&t, nama, isi);
        if hasil == Ty::Galat {
            self.tolak_panjang(span, dasar);
        } else if let Some(a) = self.s.alasan_tipe(&hasil) {
            let pesan = format!("tipe `{}` tidak dapat dipakai: {a}", hasil.sebutan());
            self.galat(span, pesan, "E0412");
            return Ty::Galat;
        }
        hasil
    }

    fn tolak_panjang(&mut self, span: Span, nama: &str) {
        let pesan = format!("`{nama}<…>` di sini melebihi batas panjang {NAMA_TERAP_MAKS} huruf");
        let saran = "tipe yang terus membesar biasanya berasal dari fungsi yang memanggil dirinya dengan tipe baru";
        self.galat_saran(span, pesan, "E0408", saran.into());
    }

    /// Panggilan fungsi generik `nama`; banyaknya argumen sudah diperiksa.
    pub(super) fn panggil_generik(
        &mut self,
        e: &Expr,
        nama: &str,
        sig: &Sig,
        args: &[Expr],
        harap: Option<&Ty>,
    ) -> Ty {
        let nilai = || args.iter().zip(sig.params.iter().map(Some));
        let mut tk = self.taksiran(&sig.generik, &sig.hasil, harap, nilai());
        for i in self.urutan(nilai()) {
            let (a, pola) = (&args[i], &sig.params[i]);
            let simpan = std::mem::take(&mut self.ctx.jangan_pindah);
            let (t, p) = self.taksir(a, pola, &mut tk);
            self.ctx.jangan_pindah = simpan;
            tk.tandai(i);
            let awal = self.s.diag.len();
            self.argumen_masuk(nama, i, a, &t, &p, &sig.hasil);
            if let Some(d) = self.s.diag.get_mut(awal).filter(|d| d.saran.is_none()) {
                d.saran = tk.sebab(pola, i).filter(|_| d.kode == "E0355");
            }
        }
        if self.s.pabrik.rusak.contains(nama) {
            return Ty::Galat;
        }
        let Some(isi) = self.simpulkan(e.span, nama, (&sig.hasil, &sig.params), tk) else {
            return Ty::Galat;
        };
        let salinan = Ty::nama_terap(nama, &isi);
        let hasil = self.s.terapkan(&sig.hasil, &sig.generik, &isi);
        if salinan.len() > NAMA_TERAP_MAKS || hasil == Ty::Galat {
            self.tolak_panjang(e.span, nama);
            return Ty::Galat;
        }
        if !self.minta(e.span, nama, &salinan, sig, isi, &hasil) {
            return Ty::Galat;
        }
        if !self.probe_pindah {
            self.s.panggil.insert(e.id, Panggilan::Fungsi(salinan));
        }
        hasil
    }

    /// Closure atau nama fungsi generik `a` untuk parameter bertipe fungsi
    /// `pola`, dengan tipe yang sudah tersimpulkan sejauh ini. `None` bila `a`
    /// bukan keduanya.
    fn taksir_fungsi(&mut self, a: &Expr, pola: &TipeFungsi, tk: &Taksiran) -> Option<Ty> {
        let generik = match &a.kind {
            ExprKind::Closure(_) => false,
            ExprKind::Var(n) if self.fungsi_generik(n) => true,
            _ => return None,
        };
        let mut satu = |t: &Ty| {
            let isi = tk.untuk(t, true)?;
            Some(self.s.terapkan(t, &tk.nama, &isi))
        };
        let harap = HarapFungsi {
            pegang: pola.pegang,
            params: pola.params.iter().map(&mut satu).collect(),
            hasil: satu(&pola.hasil),
        };
        Some(match &a.kind {
            ExprKind::Closure(c) => self.closure(a, c, Some(harap)),
            ExprKind::Var(n) if generik => {
                let t = self.nilai_fungsi(a, n, Some(harap));
                self.catat_tipe(a.id, t.clone());
                t
            }
            _ => return None,
        })
    }

    /// Salinan fungsi generik `nama` yang dipakai sebagai nilai di `e`: nama,
    /// parameter, dan hasilnya. `None` bila tipenya tidak dapat ditentukan
    /// (sudah dilaporkan).
    pub(super) fn salinan_nilai(
        &mut self,
        e: &Expr,
        nama: &str,
        sig: &Sig,
        harap: Option<HarapFungsi>,
    ) -> Option<(String, Vec<Ty>, Ty)> {
        let mut isi = vec![None; sig.generik.len()];
        if let Some(h) = harap.filter(|h| h.params.len() == sig.params.len()) {
            let pola = sig.params.iter().chain([&sig.hasil]);
            for (p, t) in pola.zip(h.params.iter().chain([&h.hasil])) {
                if let Some(t) = t {
                    self.cocokkan(p, t, &sig.generik, &mut isi);
                }
            }
        }
        if self.s.pabrik.rusak.contains(nama) {
            return None;
        }
        let tk = Taksiran {
            nama: sig.generik.clone(),
            harap: vec![None; isi.len()],
            oleh: vec![None; isi.len()],
            meleset: false,
            isi,
        };
        let sendiri = Ty::Fungsi(Box::new(TipeFungsi {
            pegang: Pegang::Milik,
            params: sig.params.clone(),
            hasil: sig.hasil.clone(),
        }));
        let isi = self.simpulkan(e.span, nama, (&sendiri, &[]), tk)?;
        let salinan = Ty::nama_terap(nama, &isi);
        let Ty::Fungsi(t) = self.s.terapkan(&sendiri, &sig.generik, &isi) else {
            return None;
        };
        if salinan.len() > NAMA_TERAP_MAKS || t.hasil == Ty::Galat {
            self.tolak_panjang(e.span, nama);
            return None;
        }
        let sah = self.minta(e.span, nama, &salinan, sig, isi, &t.hasil);
        sah.then_some((salinan, t.params, t.hasil))
    }

    /// Minta salinan fungsi `nama` dengan `isi`. `false` bila tidak dapat
    /// dibuat (dilaporkan sekali).
    fn minta(
        &mut self,
        span: Span,
        nama: &str,
        salinan: &str,
        sig: &Sig,
        isi: Vec<Ty>,
        hasil: &Ty,
    ) -> bool {
        if let Some(sah) = self.s.pabrik.diminta.get(salinan) {
            return *sah;
        }
        let params: Vec<Ty> = sig
            .params
            .iter()
            .map(|p| self.s.terapkan(p, &sig.generik, &isi))
            .collect();
        let alasan = isi.iter().find_map(|t| self.s.alasan_isi(t));
        let tipe = || params.iter().chain(std::iter::once(hasil));
        let alasan = alasan.or_else(|| tipe().find_map(|t| self.s.alasan_tipe(t)));
        let sebutan = sebutan_isi(&sig.generik, &isi);
        if let Some(a) = &alasan {
            if self.probe_pindah {
                return false;
            }
            let pesan = format!("`{nama}` tidak dapat dipakai untuk {sebutan}: {a}");
            self.galat(span, pesan, "E0412");
        }
        let sah = alasan.is_none();
        self.s.pabrik.diminta.insert(salinan.to_string(), sah);
        if !sah || salinan.contains(TANDA_PARAM) {
            return sah;
        }
        let baru = Sig {
            params,
            hasil: hasil.clone(),
            luar: false,
            lemma: false,
            generik: Vec::new(),
        };
        self.s.sig.insert(salinan.to_string(), baru);
        let asal = self.s.pabrik.asal.clone().unwrap_or_else(|| {
            Arc::new(Asal {
                berkas: self.berkas.to_string(),
                span,
                fungsi: nama.to_string(),
                isi: sebutan,
            })
        });
        self.s.pabrik.antre.push_back(Permintaan {
            nama: salinan.to_string(),
            dasar: nama.to_string(),
            isi,
            asal,
        });
        true
    }
}
