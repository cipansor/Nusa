//! Pola `kasus`: menerjemahkan semua kasus satu `cocok` menjadi satu pohon
//! keputusan yang dipakai pemeriksa, penafsir, dan pembangkit kode bersama.
//!
//! Tiap simpul menguji satu tempat di dalam nilainya, dan tempat yang sama
//! tidak pernah diuji dua kali di satu jalur. Pohon itu sekaligus menjawab
//! dua pertanyaan: jalur yang tidak sampai ke kasus mana pun berarti ada nilai
//! yang belum ditangani, dan kasus yang tidak dicapai jalur mana pun tidak
//! berguna.
//!
//! Memeriksa kelengkapan pola secara umum tidak dapat dilakukan dalam waktu
//! polinomial: beberapa puluh kasus yang saling tumpang tindih dapat menuntut
//! jutaan simpul. Karena itu pembangunannya dibatasi anggaran yang sebanding
//! dengan ukuran polanya, dan `cocok` yang melampauinya ditolak.

use super::ekspresi::{nilai_muat, sebutan_muatan};
use super::*;
use std::collections::hash_map::Entry;

/// Pekerjaan yang boleh dihabiskan satu `cocok` untuk tiap polanya, dan
/// tambahannya bila polanya saling tumpang tindih. Setiap baris yang disalin ke
/// sebuah cabang dihitung satu.
const ANGGARAN_PER_POLA: usize = 32;
const ANGGARAN_DASAR: usize = 1 << 16;
/// Seluruh tambahan itu di satu program, supaya ribuan `cocok` yang rumit tidak
/// menghasilkan kode yang ratusan kali lipat sumbernya.
pub(super) const ANGGARAN_PROGRAM: usize = 1 << 20;

/// Contoh nilai yang belum ditangani, paling banyak sekian di satu pesan.
const CONTOH_MAKS: usize = 8;
/// Panjang satu contoh, dan jumlah muatan yang ditulis per varian.
const PANJANG_CONTOH: usize = 80;
const MUATAN_CONTOH: usize = 6;

/// Yang dituntut sebuah pola dari satu tempat.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Uji {
    /// Varian ke-sekian.
    Varian(u32),
    /// Bilangan bulat atau `huruf`.
    Bulat(i64),
    Log(bool),
    Teks(Arc<str>),
}

/// Tempat di dalam nilai yang dicocokkan. Yang ke-0 nilai itu sendiri.
#[derive(Clone, Debug)]
pub struct TempatPola {
    pub asal: Option<AsalTempat>,
    pub ty: Ty,
}

/// Muatan ke-`muatan` milik varian ke-`varian` yang ada di `tempat`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AsalTempat {
    pub tempat: u32,
    pub varian: u32,
    pub muatan: u32,
}

/// Kelanjutan sebuah uji.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tuju {
    Simpul(u32),
    Kasus(u32),
    Lainnya,
}

#[derive(Clone, Debug)]
pub struct Simpul {
    pub tempat: u32,
    pub cabang: Vec<(Uji, Tuju)>,
    /// Untuk nilai di luar `cabang`; `None` bila `cabang` sudah mencakup
    /// semuanya.
    pub lain: Option<Tuju>,
}

/// Pohon keputusan satu `cocok`. Induk selalu mendahului anaknya, baik di
/// `tempat` maupun di `simpul`.
#[derive(Clone, Debug)]
pub struct PohonCocok {
    pub tempat: Vec<TempatPola>,
    pub simpul: Vec<Simpul>,
    pub akar: Tuju,
    /// Nama yang diikat tiap kasus beserta tempat isinya.
    pub ikat: Vec<Vec<(String, u32)>>,
    /// Tuntutan tiap kasus, dari luar ke dalam dan dari kiri ke kanan. Yang
    /// pertama selalu tentang nilai itu sendiri.
    pub uji: Vec<Vec<(u32, Uji)>>,
}

/// Kasus yang masih mungkin cocok di satu titik pohon. Uji sebelum `kursor`
/// sudah pasti terpenuhi di sana.
#[derive(Clone, Copy)]
struct Baris {
    kasus: u32,
    kursor: u32,
}

/// Titik pohon yang belum dibangun.
struct Kerja {
    baris: Vec<Baris>,
    /// Simpul induk dan cabangnya (`None`: cabang `lain`).
    dari: Option<(u32, Option<u32>)>,
    /// Banyaknya simpul di jalur menuju titik ini.
    dalam: usize,
}

/// Nilai yang belum ditangani kasus mana pun.
#[derive(Default)]
struct Kurang {
    contoh: Vec<String>,
    jumlah: usize,
    /// Semuanya varian dari nilai yang dicocokkan itu sendiri.
    varian_saja: bool,
}

/// Hasil menerjemahkan semua kasus satu `cocok`.
pub(super) struct Terjemahan {
    pub(super) pohon: PohonCocok,
    /// Ada kasus yang polanya sendiri salah, jadi kelengkapannya tidak dinilai.
    rusak: Vec<bool>,
    /// Nama di pola yang salah. Tetap dideklarasikan, supaya pemakaiannya
    /// tidak dilaporkan lagi.
    pub(super) nama_rusak: Vec<Vec<String>>,
    cari_tempat: HashMap<AsalTempat, u32>,
}

impl Terjemahan {
    fn tempat(&mut self, asal: AsalTempat, ty: &Ty) -> u32 {
        match self.cari_tempat.entry(asal) {
            Entry::Occupied(e) => *e.get(),
            Entry::Vacant(e) => {
                let i = self.pohon.tempat.len() as u32;
                self.pohon.tempat.push(TempatPola {
                    asal: Some(asal),
                    ty: ty.clone(),
                });
                *e.insert(i)
            }
        }
    }
}

fn nama_dalam(p: &Pola, hasil: &mut Vec<String>) {
    match &p.jenis {
        JenisPola::Nama(n) => hasil.push(n.clone()),
        JenisPola::Varian { isi, .. } => isi.iter().for_each(|p| nama_dalam(p, hasil)),
        _ => {}
    }
}

/// Tipe yang isinya dapat dibandingkan dengan literal.
fn berliteral(t: &Ty) -> bool {
    matches!(
        t,
        Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Nat | Ty::Nat8 | Ty::Huruf | Ty::Log | Ty::Teks
    )
}

impl Pemeriksa<'_> {
    /// `cocok` dapat memilih kasus menurut isi `t`.
    pub(super) fn dapat_dicocokkan(&self, t: &Ty) -> bool {
        berliteral(t) || matches!(t, Ty::Nama(n) if self.s.enumerasi.contains_key(n))
    }

    /// Terjemahkan semua `kasus` atas nilai bertipe `ty`, laporkan yang salah,
    /// yang tidak pernah tercapai, dan nilai yang belum ditangani.
    pub(super) fn terjemahkan_pola(
        &mut self,
        ty: &Ty,
        kasus: &[Kasus],
        lainnya: bool,
        span: Span,
    ) -> Terjemahan {
        let mut t = Terjemahan {
            pohon: PohonCocok {
                tempat: vec![TempatPola {
                    asal: None,
                    ty: ty.clone(),
                }],
                simpul: Vec::new(),
                akar: Tuju::Lainnya,
                ikat: Vec::with_capacity(kasus.len()),
                uji: Vec::with_capacity(kasus.len()),
            },
            rusak: Vec::with_capacity(kasus.len()),
            nama_rusak: Vec::with_capacity(kasus.len()),
            cari_tempat: HashMap::new(),
        };
        for k in kasus {
            t.pohon.ikat.push(Vec::new());
            t.nama_rusak.push(Vec::new());
            t.pohon.uji.push(Vec::new());
            let sah = self.uraikan(&mut t, &k.pola, 0);
            if let (false, JenisPola::Nama(n), Some(l)) =
                (sah, &k.pola.jenis, t.nama_rusak.last_mut())
            {
                l.push(n.clone());
            }
            t.rusak.push(!sah);
        }
        let mut p = Pembangun::baru(self.s, &t, lainnya);
        let selesai = p.bangun();
        // Yang belum terpakai dari anggaran per polanya tidak ditabung.
        let tambahan = p.tambahan - p.anggaran.min(p.tambahan);
        let (simpul, akar, tercapai, kurang) = (p.simpul, p.akar, p.tercapai, p.kurang);
        self.s.sisa_pola -= tambahan;
        if !selesai {
            self.galat_saran(
                span,
                "pola-pola `cocok` ini terlalu saling tumpang tindih untuk diperiksa dalam waktu wajar".into(),
                "E0406",
                "pecah menjadi beberapa `cocok`: cocokkan variannya dulu, lalu muatannya di dalam tiap kasus".into(),
            );
            return t;
        }
        for (i, k) in kasus.iter().enumerate() {
            if tercapai[i] || t.rusak[i] {
                continue;
            }
            self.galat(
                k.span,
                "`kasus` ini tidak pernah tercapai: semua nilainya sudah ditangani `kasus` sebelumnya".into(),
                "E0381",
            );
        }
        if kurang.jumlah > 0 && !t.rusak.contains(&true) {
            self.laporkan_kurang(ty, kurang, span);
        }
        t.pohon.simpul = simpul;
        t.pohon.akar = akar;
        t
    }

    fn laporkan_kurang(&mut self, ty: &Ty, mut k: Kurang, span: Span) {
        if berliteral(ty) && (*ty != Ty::Log || k.contoh == ["_"]) {
            self.galat_saran(
                span,
                format!("`cocok` belum menangani semua nilai `{}`", ty.sebutan()),
                "E0382",
                "tambahkan `lainnya { … }` untuk nilai selebihnya".into(),
            );
            return;
        }
        let sisa = k.jumlah - k.contoh.len();
        if !k.varian_saja {
            k.contoh.iter_mut().for_each(|c| *c = format!("`{c}`"));
        }
        if sisa > 0 {
            k.contoh.push(format!("… ({sisa} lagi)"));
        }
        let apa = if k.varian_saja { " varian" } else { "" };
        self.galat(
            span,
            format!("`cocok` belum menangani{apa}: {}", k.contoh.join(", ")),
            "E0382",
        );
    }

    /// Catat tuntutan dan ikatan `p` atas `tempat` untuk kasus terakhir.
    /// `false` bila polanya salah (sudah dilaporkan).
    fn uraikan(&mut self, t: &mut Terjemahan, p: &Pola, tempat: u32) -> bool {
        let ty = t.pohon.tempat[tempat as usize].ty.clone();
        let info = match &ty {
            Ty::Nama(n) => self.s.enumerasi.get(n).cloned(),
            _ => None,
        };
        let (enumerasi, nama, isi): (Option<&str>, &str, &[Pola]) = match &p.jenis {
            JenisPola::Abai => return tempat != 0 || self.tolak_menyeluruh(p, "_"),
            JenisPola::Varian {
                enumerasi,
                nama,
                isi,
            } => (enumerasi.as_deref(), nama, isi),
            JenisPola::Nama(n) => {
                let varian = info.as_ref().is_some_and(|e| {
                    // Nama berhuruf besar yang bukan varian hampir pasti salah
                    // ketik; sebagai ikatan ia menelan semua nilai.
                    tempat == 0
                        || e.posisi(n).is_some()
                        || n.chars().next().is_some_and(char::is_uppercase)
                });
                if !varian {
                    if tempat == 0 {
                        return self.tolak_menyeluruh(p, n);
                    }
                    if let Some(l) = t.pohon.ikat.last_mut() {
                        l.push((n.clone(), tempat));
                    }
                    return true;
                }
                (None, n, &[])
            }
            lain => {
                let Some(uji) = self.uji_literal(lain, &ty, p.span) else {
                    return false;
                };
                if let Some(l) = t.pohon.uji.last_mut() {
                    l.push((tempat, uji));
                }
                return true;
            }
        };
        let varian = (enumerasi, nama);
        self.uraikan_varian(t, p, tempat, (&ty, info.as_deref()), varian, isi)
            .unwrap_or_else(|| {
                if let Some(l) = t.nama_rusak.last_mut() {
                    isi.iter().for_each(|p| nama_dalam(p, l));
                }
                false
            })
    }

    /// `None` bila varian ini sendiri salah, jadi muatannya tidak diperiksa.
    fn uraikan_varian(
        &mut self,
        t: &mut Terjemahan,
        p: &Pola,
        tempat: u32,
        (ty, info): (&Ty, Option<&EnumInfo>),
        (enumerasi, nama): (Option<&str>, &str),
        isi: &[Pola],
    ) -> Option<bool> {
        let Some(info) = info else {
            self.galat(
                p.span,
                format!(
                    "`{nama}` ditulis seperti varian, padahal isinya `{}`, bukan enumerasi",
                    ty.sebutan()
                ),
                "E0405",
            );
            return None;
        };
        // `Mungkin::Ada(x)` cocok dengan `Mungkin<bil>`.
        let sama = |e: &&str| matches!(ty, Ty::Nama(n) if n == e || self.s.dasar_tipe(n) == *e);
        if let Some(e) = enumerasi.filter(|e| !sama(e)) {
            self.galat(
                p.span,
                format!(
                    "pola ini varian `{e}`, sedangkan nilainya `{}`",
                    ty.sebutan()
                ),
                "E0405",
            );
            return None;
        }
        let Some(posisi) = info.posisi(nama) else {
            let pesan = format!(
                "enumerasi `{}` tidak punya varian `{}` (varian: {})",
                ty.sebutan(),
                nama,
                daftar_ringkas(info.varian.iter().map(String::as_str))
            );
            if tempat == 0 {
                self.galat(p.span, pesan, "E0380");
            } else {
                let saran = "nama untuk isinya diawali huruf kecil; `_` bila tidak dipakai";
                self.galat_saran(p.span, pesan, "E0380", saran.into());
            }
            return None;
        };
        let muatan = &info.muatan[posisi];
        if !isi.is_empty() && muatan.len() != isi.len() {
            self.galat(
                p.span,
                if muatan.is_empty() {
                    format!("varian `{nama}` tidak punya muatan untuk diikat")
                } else {
                    format!(
                        "varian `{}` punya {}, tetapi polanya menyebut {}; tulis `_` untuk muatan yang tidak dipakai",
                        nama,
                        sebutan_muatan(muatan),
                        isi.len()
                    )
                },
                "E0390",
            );
            return None;
        }
        let varian = posisi as u32;
        if let Some(l) = t.pohon.uji.last_mut() {
            l.push((tempat, Uji::Varian(varian)));
        }
        let mut sah = true;
        for (i, (p, m)) in isi.iter().zip(muatan).enumerate() {
            if matches!(p.jenis, JenisPola::Abai) {
                continue;
            }
            let asal = AsalTempat {
                tempat,
                varian,
                muatan: i as u32,
            };
            let anak = t.tempat(asal, m);
            sah &= self.uraikan(t, p, anak);
        }
        Some(sah)
    }

    /// Pola terluar harus memilih sesuatu.
    fn tolak_menyeluruh(&mut self, p: &Pola, nama: &str) -> bool {
        self.galat_saran(
            p.span,
            format!("`kasus {nama}` cocok dengan nilai apa pun"),
            "E0405",
            "tulis `lainnya { … }` untuk semua nilai selebihnya".into(),
        );
        false
    }

    fn uji_literal(&mut self, p: &JenisPola, ty: &Ty, span: Span) -> Option<Uji> {
        let bulat = matches!(
            ty,
            Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Nat | Ty::Nat8 | Ty::Huruf
        );
        let (uji, sebutan) = match (p, ty) {
            (JenisPola::Bulat(v), _) if bulat => {
                if !nilai_muat(ty, *v) {
                    self.galat(
                        span,
                        format!("nilai {} tidak muat dalam tipe `{}`", v, ty.sebutan()),
                        "E0319",
                    );
                    return None;
                }
                return Some(Uji::Bulat(*v));
            }
            (JenisPola::Huruf(c), Ty::Huruf) => return Some(Uji::Bulat(*c as i64)),
            (JenisPola::Log(b), Ty::Log) => return Some(Uji::Log(*b)),
            (JenisPola::Teks(s), Ty::Teks) => return Some(Uji::Teks(s.as_str().into())),
            (JenisPola::Bulat(v), _) => (v.to_string(), "bilangan bulat"),
            (JenisPola::Huruf(_), _) => ("ini".into(), "`huruf`"),
            (JenisPola::Log(b), _) => (if *b { "benar" } else { "salah" }.into(), "`log`"),
            _ => ("ini".into(), "`teks`"),
        };
        let saran = match (p, ty) {
            (JenisPola::Huruf(_), Ty::Teks) => {
                Some("teks ditulis dengan kutip ganda, mis. `\"a\"`")
            }
            (JenisPola::Teks(_), Ty::Huruf) => {
                Some("huruf ditulis dengan kutip tunggal, mis. `'a'`")
            }
            _ => None,
        };
        let pesan = format!(
            "pola {sebutan} adalah {uji}, sedangkan nilainya `{}`",
            ty.sebutan(),
            sebutan = if uji == "ini" {
                uji.clone()
            } else {
                format!("`{uji}`")
            },
            uji = sebutan
        );
        match saran {
            Some(s) => self.galat_saran(span, pesan, "E0405", s.into()),
            None => self.galat(span, pesan, "E0405"),
        }
        None
    }
}

struct Pembangun<'a> {
    s: &'a Sema,
    t: &'a Terjemahan,
    /// (tempat, kasus) → uji kasus itu di sana.
    uji_di: HashMap<(u32, u32), &'a Uji>,
    anggaran: usize,
    /// Bagian `anggaran` yang diambil dari anggaran program.
    tambahan: usize,
    /// Indeks `lainnya`, bila ada: baris tanpa tuntutan sesudah semua kasus.
    lainnya: Option<u32>,
    simpul: Vec<Simpul>,
    akar: Tuju,
    tercapai: Vec<bool>,
    kurang: Kurang,
    /// Tempat yang sudah diuji di jalur kini.
    tahu: Vec<bool>,
    /// Simpul di jalur kini dan cabang yang diambil darinya.
    jalur: Vec<(u32, Option<u32>)>,
}

impl<'a> Pembangun<'a> {
    fn baru(s: &'a Sema, t: &'a Terjemahan, lainnya: bool) -> Self {
        let n = t.pohon.uji.len();
        let mut uji_di = HashMap::new();
        for (i, u) in t.pohon.uji.iter().enumerate() {
            uji_di.extend(u.iter().map(|(p, u)| ((*p, i as u32), u)));
        }
        let tambahan = ANGGARAN_DASAR.min(s.sisa_pola);
        Pembangun {
            s,
            t,
            anggaran: tambahan + ANGGARAN_PER_POLA * (n + uji_di.len() + 1),
            tambahan,
            uji_di,
            lainnya: lainnya.then_some(n as u32),
            simpul: Vec::new(),
            akar: Tuju::Lainnya,
            tercapai: vec![false; n + 1],
            kurang: Kurang {
                varian_saja: true,
                ..Kurang::default()
            },
            tahu: vec![false; t.pohon.tempat.len()],
            jalur: Vec::new(),
        }
    }

    fn uji(&self, b: Baris) -> Option<&'a (u32, Uji)> {
        self.t
            .pohon
            .uji
            .get(b.kasus as usize)?
            .get(b.kursor as usize)
    }

    /// Lewati tuntutan yang sudah terpenuhi di jalur kini.
    fn majukan(&mut self, mut b: Baris) -> Baris {
        while self.uji(b).is_some_and(|(p, _)| self.tahu[*p as usize]) {
            b.kursor += 1;
            self.anggaran = self.anggaran.saturating_sub(1);
        }
        b
    }

    /// Simpul tanpa cabang `lain` bila `n` uji berbeda sudah mencakup semua
    /// nilai di `tempat`.
    fn tercakup(&self, tempat: u32, n: usize) -> bool {
        match &self.t.pohon.tempat[tempat as usize].ty {
            Ty::Nama(e) => self.s.enumerasi.get(e).is_some_and(|e| e.varian.len() == n),
            Ty::Log => n == 2,
            Ty::Bil8 | Ty::Nat8 | Ty::Huruf => n == 256,
            _ => false,
        }
    }

    /// `false` bila anggarannya habis.
    fn bangun(&mut self) -> bool {
        let kasus = 0..self.t.pohon.uji.len() as u32;
        let baris = kasus
            .filter(|k| !self.t.rusak[*k as usize])
            .chain(self.lainnya)
            .map(|kasus| Baris { kasus, kursor: 0 })
            .collect();
        let mut antre = vec![Kerja {
            baris,
            dari: None,
            dalam: 0,
        }];
        while let Some(k) = antre.pop() {
            for (s, _) in self.jalur.drain(k.dalam..) {
                self.tahu[self.simpul[s as usize].tempat as usize] = false;
            }
            if let (Some(l), Some((_, c))) = (self.jalur.last_mut(), k.dari) {
                l.1 = c;
            }
            let Some(&awal) = k.baris.first() else {
                self.catat_kurang();
                continue;
            };
            let tuju = match self.uji(awal) {
                Some((tempat, _)) => {
                    let i = self.simpul.len() as u32;
                    self.bercabang(i, *tempat, k.baris, &mut antre);
                    Tuju::Simpul(i)
                }
                None => {
                    self.tercapai[awal.kasus as usize] = true;
                    match Some(awal.kasus) == self.lainnya {
                        true => Tuju::Lainnya,
                        false => Tuju::Kasus(awal.kasus),
                    }
                }
            };
            match k.dari {
                None => self.akar = tuju,
                Some((s, None)) => self.simpul[s as usize].lain = Some(tuju),
                Some((s, Some(c))) => self.simpul[s as usize].cabang[c as usize].1 = tuju,
            }
            if self.anggaran == 0 {
                return false;
            }
        }
        true
    }

    /// Simpul ke-`i`, yang menguji `tempat`. Isi cabangnya diantrekan.
    fn bercabang(&mut self, i: u32, tempat: u32, baris: Vec<Baris>, antre: &mut Vec<Kerja>) {
        self.tahu[tempat as usize] = true;
        self.jalur.push((i, None));
        let dalam = self.jalur.len();
        let mut nomor: HashMap<&Uji, usize> = HashMap::new();
        let mut milik: Vec<(&Uji, Vec<Baris>)> = Vec::new();
        let mut bebas = Vec::new();
        self.anggaran = self.anggaran.saturating_sub(baris.len());
        for b in baris {
            match self.uji_di.get(&(tempat, b.kasus)).copied() {
                Some(u) => {
                    let b = self.majukan(b);
                    let n = *nomor.entry(u).or_insert(milik.len());
                    if n == milik.len() {
                        milik.push((u, Vec::new()));
                    }
                    milik[n].1.push(b);
                }
                None => bebas.push(b),
            }
        }
        let tercakup = self.tercakup(tempat, milik.len());
        let mulai = antre.len();
        let mut cabang = Vec::with_capacity(milik.len());
        for (c, (u, milik)) in milik.into_iter().enumerate() {
            cabang.push((u.clone(), Tuju::Lainnya));
            antre.push(Kerja {
                baris: self.gabung(&milik, &bebas),
                dari: Some((i, Some(c as u32))),
                dalam,
            });
        }
        if !tercakup {
            antre.push(Kerja {
                baris: bebas,
                dari: Some((i, None)),
                dalam,
            });
        }
        // Yang pertama dikerjakan lebih dulu.
        antre[mulai..].reverse();
        self.simpul.push(Simpul {
            tempat,
            cabang,
            lain: None,
        });
    }

    /// Kedua daftar menurut urutan kasusnya, sampai baris pertama yang tidak
    /// menuntut apa-apa lagi: baris sesudahnya tidak mungkin terpilih.
    fn gabung(&mut self, a: &[Baris], b: &[Baris]) -> Vec<Baris> {
        let (mut a, mut b) = (a.iter().peekable(), b.iter().peekable());
        let mut hasil = Vec::new();
        loop {
            let dari_a = match (a.peek(), b.peek()) {
                (Some(x), Some(y)) => x.kasus < y.kasus,
                (Some(_), None) => true,
                (None, Some(_)) => false,
                (None, None) => break,
            };
            let Some(x) = (if dari_a { a.next() } else { b.next() }) else {
                break;
            };
            hasil.push(*x);
            if self.uji(*x).is_none() {
                break;
            }
        }
        self.anggaran = self.anggaran.saturating_sub(hasil.len());
        hasil
    }

    // ---- contoh nilai yang belum ditangani ---------------------------------

    /// Varian yang tidak disebut simpul `s`.
    fn varian_lain<'b>(&'b self, s: &'b Simpul) -> impl Iterator<Item = &'a str> + 'b {
        let ada: HashSet<u32> = s
            .cabang
            .iter()
            .filter_map(|(u, _)| match u {
                Uji::Varian(v) => Some(*v),
                _ => None,
            })
            .collect();
        let info = self.info(s.tempat);
        info.into_iter()
            .flat_map(|e| e.varian.iter().enumerate())
            .filter(move |(i, _)| !ada.contains(&(*i as u32)))
            .map(|(_, v)| v.as_str())
    }

    fn info(&self, tempat: u32) -> Option<&'a EnumInfo> {
        match &self.t.pohon.tempat[tempat as usize].ty {
            Ty::Nama(n) => self.s.enumerasi.get(n).map(|e| &**e),
            _ => None,
        }
    }

    /// Jalur kini tidak sampai ke kasus mana pun.
    fn catat_kurang(&mut self) {
        let akhir = self.jalur.last().copied();
        // Uji terakhir yang gagal di sebuah enumerasi mewakili semua varian
        // yang tidak disebut.
        let (jumlah, varian) = match akhir {
            Some((s, None)) if self.info(self.simpul[s as usize].tempat).is_some() => {
                let s = &self.simpul[s as usize];
                let semua = self.info(s.tempat).map_or(0, |e| e.varian.len());
                (semua - s.cabang.len(), true)
            }
            None => (
                self.info(0).map_or(1, |e| e.varian.len()),
                self.info(0).is_some(),
            ),
            _ => (1, false),
        };
        self.kurang.varian_saja &= varian && self.jalur.len() <= 1;
        self.kurang.jumlah += jumlah;
        let ruang = CONTOH_MAKS - self.kurang.contoh.len();
        if ruang == 0 {
            return;
        }
        let pilihan: HashMap<u32, (u32, Option<u32>)> = self
            .jalur
            .iter()
            .map(|(s, c)| (self.simpul[*s as usize].tempat, (*s, *c)))
            .collect();
        let mut contoh = Vec::new();
        match akhir {
            Some((s, None)) if varian => {
                let s = &self.simpul[s as usize];
                for v in self.varian_lain(s).take(ruang) {
                    contoh.push(self.contoh(&pilihan, s.tempat, v));
                }
            }
            None if varian => {
                let semua = self.info(0).into_iter().flat_map(|e| &e.varian);
                contoh.extend(semua.take(ruang).cloned());
            }
            _ => contoh.push(self.contoh(&pilihan, u32::MAX, "")),
        }
        self.kurang.contoh.extend(contoh);
    }

    /// Nilai di ujung jalur ini sebagai pola; `ganti` adalah tempat yang
    /// diisi varian `v`.
    fn contoh(&self, pilihan: &HashMap<u32, (u32, Option<u32>)>, ganti: u32, v: &str) -> String {
        let mut hasil = String::new();
        self.tulis_contoh(pilihan, (ganti, v), 0, &mut hasil);
        if hasil.chars().count() > PANJANG_CONTOH {
            hasil = hasil.chars().take(PANJANG_CONTOH).chain(['…']).collect();
        }
        hasil
    }

    fn tulis_contoh(
        &self,
        pilihan: &HashMap<u32, (u32, Option<u32>)>,
        ganti: (u32, &str),
        tempat: u32,
        hasil: &mut String,
    ) {
        // Panjangnya dipotong pemanggil; tidak perlu menulis lebih jauh.
        if hasil.len() > 4 * PANJANG_CONTOH {
            return;
        }
        let uji = pilihan.get(&tempat).map(|(s, c)| {
            let s = &self.simpul[*s as usize];
            (s, c.map(|c| &s.cabang[c as usize].0))
        });
        let nama = match uji {
            _ if tempat == ganti.0 => ganti.1,
            None => return hasil.push('_'),
            Some((_, Some(Uji::Bulat(v)))) => {
                let huruf = self.t.pohon.tempat[tempat as usize].ty == Ty::Huruf;
                return hasil.push_str(&match u8::try_from(*v) {
                    Ok(c) if huruf => format!("'{}'", c.escape_ascii()),
                    _ => v.to_string(),
                });
            }
            Some((_, Some(Uji::Log(b)))) => {
                return hasil.push_str(if *b { "benar" } else { "salah" });
            }
            Some((_, Some(Uji::Teks(t)))) => return hasil.push_str(&format!("{t:?}")),
            Some((s, Some(Uji::Varian(v)))) => self
                .info(s.tempat)
                .and_then(|e| e.varian.get(*v as usize))
                .map_or("_", String::as_str),
            Some((s, None)) => {
                if let ([(Uji::Log(b), _)], Ty::Log) =
                    (&s.cabang[..], &self.t.pohon.tempat[tempat as usize].ty)
                {
                    return hasil.push_str(if *b { "salah" } else { "benar" });
                }
                match self.varian_lain(s).next() {
                    Some(v) => v,
                    None => return hasil.push('_'),
                }
            }
        };
        hasil.push_str(nama);
        // Varian di pangkal contoh yang tidak diuji lebih jauh cukup namanya.
        let Some((varian, info)) = self.info(tempat).and_then(|e| Some((e.posisi(nama)?, e)))
        else {
            return;
        };
        let muatan = info.muatan[varian].len();
        if muatan == 0 || tempat == 0 && ganti.0 == 0 {
            return;
        }
        for i in 0..muatan.min(MUATAN_CONTOH) {
            hasil.push_str(if i == 0 { "(" } else { ", " });
            let asal = AsalTempat {
                tempat,
                varian: varian as u32,
                muatan: i as u32,
            };
            match self.t.cari_tempat.get(&asal) {
                Some(anak) => self.tulis_contoh(pilihan, ganti, *anak, hasil),
                None => hasil.push('_'),
            }
        }
        hasil.push_str(if muatan > MUATAN_CONTOH {
            ", …)"
        } else {
            ")"
        });
    }
}
