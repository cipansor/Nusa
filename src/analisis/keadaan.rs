//! Keadaan kepemilikan satu fungsi: lingkup variabel, status pindah, dan
//! pinjaman aktif, beserta jurnal pembatalan (undo).
//!
//! Percabangan dan loop perlu memotret keadaan lalu kembali ke potret itu.
//! Menyalin seluruh keadaan di setiap `jika` membuat analisis kuadratik
//! (n variabel × n percabangan). Di sini setiap perubahan dicatat di jurnal:
//!
//! * memotret cukup mencatat panjang jurnal (O(1));
//! * kembali ke potret sebanding dengan banyaknya perubahan sejak potret;
//! * selisih ([`Delta`]) hanya memuat variabel dan pinjaman yang berubah.
//!
//! Hanya modul ini yang boleh mengubah keadaan, sehingga tidak ada perubahan
//! yang lolos dari jurnal.

use super::{Pinjaman, Var};
use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};

/// Batas pinjaman yang hidup bersamaan atas satu variabel. Pemeriksaan
/// pinjaman menelusuri daftar ini, jadi tanpa batas program jahat dapat
/// membuat analisis kuadratik (`f(&a, &a, ..., &a)`).
pub(super) const MAKS_PINJAMAN: usize = 256;

/// Batas medan yang dipindahkan satu per satu dari satu variabel.
pub(super) const MAKS_MEDAN_PINDAH: usize = 256;

/// Variabel ditunjuk dengan indeks lingkup dan namanya.
pub(super) type Kunci = (usize, String);

/// Bagian keadaan variabel yang dapat berubah di dalam percabangan.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Status {
    id: u64,
    dipindah: bool,
    /// Jalur medan yang sudah dipindah, terurut.
    medan: Vec<String>,
}

impl Status {
    /// Gabungan dua jalan alur: nilai dianggap pindah bila pindah di salah
    /// satunya.
    fn gabung(&mut self, lain: &Status) {
        if self.id != lain.id {
            return;
        }
        if lain.dipindah {
            self.dipindah = true;
            self.medan.clear();
        } else if !self.dipindah {
            self.medan = gabung_terurut(&self.medan, &lain.medan);
        }
    }
}

fn gabung_terurut(a: &[String], b: &[String]) -> Vec<String> {
    let mut hasil = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => {
                hasil.push(a[i].clone());
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                hasil.push(b[j].clone());
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                hasil.push(a[i].clone());
                i += 1;
                j += 1;
            }
        }
    }
    hasil.extend(a[i..].iter().cloned());
    hasil.extend(b[j..].iter().cloned());
    hasil
}

/// Buang `jalur` dan semua turunannya (`jalur.x`, `jalur.x.y`) dari daftar
/// terurut. Turunan bersebelahan dalam urutan leksikografis.
fn buang_jalur(medan: &mut Vec<String>, jalur: &str) {
    if let Ok(i) = medan.binary_search_by(|p| p.as_str().cmp(jalur)) {
        medan.remove(i);
    }
    let awalan = format!("{}.", jalur);
    let mulai = medan.partition_point(|p| p.as_str() < awalan.as_str());
    let akhir = mulai
        + medan[mulai..]
            .iter()
            .take_while(|p| p.starts_with(&awalan))
            .count();
    medan.drain(mulai..akhir);
}

/// Pinjaman sementara ekspresi luar selama cabang di dalamnya diperiksa.
pub(super) struct SementaraLuar {
    batas: usize,
    calon: HashSet<u64>,
}

/// Posisi jurnal dan banyaknya lingkup saat dipotret.
#[derive(Clone, Copy, Debug)]
pub(super) struct Tanda {
    jurnal: usize,
    lingkup: usize,
}

impl Tanda {
    /// Banyaknya lingkup saat dipotret.
    pub(super) fn lingkup(&self) -> usize {
        self.lingkup
    }
}

/// Keadaan relatif terhadap sebuah [`Tanda`]: hanya variabel (dari lingkup
/// yang sudah ada saat dipotret) dan pinjaman yang berubah sejak itu.
#[derive(Clone, Default, Debug)]
pub(super) struct Delta {
    var: HashMap<Kunci, Status>,
    pinjaman: HashMap<u64, Vec<Pinjaman>>,
}

impl Delta {
    /// Gabungkan status variabel `lain` ke delta ini (pinjaman tetap milik
    /// delta ini). Keadaan sekarang harus sama dengan keadaan dasar kedua
    /// delta, karena variabel yang hanya berubah di satu sisi digabung
    /// dengan nilai dasarnya.
    pub(super) fn gabung(&mut self, lain: &HashMap<Kunci, Status>, kd: &Keadaan) {
        for (k, s) in self.var.iter_mut() {
            if !lain.contains_key(k) {
                if let Some(dasar) = kd.status(k.0, &k.1) {
                    s.gabung(&dasar);
                }
            }
        }
        for (k, s) in lain {
            match self.var.get_mut(k) {
                Some(g) => g.gabung(s),
                None => {
                    if let Some(mut dasar) = kd.status(k.0, &k.1) {
                        dasar.gabung(s);
                        self.var.insert(k.clone(), dasar);
                    }
                }
            }
        }
    }

    pub(super) fn var(&self) -> &HashMap<Kunci, Status> {
        &self.var
    }

    pub(super) fn dari_var(var: HashMap<Kunci, Status>) -> Delta {
        Delta {
            var,
            pinjaman: HashMap::new(),
        }
    }
}

/// Gabungan bertahap keadaan di setiap `henti` (atau `lanjut`) sebuah loop.
/// Tiap titik hanya memperbarui variabel yang berubah sejak titik
/// sebelumnya, sehingga n `henti` dalam satu loop tetap linear.
#[derive(Debug)]
pub(super) struct Gabungan {
    ada: bool,
    var: HashMap<Kunci, Status>,
    /// Variabel yang baru berubah setelah titik pertama: nilai dasarnya ikut
    /// tergabung, karena titik sebelumnya melihat nilai dasar itu.
    perlu_dasar: HashSet<Kunci>,
    pos: usize,
}

enum Jejak {
    Masuk,
    Keluar(HashMap<String, Var>),
    Deklarasi {
        nama: String,
        lama: Option<Var>,
    },
    Status {
        l: usize,
        nama: String,
        dipindah: bool,
        medan: Option<Vec<String>>,
    },
    Dorong {
        id: u64,
        panjang: usize,
    },
    Ganti {
        id: u64,
        panjang: usize,
        pos: usize,
        lama: Pinjaman,
    },
    Simpan {
        id: u64,
        lama: Vec<Pinjaman>,
    },
}

pub(super) struct Keadaan {
    lingkup: Vec<HashMap<String, Var>>,
    pinjaman: HashMap<u64, Vec<Pinjaman>>,
    jurnal: Vec<Jejak>,
    /// Kunci variabel yang statusnya berubah atau dipulihkan, urut waktu.
    log_status: Vec<Kunci>,
    /// Calon id yang memegang pinjaman sementara (superset).
    sementara: HashSet<u64>,
    /// Pinjaman sementara dari lingkup yang lebih dangkal dari ini milik
    /// ekspresi luar yang belum selesai, lihat [`Keadaan::masuk_ekspresi`].
    batas_sementara: usize,
    /// Per kedalaman: calon id yang memegang pinjaman tersimpan dari
    /// kedalaman itu (superset).
    tersimpan: Vec<HashSet<u64>>,
}

impl Keadaan {
    pub(super) fn baru() -> Self {
        Keadaan {
            lingkup: vec![HashMap::new()],
            pinjaman: HashMap::new(),
            jurnal: Vec::new(),
            log_status: Vec::new(),
            sementara: HashSet::new(),
            batas_sementara: 0,
            tersimpan: Vec::new(),
        }
    }

    pub(super) fn kedalaman(&self) -> usize {
        self.lingkup.len() - 1
    }

    // ---- lingkup dan variabel ----

    pub(super) fn masuk(&mut self) {
        self.lingkup.push(HashMap::new());
        self.jurnal.push(Jejak::Masuk);
    }

    /// Tutup lingkup terdalam; pinjaman yang disimpan variabel di lingkup itu
    /// ikut berakhir.
    pub(super) fn keluar(&mut self) {
        let k = self.kedalaman();
        if k == 0 {
            return;
        }
        let l = self.lingkup.pop().unwrap_or_default();
        self.jurnal.push(Jejak::Keluar(l));
        if let Some(calon) = self.tersimpan.get_mut(k) {
            let mut calon: Vec<u64> = std::mem::take(calon).into_iter().collect();
            calon.sort_unstable();
            for id in calon {
                self.saring(id, |p| !(p.oleh.is_some() && p.kedalaman == k));
            }
        }
    }

    pub(super) fn cari(&self, nama: &str) -> Option<&Var> {
        self.lingkup.iter().rev().find_map(|l| l.get(nama))
    }

    /// Variabel `nama` di lingkup berkedalaman `k`.
    pub(super) fn cari_di(&self, k: usize, nama: &str) -> Option<&Var> {
        self.lingkup.get(k)?.get(nama)
    }

    fn cari_mut(&mut self, nama: &str) -> Option<(usize, &mut Var)> {
        let l = self.lingkup.iter().rposition(|l| l.contains_key(nama))?;
        self.lingkup[l].get_mut(nama).map(|v| (l, v))
    }

    pub(super) fn ada_di_lingkup_ini(&self, nama: &str) -> bool {
        self.lingkup.last().is_some_and(|l| l.contains_key(nama))
    }

    pub(super) fn semua_nama(&self) -> impl Iterator<Item = &str> {
        self.lingkup
            .iter()
            .flat_map(|l| l.keys().map(|s| s.as_str()))
    }

    pub(super) fn deklarasi(&mut self, nama: String, v: Var) {
        let lama = self
            .lingkup
            .last_mut()
            .expect("lingkup")
            .insert(nama.clone(), v);
        self.jurnal.push(Jejak::Deklarasi { nama, lama });
    }

    /// Deklarasikan `v` di lingkup terluar. Tidak dijurnal: tangkapan closure
    /// tetap berlaku setelah cabang yang pertama kali menyebutnya selesai.
    pub(super) fn deklarasi_dasar(&mut self, nama: String, v: Var) {
        if let Some(l) = self.lingkup.first_mut() {
            l.insert(nama, v);
        }
    }

    fn status(&self, l: usize, nama: &str) -> Option<Status> {
        self.lingkup.get(l)?.get(nama).map(|v| Status {
            id: v.id,
            dipindah: v.dipindah,
            medan: v.dipindah_medan.clone(),
        })
    }

    /// Tandai `nama.jalur` sudah dipindah. `false` bila batas medan yang
    /// dipindah satu per satu terlampaui (keadaan tidak berubah).
    pub(super) fn tandai_pindah(&mut self, nama: &str, jalur: &str) -> bool {
        let Some((l, v)) = self.cari_mut(nama) else {
            return true;
        };
        let jejak = if jalur.is_empty() {
            if v.dipindah && v.dipindah_medan.is_empty() {
                return true;
            }
            let medan =
                (!v.dipindah_medan.is_empty()).then(|| std::mem::take(&mut v.dipindah_medan));
            let lama = std::mem::replace(&mut v.dipindah, true);
            (lama, medan)
        } else {
            let mut baru = v.dipindah_medan.clone();
            buang_jalur(&mut baru, jalur);
            let pos = baru.partition_point(|p| p.as_str() < jalur);
            baru.insert(pos, jalur.to_string());
            if baru.len() > MAKS_MEDAN_PINDAH {
                return false;
            }
            if baru == v.dipindah_medan {
                return true;
            }
            (
                v.dipindah,
                Some(std::mem::replace(&mut v.dipindah_medan, baru)),
            )
        };
        self.catat_status(l, nama, jejak);
        true
    }

    /// Nilai `nama.jalur` diisi ulang lewat penugasan.
    pub(super) fn bersihkan_pindah(&mut self, nama: &str, jalur: &str) {
        let Some((l, v)) = self.cari_mut(nama) else {
            return;
        };
        let jejak = if jalur.is_empty() {
            if !v.dipindah && v.dipindah_medan.is_empty() {
                return;
            }
            let medan =
                (!v.dipindah_medan.is_empty()).then(|| std::mem::take(&mut v.dipindah_medan));
            (std::mem::replace(&mut v.dipindah, false), medan)
        } else {
            let mut baru = v.dipindah_medan.clone();
            buang_jalur(&mut baru, jalur);
            if baru.len() == v.dipindah_medan.len() {
                return;
            }
            (
                v.dipindah,
                Some(std::mem::replace(&mut v.dipindah_medan, baru)),
            )
        };
        self.catat_status(l, nama, jejak);
    }

    fn catat_status(
        &mut self,
        l: usize,
        nama: &str,
        (dipindah, medan): (bool, Option<Vec<String>>),
    ) {
        self.jurnal.push(Jejak::Status {
            l,
            nama: nama.to_string(),
            dipindah,
            medan,
        });
        self.log_status.push((l, nama.to_string()));
    }

    fn pasang_status(&mut self, l: usize, nama: &str, s: &Status) {
        let Some(v) = self.lingkup.get_mut(l).and_then(|m| m.get_mut(nama)) else {
            return;
        };
        if v.id != s.id || (v.dipindah == s.dipindah && v.dipindah_medan == s.medan) {
            return;
        }
        let medan = Some(std::mem::replace(&mut v.dipindah_medan, s.medan.clone()));
        let dipindah = std::mem::replace(&mut v.dipindah, s.dipindah);
        self.catat_status(l, nama, (dipindah, medan));
    }

    // ---- pinjaman ----

    pub(super) fn pinjaman(&self, id: u64) -> &[Pinjaman] {
        self.pinjaman.get(&id).map(|d| d.as_slice()).unwrap_or(&[])
    }

    fn catat_calon(&mut self, id: u64, p: &Pinjaman) {
        if p.oleh.is_none() {
            self.sementara.insert(id);
        } else {
            if self.tersimpan.len() <= p.kedalaman {
                self.tersimpan.resize_with(p.kedalaman + 1, HashSet::new);
            }
            self.tersimpan[p.kedalaman].insert(id);
        }
    }

    /// Tambah pinjaman; posisinya dikembalikan. `None` bila batas pinjaman
    /// serentak atas variabel ini terlampaui (pinjaman tidak dicatat).
    pub(super) fn dorong(&mut self, id: u64, p: Pinjaman) -> Option<usize> {
        let panjang = self.pinjaman(id).len();
        if panjang >= MAKS_PINJAMAN {
            return None;
        }
        self.catat_calon(id, &p);
        self.pinjaman.entry(id).or_default().push(p);
        self.jurnal.push(Jejak::Dorong { id, panjang });
        Some(panjang)
    }

    pub(super) fn ganti(&mut self, id: u64, pos: usize, f: impl FnOnce(&mut Pinjaman)) {
        let Some(d) = self.pinjaman.get_mut(&id) else {
            return;
        };
        let panjang = d.len();
        let Some(p) = d.get_mut(pos) else {
            return;
        };
        let lama = p.clone();
        f(p);
        let baru = p.clone();
        self.catat_calon(id, &baru);
        self.jurnal.push(Jejak::Ganti {
            id,
            panjang,
            pos,
            lama,
        });
    }

    pub(super) fn buang(&mut self, id: u64, pos: usize) {
        let mut i = 0;
        self.saring(id, |_| {
            i += 1;
            i != pos + 1
        });
    }

    /// Buang pinjaman `id` yang tidak lolos `simpan` (dipanggil tepat sekali
    /// per elemen, berurutan).
    fn saring(&mut self, id: u64, mut simpan: impl FnMut(&Pinjaman) -> bool) {
        let Some(d) = self.pinjaman.get_mut(&id) else {
            return;
        };
        let tetap: Vec<bool> = d.iter().map(&mut simpan).collect();
        if tetap.iter().all(|&b| b) {
            return;
        }
        let lama = d.clone();
        let mut it = tetap.into_iter();
        d.retain(|_| it.next().unwrap_or(true));
        self.jurnal.push(Jejak::Simpan { id, lama });
    }

    /// Akhir pernyataan: semua pinjaman sementara berakhir.
    pub(super) fn akhir_pernyataan(&mut self) {
        if self.sementara.is_empty() {
            return;
        }
        let mut calon: Vec<u64> = self.sementara.drain().collect();
        calon.sort_unstable();
        let batas = self.batas_sementara;
        for id in calon {
            self.saring(id, |p| p.oleh.is_some() || p.kedalaman < batas);
        }
    }

    /// Pernyataan yang diperiksa sesudah ini berada di dalam ekspresi yang
    /// belum selesai (cabang `jika`/`cocok` sebagai nilai): akhir pernyataan
    /// di sana tidak mengakhiri pinjaman sementara ekspresi luarnya. Dipanggil
    /// tepat sebelum lingkup cabangnya dibuka.
    pub(super) fn masuk_ekspresi(&mut self) -> SementaraLuar {
        SementaraLuar {
            batas: std::mem::replace(&mut self.batas_sementara, self.lingkup.len()),
            calon: std::mem::take(&mut self.sementara),
        }
    }

    pub(super) fn batas_sementara(&self) -> usize {
        self.batas_sementara
    }

    pub(super) fn keluar_ekspresi(&mut self, luar: SementaraLuar) {
        self.batas_sementara = luar.batas;
        let dalam = std::mem::replace(&mut self.sementara, luar.calon);
        self.sementara.extend(dalam);
    }

    pub(super) fn posisi_jurnal(&self) -> usize {
        self.jurnal.len()
    }

    /// Variabel yang pinjamannya berubah sejak posisi jurnal `pos`, beserta
    /// jumlah pinjamannya saat itu.
    fn berubah_sejak(&self, pos: usize) -> Vec<(u64, usize)> {
        let mut batas: Vec<(u64, usize)> = Vec::new();
        let mut dilihat = HashSet::new();
        for j in &self.jurnal[pos.min(self.jurnal.len())..] {
            let (id, panjang) = match j {
                Jejak::Dorong { id, panjang } | Jejak::Ganti { id, panjang, .. } => (*id, *panjang),
                Jejak::Simpan { id, lama } => (*id, lama.len()),
                _ => continue,
            };
            if dilihat.insert(id) {
                batas.push((id, panjang));
            }
        }
        batas
    }

    /// Pinjaman sementara sejak posisi jurnal `pos` kini dipegang variabel
    /// `oleh`: ia hidup sampai lingkup `kedalaman` berakhir.
    pub(super) fn simpan_sementara_sejak(&mut self, pos: usize, oleh: &str, kedalaman: usize) {
        for (id, b) in self.berubah_sejak(pos) {
            for i in b..self.pinjaman(id).len() {
                if self.pinjaman(id)[i].oleh.is_none() {
                    self.ganti(id, i, |p| {
                        p.oleh = Some(oleh.to_string());
                        p.kedalaman = kedalaman;
                    });
                }
            }
        }
    }

    /// Lepas pinjaman sementara yang ditambahkan sejak posisi jurnal `pos`
    /// (panggilan yang hasilnya tidak meminjam apa pun).
    pub(super) fn lepas_sementara_sejak(&mut self, pos: usize) {
        for (id, b) in self.berubah_sejak(pos) {
            let mut i = 0;
            self.saring(id, |p| {
                i += 1;
                i <= b || p.oleh.is_some()
            });
        }
    }

    // ---- potret ----

    pub(super) fn tanda(&self) -> Tanda {
        Tanda {
            jurnal: self.jurnal.len(),
            lingkup: self.lingkup.len(),
        }
    }

    /// Batalkan semua perubahan sejak `t`.
    pub(super) fn kembali(&mut self, t: &Tanda) {
        while self.jurnal.len() > t.jurnal {
            let Some(j) = self.jurnal.pop() else {
                break;
            };
            self.batalkan(j);
        }
    }

    fn batalkan(&mut self, j: Jejak) {
        match j {
            Jejak::Masuk => {
                self.lingkup.pop();
            }
            Jejak::Keluar(l) => self.lingkup.push(l),
            Jejak::Deklarasi { nama, lama } => {
                if let Some(top) = self.lingkup.last_mut() {
                    match lama {
                        Some(v) => {
                            top.insert(nama, v);
                        }
                        None => {
                            top.remove(&nama);
                        }
                    }
                }
            }
            Jejak::Status {
                l,
                nama,
                dipindah,
                medan,
            } => {
                if let Some(v) = self.lingkup.get_mut(l).and_then(|m| m.get_mut(&nama)) {
                    v.dipindah = dipindah;
                    if let Some(m) = medan {
                        v.dipindah_medan = m;
                    }
                }
                self.log_status.push((l, nama));
            }
            Jejak::Dorong { id, .. } => {
                if let Some(d) = self.pinjaman.get_mut(&id) {
                    d.pop();
                }
            }
            Jejak::Ganti { id, pos, lama, .. } => {
                self.catat_calon(id, &lama);
                if let Some(p) = self.pinjaman.get_mut(&id).and_then(|d| d.get_mut(pos)) {
                    *p = lama;
                }
            }
            Jejak::Simpan { id, lama } => {
                for p in &lama {
                    self.catat_calon(id, p);
                }
                self.pinjaman.insert(id, lama);
            }
        }
    }

    /// Keadaan sekarang relatif terhadap `t`.
    pub(super) fn rekam(&self, t: &Tanda) -> Delta {
        let mut d = Delta::default();
        for j in &self.jurnal[t.jurnal.min(self.jurnal.len())..] {
            match j {
                Jejak::Status { l, nama, .. } if *l < t.lingkup => {
                    if let Entry::Vacant(slot) = d.var.entry((*l, nama.clone())) {
                        if let Some(s) = self.status(*l, nama) {
                            slot.insert(s);
                        }
                    }
                }
                Jejak::Dorong { id, .. } | Jejak::Ganti { id, .. } | Jejak::Simpan { id, .. } => {
                    d.pinjaman
                        .entry(*id)
                        .or_insert_with(|| self.pinjaman(*id).to_vec());
                }
                _ => {}
            }
        }
        d
    }

    /// Pasang delta di atas keadaan sekarang (perubahan dicatat di jurnal).
    pub(super) fn terapkan(&mut self, d: &Delta) {
        let mut var: Vec<_> = d.var.iter().collect();
        var.sort_by(|a, b| a.0.cmp(b.0));
        for ((l, nama), s) in var {
            self.pasang_status(*l, nama, s);
        }
        let mut pinjaman: Vec<_> = d.pinjaman.iter().collect();
        pinjaman.sort_by_key(|(id, _)| **id);
        for (id, daftar) in pinjaman {
            if self.pinjaman(*id) == daftar.as_slice() {
                continue;
            }
            for p in daftar {
                self.catat_calon(*id, p);
            }
            let lama = self
                .pinjaman
                .insert(*id, daftar.clone())
                .unwrap_or_default();
            self.jurnal.push(Jejak::Simpan { id: *id, lama });
        }
    }

    // ---- gabungan titik keluar loop ----

    pub(super) fn gabungan_baru(&self) -> Gabungan {
        Gabungan {
            ada: false,
            var: HashMap::new(),
            perlu_dasar: HashSet::new(),
            pos: self.log_status.len(),
        }
    }

    /// Serap keadaan sekarang ke gabungan `g` milik loop bertanda `t`.
    pub(super) fn serap(&self, g: &mut Gabungan, t: &Tanda) {
        let pos = std::mem::replace(&mut g.pos, self.log_status.len());
        let mut dilihat: HashSet<&Kunci> = HashSet::new();
        for k in &self.log_status[pos.min(self.log_status.len())..] {
            if k.0 >= t.lingkup || !dilihat.insert(k) {
                continue;
            }
            let Some(s) = self.status(k.0, &k.1) else {
                continue;
            };
            match g.var.get_mut(k) {
                Some(j) => j.gabung(&s),
                None => {
                    if g.ada {
                        g.perlu_dasar.insert(k.clone());
                    }
                    g.var.insert(k.clone(), s);
                }
            }
        }
        g.ada = true;
    }

    /// Selesaikan gabungan setelah kembali ke tanda loop (keadaan sekarang =
    /// keadaan dasar). `None` bila tidak ada titik yang terserap.
    pub(super) fn tuntaskan(&self, mut g: Gabungan) -> Option<HashMap<Kunci, Status>> {
        if !g.ada {
            return None;
        }
        for k in &g.perlu_dasar {
            if let (Some(dasar), Some(s)) = (self.status(k.0, &k.1), g.var.get_mut(k)) {
                s.gabung(&dasar);
            }
        }
        Some(g.var)
    }
}

impl PartialEq for Pinjaman {
    fn eq(&self, o: &Self) -> bool {
        self.ubah == o.ubah
            && self.oleh == o.oleh
            && self.jalur == o.jalur
            && self.kedalaman == o.kedalaman
    }
}
