//! Tipe rekursif: pohon, senarai berantai, dan enumerasi lain yang memuat
//! dirinya sendiri.
//!
//! Muatan yang kembali ke enumerasinya disimpan di heap, di sebuah kotak yang
//! dimiliki varian itu ([`Sema::dikotakkan`]). Penulis program tidak perlu
//! menandainya: `enumerasi Pohon { Daun, Simpul(Pohon, bil, Pohon) }` cukup.
//! Yang dikotakkan hanya muatan di komponen yang sama, yaitu yang tanpa itu
//! berukuran tak berhingga; muatan lain tetap disimpan langsung.
//!
//! Setiap siklus yang melewati sebuah enumerasi terputus oleh kotak itu.
//! Siklus yang seluruhnya struk tidak dapat dibuat: nilai pertamanya
//! memerlukan nilai lain yang sudah jadi. Begitu pula enumerasi yang setiap
//! variannya memuat dirinya sendiri. Keduanya ditolak (E0204).

use super::*;
use crate::graf;

/// Nomor komponen tipe yang sudah dihitung.
#[derive(Default)]
pub(super) struct Komponen {
    nomor: HashMap<String, u32>,
    banyak: u32,
}

/// Tipe bernama yang nilainya tersimpan langsung di dalam `t`: bukan lewat
/// `Daftar`, irisan, atau pinjaman.
fn nama_langsung(t: &Ty) -> Option<&str> {
    match t {
        Ty::Nama(n) => Some(n),
        Ty::Array(d, _) => nama_langsung(d),
        _ => None,
    }
}

impl Sema {
    /// Muatan bertipe `t` di enumerasi `enumerasi` disimpan di heap, karena
    /// `t` sendiri memuat enumerasi itu.
    pub fn dikotakkan(&self, enumerasi: &str, t: &Ty) -> bool {
        nama_langsung(t).is_some_and(|n| self.komponen(n) == self.komponen(enumerasi))
    }

    /// Ada muatan `nama` yang [`Self::dikotakkan`].
    pub(super) fn berkotak(&self, nama: &str) -> bool {
        let e = self.enumerasi.get(nama);
        let mut muatan = e.iter().flat_map(|e| e.muatan.iter().flatten());
        muatan.any(|t| self.dikotakkan(nama, t))
    }

    /// Dua tipe bernomor sama saling memuat secara langsung. Isi semua tipe
    /// yang dimuat `nama` sudah terdaftar dan tidak berubah lagi, jadi yang
    /// sudah bernomor tidak perlu ditelusuri ulang.
    fn komponen(&self, nama: &str) -> u32 {
        let mut k = self.memo_komponen.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(n) = k.nomor.get(nama) {
            return *n;
        }
        let mut simpul = vec![nama];
        let mut indeks = HashMap::from([(nama, 0usize)]);
        let mut isi: Vec<Vec<usize>> = Vec::new();
        while let Some(n) = simpul.get(isi.len()).copied() {
            let mut keluar = Vec::new();
            for m in self.isi_tipe(n).into_iter().filter_map(nama_langsung) {
                if k.nomor.contains_key(m) {
                    continue;
                }
                let berikut = simpul.len();
                let i = *indeks.entry(m).or_insert(berikut);
                if i == berikut {
                    simpul.push(m);
                }
                keluar.push(i);
            }
            isi.push(keluar);
        }
        let nomor = graf::komponen(&isi);
        let awal = k.banyak;
        k.banyak += simpul.len() as u32;
        for (n, i) in simpul.iter().zip(&nomor) {
            k.nomor.insert(n.to_string(), awal + *i as u32);
        }
        awal + nomor[0] as u32
    }

    /// Laporkan tipe yang tidak pernah dapat dibuat karena memuat dirinya
    /// sendiri. Semua tipe di sumber, termasuk susunan generiknya, sudah
    /// terdaftar.
    pub(super) fn periksa_rekursif(&mut self, prog: &Prog, berkas: &str) {
        let struk = prog.struk.iter();
        let struk = struk.map(|s| (true, &s.nama, &s.berkas, s.span));
        let enumerasi = prog.enumerasi.iter();
        let enumerasi = enumerasi.map(|e| (false, &e.nama, &e.berkas, e.span));
        let deklarasi: Vec<_> = struk.chain(enumerasi).collect();
        let nama: Vec<&str> = deklarasi.iter().map(|d| d.1.as_str()).collect();
        let salah = self.tipe_buntu(&nama);
        for d in salah {
            let (struk, nama, asal_berkas, span) = deklarasi[d];
            self.pabrik.bersiklus |= struk;
            let (pesan, saran) = if struk {
                (
                    format!("struk `{nama}` ikut dalam siklus tipe (rekursi tak berujung)"),
                    "nilai pertamanya memerlukan nilai lain yang sudah jadi; putuskan dengan `Daftar<…>` atau enumerasi yang punya varian penutup".to_string(),
                )
            } else {
                (
                    format!("enumerasi `{nama}` tidak pernah dapat dibuat: setiap variannya memerlukan `{nama}` lain yang sudah jadi"),
                    "tambahkan varian penutup yang tidak memuatnya, mis. `Kosong`".to_string(),
                )
            };
            let awal = self.diag.len();
            self.galat(asal(asal_berkas, berkas), span, pesan, "E0204");
            if let Some(d) = self.diag.get_mut(awal) {
                d.saran = Some(saran);
            }
        }
    }

    /// Posisi deklarasi yang harus dilaporkan [`Self::periksa_rekursif`]:
    /// setiap struk di sebuah siklus, dan satu enumerasi per siklus.
    fn tipe_buntu(&self, deklarasi: &[&str]) -> std::collections::BTreeSet<usize> {
        // Setiap siklus melewati susunan yang terbentuk dari deklarasi dengan
        // parameternya sendiri, jadi cukup ditelusuri dari sana.
        let mulai: Vec<String> = deklarasi.iter().map(|n| self.nama_sendiri(n)).collect();
        let g = Graf::baru(self, &mulai);
        let siklus = g.siklus_struk();
        let buntu = g.tidak_dapat_dibuat(&siklus);
        let mut salah = std::collections::BTreeSet::new();
        if !siklus.contains(&true) && !buntu.contains(&true) {
            return salah;
        }
        let komponen = graf::komponen(&g.isi);
        let mut dilapor: HashSet<usize> = HashSet::new();
        let mut terlihat: HashSet<usize> = HashSet::new();
        for (d, n) in mulai.iter().enumerate() {
            let i = g.indeks[n.as_str()];
            let sendiri = g.isi[i].iter().any(|j| komponen[*j] == komponen[i]);
            if !terlihat.insert(i) {
                continue;
            }
            if siklus[i] {
                dilapor.insert(komponen[i]);
                salah.insert(d);
            } else if buntu[i] && sendiri && g.enumerasi(i).is_some() && dilapor.insert(komponen[i])
            {
                salah.insert(d);
            }
        }
        // `struk A<T> { x: A<bil> }`: siklusnya hanya di antara susunannya.
        for (i, n) in g.nama.iter().enumerate() {
            if siklus[i] && dilapor.insert(komponen[i]) {
                let dasar = self.dasar_tipe(n);
                salah.extend(deklarasi.iter().position(|d| *d == dasar));
            }
        }
        salah
    }
}

/// Tipe-tipe yang saling memuat secara langsung.
struct Graf<'a> {
    sema: &'a Sema,
    nama: Vec<&'a str>,
    indeks: HashMap<&'a str, usize>,
    /// Simpul yang dimuat tiap tipe, dengan pengulangan.
    isi: Vec<Vec<usize>>,
}

impl<'a> Graf<'a> {
    fn baru(sema: &'a Sema, mulai: &'a [String]) -> Self {
        let mut g = Graf {
            sema,
            nama: Vec::new(),
            indeks: HashMap::new(),
            isi: Vec::new(),
        };
        for n in mulai {
            g.simpul(n);
        }
        while let Some(n) = g.nama.get(g.isi.len()).copied() {
            let isi = sema.isi_tipe(n).into_iter().filter_map(nama_langsung);
            let isi = isi.map(|m| g.simpul(m)).collect();
            g.isi.push(isi);
        }
        g
    }

    fn simpul(&mut self, n: &'a str) -> usize {
        let berikut = self.nama.len();
        let i = *self.indeks.entry(n).or_insert(berikut);
        if i == berikut {
            self.nama.push(n);
        }
        i
    }

    fn enumerasi(&self, i: usize) -> Option<&'a EnumInfo> {
        self.sema.enumerasi.get(self.nama[i]).map(|e| &**e)
    }

    /// Struk yang ikut dalam siklus tanpa satu pun enumerasi.
    fn siklus_struk(&self) -> Vec<bool> {
        let struk = |i: usize| self.enumerasi(i).is_none();
        let isi = self.isi.iter().enumerate().map(|(i, isi)| {
            let isi = isi.iter().copied().filter(|j| struk(i) && struk(*j));
            isi.collect()
        });
        graf::dalam_siklus(&isi.collect::<Vec<_>>())
    }

    /// Tipe yang tidak punya satu nilai pun. Dihitung dari yang dapat dibuat:
    /// struk bila semua medannya dapat dibuat, enumerasi bila semua muatan
    /// salah satu variannya dapat dibuat. Setiap sisi dikunjungi sekali.
    /// Yang sudah dilaporkan di `siklus` dianggap dapat dibuat, supaya
    /// pemakainya tidak ikut disalahkan.
    fn tidak_dapat_dibuat(&self, siklus: &[bool]) -> Vec<bool> {
        // Satu kelompok per struk dan per varian: pemiliknya, dan banyak
        // isinya yang belum diketahui dapat dibuat.
        let mut kelompok: Vec<(usize, usize)> = Vec::new();
        let mut dipakai: Vec<Vec<usize>> = vec![Vec::new(); self.nama.len()];
        let mut siap: Vec<usize> = (0..siklus.len()).filter(|i| siklus[*i]).collect();
        for (i, isi) in self.isi.iter().enumerate() {
            let mut isi = isi.iter();
            let langsung = |m: &Vec<Ty>| m.iter().filter(|t| nama_langsung(t).is_some()).count();
            let banyak: Vec<usize> = match self.enumerasi(i) {
                Some(e) => e.muatan.iter().map(langsung).collect(),
                None => vec![isi.len()],
            };
            for n in banyak {
                for j in isi.by_ref().take(n) {
                    dipakai[*j].push(kelompok.len());
                }
                if n == 0 {
                    siap.push(i);
                }
                kelompok.push((i, n));
            }
        }
        let mut buntu = vec![true; self.nama.len()];
        while let Some(i) = siap.pop() {
            if !std::mem::replace(&mut buntu[i], false) {
                continue;
            }
            for k in &dipakai[i] {
                let (pemilik, sisa) = &mut kelompok[*k];
                *sisa -= 1;
                if *sisa == 0 {
                    siap.push(*pemilik);
                }
            }
        }
        buntu
    }
}
