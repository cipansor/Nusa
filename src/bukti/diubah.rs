//! Yang dapat berubah saat sebuah blok dijalankan. Dipakai loop: badannya
//! dibuktikan dari keadaan sembarang, tetapi yang tidak pernah ditulisnya
//! tetap diketahui, sampai ke medan struknya.

use super::*;
use crate::analisis::metode_mengubah;
use std::collections::{BTreeMap, BTreeSet};

/// Bagian sebuah variabel yang diubah.
#[derive(Default)]
struct Bagian {
    /// Variabelnya sendiri ditugasi, jadi panjangnya juga dapat berubah.
    seluruh: bool,
    /// Medan yang ditulis atau dipinjam `&ubah`; kosong berarti isinya.
    medan: BTreeSet<Vec<String>>,
}

#[derive(Default)]
pub(super) struct Diubah(BTreeMap<String, Bagian>);

/// Arti nama yang dideklarasikan di dalam blok yang ditelusuri.
#[derive(Clone)]
enum Lokal {
    /// Milik blok itu sendiri: perubahannya tidak terlihat di luar.
    Sendiri,
    /// Ikatan `kasus` ke dalam tempat ini, yang boleh diubah.
    Bagian(Rc<(String, Vec<String>)>),
}

type Lingkup = Peta<Lokal>;

struct Penulis<'a> {
    sema: &'a Sema,
    hasil: Diubah,
}

/// Variabel tempat `e` dan medan di dalamnya, sampai indeks pertamanya.
/// Sesudah indeks, yang berubah dianggap seluruh lariknya.
fn akar_medan(e: &Expr) -> Option<(&str, Vec<String>)> {
    let mut medan = Vec::new();
    let mut e = e;
    loop {
        e = match &e.kind {
            ExprKind::Var(n) => {
                medan.reverse();
                return Some((n, medan));
            }
            ExprKind::Medan { dasar, nama } => {
                medan.push(nama.clone());
                dasar
            }
            ExprKind::Indeks { dasar, .. } => {
                medan.clear();
                dasar
            }
            _ => return None,
        };
    }
}

impl Diubah {
    pub(super) fn oleh_blok(sema: &Sema, b: &Block) -> Self {
        let hasil = Diubah::default();
        let mut p = Penulis { sema, hasil };
        p.blok(b, &Lingkup::new());
        p.hasil
    }

    /// Tambahkan yang dapat berubah saat `e` dihitung.
    pub(super) fn dan_ekspresi(self, sema: &Sema, e: &Expr) -> Self {
        let mut p = Penulis { sema, hasil: self };
        p.ekspresi(e, &Lingkup::new());
        p.hasil
    }

    pub(super) fn nama(&self) -> impl Iterator<Item = &String> {
        self.0.keys()
    }
}

impl Penulis<'_> {
    /// Isi `tempat` ditulis; `seluruh` bila variabelnya sendiri ditugasi.
    fn catat(&mut self, tempat: &Expr, seluruh: bool, l: &Lingkup) {
        let Some((akar, medan)) = akar_medan(tempat) else {
            return;
        };
        let (akar, medan, seluruh) = match l.get(akar) {
            Some(Lokal::Sendiri) => return,
            Some(Lokal::Bagian(t)) => (t.0.clone(), t.1.clone(), false),
            None => (akar.to_string(), medan, seluruh),
        };
        let b = self.hasil.0.entry(akar).or_default();
        b.seluruh |= seluruh;
        b.medan.insert(medan);
    }

    /// `e` pinjaman `&ubah` yang diserahkan, bukan dibaca isinya.
    fn pinjaman_ubah(&self, e: &Expr) -> bool {
        !self.sema.baca_lewat.contains(&e.id)
            && matches!(self.sema.tipe.get(&e.id), Some(Ty::Ref { ubah: true, .. }))
    }

    fn ekspresi(&mut self, e: &Expr, l: &Lingkup) {
        let mut semua = Vec::new();
        e.telusuri_dangkal(&mut |x| semua.push(x), &mut |_| {});
        // Yang hanya dilihat isinya oleh simpul di atasnya. Simpul di atas
        // selalu lebih dulu.
        let mut dilihat: HashSet<u32> = HashSet::new();
        for x in semua {
            match &x.kind {
                ExprKind::Medan { dasar, .. }
                | ExprKind::Indeks { dasar, .. }
                | ExprKind::Potong { dasar, .. }
                | ExprKind::Alamat { ubah: false, dasar } => {
                    dilihat.insert(dasar.id);
                }
                ExprKind::Alamat { ubah: true, dasar } => self.catat(dasar, false, l),
                ExprKind::Panggil { nama, args, .. } => {
                    let Some(a) = args.first() else {
                        continue;
                    };
                    let kanonik = crate::analisis::bawaan_kanonik(
                        nama.strip_prefix("__metode__").unwrap_or(nama),
                    );
                    if metode_mengubah(kanonik) {
                        self.catat(a, false, l);
                    } else if matches!(kanonik, "panjang" | "ambil" | "punya") {
                        dilihat.insert(a.id);
                    }
                }
                ExprKind::Var(_) if self.pinjaman_ubah(x) && !dilihat.contains(&x.id) => {
                    self.catat(x, false, l)
                }
                ExprKind::Jika(p) => {
                    self.blok(&p.maka, l);
                    self.blok(&p.lain, l);
                }
                ExprKind::Cocok(p) => {
                    dilihat.insert(p.nilai.id);
                    self.kasus(&p.nilai, &p.kasus, p.lainnya.as_ref(), l);
                }
                ExprKind::Closure(c) => {
                    let mut dalam = l.clone();
                    for p in &c.params {
                        dalam.insert(p.nama.clone(), Lokal::Sendiri);
                    }
                    self.blok(&c.badan, &dalam);
                }
                _ => {}
            }
        }
    }

    fn kasus(&mut self, nilai: &Expr, kasus: &[Kasus], lainnya: Option<&Block>, l: &Lingkup) {
        let tempat = match &nilai.kind {
            ExprKind::Alamat { ubah: true, dasar } => Some(&**dasar),
            _ => self.pinjaman_ubah(nilai).then_some(nilai),
        };
        let arti = tempat.and_then(akar_medan).map(|(akar, medan)| {
            let bagian = |t| Lokal::Bagian(Rc::new(t));
            match l.get(akar) {
                Some(l) => l.clone(),
                None => bagian((akar.to_string(), medan)),
            }
        });
        let arti = arti.unwrap_or(Lokal::Sendiri);
        let pohon = cocok::pohon(self.sema, nilai);
        for (i, k) in kasus.iter().enumerate() {
            let mut dalam = l.clone();
            for (n, _) in pohon.iter().filter_map(|p| p.ikat.get(i)).flatten() {
                dalam.insert(n.clone(), arti.clone());
            }
            self.blok(&k.badan, &dalam);
        }
        if let Some(b) = lainnya {
            self.blok(b, l);
        }
    }

    fn blok(&mut self, b: &Block, l: &Lingkup) {
        let mut l = l.clone();
        for s in &b.stmts {
            match s {
                Stmt::Ikat { nama, nilai, .. } => {
                    self.ekspresi(nilai, &l);
                    l.insert(nama.clone(), Lokal::Sendiri);
                    continue;
                }
                Stmt::Tugas { target, .. } => {
                    self.catat(target, matches!(target.kind, ExprKind::Var(_)), &l)
                }
                Stmt::Cocok {
                    nilai,
                    kasus,
                    lainnya,
                    ..
                } => {
                    // Isi `&ubah tempat` hanya berubah lewat ikatannya.
                    match &nilai.kind {
                        ExprKind::Alamat { dasar, .. } => self.ekspresi(dasar, &l),
                        ExprKind::Var(_) => {}
                        _ => self.ekspresi(nilai, &l),
                    }
                    self.kasus(nilai, kasus, lainnya.as_ref(), &l);
                    continue;
                }
                _ => {}
            }
            // Klausa kontrak ikut ditelusuri; tidak ada yang ditulisnya.
            s.ekspresi_langsung(&mut |e| self.ekspresi(e, &l));
            let dalam = match s {
                Stmt::UntukRentang { nama, .. } | Stmt::UntukIsi { nama, .. } => {
                    let mut dalam = l.clone();
                    dalam.insert(nama.clone(), Lokal::Sendiri);
                    if let Stmt::UntukIsi { kedua: Some(k), .. } = s {
                        dalam.insert(k.clone(), Lokal::Sendiri);
                    }
                    dalam
                }
                _ => l.clone(),
            };
            s.blok_langsung(&mut |b| self.blok(b, &dalam));
        }
        if let Some(n) = &b.nilai {
            self.ekspresi(n, &l);
        }
    }
}

impl<'a> Vc<'a> {
    /// Ganti yang diubah sebuah loop dengan nilai sembarang. Ini
    /// overapproximation yang sound: nilai setelah loop boleh apa saja, bukan
    /// salinan keadaan badan iterasi terakhir.
    pub(super) fn havok_diubah(&mut self, j: &mut Jalur, d: &Diubah) {
        for (nama, u) in &d.0 {
            let asal = Jejak::nama(nama, &j.env);
            if u.seluruh {
                let Some(lama) = j.env.get(nama).cloned() else {
                    // Lewat pinjaman, yang diganti isi tempat asalnya.
                    self.lupakan(&asal, j);
                    continue;
                };
                let baru = match &lama.ty {
                    // Pinjaman lain ke larik yang panjangnya sama.
                    Ty::Ref { dalam, .. } => {
                        let panjang = lama.panjang.filter(|_| panjang_tipe(dalam).is_some());
                        Nl::baru("0", lama.ty.clone()).berpanjang(panjang)
                    }
                    ty => self.sembarang(nama, ty, j),
                };
                j.env.ubah(nama, baru);
                continue;
            }
            // Medan di dalam medan yang sudah dilupakan tidak perlu lagi.
            let mut terakhir: Option<&Vec<String>> = None;
            for medan in &u.medan {
                if terakhir.is_some_and(|t| medan.starts_with(t)) {
                    continue;
                }
                terakhir = Some(medan);
                let mut jejak = asal.clone();
                let medan = medan.iter().cloned().map(Langkah::Medan);
                jejak.langkah.extend(medan);
                self.lupakan(&jejak, j);
            }
        }
    }
}
