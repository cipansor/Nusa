//! Penurunan AST + hasil analisis menjadi [`Kode`] terselesaikan.

use super::kode::*;
use super::nilai::{Proyeksi, Teks};
use crate::analisis::pola::{Simpul, Tuju, Uji};
use crate::analisis::{bawaan_kanonik, urutan_nilai, Cara, Dipanggil, Panggilan, Sema, Tangkapan};
use crate::sintaks::ast::{
    self, letak, BinOp, Closure, Expr, ExprKind, Prog, Stmt, TipeFungsi, Ty, UnOp, HIMPUNAN_BARU,
    PETA_BARU,
};
use crate::sistem::Sistem;
use std::collections::HashMap;
use std::rc::Rc;

pub(crate) fn turunkan(prog: &Prog, sema: &Sema) -> Kode {
    let mut indeks: HashMap<&str, u32> = HashMap::new();
    for (i, f) in prog.fungsi.iter().enumerate() {
        indeks.entry(f.nama.as_str()).or_insert(i as u32);
    }
    let utama = prog
        .fungsi
        .iter()
        .position(|f| f.nama == "utama" && !f.luar)
        .map(|i| i as u32);
    let mut fungsi = Vec::with_capacity(prog.fungsi.len());
    let mut closure = Vec::new();
    for f in &prog.fungsi {
        let mut t = Penurun {
            prog,
            modul: f.modul,
            sema,
            indeks: &indeks,
            lingkup: Lingkup::default(),
            slot: 0,
            antar: HashMap::new(),
            literal: HashMap::new(),
            closure,
        };
        let mut params = Vec::with_capacity(f.params.len());
        for p in &f.params {
            let s = t.slot_baru(&p.nama);
            debug_assert_eq!(s as usize, params.len());
            params.push(jenis_param(&p.ty));
        }
        let badan = match f.lemma {
            true => Default::default(),
            false => t.blok(&f.badan),
        };
        fungsi.push(Fungsi {
            nama: Rc::from(f.nama.as_str()),
            jumlah_slot: t.slot,
            params: params.into_boxed_slice(),
            badan,
        });
        closure = t.closure;
    }
    fungsi.append(&mut closure);
    Kode {
        fungsi,
        utama,
        berkas: prog.berkas.clone(),
        peta_baris: Vec::new(),
    }
}

fn jenis_param(t: &Ty) -> JenisParam {
    match t {
        Ty::Ref { .. } => JenisParam::Rujukan,
        Ty::Irisan(_) => JenisParam::Irisan,
        _ => JenisParam::Biasa,
    }
}

struct Penurun<'a> {
    prog: &'a Prog,
    modul: u32,
    sema: &'a Sema,
    indeks: &'a HashMap<&'a str, u32>,
    lingkup: Lingkup<'a>,
    slot: u32,
    antar: HashMap<String, Rc<str>>,
    literal: HashMap<String, Teks>,
    /// Badan semua closure sejauh ini. Indeksnya mengikuti fungsi biasa.
    closure: Vec<Fungsi>,
}

fn tipe_tetap(t: &Ty) -> bool {
    matches!(t, Ty::Array(_, _))
        || matches!(t, Ty::Ref { dalam, .. } if matches!(&**dalam, Ty::Array(_, _)))
}

fn wadah_ulang(t: &Ty) -> bool {
    matches!(t, Ty::Daftar(_) | Ty::Array(_, _))
        || matches!(t, Ty::Ref { dalam, .. } if matches!(&**dalam, Ty::Daftar(_) | Ty::Array(_, _)))
}

fn tanpa_ref(t: &Ty) -> &Ty {
    match t {
        Ty::Ref { dalam, .. } => tanpa_ref(dalam),
        lain => lain,
    }
}

fn bulat(t: &Ty) -> bool {
    matches!(
        t,
        Ty::Bil | Ty::Bil32 | Ty::Bil8 | Ty::Nat | Ty::Nat8 | Ty::Huruf
    )
}

/// `x = nilai`; `rujukan` bila `x` rujukan yang isinya diganti. `x = x`
/// tidak menyalin apa pun: bentuk itu muncul dari
/// `x = jika a { x[i] = v; x } lain { x }`.
fn tugas_var(slot: u32, nilai: E, ty: &Ty, rujukan: bool) -> S {
    match nilai {
        E::Var(asal) if asal == slot => S::Blok(Box::new([])),
        nilai if rujukan => S::TugasIsi { slot, nilai },
        nilai if bulat(ty) => S::TugasVarBulat { slot, nilai },
        nilai => S::TugasVar { slot, nilai },
    }
}

fn sajian(t: &Ty) -> Sajian {
    match tanpa_ref(t) {
        Ty::Nat | Ty::Nat8 => Sajian::Nat,
        Ty::Huruf => Sajian::Huruf,
        _ => Sajian::Biasa,
    }
}

/// Nama yang terlihat. Mencarinya tidak bergantung pada banyaknya variabel.
#[derive(Default)]
struct Lingkup<'a> {
    /// Slot tiap nama; yang terdalam paling akhir.
    nama: HashMap<&'a str, Vec<u32>>,
    /// Nama yang diikat, menurut urutannya.
    urut: Vec<&'a str>,
    /// Panjang `urut` saat tiap lingkup dibuka.
    batas: Vec<usize>,
}

/// `nilai` menurut urutan dihitungnya, masing-masing dengan tempatnya.
fn susun_isi(nilai: impl Iterator<Item = (usize, E)>) -> Isi {
    let (letak, nilai): (Vec<usize>, Vec<E>) = nilai.unzip();
    let berurutan = letak.iter().enumerate().all(|(i, l)| i == *l);
    Isi {
        nilai: nilai.into(),
        letak: (!berurutan).then(|| letak.into()),
    }
}

fn galat(pesan: String) -> E {
    E::Galat(Rc::from(pesan))
}

impl<'a> Penurun<'a> {
    fn rc(&mut self, s: &str) -> Rc<str> {
        if let Some(r) = self.antar.get(s) {
            return r.clone();
        }
        let r: Rc<str> = Rc::from(s);
        self.antar.insert(s.to_string(), r.clone());
        r
    }

    /// Literal teks yang isinya sama berbagi satu penyangga.
    fn teks(&mut self, s: &str) -> Teks {
        if let Some(t) = self.literal.get(s) {
            return t.clone();
        }
        let t = Teks::dari(s.as_bytes().to_vec());
        self.literal.insert(s.to_string(), t.clone());
        t
    }

    fn tipe(&self, e: &Expr) -> Ty {
        self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil)
    }

    /// `e` bertipe `Peta` atau `Himpunan` (atau rujukan ke sana).
    fn peta(&self, e: &Expr) -> bool {
        let t = self.sema.tipe.get(&e.id);
        t.is_some_and(|t| tanpa_ref(t).berkunci().is_some())
    }

    /// `e` bertipe rujukan, tetapi yang dipakai isinya.
    fn isinya(&self, e: &Expr) -> bool {
        self.sema.baca_lewat.contains(&e.id)
    }

    fn slot_baru(&mut self, nama: &'a str) -> u32 {
        let s = self.slot;
        self.slot += 1;
        self.beri_nama(nama, s);
        s
    }

    fn beri_nama(&mut self, nama: &'a str, slot: u32) {
        self.lingkup.nama.entry(nama).or_default().push(slot);
        self.lingkup.urut.push(nama);
    }

    fn cari(&self, nama: &str) -> Option<u32> {
        self.lingkup.nama.get(nama)?.last().copied()
    }

    fn masuk(&mut self) {
        self.lingkup.batas.push(self.lingkup.urut.len());
    }

    fn keluar(&mut self) {
        let batas = self.lingkup.batas.pop().unwrap_or(0);
        for n in self.lingkup.urut.drain(batas..) {
            if let Some(s) = self.lingkup.nama.get_mut(n) {
                s.pop();
            }
        }
    }

    // ---- pernyataan ------------------------------------------------------

    fn blok(&mut self, b: &'a ast::Block) -> Blok {
        self.masuk();
        let isi = self.stmts(&b.stmts);
        self.keluar();
        isi
    }

    fn stmts(&mut self, stmts: &'a [Stmt]) -> Blok {
        self.pernyataan(stmts).into()
    }

    /// Pernyataan yang sungguh dijalankan: tanpa pemanggilan lemma.
    fn pernyataan(&mut self, stmts: &'a [Stmt]) -> Vec<S> {
        let sema = self.sema;
        let jalan = stmts.iter().filter(|s| !sema.hanya_bukti(s));
        jalan.map(|s| self.stmt(s)).collect()
    }

    fn stmt(&mut self, st: &'a Stmt) -> S {
        match st {
            Stmt::Ikat { nama, nilai, .. } => {
                // Slotnya dipesan dulu, tetapi namanya baru berlaku sesudah
                // nilainya: `tetap x = jika a { x } lain { 0 }` membaca `x`
                // yang lama.
                let slot = self.slot;
                self.slot += 1;
                let s = match self.tanam(nilai, &|nilai| S::Ikat { slot, nilai }) {
                    Some(s) => s,
                    None => S::Ikat {
                        slot,
                        nilai: self.simpan(nilai),
                    },
                };
                self.beri_nama(nama, slot);
                s
            }
            Stmt::Tugas {
                target,
                nilai,
                span,
            } => {
                let ty_nilai = self.tipe(nilai);
                let rujukan = self.isinya(target);
                let mut dahulu = None;
                let nilai = match (&target.kind, &nilai.kind) {
                    (ExprKind::Var(n), ExprKind::Jika(_) | ExprKind::Cocok(_)) => {
                        let slot = self.cari(n);
                        let tugas = |nilai| match slot {
                            Some(slot) => tugas_var(slot, nilai, &ty_nilai, rujukan),
                            None => S::Ekspresi {
                                e: galat(format!("variabel `{}` tidak ada", n)),
                                ty: Ty::Kosong,
                            },
                        };
                        if let Some(s) = self.tanam(nilai, &tugas) {
                            return s;
                        }
                        self.simpan(nilai)
                    }
                    // Tujuannya dievaluasi sesudah nilainya, dan hanya sekali.
                    (_, ExprKind::Jika(_) | ExprKind::Cocok(_)) => {
                        let slot = self.slot;
                        self.slot += 1;
                        dahulu = self.tanam(nilai, &|nilai| S::Ikat { slot, nilai });
                        E::Var(slot)
                    }
                    _ => self.simpan(nilai),
                };
                let tugas = match &target.kind {
                    ExprKind::Var(n) => match self.cari(n) {
                        Some(slot) => tugas_var(slot, nilai, &ty_nilai, rujukan),
                        None => S::Blok(Box::new([
                            S::Ekspresi {
                                e: nilai,
                                ty: Ty::Kosong,
                            },
                            S::Ekspresi {
                                e: galat(format!("variabel `{}` tidak ada", n)),
                                ty: Ty::Kosong,
                            },
                        ])),
                    },
                    ExprKind::Indeks { dasar, indeks } if self.peta(dasar) => S::TugasKunci {
                        peta: self.eks(dasar),
                        kunci: self.simpan(indeks),
                        nilai,
                    },
                    // `d[0].a[f(&ubah d)] = v`: indeks dapat memindahkan atau
                    // menghapus elemen yang memuat lariknya, jadi tempatnya
                    // diurai ulang setelah indeks dievaluasi. Elemen berupa
                    // rujukan ditembus, bukan diganti.
                    ExprKind::Indeks { dasar, indeks }
                        if rujukan || lewat_indeks(dasar) && !indeks.tanpa_panggilan() =>
                    {
                        S::TugasTempat {
                            tempat: self.tempat(target),
                            nilai,
                            baris: letak(self.modul, *span),
                        }
                    }
                    ExprKind::Indeks { dasar, indeks } => S::TugasIndeks {
                        dasar: self.eks(dasar),
                        indeks: self.eks(indeks),
                        nilai,
                        baris: letak(self.modul, *span),
                    },
                    // `l[i].x = v`: struk disalin saat dibaca dari wadah, jadi
                    // tulis-balik lewat variabel tidak cukup; tulis menembus
                    // tempatnya.
                    ExprKind::Medan { dasar, .. } if lewat_indeks(dasar) => S::TugasTempat {
                        tempat: self.tempat(target),
                        nilai,
                        baris: letak(self.modul, *span),
                    },
                    ExprKind::Medan { .. } => match self.jalur_medan(target) {
                        Some((slot, jalur)) => S::TugasMedan {
                            slot,
                            jalur: jalur.into(),
                            nilai,
                        },
                        None => S::TugasTempat {
                            tempat: self.tempat(target),
                            nilai,
                            baris: letak(self.modul, *span),
                        },
                    },
                    _ => S::Ekspresi {
                        e: nilai,
                        ty: Ty::Kosong,
                    },
                };
                match dahulu {
                    Some(d) => S::Blok(Box::new([d, tugas])),
                    None => tugas,
                }
            }
            Stmt::Jika {
                kond, maka, lain, ..
            } => S::Jika {
                kond: self.eks(kond),
                maka: self.blok(maka),
                lain: lain.as_ref().map(|l| self.blok(l)),
            },
            Stmt::Selama { kond, badan, .. } => S::Selama {
                kond: self.eks(kond),
                badan: self.blok(badan),
            },
            Stmt::UntukRentang {
                nama,
                dari,
                sampai,
                inklusif,
                badan,
                ..
            } => {
                let dari = self.eks(dari);
                let sampai = self.eks(sampai);
                self.masuk();
                let slot = self.slot_baru(nama);
                let badan = self.blok(badan);
                self.keluar();
                S::UntukRentang {
                    slot,
                    dari,
                    sampai,
                    inklusif: *inklusif,
                    badan,
                }
            }
            Stmt::UntukIsi {
                nama,
                kedua,
                wadah,
                badan,
                ..
            } => {
                let wadah = self.eks(wadah);
                self.masuk();
                let slot = self.slot_baru(nama);
                let kedua = kedua.as_ref().map(|n| self.slot_baru(n));
                let badan = self.blok(badan);
                self.keluar();
                S::UntukIsi {
                    slot,
                    kedua,
                    wadah,
                    badan,
                }
            }
            Stmt::Kembali(None, _) => S::Kembali(None),
            Stmt::Kembali(Some(e), _) => match self.tanam(e, &|nilai| S::Kembali(Some(nilai))) {
                Some(s) => s,
                None => S::Kembali(Some(self.simpan(e))),
            },
            Stmt::Tegas { kond, pesan, span } => S::Tegas {
                kond: self.eks(kond),
                pesan: pesan.as_ref().map(|p| self.eks(p)),
                baris: letak(self.modul, *span),
            },
            Stmt::Ekspresi(e) => S::Ekspresi {
                ty: self.tipe(e),
                e: self.eks(e),
            },
            Stmt::Henti(_) => S::Henti,
            Stmt::Lanjut(_) => S::Lanjut,
            Stmt::Blok(b) => S::Blok(self.blok(b)),
            Stmt::Takaman(b) => S::Takaman(self.blok(b)),
            Stmt::Cocok {
                nilai,
                kasus,
                lainnya,
                ..
            } => {
                let e = self.nilai_cocok(nilai);
                let kasus = self.kasus(nilai, kasus, lainnya.as_ref(), |t, b| t.stmts(&b.stmts));
                S::Cocok { nilai: e, kasus }
            }
        }
    }

    /// Nilai yang dicocokkan. Rujukan `&ubah` dibiarkan sebagai rujukan,
    /// karena ikatan muatannya merujuk tempat yang sama.
    fn nilai_cocok(&mut self, nilai: &'a Expr) -> E {
        match self.tipe(nilai) {
            Ty::Ref { ubah: true, .. } => self.simpan(nilai),
            _ => self.eks(nilai),
        }
    }

    /// Kasus-kasus `cocok` atas `nilai`; `isi` menurunkan tiap bloknya di
    /// lingkup yang juga memuat ikatan muatannya.
    fn kasus<B>(
        &mut self,
        nilai: &Expr,
        kasus: &'a [ast::Kasus],
        lainnya: Option<&'a ast::Block>,
        mut isi: impl FnMut(&mut Self, &'a ast::Block) -> B,
    ) -> Kasus<B> {
        let ty = self.tipe(nilai);
        let sema = self.sema;
        let pohon = sema.pohon.get(&nilai.id);
        let jalur = |mut t: u32| -> JalurMuatan {
            let mut j = Vec::new();
            while let Some(a) = pohon.and_then(|p| p.tempat[t as usize].asal) {
                j.push(a.muatan as usize);
                t = a.tempat;
            }
            j.reverse();
            j.into()
        };
        let akar = match &nilai.kind {
            ExprKind::Var(n) if !matches!(ty, Ty::Ref { .. }) => self.cari(n),
            _ => None,
        };
        let mut turun = |t: &mut Self, k: Option<(usize, u32)>, b: &'a ast::Block| {
            t.masuk();
            let ikat: Box<[IkatMuatan]> = k
                .and_then(|(i, id)| Some((pohon?, pohon?.ikat.get(i)?, id)))
                .into_iter()
                .flat_map(|(p, ikat, id)| ikat.iter().map(move |(n, tempat)| (p, n, *tempat, id)))
                .map(|(p, n, tempat, id)| IkatMuatan {
                    slot: t.slot_baru(n),
                    jalur: jalur(tempat),
                    cara: sema.ikatan(&ty, id, &p.tempat[tempat as usize].ty),
                })
                .collect();
            let isi = isi(t, b);
            t.keluar();
            (ikat, isi)
        };
        Kasus {
            simpul: pohon
                .iter()
                .flat_map(|p| &p.simpul)
                .map(|s| SimpulUji {
                    jalur: jalur(s.tempat),
                    uji: tabel_uji(sema, pohon.map(|p| &p.tempat[s.tempat as usize].ty), s),
                })
                .collect(),
            mulai: pohon.map_or(Tuju::Lainnya, |p| p.akar),
            isi: kasus
                .iter()
                .enumerate()
                .map(|(i, k)| turun(self, Some((i, k.id)), &k.badan))
                .collect(),
            lainnya: lainnya.map(|b| turun(self, None, b).1),
            akar,
        }
    }

    /// `jika`/`cocok` yang hasilnya langsung disimpan: `tetap x = jika k { a }
    /// lain { b }` menjadi `jika k { x = a } lain { x = b }`. Selain lebih
    /// cepat, cabangnya boleh memuat `kembali`, `henti`, dan `lanjut`. `None`
    /// bila `e` ekspresi biasa.
    fn tanam(&mut self, e: &'a Expr, simpan: &dyn Fn(E) -> S) -> Option<S> {
        let cabang = |t: &mut Self, b: &'a ast::Block| -> Blok {
            let mut isi = t.pernyataan(&b.stmts);
            isi.extend(b.nilai.as_ref().and_then(|n| t.akhir(n, simpan)));
            isi.into()
        };
        Some(match &e.kind {
            ExprKind::Jika(p) => {
                let kond = self.eks(&p.kond);
                let mut turun = |b| {
                    self.masuk();
                    let isi = cabang(self, b);
                    self.keluar();
                    isi
                };
                S::Jika {
                    kond,
                    maka: turun(&p.maka),
                    lain: Some(turun(&p.lain)),
                }
            }
            ExprKind::Cocok(p) => {
                let nilai = self.nilai_cocok(&p.nilai);
                let kasus = self.kasus(&p.nilai, &p.kasus, p.lainnya.as_ref(), cabang);
                S::Cocok { nilai, kasus }
            }
            _ => return None,
        })
    }

    /// Nilai di akhir badan closure atau cabang yang ditanam. `None` bila `n`
    /// pemanggilan lemma.
    fn akhir(&mut self, n: &'a Expr, simpan: &dyn Fn(E) -> S) -> Option<S> {
        if self.sema.panggil_lemma(n) {
            return None;
        }
        let tanam = self.tanam(n, simpan);
        Some(tanam.unwrap_or_else(|| simpan(self.simpan(n))))
    }

    /// Cabang bernilai di dalam ekspresi yang lebih besar.
    fn cabang(&mut self, b: &'a ast::Block) -> Cabang {
        Cabang {
            isi: self.stmts(&b.stmts),
            nilai: b.nilai.as_ref().map(|n| self.simpan(n)),
        }
    }

    fn medan_indeks(&self, t: &Ty, nama: &str) -> Option<usize> {
        let t = match t {
            Ty::Ref { dalam, .. } => &**dalam,
            lain => lain,
        };
        match t {
            Ty::Nama(n) => self
                .sema
                .struk
                .get(n)
                .and_then(|s| s.indeks.get(nama).copied()),
            _ => None,
        }
    }

    /// Akar variabel dan jalur medan dari `x.a.b`; `None` bila akarnya bukan
    /// variabel (nilai sementara: tidak ada yang dapat ditulis).
    fn jalur_medan(&mut self, e: &'a Expr) -> Option<(u32, Vec<Proyeksi>)> {
        let mut jalur = Vec::new();
        let mut kini = e;
        loop {
            match &kini.kind {
                ExprKind::Var(n) => {
                    jalur.reverse();
                    return Some((self.cari(n)?, jalur));
                }
                ExprKind::Medan { dasar, nama } => {
                    let i = self.medan_indeks(&self.tipe(dasar), nama)?;
                    jalur.push(Proyeksi::Medan(i));
                    kini = dasar;
                }
                _ => return None,
            }
        }
    }

    // ---- tempat ----------------------------------------------------------

    fn tempat(&mut self, e: &'a Expr) -> P {
        match &e.kind {
            ExprKind::Var(n) => match self.cari(n) {
                Some(s) => P {
                    jenis: JenisP::Var(s),
                    stabil: true,
                },
                None => P {
                    jenis: JenisP::Lain(Box::new(galat(format!("variabel `{}` tidak ada", n)))),
                    stabil: false,
                },
            },
            ExprKind::Medan { dasar, nama } => {
                let td = self.tipe(dasar);
                let idx = self.medan_indeks(&td, nama);
                let d = self.tempat(dasar);
                let stabil = d.stabil;
                P {
                    jenis: JenisP::Medan {
                        dasar: Box::new(d),
                        idx,
                        nama: self.rc(nama),
                        rujukan: matches!(td, Ty::Ref { .. }),
                    },
                    stabil,
                }
            }
            // `&x` atas rujukan meminjam ulang isinya: rujukan yang sama.
            ExprKind::Alamat { dasar, .. } if self.isinya(dasar) => self.tempat(dasar),
            ExprKind::Alamat { dasar, .. } => {
                let d = self.tempat(dasar);
                let stabil = d.stabil;
                P {
                    jenis: JenisP::Alamat(Box::new(d)),
                    stabil,
                }
            }
            ExprKind::Indeks { dasar, indeks } if self.peta(dasar) => P {
                jenis: JenisP::Kunci {
                    peta: Box::new(self.tempat(dasar)),
                    kunci: Box::new(self.eks(indeks)),
                    baris: letak(self.modul, e.span),
                    rujukan: matches!(self.tipe(dasar), Ty::Ref { .. }),
                },
                stabil: false,
            },
            ExprKind::Indeks { dasar, indeks } => {
                let td = self.tipe(dasar);
                let d = self.tempat(dasar);
                let stabil = tipe_tetap(&td) && d.stabil;
                P {
                    jenis: JenisP::Indeks {
                        dasar: Box::new(d),
                        indeks: Box::new(self.eks(indeks)),
                        baris: letak(self.modul, e.span),
                        baris_indeks: letak(self.modul, indeks.span),
                        ulang: wadah_ulang(&td),
                        rujukan: matches!(td, Ty::Ref { .. }),
                    },
                    stabil,
                }
            }
            _ => P {
                jenis: JenisP::Lain(Box::new(self.eks(e))),
                stabil: false,
            },
        }
    }

    /// Ekspresi untuk disimpan (`eks_simpan` pada penafsir lama).
    fn simpan(&mut self, e: &'a Expr) -> E {
        if matches!(self.tipe(e), Ty::Ref { .. }) {
            match &e.kind {
                ExprKind::Var(_) => {
                    let p = self.tempat(e);
                    if matches!(p.jenis, JenisP::Var(_)) {
                        return E::Simpan(Box::new(p));
                    }
                    return E::Tempat(Box::new(p));
                }
                ExprKind::Medan { .. } | ExprKind::Indeks { .. } => {
                    let p = self.tempat(e);
                    return if p.stabil {
                        E::Simpan(Box::new(p))
                    } else {
                        E::Tempat(Box::new(p))
                    };
                }
                _ => {}
            }
        }
        self.eks(e)
    }

    // ---- ekspresi --------------------------------------------------------

    fn eks(&mut self, e: &'a Expr) -> E {
        match &e.kind {
            ExprKind::Bil(v) => E::Bulat(*v),
            ExprKind::Huruf(v) => E::Bulat(*v as i64),
            ExprKind::Pecah(v) => E::Pecah(*v),
            ExprKind::Teks(s) => E::Teks(self.teks(s)),
            ExprKind::Potong {
                dasar,
                dari,
                sampai,
                inklusif,
            } => E::Potong(Box::new(Potong {
                dasar: self.eks(dasar),
                dari: dari.as_ref().map(|x| self.eks(x)),
                sampai: sampai.as_ref().map(|x| self.eks(x)),
                inklusif: *inklusif,
                baris: letak(self.modul, e.span),
            })),
            ExprKind::Log(b) => E::Log(*b),
            ExprKind::Var(_) if self.sema.fungsi_nilai.contains_key(&e.id) => {
                match self.indeks.get(self.sema.fungsi_nilai[&e.id].as_str()) {
                    Some(&fungsi) => E::Closure(Box::new(BuatClosure {
                        fungsi,
                        tangkapan: Box::new([]),
                    })),
                    None => galat("fungsi tidak ditemukan".into()),
                }
            }
            ExprKind::Var(n) => match self.cari(n) {
                Some(s) => E::Var(s),
                None => galat(format!("variabel `{}` tidak ada", n)),
            },
            ExprKind::Alamat { dasar, .. } if self.isinya(dasar) => {
                E::Simpan(Box::new(self.tempat(dasar)))
            }
            ExprKind::Indeks { .. } if self.isinya(e) => E::Isi(Box::new(self.tempat(e))),
            ExprKind::Medan { .. } | ExprKind::Indeks { .. } | ExprKind::Alamat { .. } => {
                E::Tempat(Box::new(self.tempat(e)))
            }
            ExprKind::Biner(op, a, b) => {
                self.biner(*op, a, b, &self.tipe(e), letak(self.modul, e.span))
            }
            ExprKind::Uner(op, a) => match op {
                UnOp::Bukan => E::Bukan(Box::new(self.eks(a))),
                UnOp::Neg => {
                    let ty = self.tipe(e);
                    let a = Box::new(self.eks(a));
                    if ty == Ty::Pecah {
                        E::NegPecah(a)
                    } else {
                        E::NegBulat {
                            num: Num::dari(&ty),
                            a,
                            baris: letak(self.modul, e.span),
                        }
                    }
                }
            },
            ExprKind::Sebagai { nilai, ty: ke } => {
                let dari = self.tipe(nilai);
                let konversi = if dari == *ke {
                    Konversi::Sama
                } else if *ke == Ty::Teks {
                    Konversi::KeTeks(sajian(&dari))
                } else if dari == Ty::Teks {
                    match ke {
                        Ty::Pecah => Konversi::TeksKePecah,
                        _ => Konversi::TeksKeBulat { ke: Num::dari(ke) },
                    }
                } else if *ke == Ty::Pecah {
                    Konversi::KePecah {
                        dari: Num::dari(&dari),
                    }
                } else if dari == Ty::Pecah {
                    Konversi::DariPecah { ke: Num::dari(ke) }
                } else {
                    Konversi::Bulat {
                        dari: Num::dari(&dari),
                        ke: Num::dari(ke),
                    }
                };
                E::Sebagai {
                    a: Box::new(self.eks(nilai)),
                    konversi,
                    baris: letak(self.modul, e.span),
                }
            }
            ExprKind::StrukLit { nama, medan } => {
                let nama = &self.nama_lengkap(e, nama);
                let Some(info) = self.sema.struk.get(nama) else {
                    return galat(format!("struk `{}` tidak dikenal", nama));
                };
                if medan.len() != info.medan.len() {
                    return galat(format!("medan `{}` tidak lengkap", nama));
                }
                let isi = urutan_nilai(medan.iter().map(|(_, m)| m)).into_iter();
                let isi = isi.map(|i| {
                    let (nama, nilai) = &medan[i];
                    (
                        info.indeks.get(nama).copied().unwrap_or(i),
                        self.simpan(nilai),
                    )
                });
                let medan = susun_isi(isi);
                E::StrukLit {
                    nama: self.rc(nama),
                    medan,
                }
            }
            ExprKind::Varian {
                enumerasi,
                varian,
                muatan,
            } => {
                let enumerasi = &self.nama_lengkap(e, enumerasi);
                let indeks = self
                    .sema
                    .enumerasi
                    .get(enumerasi)
                    .and_then(|e| e.posisi(varian))
                    .unwrap_or(0);
                let sema = self.sema;
                let info = sema.enumerasi.get(enumerasi);
                let tipe = info.map_or(&[][..], |e| e.muatan_varian(varian));
                let isi = urutan_nilai(muatan).into_iter().map(|i| {
                    let nilai = self.simpan(&muatan[i]);
                    let kotak = tipe.get(i).is_some_and(|t| sema.dikotakkan(enumerasi, t));
                    let nilai = match kotak {
                        true => E::Kotak(Box::new(nilai)),
                        false => nilai,
                    };
                    (i, nilai)
                });
                let muatan = susun_isi(isi);
                E::Varian {
                    nama: self.rc(enumerasi),
                    indeks,
                    muatan,
                }
            }
            ExprKind::Ulang { nilai, n } => E::Ulang(Box::new(self.simpan(nilai)), *n),
            ExprKind::ArrayLit(isi) => E::Larik(isi.iter().map(|x| self.simpan(x)).collect()),
            ExprKind::Panggil { args, .. } => self.panggil(e, args),
            ExprKind::PanggilNilai { args, .. } => self.panggil(e, args),
            ExprKind::Closure(c) => match self.closure(e, c) {
                Some(b) => E::Closure(Box::new(b)),
                None => galat("closure tidak dikenali".into()),
            },
            ExprKind::Jika(p) => {
                let kond = self.eks(&p.kond);
                let mut turun = |b| {
                    self.masuk();
                    let c = self.cabang(b);
                    self.keluar();
                    c
                };
                E::Jika(Box::new(PilihJika {
                    kond,
                    maka: turun(&p.maka),
                    lain: turun(&p.lain),
                }))
            }
            ExprKind::Cocok(p) => {
                let nilai = self.nilai_cocok(&p.nilai);
                let kasus = self.kasus(&p.nilai, &p.kasus, p.lainnya.as_ref(), Self::cabang);
                E::Cocok(Box::new(PilihCocok { nilai, kasus }))
            }
        }
    }

    /// Nama struk atau enumerasi yang dibuat `e`; yang generik ditulis dengan
    /// isinya (`Kotak<bil>`).
    fn nama_lengkap(&self, e: &Expr, tertulis: &str) -> String {
        match self.sema.tipe.get(&e.id) {
            Some(Ty::Nama(n)) => n.clone(),
            _ => tertulis.to_string(),
        }
    }

    /// Operan sambungan: `huruf` menjadi teks satu byte.
    fn bagian_teks(&mut self, e: &'a Expr) -> Box<E> {
        let t = self.tipe(e);
        let a = Box::new(self.eks(e));
        if t == Ty::Teks {
            return a;
        }
        Box::new(E::Sebagai {
            a,
            konversi: Konversi::KeTeks(sajian(&t)),
            baris: letak(self.modul, e.span),
        })
    }

    fn biner(&mut self, op: BinOp, a: &'a Expr, b: &'a Expr, ty: &Ty, baris: u32) -> E {
        let kotak = |s: &mut Self, x: &'a Expr| Box::new(s.eks(x));
        match op {
            BinOp::Dan => return E::Dan(kotak(self, a), kotak(self, b)),
            BinOp::Atau => return E::Atau(kotak(self, a), kotak(self, b)),
            _ => {}
        }
        if *ty == Ty::Log {
            let ta = self.tipe(a);
            let jenis = jenis_banding(tanpa_ref(&ta));
            let op = match op {
                BinOp::Sama => OpBanding::Sama,
                BinOp::TidakSama => OpBanding::TidakSama,
                BinOp::Kecil => OpBanding::Kecil,
                BinOp::KecilSama => OpBanding::KecilSama,
                BinOp::Besar => OpBanding::Besar,
                BinOp::BesarSama => OpBanding::BesarSama,
                lain => {
                    return galat(format!(
                        "operator `{}` tidak menghasilkan log",
                        lain.simbol()
                    ))
                }
            };
            return E::Banding {
                op,
                jenis,
                a: kotak(self, a),
                b: kotak(self, b),
            };
        }
        if *ty == Ty::Teks {
            return E::Sambung(self.bagian_teks(a), self.bagian_teks(b));
        }
        let num = Num::dari(ty);
        match op {
            BinOp::GeserKiri | BinOp::GeserKanan => E::Geser {
                kiri: op == BinOp::GeserKiri,
                num,
                a: kotak(self, a),
                b: kotak(self, b),
                baris,
            },
            _ if *ty == Ty::Pecah => E::OpPecah {
                op: match op {
                    BinOp::Tambah => OpPecah::Tambah,
                    BinOp::Kurang => OpPecah::Kurang,
                    BinOp::Kali => OpPecah::Kali,
                    BinOp::Bagi => OpPecah::Bagi,
                    BinOp::Sisa => OpPecah::Sisa,
                    _ => OpPecah::Lain,
                },
                a: kotak(self, a),
                b: kotak(self, b),
            },
            BinOp::Bagi | BinOp::Sisa => E::Bagi {
                sisa: op == BinOp::Sisa,
                num,
                a: kotak(self, a),
                b: kotak(self, b),
                baris,
            },
            BinOp::Tambah | BinOp::Kurang | BinOp::Kali => E::Arit {
                op: match op {
                    BinOp::Tambah => OpArit::Tambah,
                    BinOp::Kurang => OpArit::Kurang,
                    _ => OpArit::Kali,
                },
                num,
                a: kotak(self, a),
                b: kotak(self, b),
                baris,
            },
            lain => galat(format!(
                "operator `{}` tidak didukung di sini",
                lain.simbol()
            )),
        }
    }

    fn panggil(&mut self, e: &'a Expr, args: &'a [Expr]) -> E {
        match self.sema.panggil.get(&e.id) {
            Some(Panggilan::Bawaan(n)) => {
                self.bawaan(bawaan_kanonik(n), args, letak(self.modul, e.span))
            }
            Some(&Panggilan::Pustaka(fungsi)) => {
                let Some((penerima, lain)) = args.split_first() else {
                    return galat(format!("`{}` memerlukan penerima", fungsi.nama()));
                };
                E::Bawaan(Box::new(Bawaan::Pustaka {
                    fungsi,
                    penerima: self.eks(penerima),
                    args: lain.iter().map(|a| *self.bagian_teks(a)).collect(),
                }))
            }
            Some(Panggilan::Fungsi(n)) => {
                let Some(&fi) = self.indeks.get(n.as_str()) else {
                    return galat(format!("fungsi `{}` tidak ditemukan", n));
                };
                let f = &self.prog.fungsi[fi as usize];
                let pasangan = f.params.iter().zip(args);
                E::Panggil {
                    fungsi: fi,
                    kurang: args.len() < f.params.len(),
                    args: pasangan.map(|(p, a)| self.argumen(a, &p.ty)).collect(),
                }
            }
            Some(Panggilan::Nilai) => {
                let sema = self.sema;
                let (Some(d), dasar) = (
                    sema.dipanggil.get(&e.id),
                    match &e.kind {
                        ExprKind::PanggilNilai { fungsi, .. } => Some(&**fungsi),
                        _ => None,
                    },
                ) else {
                    return galat("pemanggilan tidak dikenali".into());
                };
                let Dipanggil {
                    fungsi,
                    lewati,
                    tipe,
                } = &**d;
                let Some(fungsi) = fungsi.as_ref().or(dasar) else {
                    return galat("pemanggilan tidak dikenali".into());
                };
                let fungsi = self.eks(fungsi);
                let pasangan = tipe.params.iter().zip(&args[*lewati..]);
                E::PanggilNilai(Box::new(PanggilNilai {
                    fungsi,
                    args: pasangan.map(|(p, a)| self.argumen(a, p)).collect(),
                }))
            }
            Some(Panggilan::Lemma(_)) | None => galat("pemanggilan tidak dikenali".into()),
        }
    }

    /// Argumen `a` untuk parameter bertipe `t`.
    fn argumen(&mut self, a: &'a Expr, t: &Ty) -> Arg {
        if let ExprKind::Closure(c) = &a.kind {
            if let Some(b) = self.closure(a, c) {
                return Arg::Closure(b);
            }
        }
        match jenis_param(t) {
            JenisParam::Rujukan => Arg::Sel(self.tempat(a)),
            jenis => Arg::Nilai {
                e: self.eks(a),
                irisan: jenis == JenisParam::Irisan,
            },
        }
    }

    /// Turunkan badan closure `e` menjadi fungsi tersendiri. Tangkapannya
    /// menempati slot sesudah parameter.
    fn closure(&mut self, e: &Expr, c: &'a Closure) -> Option<BuatClosure> {
        let sema = self.sema;
        let info = sema.closure.get(&e.id)?;
        let tangkapan = info.tangkapan.iter();
        let tangkapan = tangkapan.map(|t: &'a Tangkapan| match t.cara {
            Cara::Pinjam => Arg::Sel(self.tempat(&t.sumber)),
            Cara::Milik | Cara::Lihat => self.argumen(&t.sumber, &t.ty),
        });
        let tangkapan = tangkapan.collect();

        let lingkup = std::mem::take(&mut self.lingkup);
        let slot = std::mem::take(&mut self.slot);
        let TipeFungsi { params, hasil, .. } = &info.tipe;
        // Slot tangkapan sesudah semua parameter, tetapi parameter menutupi
        // tangkapan yang bernama sama.
        self.slot = params.len() as u32;
        for t in &info.tangkapan {
            self.slot_baru(&t.nama);
        }
        for (p, i) in c.params.iter().zip(0..) {
            if p.nama != "_" {
                self.beri_nama(&p.nama, i);
            }
        }
        self.masuk();
        let mut badan = self.pernyataan(&c.badan.stmts);
        if let Some(n) = &c.badan.nilai {
            let akhir = |e| match hasil {
                Ty::Kosong => S::Ekspresi { e, ty: Ty::Kosong },
                _ => S::Kembali(Some(e)),
            };
            badan.extend(self.akhir(n, &akhir));
        }
        let jumlah_slot = self.slot;
        self.lingkup = lingkup;
        self.slot = slot;
        let nama = self.rc("closure");
        self.closure.push(Fungsi {
            nama,
            jumlah_slot,
            params: params.iter().map(jenis_param).collect(),
            badan: badan.into(),
        });
        Some(BuatClosure {
            fungsi: (self.prog.fungsi.len() + self.closure.len() - 1) as u32,
            tangkapan,
        })
    }

    fn cara_urut(&mut self, args: &'a [Expr]) -> CaraUrut {
        let t = self.tipe(&args[0]);
        let elemen = match tanpa_ref(&t) {
            Ty::Daftar(t) => &**t,
            t => t,
        };
        match args.get(1) {
            Some(f) => CaraUrut::Fungsi {
                pembanding: self.eks(f),
                rujukan: jenis_param(&self.sema.tipe_pembanding(elemen).params[0])
                    == JenisParam::Rujukan,
            },
            None => CaraUrut::Biasa(jenis_banding(elemen)),
        }
    }

    /// Bawaan atas satu kunci `args[0]`, sebuah `Peta` atau `Himpunan`.
    fn bawaan_peta(&mut self, nama: &str, args: &'a [Expr], baris: u32) -> Option<Bawaan> {
        let apa = match nama {
            "punya" => OpKunci::Punya,
            "tambah" => OpKunci::Tambah,
            "hapus" => OpKunci::Hapus,
            "keluarkan" => OpKunci::Keluarkan,
            "ambil" => {
                return Some(Bawaan::AmbilKunci {
                    peta: self.tempat(&args[0]),
                    kunci: self.eks(args.get(1)?),
                    bawaan: self.simpan(args.get(2)?),
                })
            }
            _ => return None,
        };
        Some(Bawaan::Kunci {
            apa,
            wadah: self.tempat(&args[0]),
            kunci: match apa {
                OpKunci::Tambah => self.simpan(args.get(1)?),
                _ => self.eks(args.get(1)?),
            },
            baris,
        })
    }

    fn bawaan(&mut self, nama: &str, args: &'a [Expr], baris: u32) -> E {
        if let Some(apa) = Sistem::dari_nama(nama) {
            return E::Bawaan(Box::new(Bawaan::Sistem {
                apa,
                args: args.iter().map(|a| *self.bagian_teks(a)).collect(),
                baris,
            }));
        }
        if let Some(b) = args.first().filter(|a| self.peta(a)).and_then(|_| {
            // Penerimanya dievaluasi sebelum kuncinya.
            self.bawaan_peta(nama, args, baris)
        }) {
            return E::Bawaan(Box::new(b));
        }
        let butuh = match nama {
            "cetak" | "tulis" | "daftar" | PETA_BARU | HIMPUNAN_BARU => 0,
            "panjang" | "gagal" | "keluarkan" | "urutkan" => 1,
            "ambil" | "tambah" | "hapus" => 2,
            "sisip" | "tukar" => 3,
            lain => return galat(format!("bawaan `{}` belum dikenal penafsir", lain)),
        };
        if args.len() < butuh {
            return galat(format!("`{}` memerlukan {} argumen", nama, butuh));
        }
        let b = match nama {
            "cetak" | "tulis" => Bawaan::Cetak {
                baris_baru: nama == "cetak",
                args: args
                    .iter()
                    .map(|a| {
                        let s = sajian(&self.tipe(a));
                        (self.eks(a), s)
                    })
                    .collect(),
            },
            "panjang" => Bawaan::Panjang(self.eks(&args[0])),
            "ambil" => {
                let ulang = wadah_ulang(&self.tipe(&args[0]));
                Bawaan::Ambil {
                    wadah: self.tempat(&args[0]),
                    ulang,
                    indeks: self.eks(&args[1]),
                    baris,
                }
            }
            "daftar" => Bawaan::Daftar,
            PETA_BARU | HIMPUNAN_BARU => Bawaan::Peta,
            "tambah" => Bawaan::Tambah {
                sel: self.tempat(&args[0]),
                nilai: self.simpan(&args[1]),
            },
            "sisip" => Bawaan::Sisip {
                sel: self.tempat(&args[0]),
                indeks: self.eks(&args[1]),
                nilai: self.simpan(&args[2]),
                baris,
            },
            "hapus" => Bawaan::Hapus {
                sel: self.tempat(&args[0]),
                indeks: self.eks(&args[1]),
                baris,
            },
            "keluarkan" => Bawaan::Keluarkan {
                sel: self.tempat(&args[0]),
                indeks: args.get(1).map(|i| self.eks(i)),
                baris,
            },
            "tukar" => Bawaan::Tukar {
                sel: self.tempat(&args[0]),
                i: self.eks(&args[1]),
                j: self.eks(&args[2]),
                baris,
            },
            "urutkan" => Bawaan::Urutkan {
                sel: self.tempat(&args[0]),
                cara: self.cara_urut(args),
            },
            _ => Bawaan::Gagal(self.eks(&args[0])),
        };
        E::Bawaan(Box::new(b))
    }
}

fn jenis_banding(t: &Ty) -> JenisBanding {
    match t {
        t if t.wadah() => JenisBanding::Struktur,
        Ty::Teks => JenisBanding::Teks,
        Ty::Pecah => JenisBanding::Pecah,
        Ty::Log => JenisBanding::Log,
        Ty::Nama(_) | Ty::Array(..) | Ty::Irisan(_) => JenisBanding::Struktur,
        lain => JenisBanding::Bulat {
            bertanda: Num::dari(lain).bertanda,
        },
    }
}

/// Apakah rantai medan `e` melewati indeks (`a[i].b`, `a.b[i].c`).
fn lewat_indeks(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Indeks { .. } => true,
        ExprKind::Medan { dasar, .. } => lewat_indeks(dasar),
        _ => false,
    }
}

/// Tujuan simpul `s`, disusun supaya memilihnya tidak perlu mencoba semua
/// cabang satu per satu.
fn tabel_uji(sema: &Sema, ty: Option<&Ty>, s: &Simpul) -> TabelUji {
    // Tanpa `lain`, cabangnya sudah mencakup semua nilai.
    let lain = s.lain.unwrap_or(Tuju::Lainnya);
    let mut varian = Vec::new();
    let mut bulat = Vec::new();
    let mut teks = Vec::new();
    let mut log = [lain; 2];
    for (u, t) in &s.cabang {
        match u {
            Uji::Varian(v) => varian.push((*v as usize, *t)),
            Uji::Bulat(v) => bulat.push((*v, *t)),
            Uji::Teks(v) => teks.push((v.clone(), *t)),
            Uji::Log(b) => log[usize::from(*b)] = *t,
        }
    }
    match ty {
        Some(Ty::Log) => TabelUji::Log(log),
        Some(Ty::Teks) => {
            teks.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
            TabelUji::Teks(teks.into(), lain)
        }
        Some(Ty::Nama(n)) => {
            let jumlah = sema.enumerasi.get(n).map_or(0, |e| e.varian.len());
            // Tabel penuh hanya bila sebanding dengan kasusnya: ribuan `cocok`
            // atas enumerasi raksasa tidak boleh menyalin daftar variannya.
            if jumlah > 16 + 4 * varian.len() {
                varian.sort_by_key(|(v, _)| *v);
                return TabelUji::VarianJarang(varian.into(), lain);
            }
            let mut tabel = vec![lain; jumlah];
            for (v, t) in varian {
                tabel[v] = t;
            }
            TabelUji::Varian(tabel.into())
        }
        _ => {
            bulat.sort_by_key(|(v, _)| *v);
            TabelUji::Bulat(bulat.into(), lain)
        }
    }
}
