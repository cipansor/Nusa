//! Tempat yang ditulis: `a`, `s.x`, `a[i].y`, dan pinjaman `&ubah` ke sana.
//!
//! Hanya bagian yang benar-benar ditulis yang berubah. Medan dan elemen lain
//! dari variabel yang sama tetap diketahui.

use super::*;

/// Pinjaman yang tempatnya lebih dalam dari ini tidak dilacak: setiap baca dan
/// tulis lewatnya menelusuri seluruh jejaknya.
const JEJAK_MAKS: usize = 128;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Langkah {
    Medan(String),
    /// Suku indeksnya, yang sudah dihitung.
    Elemen(String),
    /// Muatan ke sekian dari varian ke sekian. Selama tempat ini dapat
    /// disebut, variannya tidak dapat diganti.
    Muatan(usize, usize),
}

/// Sebuah tempat di dalam variabel.
#[derive(Clone, Debug)]
pub(super) struct Jejak {
    /// Kunci variabelnya, lihat [`Env::kunci`].
    pub(super) akar: String,
    pub(super) langkah: Vec<Langkah>,
}

impl Jejak {
    /// Variabel atau pinjaman `nama` sendiri.
    pub(super) fn nama(nama: &str, env: &Env) -> Self {
        match (env.pinjaman(nama), env.kunci(nama)) {
            (Some(t), _) => (**t).clone(),
            (None, kunci) => Jejak {
                akar: kunci.unwrap_or(nama).to_string(),
                langkah: Vec::new(),
            },
        }
    }

    /// Tempat ini, bila cukup dangkal untuk dilacak sebagai pinjaman.
    pub(super) fn dangkal(self) -> Result<Self, Self> {
        match self.langkah.len() <= JEJAK_MAKS {
            true => Ok(self),
            false => Err(self),
        }
    }
}

impl<'a> Vc<'a> {
    /// Hitung indeks di dalam tempat `e` beserta kewajiban batasnya, lalu
    /// kembalikan nilai yang kini ada di sana dan jejaknya. Jejaknya `None`
    /// bila `e` bukan tempat di dalam variabel yang dilacak.
    pub(super) fn telusuri(&mut self, e: &'a Expr, j: &mut Jalur) -> (Nl, Option<Jejak>) {
        match &e.kind {
            ExprKind::Var(n) => match self.nilai_var(n, j) {
                Some(v) => {
                    let dilacak = !matches!(v.ty, Ty::Ref { .. });
                    let jejak = dilacak.then(|| Jejak::nama(n, &j.env));
                    (v, jejak)
                }
                None => (self.eks(e, j), None),
            },
            ExprKind::Medan { dasar, nama } => {
                let (d, mut jejak) = self.telusuri(dasar, j);
                let v = self.medan_atau_buram(&d, nama, e);
                if let Some(t) = &mut jejak {
                    t.langkah.push(Langkah::Medan(nama.clone()));
                }
                (v, jejak)
            }
            ExprKind::Indeks { dasar, indeks } => {
                let (mut d, jejak) = self.telusuri(dasar, j);
                let i = self.eks(indeks, j);
                if !indeks.tanpa_panggilan() {
                    // Panggilan di indeksnya boleh mengubah wadahnya.
                    if let Some(baru) = jejak.as_ref().and_then(|t| self.baca(t, j)) {
                        d = baru;
                    }
                }
                let desk = format!("batas indeks pada penugasan `{}[...]`", sebutan(dasar));
                let v = self.elemen_ke(&d, &i, desk, e, j);
                let jejak = jejak.filter(|_| !matches!(v.ty, Ty::Ref { .. }));
                let jejak = jejak.map(|mut t| {
                    t.langkah.push(Langkah::Elemen(i.term));
                    t
                });
                (v, jejak)
            }
            _ => (self.eks(e, j), None),
        }
    }

    /// Isi variabel atau pinjaman `nama`.
    pub(super) fn nilai_var(&mut self, nama: &str, j: &Jalur) -> Option<Nl> {
        match j.env.pinjaman(nama).cloned() {
            Some(t) => self.baca(&t, j),
            None => j.env.get(nama).cloned(),
        }
    }

    /// Medan `nama` dari `d` untuk ekspresi `e`. Isi yang tidak dilacak (mis.
    /// lewat `&ubah`) menjadi nilai sembarang.
    pub(super) fn medan_atau_buram(&mut self, d: &Nl, nama: &str, e: &Expr) -> Nl {
        match self.medan(d, nama) {
            Some(v) => v,
            None => {
                let t = self.tipe(e);
                self.buram(nama, &t)
            }
        }
    }

    /// `d[i]` untuk ekspresi `e`, sesudah kewajiban batasnya dicatat.
    pub(super) fn elemen_ke(
        &mut self,
        d: &Nl,
        i: &Nl,
        desk: String,
        e: &'a Expr,
        j: &mut Jalur,
    ) -> Nl {
        let larik = matches!(d.ty, Ty::Array(..) | Ty::Irisan(_));
        let Some(len) = d.panjang.clone().filter(|_| larik || d.ty == Ty::Teks) else {
            // Irisan yang disimpan lewat `&ubah` hanya diketahui panjangnya.
            if let (Ty::Ref { .. }, Some(len)) = (&d.ty, d.panjang.clone()) {
                self.wajib_indeks(i, &len, desk, e, j);
            } else {
                self.lewat.get_or_insert_with(|| match d.ty == Ty::Teks {
                    true => "indeks teks tanpa panjang yang diketahui belum dimodelkan".into(),
                    false => format!(
                        "indeks pada `{}` belum dimodelkan oleh verifier",
                        d.ty.sebutan()
                    ),
                });
            }
            let t = self.tipe(e);
            return self.buram("elemen", &t);
        };
        self.wajib_indeks(i, &len, desk, e, j);
        match larik {
            true => self.elemen_larik(d, &i.term),
            // Isi teks tidak dimodelkan; panjangnya cukup untuk batasnya.
            false => self.buram("huruf", &Ty::Huruf),
        }
    }

    fn wajib_indeks(&mut self, i: &Nl, len: &str, desk: String, e: &Expr, j: &Jalur) {
        if self.spek {
            return;
        }
        if indeks_pasti(i, len) {
            self.tugas_pasti(desk, e.span.baris);
        } else {
            let harus = format!("(and (<= 0 {0}) (< {0} {1}))", i.term, len);
            self.tugas(desk, e.span.baris, harus, &j.pc);
        }
    }

    /// `v` disimpan di `jejak`.
    pub(super) fn tulis(&mut self, jejak: &Jejak, v: Nl, j: &mut Jalur) {
        let Some(lama) = j.env.isi(&jejak.akar).cloned() else {
            return;
        };
        let baru = self.ganti(&lama, &jejak.langkah, v, j);
        let baru = self.simpan_atomik(nama_kunci(&jejak.akar), baru);
        j.env.setel(jejak.akar.clone(), baru);
    }

    /// `d` dengan isi di `langkah` diganti `v`.
    fn ganti(&mut self, d: &Nl, langkah: &[Langkah], v: Nl, j: &mut Jalur) -> Nl {
        let Some((satu, sisa)) = langkah.split_first() else {
            return v.bertipe(&d.ty);
        };
        match satu {
            Langkah::Medan(nama) => {
                let Some(dalam) = self.medan(d, nama) else {
                    return d.clone();
                };
                let dalam = self.ganti(&dalam, sisa, v, j);
                self.setel_medan(d, nama, dalam)
            }
            Langkah::Muatan(varian, i) => {
                let Some(dalam) = self.muatan(d, *varian, *i) else {
                    return d.clone();
                };
                let dalam = self.ganti(&dalam, sisa, v, j);
                self.setel_muatan(d, *varian, *i, dalam)
            }
            Langkah::Elemen(i) => {
                let v = match sisa.is_empty() {
                    true => v,
                    false => {
                        let dalam = self.elemen_larik(d, i);
                        self.ganti(&dalam, sisa, v, j)
                    }
                };
                self.tautkan_panjang(&v);
                let v = self.utuh(&v);
                let suku = format!("(store {} {} {})", d.term, i, v);
                let suku = self.definisi("larik", &d.ty, suku);
                let baru = Nl::baru(suku, d.ty.clone()).berpanjang(d.panjang.clone());
                self.catat_sah(&baru, j);
                baru
            }
        }
    }

    /// Nilai sembarang bertipe `ty` yang mungkin ada saat program berjalan.
    pub(super) fn sembarang(&mut self, nama: &str, ty: &Ty, j: &mut Jalur) -> Nl {
        let term = self.segar(nama, ty);
        if *ty != Ty::Teks {
            if let Some(s) = self.syarat_tipe(ty, &term) {
                j.pc.push(s);
            }
        }
        let mut n = Nl::baru(term, ty.clone());
        self.lengkapi_panjang(&mut n, j);
        n
    }

    /// Isi `jejak` boleh menjadi apa saja. Panjang larik dan irisannya tetap.
    /// Hasilnya isi barunya, bila tempat itu dilacak.
    pub(super) fn lupakan(&mut self, jejak: &Jejak, j: &mut Jalur) -> Option<Nl> {
        let lama = self.baca(jejak, j)?;
        if matches!(lama.ty, Ty::Ref { .. }) {
            return None;
        }
        let nama = jejak.langkah.iter().rev().find_map(|l| match l {
            Langkah::Medan(m) => Some(m.as_str()),
            _ => None,
        });
        let nama = nama.unwrap_or(nama_kunci(&jejak.akar));
        let mut baru = self.sembarang(nama, &lama.ty, j);
        if matches!(lama.ty, Ty::Irisan(_)) {
            baru.panjang = lama.panjang;
        }
        self.tulis(jejak, baru.clone(), j);
        Some(baru)
    }

    /// `tetap nama = &ubah asal`: `nama` menjadi nama lain untuk `asal`.
    /// `false` bila terlalu dalam untuk dilacak. `asal` tidak dapat dibaca
    /// selama pinjamannya hidup, jadi isi barunya mewakili isi sesudahnya.
    pub(super) fn ikat_pinjaman(&mut self, nama: &str, asal: Jejak, j: &mut Jalur) -> bool {
        match asal.dangkal() {
            Ok(t) => {
                j.env.ikat_pinjaman(nama, t);
                true
            }
            Err(t) => {
                self.lupakan(&t, j);
                false
            }
        }
    }

    /// Nilai yang kini ada di `jejak`.
    pub(super) fn baca(&mut self, jejak: &Jejak, j: &Jalur) -> Option<Nl> {
        let mut v = j.env.isi(&jejak.akar)?.clone();
        for l in &jejak.langkah {
            v = match l {
                Langkah::Medan(m) => self.medan(&v, m)?,
                Langkah::Muatan(varian, i) => self.muatan(&v, *varian, *i)?,
                Langkah::Elemen(i) => match v.ty {
                    Ty::Array(..) | Ty::Irisan(_) => self.elemen_larik(&v, i),
                    _ => return None,
                },
            };
        }
        Some(v)
    }

    pub(super) fn tipe(&self, e: &Expr) -> Ty {
        self.sema.tipe.get(&e.id).cloned().unwrap_or(Ty::Bil)
    }
}

/// Variabel yang memuat tempat `e`.
pub(super) fn akar(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Var(n) => Some(n),
        ExprKind::Medan { dasar, .. }
        | ExprKind::Indeks { dasar, .. }
        | ExprKind::Alamat { dasar, .. } => akar(dasar),
        _ => None,
    }
}

/// Tempat `e` seperti ditulis di sumbernya, untuk deskripsi tugas.
pub(super) fn sebutan(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Var(n) => n.clone(),
        ExprKind::Medan { dasar, nama } => format!("{}.{}", sebutan(dasar), nama),
        ExprKind::Indeks { dasar, .. } => format!("{}[...]", sebutan(dasar)),
        _ => "…".into(),
    }
}
