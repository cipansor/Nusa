//! Menyalin potongan pohon sintaks.
//!
//! Pohon sintaks sengaja tidak `Clone`: setiap ekspresi punya nomor, dan
//! hasil analisis dicatat menurut nomor itu. Hanya tiga tempat yang menyalin:
//! tujuan `t op= v`, yang muncul dua kali di `t = t op v`, badan deklarasi
//! generik, yang disalin sekali untuk setiap susunan tipe yang dipakai, dan
//! `s.f` di panggilan `s.f(x)`.

use super::ast::*;

/// Yang berubah saat menyalin.
pub trait Penyalin {
    /// `jika`, `cocok`, dan closure ikut disalin.
    const CABANG: bool = true;
    fn nomor(&mut self, id: u32) -> u32;
    fn tipe(&mut self, t: &Ty) -> Ty;
    /// Salinan literal `v`, yang bernomor `id` di aslinya.
    fn literal(&mut self, _id: u32, v: i64) -> ExprKind {
        ExprKind::Bil(v)
    }
}

/// Salinan persis, dengan nomor yang sama.
struct Tujuan;

impl Penyalin for Tujuan {
    /// Tidak pernah ada di tujuan yang sah: di indeks sudah diangkat ke
    /// variabel sendiri, dan di tempat lain ditolak analisis. Menyalinnya
    /// membuat `t op= v` yang bersarang tumbuh berlipat ganda.
    const CABANG: bool = false;
    fn nomor(&mut self, id: u32) -> u32 {
        id
    }
    fn tipe(&mut self, t: &Ty) -> Ty {
        t.clone()
    }
}

/// Seperti [`Tujuan`], beserta cabangnya.
struct Utuh;

impl Penyalin for Utuh {
    fn nomor(&mut self, id: u32) -> u32 {
        id
    }
    fn tipe(&mut self, t: &Ty) -> Ty {
        t.clone()
    }
}

impl Expr {
    /// Salinan ekspresi ini dengan nomor yang sama, untuk tujuan `t op= v`.
    pub fn salin(&self) -> Expr {
        self.salin_dengan(&mut Tujuan)
    }

    /// Salinan persis ekspresi ini, yang menggantikan aslinya.
    pub fn salin_utuh(&self) -> Expr {
        self.salin_dengan(&mut Utuh)
    }

    pub fn salin_dengan<P: Penyalin>(&self, p: &mut P) -> Expr {
        fn kotak<P: Penyalin>(e: &Expr, p: &mut P) -> Box<Expr> {
            Box::new(e.salin_dengan(p))
        }
        fn opsi<P: Penyalin>(e: &Option<Box<Expr>>, p: &mut P) -> Option<Box<Expr>> {
            e.as_ref().map(|e| kotak(e, p))
        }
        let id = p.nomor(self.id);
        let kind = match &self.kind {
            ExprKind::Bil(v) => p.literal(self.id, *v),
            ExprKind::Huruf(v) => ExprKind::Huruf(*v),
            ExprKind::Pecah(v) => ExprKind::Pecah(*v),
            ExprKind::Teks(s) => ExprKind::Teks(s.clone()),
            ExprKind::Log(b) => ExprKind::Log(*b),
            ExprKind::Var(n) => ExprKind::Var(n.clone()),
            ExprKind::Biner(op, a, b) => ExprKind::Biner(*op, kotak(a, p), kotak(b, p)),
            ExprKind::Uner(op, a) => ExprKind::Uner(*op, kotak(a, p)),
            ExprKind::Panggil { nama, lokal, args } => ExprKind::Panggil {
                nama: nama.clone(),
                lokal: lokal.clone(),
                args: semua(args, p),
            },
            ExprKind::PanggilNilai { fungsi, args } => ExprKind::PanggilNilai {
                fungsi: kotak(fungsi, p),
                args: semua(args, p),
            },
            ExprKind::Indeks { dasar, indeks } => ExprKind::Indeks {
                dasar: kotak(dasar, p),
                indeks: kotak(indeks, p),
            },
            ExprKind::Potong {
                dasar,
                dari,
                sampai,
                inklusif,
            } => ExprKind::Potong {
                dasar: kotak(dasar, p),
                dari: opsi(dari, p),
                sampai: opsi(sampai, p),
                inklusif: *inklusif,
            },
            ExprKind::Medan { dasar, nama } => ExprKind::Medan {
                dasar: kotak(dasar, p),
                nama: nama.clone(),
            },
            ExprKind::Alamat { ubah, dasar } => ExprKind::Alamat {
                ubah: *ubah,
                dasar: kotak(dasar, p),
            },
            ExprKind::Sebagai { nilai, ty } => ExprKind::Sebagai {
                nilai: kotak(nilai, p),
                ty: p.tipe(ty),
            },
            ExprKind::StrukLit { nama, medan } => ExprKind::StrukLit {
                nama: nama.clone(),
                medan: medan
                    .iter()
                    .map(|(n, m)| (n.clone(), m.salin_dengan(p)))
                    .collect(),
            },
            ExprKind::Varian {
                enumerasi,
                varian,
                muatan,
            } => ExprKind::Varian {
                enumerasi: enumerasi.clone(),
                varian: varian.clone(),
                muatan: semua(muatan, p),
            },
            ExprKind::ArrayLit(isi) => ExprKind::ArrayLit(semua(isi, p)),
            ExprKind::Ulang { nilai, n } => ExprKind::Ulang {
                nilai: kotak(nilai, p),
                n: *n,
            },
            ExprKind::Jika(_) | ExprKind::Cocok(_) | ExprKind::Closure(_) if !P::CABANG => {
                ExprKind::Bil(0)
            }
            ExprKind::Closure(c) => {
                let param = |q: &ParamClosure| ParamClosure {
                    nama: q.nama.clone(),
                    ty: q.ty.as_ref().map(|t| p.tipe(t)),
                    span: q.span,
                };
                ExprKind::Closure(Box::new(Closure {
                    params: c.params.iter().map(param).collect(),
                    hasil: c.hasil.as_ref().map(|t| p.tipe(t)),
                    badan: c.badan.salin_dengan(p),
                }))
            }
            ExprKind::Jika(j) => {
                let kond = j.kond.salin_dengan(p);
                let maka = j.maka.salin_dengan(p);
                let lain = j.lain.salin_dengan(p);
                ExprKind::Jika(Box::new(JikaNilai::baru(kond, maka, lain)))
            }
            ExprKind::Cocok(c) => ExprKind::Cocok(Box::new(CocokNilai {
                nilai: c.nilai.salin_dengan(p),
                kasus: salin_kasus(&c.kasus, p),
                lainnya: c.lainnya.as_ref().map(|b| b.salin_dengan(p)),
                span: c.span,
            })),
        };
        Expr {
            id,
            span: self.span,
            kind,
        }
    }
}

fn semua<P: Penyalin>(isi: &[Expr], p: &mut P) -> Vec<Expr> {
    isi.iter().map(|e| e.salin_dengan(p)).collect()
}

fn salin_kasus<P: Penyalin>(kasus: &[Kasus], p: &mut P) -> Vec<Kasus> {
    kasus
        .iter()
        .map(|k| Kasus {
            id: p.nomor(k.id),
            pola: k.pola.clone(),
            badan: k.badan.salin_dengan(p),
            span: k.span,
        })
        .collect()
}

impl Block {
    pub fn salin_dengan<P: Penyalin>(&self, p: &mut P) -> Block {
        let stmts = self.stmts.iter().map(|s| s.salin_dengan(p)).collect();
        let nilai = self.nilai.as_ref().map(|n| Box::new(n.salin_dengan(p)));
        // Literal yang menjadi `pecah` tidak lagi mengikuti cabang lain.
        let literal = self.literal && nilai.as_ref().is_some_and(|n| n.tipe_bebas());
        Block {
            stmts,
            nilai,
            literal,
            span: self.span,
        }
    }
}

impl Stmt {
    pub fn salin_dengan<P: Penyalin>(&self, p: &mut P) -> Stmt {
        match self {
            Stmt::Ikat {
                tetap,
                nama,
                ty,
                nilai,
                span,
            } => Stmt::Ikat {
                tetap: *tetap,
                nama: nama.clone(),
                ty: ty.as_ref().map(|t| p.tipe(t)),
                nilai: nilai.salin_dengan(p),
                span: *span,
            },
            Stmt::Tugas {
                target,
                nilai,
                span,
            } => Stmt::Tugas {
                target: target.salin_dengan(p),
                nilai: nilai.salin_dengan(p),
                span: *span,
            },
            Stmt::Jika {
                kond,
                maka,
                lain,
                span,
            } => Stmt::Jika {
                kond: kond.salin_dengan(p),
                maka: maka.salin_dengan(p),
                lain: lain.as_ref().map(|b| b.salin_dengan(p)),
                span: *span,
            },
            Stmt::Selama {
                kond,
                invarian,
                badan,
                span,
            } => Stmt::Selama {
                kond: kond.salin_dengan(p),
                invarian: semua(invarian, p),
                badan: badan.salin_dengan(p),
                span: *span,
            },
            Stmt::UntukRentang {
                nama,
                dari,
                sampai,
                inklusif,
                invarian,
                badan,
                span,
            } => Stmt::UntukRentang {
                nama: nama.clone(),
                dari: dari.salin_dengan(p),
                sampai: sampai.salin_dengan(p),
                inklusif: *inklusif,
                invarian: semua(invarian, p),
                badan: badan.salin_dengan(p),
                span: *span,
            },
            Stmt::UntukIsi {
                nama,
                kedua,
                wadah,
                invarian,
                badan,
                span,
            } => Stmt::UntukIsi {
                nama: nama.clone(),
                kedua: kedua.clone(),
                wadah: wadah.salin_dengan(p),
                invarian: semua(invarian, p),
                badan: badan.salin_dengan(p),
                span: *span,
            },
            Stmt::Kembali(e, span) => Stmt::Kembali(e.as_ref().map(|e| e.salin_dengan(p)), *span),
            Stmt::Tegas { kond, pesan, span } => Stmt::Tegas {
                kond: kond.salin_dengan(p),
                pesan: pesan.as_ref().map(|e| e.salin_dengan(p)),
                span: *span,
            },
            Stmt::Ekspresi(e) => Stmt::Ekspresi(e.salin_dengan(p)),
            Stmt::Henti(s) => Stmt::Henti(*s),
            Stmt::Lanjut(s) => Stmt::Lanjut(*s),
            Stmt::Blok(b) => Stmt::Blok(b.salin_dengan(p)),
            Stmt::Takaman(b) => Stmt::Takaman(b.salin_dengan(p)),
            Stmt::Cocok {
                nilai,
                kasus,
                lainnya,
                span,
            } => Stmt::Cocok {
                nilai: nilai.salin_dengan(p),
                kasus: salin_kasus(kasus, p),
                lainnya: lainnya.as_ref().map(|b| b.salin_dengan(p)),
                span: *span,
            },
        }
    }
}

impl Fungsi {
    /// Salinan bernama `nama` tanpa parameter tipe.
    pub fn salin_dengan<P: Penyalin>(&self, nama: String, p: &mut P) -> Fungsi {
        Fungsi {
            nama,
            generik: Vec::new(),
            nomor: (p.nomor(self.nomor.0), p.nomor(self.nomor.1)),
            berkas: self.berkas.clone(),
            modul: self.modul,
            params: self
                .params
                .iter()
                .map(|q| Param {
                    nama: q.nama.clone(),
                    ty: p.tipe(&q.ty),
                    span: q.span,
                })
                .collect(),
            hasil: p.tipe(&self.hasil),
            perlu: semua(&self.perlu, p),
            jamin: semua(&self.jamin, p),
            susut: semua(&self.susut, p),
            badan: self.badan.salin_dengan(p),
            span: self.span,
            luar: self.luar,
            lemma: self.lemma,
        }
    }
}
