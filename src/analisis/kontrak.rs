//! Bagian program yang dibuktikan, bukan dijalankan: klausa kontrak, `susut`,
//! dan `lemma`.

use super::*;

const SARAN_LEMMA: &str = "di dalam lemma hanya ada `tetap`, `jika`, `tegas`, dan panggilan lemma; untuk mengulang, lemma memanggil dirinya sendiri dengan nilai yang lebih kecil";

impl Pemeriksa<'_> {
    /// Periksa `isi` sebagai kontrak. Karena tidak pernah dijalankan, tidak
    /// ada nilai yang dipindahkan atau dipinjam olehnya.
    fn di_kontrak<T>(&mut self, isi: impl FnOnce(&mut Self) -> T) -> T {
        let lama = std::mem::replace(&mut self.ctx.dalam_kontrak, true);
        let tanda = self.ctx.kd.tanda();
        let hasil = isi(self);
        self.ctx.kd.kembali(&tanda);
        self.ctx.dalam_kontrak = lama;
        hasil
    }

    /// Tipe satu klausa kontrak.
    pub(super) fn klausa(&mut self, e: &Expr) -> Ty {
        self.di_kontrak(|s| s.eks(e, Some(&Ty::Log)))
    }

    pub(super) fn invarian(&mut self, invarian: &[Expr]) {
        for inv in invarian {
            let t = self.klausa(inv);
            if t != Ty::Log {
                self.galat(
                    inv.span,
                    format!("invarian harus `log`, bukan `{}`", t.sebutan()),
                    "E0309",
                );
            }
        }
    }

    /// `perlu`, `jamin`, dan `susut` fungsi `f`.
    pub(super) fn kontrak_fungsi(&mut self, f: &Fungsi) {
        for e in &f.perlu {
            let t = self.klausa(e);
            self.wajib_log("perlu", e, &t);
        }
        for e in &f.susut {
            let t = self.di_kontrak(|s| s.eks(e, Some(&Ty::Bil)));
            if !self.bulat(&t) {
                self.galat_saran(
                    e.span,
                    format!("`susut` harus bilangan bulat, bukan `{}`", t.sebutan()),
                    "E0419",
                    "tulis ukuran yang mengecil setiap kali fungsinya memanggil dirinya sendiri, mis. `susut n` atau `susut akhir - awal`".into(),
                );
            }
        }
        self.ctx.dalam_jamin = true;
        for e in &f.jamin {
            let t = self.klausa(e);
            self.wajib_log("jamin", e, &t);
        }
        self.ctx.dalam_jamin = false;
    }

    fn wajib_log(&mut self, klausa: &str, e: &Expr, t: &Ty) {
        if *t != Ty::Log {
            let pesan = format!("`{klausa}` harus bertipe `log`, bukan `{}`", t.sebutan());
            self.galat(e.span, pesan, "E0300");
        }
    }

    /// Badan lemma mengikuti aturan kontrak dari awal sampai akhir.
    pub(super) fn badan_lemma(&mut self, badan: &Block) {
        self.ctx.dalam_lemma = true;
        self.ctx.dalam_kontrak = true;
        self.blok(badan);
        self.ctx.dalam_kontrak = false;
        self.ctx.dalam_lemma = false;
    }

    /// Tolak pernyataan yang tidak berarti di dalam lemma. Isinya tetap
    /// diperiksa, tetapi tidak dilaporkan lagi dengan alasan yang sama.
    pub(super) fn stmt_lemma(&mut self, st: &Stmt) -> bool {
        if !self.ctx.dalam_lemma {
            return false;
        }
        let (apa, span) = match st {
            Stmt::Ikat {
                tetap: false, span, ..
            } => ("variabel `ubah`", *span),
            Stmt::Tugas { span, .. } => ("penugasan", *span),
            Stmt::Selama { span, .. }
            | Stmt::UntukRentang { span, .. }
            | Stmt::UntukIsi { span, .. } => ("loop", *span),
            Stmt::Cocok { span, .. } => ("`cocok`", *span),
            Stmt::Takaman(b) => ("blok `takaman`", b.span),
            _ => return false,
        };
        self.tolak_di_lemma(span, apa);
        self.ctx.dalam_lemma = false;
        match st {
            Stmt::Tugas { nilai, .. } => {
                self.eks(nilai, None);
            }
            Stmt::Takaman(b) => self.blok(b),
            _ => self.stmt(st),
        }
        self.ctx.dalam_lemma = true;
        true
    }

    fn tolak_di_lemma(&mut self, span: Span, apa: &str) {
        self.galat_saran(
            span,
            format!("{apa} tidak boleh ada di dalam lemma: lemma dibuktikan, tidak dijalankan"),
            "E0418",
            SARAN_LEMMA.into(),
        );
    }

    /// Pernyataan `e;` yang sudah diperiksa sejak ada `awal` galat.
    pub(super) fn ekspresi_di_lemma(&mut self, e: &Expr, awal: usize) {
        if self.ctx.dalam_lemma && self.s.diag.len() == awal && !self.s.panggil_lemma(e) {
            self.tolak_di_lemma(e.span, "pernyataan ini");
        }
    }

    /// `nama(args)` untuk lemma `nama`: sebuah pernyataan, atau baris terakhir
    /// closure yang tidak menghasilkan nilai.
    pub(super) fn lemma(&mut self, e: &Expr, nama: &str, sig: &Sig, args: &[Expr]) -> Ty {
        let sah = [self.ctx.pernyataan, self.ctx.boleh_kosong].contains(&Some(e.id));
        self.di_kontrak(|s| s.argumen_semua(nama, args, &sig.params, &Ty::Kosong));
        if !sah {
            self.lemma_bukan_nilai(e.span, nama);
            return Ty::Galat;
        }
        if !self.probe_pindah {
            let panggilan = Panggilan::Lemma(nama.to_string());
            self.s.panggil.insert(e.id, panggilan);
        }
        Ty::Kosong
    }

    pub(super) fn lemma_bukan_nilai(&mut self, span: Span, nama: &str) {
        self.galat_saran(
            span,
            format!("`{nama}` adalah lemma, jadi tidak punya nilai"),
            "E0417",
            format!("panggil sebagai pernyataan tersendiri: `{nama}(…);`"),
        );
    }
}

impl Sema {
    /// `e` memanggil lemma. Tidak ada yang dijalankan, termasuk argumennya.
    pub fn panggil_lemma(&self, e: &Expr) -> bool {
        matches!(self.panggil.get(&e.id), Some(Panggilan::Lemma(_)))
    }

    /// Pernyataan yang hanya untuk verifier, jadi tidak ikut dijalankan.
    pub fn hanya_bukti(&self, s: &Stmt) -> bool {
        matches!(s, Stmt::Ekspresi(e) if self.panggil_lemma(e))
    }
}
