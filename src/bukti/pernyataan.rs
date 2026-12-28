//! Eksekusi simbolik pernyataan dan penggabungan jalur percabangan.

use super::*;

/// Nama nilai cabang di lingkungan selama digabung. Kata kunci, jadi tidak
/// mungkin sama dengan nama variabel.
const NILAI_CABANG: &str = "jika";

const MASUK: &str = "invarian berlaku saat masuk loop";
const DIPERTAHANKAN: &str = "invarian dipertahankan oleh badan loop";

impl<'a> Vc<'a> {
    pub(super) fn blok(&mut self, b: &'a Block, j: &mut Jalur) {
        if let Some(n) = self.isi_blok(b, j) {
            j.env.setel(NILAI_CABANG.into(), n);
        }
    }

    /// Jalankan `b`, lalu hitung nilainya selagi variabel di dalamnya masih
    /// terlihat.
    fn isi_blok(&mut self, b: &'a Block, j: &mut Jalur) -> Option<Nl> {
        self.di_lingkup(Vec::new(), j, |vc, j| {
            for s in &b.stmts {
                if !j.hidup {
                    break;
                }
                vc.stmt(s, j);
            }
            let nilai = b.nilai.as_ref().filter(|_| j.hidup);
            nilai.map(|n| vc.eks(n, j))
        })
    }

    fn jika(&mut self, kond: &'a Expr, maka: &'a Block, lain: Option<&'a Block>, j: &mut Jalur) {
        let k = self.eks(kond, j);
        let mut a = j.clone();
        a.pc.push(k.term.clone());
        persempit(&mut a, kond, true);
        self.blok(maka, &mut a);
        let mut b = j.clone();
        b.pc.push(format!("(not {})", k.term));
        persempit(&mut b, kond, false);
        if let Some(l) = lain {
            self.blok(l, &mut b);
        }
        *j = self.gabung(&k.term, &j.pc, a, b);
    }

    /// `jika … { a } lain { b }` sebagai nilai: tiap cabang menitipkan
    /// nilainya di lingkungannya, sehingga ikut digabung seperti variabel yang
    /// diubah kedua cabang.
    pub(super) fn jika_nilai(&mut self, p: &'a JikaNilai, ty: &Ty, j: &mut Jalur) -> Nl {
        self.nilai_cabang("jika", ty, j, |vc, j| {
            vc.jika(&p.kond, &p.maka, Some(&p.lain), j)
        })
    }

    /// Nilai yang dititipkan cabang-cabang yang dijalankan `isi`.
    pub(super) fn nilai_cabang(
        &mut self,
        dasar: &str,
        ty: &Ty,
        j: &mut Jalur,
        isi: impl FnOnce(&mut Self, &mut Jalur),
    ) -> Nl {
        // Pinjaman yang disimpan di dalam cabang bukan argumen panggilan di
        // luarnya, lihat `pinjam_ubah`.
        let dipinjam = std::mem::take(&mut self.dipinjam_ubah);
        isi(self, j);
        self.dipinjam_ubah = dipinjam;
        let nilai = j.env.get(NILAI_CABANG).cloned();
        j.env.hapus(NILAI_CABANG);
        match nilai {
            Some(n) if j.hidup => {
                // Nilai antara tidak berarti apa-apa di contoh penyangkal.
                for s in [Some(&n.term), n.panjang.as_ref()].into_iter().flatten() {
                    if s.starts_with(NILAI_CABANG) {
                        self.simbol.remove(s);
                    }
                }
                n
            }
            _ => {
                // Semua cabang keluar: sisa ekspresinya tidak pernah dihitung.
                j.pc.push("false".into());
                self.buram(dasar, ty)
            }
        }
    }

    pub(super) fn stmt(&mut self, st: &'a Stmt, j: &mut Jalur) {
        match st {
            Stmt::Ikat {
                nama, nilai, ty, ..
            } => {
                if let ExprKind::Alamat { ubah: true, dasar } = &nilai.kind {
                    if let (_, Some(asal)) = self.telusuri(dasar, j) {
                        if self.ikat_pinjaman(nama, asal, j) {
                            return;
                        }
                    }
                    let n = Nl::baru("0", self.tipe(nilai));
                    return self.deklarasikan(nama, n, j);
                }
                let mut n = self.eks(nilai, j);
                if let Some(t) = ty {
                    n = n.bertipe(t);
                }
                let n = self.simpan_atomik(nama, n);
                self.deklarasikan(nama, n, j);
            }
            Stmt::Tugas { target, nilai, .. } => {
                // Urutan jalannya: nilai, indeks, baru wadahnya.
                let v = self.eks(nilai, j);
                if let ExprKind::Indeks { dasar, indeks } = &target.kind {
                    if isi_param(&self.tipe(dasar)).berkunci().is_some() {
                        // Isi peta tidak dilacak, dan kunci barunya selalu
                        // boleh ditambahkan.
                        self.telusuri(dasar, j);
                        self.eks(indeks, j);
                        return;
                    }
                }
                if let (_, Some(t)) = self.telusuri(target, j) {
                    self.tulis(&t, v, j);
                }
            }
            Stmt::Jika {
                kond, maka, lain, ..
            } => {
                self.jika(kond, maka, lain.as_ref(), j);
            }
            Stmt::Selama {
                kond,
                invarian,
                badan,
                ..
            } => {
                self.periksa_invarian(invarian, MASUK, j);
                let diubah = Diubah::oleh_blok(self.sema, badan).dan_ekspresi(self.sema, kond);
                let mut h = j.clone();
                self.havok_diubah(&mut h, &diubah);
                self.anggap_invarian(invarian, &mut h);
                let mut bj = h.clone();
                let k = self.eks(kond, &mut bj);
                bj.pc.push(k.term.clone());
                persempit(&mut bj, kond, true);
                self.blok(badan, &mut bj);
                self.periksa_invarian(invarian, DIPERTAHANKAN, &bj);
                let mut keluar_ = h;
                let k_keluar = self.eks(kond, &mut keluar_);
                keluar_.pc.push(format!("(not {})", k_keluar.term));
                persempit(&mut keluar_, kond, false);
                *j = keluar_;
            }
            Stmt::UntukRentang {
                nama,
                dari,
                sampai,
                inklusif,
                invarian,
                badan,
                span,
            } => {
                let a = self.eks(dari, j);
                let b = self.eks(sampai, j);
                if !invarian.is_empty() {
                    self.untuk_berinvarian(nama, [&a, &b], *inklusif, invarian, badan, j);
                    return;
                }
                if self.coba_unroll_rentang(j, nama, dari, sampai, *inklusif, badan) {
                    return;
                }
                let awal = self.segar(&format!("{}_awal", nama), &Ty::Bil);
                let akhir = self.segar(&format!("{}_akhir", nama), &Ty::Bil);
                let a_term = Self::term_tertanda(&a);
                let b_term = Self::term_tertanda(&b);
                let mut h = j.clone();
                h.pc.push(format!("(= {} {})", awal, a_term));
                h.pc.push(format!("(= {} {})", akhir, b_term));
                let i_sym = self.segar(nama, &Ty::Bil);
                let rentang_i = rentang_indeks(&a, &b, *inklusif);
                let i_nl = Nl::baru(i_sym.clone(), Ty::Bil).berentang(rentang_i);
                let batas = if *inklusif {
                    format!("(< {} (+ {} 1))", i_sym, akhir)
                } else {
                    format!("(< {} {})", i_sym, akhir)
                };
                let inv = vec![format!("(<= {} {})", awal, i_sym), batas];
                for i in &inv {
                    h.pc.push(i.clone());
                }
                let diubah = Diubah::oleh_blok(self.sema, badan);
                self.havok_diubah(&mut h, &diubah);
                let mut bj = h.clone();
                let kond = if *inklusif {
                    format!("(<= {} {})", i_sym, akhir)
                } else {
                    format!("(< {} {})", i_sym, akhir)
                };
                bj.pc.push(kond.clone());
                self.blok_dengan(nama, i_nl, badan, &mut bj);
                for i in &inv {
                    self.tugas(
                        "invarian `untuk` dipertahankan".into(),
                        span.baris,
                        i.clone(),
                        &bj.pc,
                    );
                }
                // Keadaan keluar bukan keadaan badan iterasi terakhir:
                // indeks akhir bebas yang menyangkal kondisi loop, dan lokal
                // yang diubah badan di-havok. Jangan sertakan `batas` badan,
                // karena `i < akhir` bersama `i >= akhir` membuat asumsi palsu.
                let mut keluar_ = j.clone();
                keluar_.pc.push(format!("(= {} {})", akhir, b_term));
                self.havok_diubah(&mut keluar_, &diubah);
                // Simbol keluar privat: jangan menimpa binding luar yang
                // mungkin dibayangi oleh variabel loop.
                let i_keluar = self.segar(nama, &Ty::Bil);
                let kond_keluar = if *inklusif {
                    format!("(<= {} {})", i_keluar, akhir)
                } else {
                    format!("(< {} {})", i_keluar, akhir)
                };
                keluar_.pc.push(format!("(not {})", kond_keluar));
                *j = keluar_;
            }
            Stmt::UntukIsi {
                nama,
                kedua,
                wadah,
                invarian,
                badan,
                ..
            } => {
                let w = self.eks_dasar(wadah, j);
                let nama = (nama.as_str(), kedua.as_deref());
                if invarian.is_empty() && self.coba_unroll_isi(j, nama, &w, badan) {
                    return;
                }
                self.periksa_invarian(invarian, MASUK, j);
                let (nama, kedua) = nama;
                let i_sym = self.segar(&format!("{}_i", nama), &Ty::Bil);
                // Badan dan sesudah loop sama-sama mulai dari keadaan sembarang
                // yang memenuhi invariannya. Wadahnya tidak berubah karena
                // dipinjam selama iterasi.
                let mut keluar_ = j.clone();
                self.havok_diubah(&mut keluar_, &Diubah::oleh_blok(self.sema, badan));
                self.anggap_invarian(invarian, &mut keluar_);
                let mut h = keluar_.clone();
                h.pc.push(format!("(<= 0 {})", i_sym));
                // Panjang yang tidak diketahui (mis. `Daftar`) tidak boleh
                // diasumsikan: `i < 0` membuat seluruh badan "terbukti".
                let maks = i64::MAX as i128 - 1;
                let akhir = match &w.panjang {
                    Some(len) => {
                        h.pc.push(format!("(< {} {})", i_sym, len));
                        len.parse().map_or(maks, |n: i128| n - 1)
                    }
                    None => maks,
                };
                let isi = lihat(&w.ty);
                let elemen_ini = kedua.unwrap_or(nama);
                let el = match &w.ty {
                    Ty::Array(..) | Ty::Irisan(_) => self.elemen_larik(&w, &i_sym),
                    _ => match (isi.berkunci(), kedua) {
                        (Some((_, Some(v))), Some(k)) => self.buram(k, v),
                        (Some((k, _)), _) => self.buram(nama, k),
                        (None, _) => self.buram(elemen_ini, &elemen(isi)),
                    },
                };
                let mut lokal = vec![(elemen_ini.to_string(), el)];
                if kedua.is_some() {
                    let letak = match isi.berkunci() {
                        Some((k, _)) => self.buram(nama, k),
                        None => {
                            Nl::baru(i_sym, Ty::Bil).berentang((akhir >= 0).then_some((0, akhir)))
                        }
                    };
                    lokal.insert(0, (nama.to_string(), letak));
                }
                self.di_lingkup(lokal, &mut h, |vc, j| vc.blok(badan, j));
                self.periksa_invarian(invarian, DIPERTAHANKAN, &h);
                *j = keluar_;
            }
            Stmt::Kembali(nilai, span) => {
                if let Some(e) = nilai {
                    let mut n = self.eks(e, j);
                    self.lengkapi_panjang(&mut n, j);
                    self.periksa_jamin(Some(n), e.span.baris, j);
                } else {
                    self.periksa_jamin(None, span.baris, j);
                }
                j.hidup = false;
            }
            // `tegas` di badan definisi sudah dibuktikan sebagai bagian
            // program dan tidak mengubah nilainya. Yang diperiksa di sini
            // hanya rekursi di dalamnya.
            Stmt::Tegas { kond, .. } if self.bukaan.matematis && !self.fungsi.lemma => {
                self.eks(kond, j);
            }
            Stmt::Tegas { kond, pesan, .. } => {
                let k = self.eks(kond, j);
                let pc = j.pc.clone();
                if k.konstan() == Some(1) {
                    self.tugas_pasti("`tegas` harus selalu benar".into(), st_span(st).baris);
                } else {
                    // Pesannya dijalankan hanya bila kondisinya salah, lalu
                    // program berhenti: akibatnya tidak terlihat sesudahnya.
                    if let Some(p) = pesan {
                        let mut gagal = j.clone();
                        gagal.pc.push(format!("(not {})", k.term));
                        persempit(&mut gagal, kond, false);
                        self.eks(p, &mut gagal);
                    }
                    self.tugas(
                        "`tegas` harus selalu benar".into(),
                        st_span(st).baris,
                        k.term.clone(),
                        &pc,
                    );
                    // Diperiksa saat jalan (atau langkah lemma yang baru
                    // dibuktikan), jadi sesudahnya pasti benar.
                    j.pc.push(k.term);
                    if self.lewat.is_none() {
                        persempit(j, kond, true);
                    }
                }
            }
            Stmt::Ekspresi(e) => {
                self.eks(e, j);
                if let ExprKind::Panggil { nama, .. } = &e.kind {
                    if nama == "gagal" {
                        j.hidup = false;
                    }
                }
            }
            Stmt::Henti(_) | Stmt::Lanjut(_) => {
                j.hidup = false;
            }
            Stmt::Cocok {
                nilai,
                kasus,
                lainnya,
                ..
            } => self.cocok(nilai, kasus, lainnya.as_ref(), j),
            Stmt::Blok(b) | Stmt::Takaman(b) => self.blok(b, j),
        }
    }

    /// Setiap invarian berlaku di `j`; yang sudah dibuktikan boleh dipakai
    /// untuk yang berikutnya.
    fn periksa_invarian(&mut self, invarian: &'a [Expr], desk: &str, j: &Jalur) {
        if !j.hidup {
            return;
        }
        let lama_spek = self.spek_mulai();
        let mut jj = j.clone();
        for e in invarian {
            let t = self.eks(e, &mut jj);
            if t.konstan() == Some(1) {
                self.tugas_pasti(desk.into(), e.span.baris);
            } else {
                let pc = jj.pc.clone();
                self.tugas(desk.into(), e.span.baris, t.term.clone(), &pc);
                jj.pc.push(t.term);
            }
        }
        self.spek_selesai(lama_spek);
    }

    fn anggap_invarian(&mut self, invarian: &'a [Expr], j: &mut Jalur) {
        let lama_spek = self.spek_mulai();
        for e in invarian {
            let t = self.eks(e, j);
            j.pc.push(t.term);
        }
        for e in invarian {
            persempit(j, e, true);
        }
        self.spek_selesai(lama_spek);
    }

    /// `untuk nama dalam a..b invarian …`. Invariannya berlaku untuk `nama`
    /// di awal setiap putaran, dan sesudah putaran terakhir untuk nilai
    /// berikutnya (`b`, atau `a` bila tidak pernah berputar).
    fn untuk_berinvarian(
        &mut self,
        nama: &str,
        [a, b]: [&Nl; 2],
        inklusif: bool,
        invarian: &'a [Expr],
        badan: &'a Block,
        j: &mut Jalur,
    ) {
        let awal = self.definisi(&format!("{nama}_awal"), &Ty::Bil, Self::term_tertanda(a));
        let batas = match inklusif {
            true => format!("(+ {} 1)", Self::term_tertanda(b)),
            false => Self::term_tertanda(b),
        };
        let batas = self.definisi(&format!("{nama}_batas"), &Ty::Bil, batas);
        let indeks =
            |term: String, rentang: Option<Rentang>| Nl::baru(term, Ty::Bil).berentang(rentang);
        let mut masuk = j.clone();
        let rentang_awal = (a.ty == Ty::Bil).then(|| a.batas()).flatten();
        let i = indeks(awal.clone(), rentang_awal.or(Some(TAK_BERBATAS)));
        self.di_lingkup(vec![(nama.into(), i)], &mut masuk, |vc, j| {
            vc.periksa_invarian(invarian, MASUK, j)
        });

        let mut keluar = j.clone();
        self.havok_diubah(&mut keluar, &Diubah::oleh_blok(self.sema, badan));
        let mut dalam = keluar.clone();
        let kini = self.segar(nama, &Ty::Bil);
        dalam.pc.push(format!("(<= {awal} {kini})"));
        dalam.pc.push(format!("(< {kini} {batas})"));
        let i = indeks(kini.clone(), rentang_indeks(a, b, inklusif));
        self.di_lingkup(vec![(nama.into(), i)], &mut dalam, |vc, j| {
            vc.anggap_invarian(invarian, j);
            vc.blok(badan, j);
            let i = indeks(format!("(+ {kini} 1)"), Some(TAK_BERBATAS));
            j.env.ubah(nama, i);
            vc.periksa_invarian(invarian, DIPERTAHANKAN, j);
        });

        let akhir = format!("(ite (<= {awal} {batas}) {batas} {awal})");
        let akhir = self.definisi(&format!("{nama}_akhir"), &Ty::Bil, akhir);
        let i = indeks(akhir, Some(TAK_BERBATAS));
        self.di_lingkup(vec![(nama.into(), i)], &mut keluar, |vc, j| {
            vc.anggap_invarian(invarian, j)
        });
        *j = keluar;
    }

    /// `badan` dengan `nama` berisi `n`.
    pub(super) fn blok_dengan(&mut self, nama: &str, n: Nl, badan: &'a Block, j: &mut Jalur) {
        self.di_lingkup(vec![(nama.into(), n)], j, |vc, j| vc.blok(badan, j));
    }

    /// Gabungkan dua jalur yang bercabang dari kondisi `asal` pada kondisi
    /// `k`. Hanya variabel yang berbeda yang diproses, dan nilai gabungan
    /// diikat ke konstanta segar, jadi biayanya sebanding dengan perubahan
    /// di kedua cabang, bukan dengan ukuran lingkungan atau panjang jalur.
    pub(super) fn gabung(&mut self, k: &str, asal: &Pc, a: Jalur, b: Jalur) -> Jalur {
        match (a.hidup, b.hidup) {
            (true, false) => a,
            (false, true) => b,
            (false, false) => Jalur {
                env: a.env,
                pc: a.pc,
                hidup: false,
            },
            (true, true) => {
                let mut env = a.env.clone();
                let mut panjang_pc = Vec::new();
                for kunci in Env::beda(&a.env, &b.env) {
                    let (Some(na), Some(nb)) = (a.env.isi(&kunci), b.env.isi(&kunci)) else {
                        // Hanya di `a`: sudah ada di `env`. Hanya di `b`:
                        // binding lokal cabang itu, tidak terlihat di luar.
                        continue;
                    };
                    let nama = nama_kunci(&kunci);
                    let nl = self.gabung_nilai(nama, k, na, nb, &mut panjang_pc);
                    env.setel(kunci, nl);
                }
                // asal /\ ((k /\ jalur a) \/ (~k /\ jalur b)): penjaga tiap
                // cabang sudah memuat seluruh kondisinya sampai akar.
                let mut pc = asal.clone();
                if !(a.pc.sama(asal) && b.pc.sama(asal)) {
                    let ga = self.penjaga(&a.pc);
                    let gb = self.penjaga(&b.pc);
                    pc.push(format!("(or {} {})", ga, gb));
                }
                for x in panjang_pc {
                    pc.push(x);
                }
                Jalur {
                    env,
                    pc,
                    hidup: true,
                }
            }
        }
    }
}

/// `a <= i < b` (atau `<=`): rentang `i` dari rentang ujungnya.
fn rentang_indeks(a: &Nl, b: &Nl, inklusif: bool) -> Option<Rentang> {
    if a.ty != Ty::Bil || b.ty != Ty::Bil {
        return None;
    }
    let ((bawah, _), (_, atas)) = (a.batas()?, b.batas()?);
    let atas = if inklusif {
        atas
    } else {
        atas.saturating_sub(1)
    };
    (bawah <= atas).then_some((bawah, atas))
}
