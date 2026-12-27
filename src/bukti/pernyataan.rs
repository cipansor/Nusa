//! Eksekusi simbolik pernyataan dan penggabungan jalur percabangan.

use super::*;

/// Nama nilai cabang di lingkungan selama digabung. Kata kunci, jadi tidak
/// mungkin sama dengan nama variabel.
const NILAI_CABANG: &str = "jika";

const MASUK: &str = "invarian berlaku saat masuk loop";
const DIPERTAHANKAN: &str = "invarian dipertahankan oleh badan loop";

impl Vc<'_> {
    pub(super) fn blok(&mut self, b: &Block, j: &mut Jalur) {
        if let Some(n) = self.isi_blok(b, j) {
            j.env.insert(NILAI_CABANG.into(), n);
        }
    }

    /// Jalankan `b`, lalu hitung nilainya selagi variabel di dalamnya masih
    /// terlihat.
    fn isi_blok(&mut self, b: &Block, j: &mut Jalur) -> Option<Nl> {
        self.pulih.push(Vec::new());
        self.bayang.push(HashSet::new());
        for s in &b.stmts {
            if !j.hidup {
                break;
            }
            self.stmt(s, j);
        }
        let nilai = b.nilai.as_ref().filter(|_| j.hidup);
        let nilai = nilai.map(|n| self.eks(n, j));
        if let Some(lama) = self.pulih.pop() {
            for (n, v) in lama.into_iter().rev() {
                match v {
                    Some(v) => {
                        j.env.insert(n, v);
                    }
                    None => {
                        j.env.remove(&n);
                    }
                }
            }
        }
        self.bayang.pop();
        nilai
    }

    fn jika(&mut self, kond: &Expr, maka: &Block, lain: Option<&Block>, j: &mut Jalur) {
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
    pub(super) fn jika_nilai(&mut self, p: &JikaNilai, ty: &Ty, j: &mut Jalur) -> Nl {
        // Pinjaman yang disimpan di dalam cabang bukan argumen panggilan di
        // luarnya, lihat `pinjam_ubah`.
        let dipinjam = std::mem::take(&mut self.dipinjam_ubah);
        self.jika(&p.kond, &p.maka, Some(&p.lain), j);
        self.dipinjam_ubah = dipinjam;
        let nilai = j.env.get(NILAI_CABANG).cloned();
        j.env.remove(NILAI_CABANG);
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
                // Kedua cabang keluar: sisa ekspresinya tidak pernah dihitung.
                j.pc.push("false".into());
                self.buram("jika", ty)
            }
        }
    }

    pub(super) fn stmt(&mut self, st: &Stmt, j: &mut Jalur) {
        match st {
            Stmt::Ikat {
                nama, nilai, ty, ..
            } => {
                let mut n = self.eks(nilai, j);
                let nilai_ty = n.ty.clone();
                if let Some(t) = ty {
                    n.ty = t.clone();
                    if let Ty::Array(_, k) = t {
                        n.panjang = Some(k.to_string());
                    } else if n.panjang.is_none() {
                        if let Ty::Array(_, k) = &nilai_ty {
                            n.panjang = Some(k.to_string());
                        }
                    }
                } else if let Ty::Array(_, k) = &n.ty {
                    n.panjang = Some(k.to_string());
                }
                let lama = j.env.get(nama).cloned();
                let sudah_bayang = self.bayang.iter().any(|f| f.contains(nama));
                if !sudah_bayang && self.param_nilai.contains_key(nama) {
                    if let Some(v) = lama.clone() {
                        self.param_nilai.insert(nama.clone(), v);
                    }
                }
                if let Some(frame) = self.pulih.last_mut() {
                    frame.push((nama.clone(), lama));
                }
                if let Some(frame) = self.bayang.last_mut() {
                    frame.insert(nama.clone());
                }
                let n = self.simpan_atomik(nama, n);
                j.env.insert(nama.clone(), n);
            }
            // `r = v` lewat pinjaman: isi pemiliknya sudah dilupakan saat
            // dipinjam, dan `r` sendiri tetap pinjaman yang sama.
            Stmt::Tugas { target, nilai, .. } if self.sema.baca_lewat.contains(&target.id) => {
                self.eks(nilai, j);
                self.eks(target, j);
            }
            Stmt::Tugas { target, nilai, .. } => match &target.kind {
                ExprKind::Var(nama) => {
                    let mut n = self.eks(nilai, j);
                    let nilai_ty = n.ty.clone();
                    // Tipe deklarasi (mis. irisan) harus dipertahankan;
                    // panjang tetap mengikuti nilai yang baru ditugaskan.
                    if let Some(lama) = j.env.get(nama) {
                        n.ty = lama.ty.clone();
                        if let Ty::Array(_, k) = &n.ty {
                            n.panjang = Some(k.to_string());
                        } else if n.panjang.is_none() {
                            if let Ty::Array(_, k) = &nilai_ty {
                                n.panjang = Some(k.to_string());
                            }
                        }
                    }
                    let n = self.simpan_atomik(nama, n);
                    j.env.insert(nama.clone(), n);
                }
                ExprKind::Indeks { dasar, indeks } => {
                    if let ExprKind::Var(nama) = &dasar.kind {
                        // Urutan jalannya: nilai, indeks, baru wadahnya.
                        let v = self.eks(nilai, j);
                        let i = self.eks(indeks, j);
                        let dasar_n = match j.env.get(nama).cloned() {
                            Some(x) => x,
                            None => return,
                        };
                        let len = self.panj(dasar_n.clone());
                        let pc = j.pc.clone();
                        let desk = format!("batas indeks pada penugasan `{}[...]`", nama);
                        if indeks_pasti(&i, &len) {
                            self.tugas_pasti(desk, target.span.baris);
                        } else {
                            self.tugas(
                                desk,
                                target.span.baris,
                                format!("(and (<= 0 {}) (< {} {}))", i.term, i.term, len),
                                &pc,
                            );
                        }
                        if matches!(dasar_n.ty, Ty::Ref { .. }) {
                            // Isi pemiliknya sudah dilupakan saat dipinjam.
                            return;
                        }
                        let baru = Nl {
                            term: format!("(store {} {} {})", dasar_n.term, i.term, v.term),
                            ty: dasar_n.ty.clone(),
                            panjang: dasar_n.panjang.clone(),
                            rentang: None,
                        };
                        let baru = self.simpan_atomik(nama, baru);
                        j.env.insert(nama.clone(), baru);
                    } else {
                        self.tugas_bertingkat(target, nilai, j);
                    }
                }
                _ => self.tugas_bertingkat(target, nilai, j),
            },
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
                let mut diubah = ditugaskan(badan);
                kumpul_pinjam(kond, &mut diubah, &HashSet::new());
                let mut h = j.clone();
                self.havok_diubah(&mut h, &diubah, None);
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
                self.binder_mulai(nama, j);
                let i_sym = self.segar(nama, &Ty::Bil);
                let rentang_i = rentang_indeks(&a, &b, *inklusif);
                h.env.insert(
                    nama.clone(),
                    Nl {
                        term: i_sym.clone(),
                        ty: Ty::Bil,
                        panjang: None,
                        rentang: rentang_i,
                    },
                );
                let batas = if *inklusif {
                    format!("(< {} (+ {} 1))", i_sym, akhir)
                } else {
                    format!("(< {} {})", i_sym, akhir)
                };
                let inv = vec![format!("(<= {} {})", awal, i_sym), batas];
                for i in &inv {
                    h.pc.push(i.clone());
                }
                let diubah = ditugaskan(badan);
                self.havok_diubah(&mut h, &diubah, Some(nama));
                let mut bj = h.clone();
                let kond = if *inklusif {
                    format!("(<= {} {})", i_sym, akhir)
                } else {
                    format!("(< {} {})", i_sym, akhir)
                };
                bj.pc.push(kond.clone());
                self.binder_blok(nama, badan, &mut bj);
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
                let diubah = ditugaskan(badan);
                self.havok_diubah(&mut keluar_, &diubah, Some(nama));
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
                wadah,
                invarian,
                badan,
                ..
            } => {
                let w = self.eks(wadah, j);
                if invarian.is_empty() && self.coba_unroll_isi(j, nama, &w, badan) {
                    return;
                }
                self.periksa_invarian(invarian, MASUK, j);
                let i_sym = self.segar(&format!("{}_i", nama), &Ty::Bil);
                // Badan dan sesudah loop sama-sama mulai dari keadaan sembarang
                // yang memenuhi invariannya. Wadahnya tidak berubah karena
                // dipinjam selama iterasi.
                let mut keluar_ = j.clone();
                self.havok_diubah(&mut keluar_, &ditugaskan(badan), Some(nama));
                self.anggap_invarian(invarian, &mut keluar_);
                let mut h = keluar_.clone();
                h.pc.push(format!("(<= 0 {})", i_sym));
                // Panjang yang tidak diketahui (mis. `Daftar`) tidak boleh
                // diasumsikan: `i < 0` membuat seluruh badan "terbukti".
                if let Some(len) = &w.panjang {
                    h.pc.push(format!("(< {} {})", i_sym, len));
                }
                let el = match &w.ty {
                    Ty::Array(t, _) | Ty::Irisan(t) => Nl {
                        term: format!("(select {} {})", w.term, i_sym),
                        ty: (**t).clone(),
                        panjang: self.panjang_segar(nama, t),
                        rentang: None,
                    },
                    Ty::Teks => self.buram(nama, &Ty::Huruf),
                    lain => {
                        let t = match lain {
                            Ty::Ref { dalam, .. } => elemen(dalam),
                            lain => elemen(lain),
                        };
                        self.buram(nama, &t)
                    }
                };
                self.binder_mulai(nama, j);
                h.env.insert(nama.clone(), el);
                self.binder_blok(nama, badan, &mut h);
                pulihkan(&mut h.env, nama, &j.env);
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
            Stmt::Cocok { .. } => self.lewati_cocok(j),
            Stmt::Blok(b) | Stmt::Takaman(b) => self.blok(b, j),
        }
    }

    /// Setiap invarian berlaku di `j`; yang sudah dibuktikan boleh dipakai
    /// untuk yang berikutnya.
    fn periksa_invarian(&mut self, invarian: &[Expr], desk: &str, j: &Jalur) {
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

    fn anggap_invarian(&mut self, invarian: &[Expr], j: &mut Jalur) {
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
        invarian: &[Expr],
        badan: &Block,
        j: &mut Jalur,
    ) {
        let awal = self.definisi(&format!("{nama}_awal"), &Ty::Bil, Self::term_tertanda(a));
        let batas = match inklusif {
            true => format!("(+ {} 1)", Self::term_tertanda(b)),
            false => Self::term_tertanda(b),
        };
        let batas = self.definisi(&format!("{nama}_batas"), &Ty::Bil, batas);
        let indeks = |term: String, rentang: Option<Rentang>| Nl {
            term,
            ty: Ty::Bil,
            panjang: None,
            rentang,
        };
        self.binder_mulai(nama, j);
        let mut masuk = j.clone();
        let rentang_awal = (a.ty == Ty::Bil).then(|| a.batas()).flatten();
        let i = indeks(awal.clone(), rentang_awal.or(Some(TAK_BERBATAS)));
        masuk.env.insert(nama.into(), i);
        self.periksa_invarian(invarian, MASUK, &masuk);

        let mut keluar = j.clone();
        self.havok_diubah(&mut keluar, &ditugaskan(badan), Some(nama));
        let mut dalam = keluar.clone();
        let kini = self.segar(nama, &Ty::Bil);
        dalam.pc.push(format!("(<= {awal} {kini})"));
        dalam.pc.push(format!("(< {kini} {batas})"));
        let i = indeks(kini.clone(), rentang_indeks(a, b, inklusif));
        dalam.env.insert(nama.into(), i);
        self.anggap_invarian(invarian, &mut dalam);
        self.binder_blok(nama, badan, &mut dalam);
        let i = indeks(format!("(+ {kini} 1)"), Some(TAK_BERBATAS));
        dalam.env.insert(nama.into(), i);
        self.periksa_invarian(invarian, DIPERTAHANKAN, &dalam);

        let akhir = format!("(ite (<= {awal} {batas}) {batas} {awal})");
        let akhir = self.definisi(&format!("{nama}_akhir"), &Ty::Bil, akhir);
        let i = indeks(akhir, Some(TAK_BERBATAS));
        keluar.env.insert(nama.into(), i);
        self.anggap_invarian(invarian, &mut keluar);
        pulihkan(&mut keluar.env, nama, &j.env);
        *j = keluar;
    }

    pub(super) fn lewati_cocok(&mut self, j: &mut Jalur) {
        self.lewat = Some("`cocok` belum dimodelkan oleh verifier".into());
        j.hidup = false;
    }

    /// Penugasan ke medan atau elemen bertingkat: batas indeks dan isi
    /// barunya belum dimodelkan, jadi fungsinya tidak boleh dinyatakan
    /// terbukti.
    fn tugas_bertingkat(&mut self, target: &Expr, nilai: &Expr, j: &mut Jalur) {
        self.eks(nilai, j);
        self.eks(target, j);
        self.lewat.get_or_insert_with(|| {
            "penugasan ke medan atau elemen bertingkat belum dimodelkan oleh verifier".into()
        });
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
                for nama in Peta::beda(&a.env, &b.env) {
                    let (Some(na), Some(nb)) = (a.env.get(&nama), b.env.get(&nama)) else {
                        // Hanya di `a`: sudah ada di `env`. Hanya di `b`:
                        // binding lokal cabang itu, tidak terlihat di luar.
                        continue;
                    };
                    let term = if na.term == nb.term {
                        na.term.clone()
                    } else {
                        let ite = format!("(ite {} {} {})", k, na.term, nb.term);
                        self.definisi(&nama, &na.ty, ite)
                    };
                    let gabung_panjang = |vc: &mut Self, pa: &str, pb: &str| {
                        vc.definisi(
                            &format!("{}_panjang", nama),
                            &Ty::Bil,
                            format!("(ite {} {} {})", k, pa, pb),
                        )
                    };
                    let panjang = match (&na.panjang, &nb.panjang) {
                        (Some(pa), Some(pb)) if pa == pb => Some(pa.clone()),
                        (Some(pa), Some(pb)) => Some(gabung_panjang(self, pa, pb)),
                        (Some(pa), None) => match &nb.ty {
                            Ty::Irisan(_) => {
                                let l = self.segar(&format!("{}__gabung", nama), &Ty::Bil);
                                panjang_pc.push(rentang_panjang(&l));
                                Some(gabung_panjang(self, pa, &l))
                            }
                            Ty::Array(_, n) => Some(n.to_string()),
                            _ => None,
                        },
                        (None, Some(pb)) => match &na.ty {
                            Ty::Irisan(_) => {
                                let l = self.segar(&format!("{}__gabung", nama), &Ty::Bil);
                                panjang_pc.push(rentang_panjang(&l));
                                Some(gabung_panjang(self, &l, pb))
                            }
                            Ty::Array(_, n) => Some(n.to_string()),
                            _ => None,
                        },
                        (None, None) => match (&na.ty, &nb.ty) {
                            (Ty::Irisan(_), Ty::Irisan(_)) => {
                                let la = self.segar(&format!("{}__gabung", nama), &Ty::Bil);
                                let lb = self.segar(&format!("{}__gabung", nama), &Ty::Bil);
                                panjang_pc.push(rentang_panjang(&la));
                                panjang_pc.push(rentang_panjang(&lb));
                                Some(gabung_panjang(self, &la, &lb))
                            }
                            (Ty::Array(_, n), _) | (_, Ty::Array(_, n)) => Some(n.to_string()),
                            _ => None,
                        },
                    };
                    let nl = Nl {
                        term,
                        ty: na.ty.clone(),
                        panjang,
                        rentang: if na.ty == nb.ty {
                            rentang_hull(na.batas(), nb.batas())
                        } else {
                            None
                        },
                    };
                    env.insert(nama, nl);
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

/// Variabel `nama` kembali berarti seperti di `luar`.
fn pulihkan(env: &mut Env, nama: &str, luar: &Env) {
    match luar.get(nama) {
        Some(v) => env.insert(nama.into(), v.clone()),
        None => env.remove(nama),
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
