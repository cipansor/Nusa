//! Nilai matematis fungsi di dalam kontrak, lemma, dan induksi.
//!
//! `f(x)` di dalam kontrak menjadi suku SMT `f_f(x)` dari fungsi tak
//! tertafsir. Faktanya (definisi dan `jamin`) ditulis sebagai contoh konkret
//! untuk setiap suku yang disebut, bukan sebagai kuantor, jadi Z3 tidak pernah
//! perlu menebak contohnya. Definisi rekursif dibuka satu lapis per suku, dan
//! seluruhnya dibatasi anggaran, sehingga biayanya sebanding dengan panjang
//! fungsi yang dibuktikan.

use super::logika::{Info, Ukuran};
use super::*;

/// Simpul ekspresi yang boleh dibuka dari definisi, di luar bagian yang
/// sebanding dengan ukuran fungsi yang dibuktikan.
const ANGGARAN_DEFINISI: usize = 1 << 14;
/// Tambahan anggaran per simpul ekspresi fungsi yang dibuktikan.
const ANGGARAN_PER_SIMPUL: usize = 16;
/// Simpul ekspresi yang dibuka karena satu suku disebut: definisi di dalam
/// definisinya, yang paling dangkal dulu.
const JATAH_SUKU: usize = 1 << 9;
/// Simpul ekspresi untuk menghitung satu fungsi di seluruh domainnya.
const BATAS_TABEL: i128 = 1 << 13;
/// Argumen yang lebih panjang dari ini diikat ke konstanta.
const BATAS_ARGUMEN: usize = 48;

const BENAR: &str = "true";
const SALAH: &str = "false";

/// Keadaan pembukaan definisi selama satu fungsi dibuktikan.
pub(super) struct Bukaan {
    /// Bagian matematis: definisi atau lemma ini sendiri sedang dibuktikan,
    /// jadi fakta tentang kelompoknya hanya berlaku untuk ukuran yang lebih
    /// kecil daripada `ukuran`.
    pub(super) matematis: bool,
    /// Ukuran fungsi ini untuk parameternya; `None` bila tidak diketahui.
    pub(super) ukuran: Option<Vec<String>>,
    /// Badan definisi sedang dijalankan: panggilan rekursifnya harus
    /// mengecil.
    pub(super) wajib_turun: bool,
    /// Suku yang faktanya sudah ditulis.
    disebut: HashMap<String, Fakta>,
    antre: std::collections::VecDeque<Antrean>,
    menguras: bool,
    /// Kelompok definisi yang sedang dibuka.
    asal: Option<usize>,
    anggaran: usize,
    /// Sisa [`JATAH_SUKU`] suku yang terakhir disebut.
    jatah: usize,
    /// Fungsi tanpa definisi yang disebut di kontrak.
    buta: Vec<usize>,
    /// Panggilan rekursif yang ukurannya tidak diketahui.
    tanpa_ukuran: bool,
}

#[derive(Clone)]
struct Fakta {
    /// Argumennya memenuhi `perlu` dan muat di tipenya.
    domain: String,
    /// Ukurannya lebih kecil daripada ukuran yang sedang dibuktikan.
    turun: String,
}

struct Antrean {
    fungsi: usize,
    args: Vec<Nl>,
    suku: String,
    /// Dibuka di luar [`JATAH_SUKU`].
    bebas: bool,
}

impl Bukaan {
    pub(super) fn baru(simpul: u32) -> Self {
        let tambahan = (simpul as usize).saturating_mul(ANGGARAN_PER_SIMPUL);
        Bukaan {
            matematis: false,
            ukuran: None,
            wajib_turun: false,
            disebut: HashMap::new(),
            antre: Default::default(),
            menguras: false,
            asal: None,
            anggaran: ANGGARAN_DEFINISI.saturating_add(tambahan),
            jatah: 0,
            buta: Vec::new(),
            tanpa_ukuran: false,
        }
    }
}

fn dan(a: &str, b: &str) -> String {
    match (a, b) {
        (SALAH, _) | (_, SALAH) => SALAH.into(),
        (BENAR, x) | (x, BENAR) => x.into(),
        _ => format!("(and {a} {b})"),
    }
}

fn atau(a: &str, b: &str) -> String {
    match (a, b) {
        (BENAR, _) | (_, BENAR) => BENAR.into(),
        (SALAH, x) | (x, SALAH) => x.into(),
        _ => format!("(or {a} {b})"),
    }
}

fn bila(k: &str, a: &str, b: &str) -> String {
    match (k, a, b) {
        (BENAR, a, _) => a.into(),
        (SALAH, _, b) => b.into(),
        (_, a, b) if a == b => a.into(),
        (k, BENAR, b) => atau(k, b),
        (k, a, SALAH) => dan(k, a),
        _ => format!("(ite {k} {a} {b})"),
    }
}

impl<'a> Vc<'a> {
    /// Seluruh argumennya sudah pasti, sampai ke isinya.
    fn semua_pasti(&self, args: &[Nl]) -> bool {
        !args.is_empty() && args.iter().all(|a| self.pasti(a))
    }

    fn info(&self, i: usize) -> &'a Info {
        &self.logika[i]
    }

    /// Bernomor, karena dua nama Nusa dapat sama setelah dibersihkan.
    fn nama_smt(&self, i: usize) -> String {
        format!("f_{}_{}", nama_aman(&self.prog.fungsi[i].nama), i)
    }

    fn nama_ukuran(&self, i: usize) -> String {
        match self.info(i).ukuran {
            Ukuran::Ditulis => "`susut`".into(),
            Ukuran::Param(p) => format!("`{}`", self.prog.fungsi[i].params[p].nama),
            Ukuran::Tidak => "ukuran yang tidak diketahui".into(),
        }
    }

    /// Lingkungan yang hanya berisi parameter `f`.
    fn env_param(f: &Fungsi, args: &[Nl]) -> Env {
        let mut env = Env::new();
        for (p, a) in f.params.iter().zip(args) {
            env.insert(p.nama.clone(), a.clone().bertipe(&p.ty));
        }
        env
    }

    /// Argumen `a` untuk parameter `p`, dalam bentuk yang boleh dipakai di
    /// fakta global: rentangnya tidak ikut, karena itu hanya berlaku di jalur
    /// tempat ia dihitung.
    fn argumen_bukti(&mut self, p: &Param, a: &Nl, j: &mut Jalur) -> Nl {
        let mut a = self.jadikan_utuh(a);
        let mut rentang = None;
        let ty = lihat(&p.ty);
        if let Some(k) = a.konstan().filter(|_| self.skalar_smt(ty)) {
            a.term = suku_literal(k, ty);
            rentang = titik(k);
        }
        if matches!(ty, Ty::Array(..) | Ty::Irisan(_)) {
            self.lengkapi_panjang(&mut a, j);
        }
        if a.term.len() > BATAS_ARGUMEN {
            a.term = self.nama_suku(&p.nama, ty, &a.term);
        }
        if *ty == Ty::Teks {
            self.tautkan_panjang(&a);
            a.panjang = Some(self.panjang_isi(&a.term));
        }
        a.rentang = rentang;
        a.bertipe(ty)
    }

    /// Argumen panggilan `a` untuk parameter `p`. Isi `Daftar` dan pinjaman
    /// `&ubah` tidak dimodelkan, jadi menjadi larik sembarang.
    pub(super) fn argumen(&mut self, a: &'a Expr, p: Option<&Ty>, j: &mut Jalur) -> Nl {
        let mut n = self.eks(a, j);
        let Some(p) = p.map(lihat) else {
            return n;
        };
        if matches!(p, Ty::Array(..) | Ty::Irisan(_)) {
            self.lengkapi_panjang(&mut n, j);
            if !matches!(n.ty, Ty::Array(..) | Ty::Irisan(_)) {
                let isi = self.segar_nilai("isi", p);
                n = Nl::baru(isi, p.clone()).berpanjang(n.panjang);
            }
        }
        match matches!(p, Ty::Ref { .. }) {
            true => n,
            false => n.bertipe(p),
        }
    }

    /// Fungsi yang hasilnya tidak diketahui apa-apanya, juga rentangnya:
    /// di kontrak ia tidak dijalankan, jadi tidak ada yang memotongnya.
    fn tak_diketahui(&mut self, nama: &str, hasil: &Ty) -> Nl {
        let hasil = lihat(hasil);
        let term = self.segar(&format!("{}_nilai", nama), hasil);
        let panjang = self.panjang_segar(nama, hasil);
        Nl::baru(term, hasil.clone())
            .berpanjang(panjang)
            .berentang(self.tak_terbatas(hasil))
    }

    /// Suku `f(…)` sebagai nilai bertipe `hasil`.
    fn nilai_matematis(&mut self, suku: &str, hasil: &Ty) -> Nl {
        let hasil = lihat(hasil);
        // Tanpa hitungan, jadi selalu muat di tipenya. Di luar domain fungsinya
        // nilainya boleh apa saja, termasuk yang muat.
        if *hasil == Ty::Teks || self.banyak_varian(hasil).is_some() {
            let syarat = self.syarat_tipe(hasil, suku);
            if let Some(s) = syarat.filter(|_| self.model.sekali(format!("muat {suku}"))) {
                self.skrip.push_str(&format!("(assert {s})\n"));
            }
        }
        let panjang = match hasil {
            Ty::Teks => Some(self.panjang_isi(suku)),
            t => panjang_tipe(t),
        };
        Nl::baru(suku, hasil.clone())
            .berpanjang(panjang)
            .berentang(self.tak_terbatas(hasil))
    }

    /// Nilai matematis `f(args)`, beserta fakta yang sudah dibuktikan
    /// tentangnya.
    pub(super) fn sebut(&mut self, i: usize, args: &[Nl], baris: u32, j: &mut Jalur) -> Nl {
        let prog = self.prog;
        let f = &prog.fungsi[i];
        let info = self.info(i);
        if !info.murni || args.len() != f.params.len() {
            self.catat_buta(i);
            return self.tak_diketahui(&f.nama, &f.hasil);
        }
        let args: Vec<Nl> = (f.params.iter().zip(args))
            .map(|(p, a)| self.argumen_bukti(p, a, j))
            .collect();
        let nama = self.nama_smt(i);
        let mut suku = format!("({}", nama);
        for a in &args {
            suku.push(' ');
            suku.push_str(&a.term);
            if let Ty::Irisan(_) = a.ty {
                suku.push(' ');
                suku.push_str(a.panjang.as_deref().unwrap_or("0"));
            }
        }
        suku.push(')');
        if args.is_empty() {
            suku.clone_from(&nama);
        }
        if !self.fungsi_smt.contains(&nama) {
            let mut sorts = Vec::new();
            for p in &f.params {
                sorts.push(self.sort(&p.ty));
                if let Ty::Irisan(_) = lihat(&p.ty) {
                    sorts.push("Int".into());
                }
            }
            let sorts: Vec<&str> = sorts.iter().map(|s| &**s).collect();
            let hasil = self.sort(&f.hasil);
            self.fungsi_smt(nama, &sorts, &hasil);
            self.antre_domain(i);
        }
        let nl = self.nilai_matematis(&suku, &f.hasil);
        if info.definisi.is_err() {
            self.catat_buta(i);
            return nl;
        }
        // Yang disebut di dalam definisi lain hanya dibuka bila lebih sederhana
        // daripadanya, atau bila argumennya sudah pasti.
        let bebas = self.bukaan.asal.is_none() || self.semua_pasti(&args);
        if !bebas && self.bukaan.asal.is_some_and(|asal| info.kelompok >= asal) {
            return nl;
        }
        if !self.bukaan.disebut.contains_key(&suku) {
            let antrean = Antrean {
                fungsi: i,
                args,
                suku: suku.clone(),
                bebas,
            };
            if self.bukaan.asal.is_none() {
                self.bukaan.jatah = JATAH_SUKU;
                self.bukaan.antre.push_front(antrean);
            } else {
                self.bukaan.antre.push_back(antrean);
            }
            self.kuras();
        }
        if self.bukaan.wajib_turun && !self.bukaan.menguras && self.sekelompok(i) {
            self.tugas_turun(i, &suku, baris, j);
        }
        nl
    }

    fn catat_buta(&mut self, i: usize) {
        if !self.bukaan.buta.contains(&i) && self.bukaan.buta.len() < 8 {
            self.bukaan.buta.push(i);
        }
    }

    /// Fungsi rekursif berdomain kecil dihitung untuk seluruh masukannya,
    /// mis. `faktorial` dengan `perlu n >= 0 dan n <= 20`.
    fn antre_domain(&mut self, i: usize) {
        let f = &self.prog.fungsi[i];
        let Some((lo, hi)) = self.info(i).kecil else {
            return;
        };
        if (hi - lo + 1) * i128::from(f.nomor.1 - f.nomor.0) > BATAS_TABEL {
            return;
        }
        let nama = self.nama_smt(i);
        for k in lo..=hi {
            let a = Nl::baru(num(k), f.params[0].ty.clone()).berentang(titik(k));
            self.bukaan.antre.push_back(Antrean {
                fungsi: i,
                suku: format!("({} {})", nama, a.term),
                args: vec![a],
                bebas: true,
            });
        }
    }

    /// Tulis fakta semua suku yang mengantre, termasuk yang ditemukan di
    /// dalam definisi yang dibuka. Tanpa rekursi: definisi berargumen angka
    /// dapat membuka rantai yang panjang.
    fn kuras(&mut self) {
        if std::mem::replace(&mut self.bukaan.menguras, true) {
            return;
        }
        while let Some(a) = self.bukaan.antre.pop_front() {
            self.tulis_fakta(a);
        }
        self.bukaan.menguras = false;
    }

    fn sekelompok(&self, i: usize) -> bool {
        self.bukaan.matematis && self.info(i).kelompok == self.info(self.indeks).kelompok
    }

    fn tulis_fakta(&mut self, a: Antrean) {
        if self.bukaan.disebut.contains_key(&a.suku) {
            return;
        }
        let prog = self.prog;
        let f = &prog.fungsi[a.fungsi];
        let info = self.info(a.fungsi);
        let biaya = (f.nomor.1 - f.nomor.0) as usize + 1;
        if !a.bebas {
            match self.bukaan.jatah.checked_sub(biaya) {
                Some(sisa) => self.bukaan.jatah = sisa,
                None => return,
            }
        }
        // Diisi dulu: kontraknya boleh menyebut suku ini sendiri. Selama
        // faktanya belum diketahui, rekursi ke sini dianggap tidak mengecil.
        let belum = Fakta {
            domain: BENAR.into(),
            turun: SALAH.into(),
        };
        self.bukaan.disebut.insert(a.suku.clone(), belum);
        let cukup = self.bukaan.anggaran.checked_sub(biaya);
        if cukup.is_none() && !self.sekelompok(a.fungsi) {
            return;
        }
        let lama_asal = self.bukaan.asal.replace(info.kelompok);
        let lama_spek = self.spek_mulai();
        let mut j = Jalur {
            env: Self::env_param(f, &a.args),
            pc: Pc::default(),
            hidup: true,
        };
        let domain = self.domain_argumen(f, &mut j);
        let turun = match self.sekelompok(a.fungsi) {
            true => self.lebih_kecil(a.fungsi, &mut j),
            false => BENAR.into(),
        };
        let fakta = Fakta { domain, turun };
        let penjaga = dan(&fakta.domain, &fakta.turun);
        self.bukaan.disebut.insert(a.suku.clone(), fakta);
        if let (Some(sisa), true) = (cukup, penjaga != SALAH) {
            self.bukaan.anggaran = sisa;
            let sendiri = self.nilai_matematis(&a.suku, &f.hasil);
            let (kembali, nilai) = self.nilai_blok(&f.badan.stmts, &mut j, &sendiri);
            j.env = Self::env_param(f, &a.args);
            let mut isi = vec![match (kembali.as_str(), nilai == a.suku) {
                (SALAH, _) | (_, true) => BENAR.into(),
                (BENAR, _) => format!("(= {} {})", a.suku, nilai),
                (k, _) => format!("(=> {} (= {} {}))", k, a.suku, nilai),
            }];
            if info.jamin_matematis() {
                if !f.params.iter().any(|p| p.nama == "hasil") {
                    j.env.insert("hasil".into(), sendiri);
                }
                for c in &f.jamin {
                    isi.push(self.eks(c, &mut j).term);
                }
            }
            if info.hasil_muat(f) && self.punya_sah(&f.hasil) {
                isi.extend(self.syarat_tipe(&f.hasil, &a.suku));
            }
            for i in isi.into_iter().filter(|i| i != BENAR) {
                let baris = match penjaga.as_str() {
                    BENAR => format!("(assert {})\n", i),
                    p => format!("(assert (=> {} {}))\n", p, i),
                };
                self.skrip.push_str(&baris);
            }
        }
        // Fakta tentang simbol bantu (mis. panjang teks) selalu benar.
        let g = self.penjaga(&j.pc);
        if g != BENAR {
            self.skrip.push_str(&format!("(assert {})\n", g));
        }
        self.spek_selesai(lama_spek);
        self.bukaan.asal = lama_asal;
    }

    /// Syarat agar parameter `f` di `j.env` termasuk masukannya: muat di
    /// tipenya dan memenuhi `perlu`.
    fn domain_argumen(&mut self, f: &'a Fungsi, j: &mut Jalur) -> String {
        let mut syarat = BENAR.to_string();
        for p in &f.params {
            let Some(a) = j.env.get(&p.nama).cloned() else {
                continue;
            };
            let s = match a.konstan() {
                Some(k) if di_dalam(titik(k), batas128(&a.ty)) => continue,
                Some(_) => SALAH.into(),
                None => match self.syarat_tipe(&p.ty, &a.term.clone()) {
                    Some(s) => s,
                    None => continue,
                },
            };
            syarat = self.pendekkan("domain", &Ty::Log, dan(&syarat, &s));
        }
        for e in &f.perlu {
            if syarat == SALAH {
                break;
            }
            let t = self.klausa(e, j);
            syarat = self.pendekkan("domain", &Ty::Log, dan(&syarat, &t));
        }
        self.definisi("domain", &Ty::Log, syarat)
    }

    /// Suku logika sebuah klausa.
    fn klausa(&mut self, e: &'a Expr, j: &mut Jalur) -> String {
        let n = self.eks(e, j);
        match n.konstan() {
            Some(0) => SALAH.into(),
            Some(1) => BENAR.into(),
            _ => n.term,
        }
    }

    /// Ukuran fungsi `i` untuk parameter di `j.env`.
    fn ukuran(&mut self, i: usize, j: &mut Jalur) -> Option<Vec<String>> {
        let f = &self.prog.fungsi[i];
        let lama = self.spek_mulai();
        let hasil = match self.info(i).ukuran {
            Ukuran::Ditulis => {
                let mut semua = Vec::new();
                for e in &f.susut {
                    semua.push(self.eks(e, j).term);
                }
                Some(semua)
            }
            Ukuran::Param(p) => {
                let n = j.env.get(&f.params[p].nama).cloned();
                n.map(|n| match self.bertingkat(&n.ty) {
                    true => {
                        let suku = self.utuh(&n);
                        vec![self.besar(&n.ty, &suku)]
                    }
                    false => vec![n.term],
                })
            }
            Ukuran::Tidak => None,
        };
        self.spek_selesai(lama);
        hasil
    }

    /// Syarat agar ukuran fungsi `i` untuk parameter di `j.env` lebih kecil
    /// daripada ukuran yang sedang dibuktikan.
    fn lebih_kecil(&mut self, i: usize, j: &mut Jalur) -> String {
        let Some(kini) = self.bukaan.ukuran.clone() else {
            return SALAH.into();
        };
        let Some(baru) = self.ukuran(i, j) else {
            return SALAH.into();
        };
        // Leksikografis: komponen sebelumnya sama, lalu satu mengecil tanpa
        // menjadi negatif.
        let mut hasil = SALAH.to_string();
        for (b, k) in baru.iter().zip(&kini).rev() {
            let susut = format!("(and (<= 0 {b}) (< {b} {k}))");
            hasil = match hasil.as_str() {
                SALAH => susut,
                h => format!("(or {susut} (and (= {b} {k}) {h}))"),
            };
            hasil = self.pendekkan("turun", &Ty::Log, hasil);
        }
        self.definisi("turun", &Ty::Log, hasil)
    }

    /// Panggilan rekursif `suku` di badan definisi harus mengecil.
    fn tugas_turun(&mut self, i: usize, suku: &str, baris: u32, j: &Jalur) {
        let Some(f) = self.bukaan.disebut.get(suku).cloned() else {
            return;
        };
        self.catat_turun(i, baris, bila(&f.domain, &f.turun, BENAR), &j.pc);
    }

    fn catat_turun(&mut self, i: usize, baris: u32, harus: String, pc: &Pc) {
        self.bukaan.tanpa_ukuran |= self.info(i).ukuran == Ukuran::Tidak;
        let desk = format!(
            "rekursi `{}` mengecil menurut {}",
            self.prog.fungsi[i].nama,
            self.nama_ukuran(i)
        );
        if harus == BENAR {
            self.tugas_pasti(desk, baris);
        } else {
            self.tugas(desk, baris, harus, pc);
        }
    }

    /// `(kembali, nilai)` sebuah badan definisi: kapan ia mengembalikan nilai,
    /// dan nilainya bila demikian. `gagal` dianggap mengembalikan suku itu
    /// sendiri, yaitu tidak mengatakan apa-apa tentangnya.
    fn nilai_blok(&mut self, isi: &'a [Stmt], j: &mut Jalur, sendiri: &Nl) -> (String, String) {
        let mut bagian: Vec<(String, String)> = Vec::new();
        for s in isi {
            let satu = match s {
                Stmt::Ikat {
                    nama, nilai, ty, ..
                } => {
                    let mut n = self.eks(nilai, j);
                    if let Some(t) = ty {
                        n = n.bertipe(t);
                    }
                    let n = self.simpan_atomik(nama, n);
                    j.env.insert(nama.clone(), n);
                    continue;
                }
                Stmt::Kembali(Some(e), _) => {
                    let n = self.eks(e, j);
                    self.tautkan_panjang(&n);
                    (BENAR.into(), self.utuh(&n))
                }
                Stmt::Jika {
                    kond, maka, lain, ..
                } => {
                    let k = self.klausa(kond, j);
                    let env = j.env.clone();
                    let kosong = || (SALAH.to_string(), sendiri.term.clone());
                    let a = match k.as_str() {
                        SALAH => kosong(),
                        _ => self.nilai_blok(&maka.stmts, j, sendiri),
                    };
                    j.env = env.clone();
                    let b = match (k.as_str(), lain) {
                        (BENAR, _) | (_, None) => kosong(),
                        (_, Some(l)) => self.nilai_blok(&l.stmts, j, sendiri),
                    };
                    j.env = env;
                    // Nilai cabang yang tidak mengembalikan apa-apa tidak
                    // pernah dipakai.
                    let nilai = match (a.0.as_str(), b.0.as_str()) {
                        (SALAH, _) => b.1,
                        (_, SALAH) => a.1,
                        _ => bila(&k, &a.1, &b.1),
                    };
                    (bila(&k, &a.0, &b.0), nilai)
                }
                Stmt::Cocok {
                    nilai,
                    kasus,
                    lainnya,
                    ..
                } => {
                    let env = j.env.clone();
                    let lainnya = lainnya.as_ref();
                    let isi = self.pilih_kasus(nilai, kasus, lainnya, false, j, |vc, b, c| {
                        vc.nilai_blok(&b.stmts, c, sendiri)
                    });
                    j.env = env;
                    self.nilai_kasus(isi, sendiri)
                }
                Stmt::Blok(b) => {
                    let env = j.env.clone();
                    let r = self.nilai_blok(&b.stmts, j, sendiri);
                    j.env = env;
                    r
                }
                Stmt::Ekspresi(e) if e.panggil_gagal() => (BENAR.into(), sendiri.term.clone()),
                _ => continue,
            };
            let selesai = satu.0 == BENAR;
            if satu.0 != SALAH {
                bagian.push(satu);
            }
            if selesai {
                break;
            }
        }
        let Some((mut kembali, mut nilai)) = bagian.pop() else {
            return (SALAH.into(), sendiri.term.clone());
        };
        for (k, n) in bagian.into_iter().rev() {
            nilai = self.pendekkan("nilai", &sendiri.ty, bila(&k, &n, &nilai));
            kembali = self.pendekkan("kembali", &Ty::Log, atau(&k, &kembali));
        }
        (kembali, nilai)
    }

    /// `(kembali, nilai)` sebuah `cocok` dari hasil setiap kasusnya.
    fn nilai_kasus(
        &mut self,
        isi: Vec<(String, (String, String))>,
        sendiri: &Nl,
    ) -> (String, String) {
        let mut hasil: Option<(String, String)> = None;
        for (syarat, (kembali, nilai)) in isi.into_iter().rev() {
            hasil = Some(match hasil {
                None => (kembali, nilai),
                Some((k, n)) => {
                    // Nilai kasus yang tidak mengembalikan apa-apa tidak
                    // pernah dipakai.
                    let n = match (kembali.as_str(), k.as_str()) {
                        (SALAH, _) => n,
                        (_, SALAH) => nilai,
                        _ => bila(&syarat, &nilai, &n),
                    };
                    let k = bila(&syarat, &kembali, &k);
                    (
                        self.pendekkan("kembali", &Ty::Log, k),
                        self.pendekkan("nilai", &sendiri.ty, n),
                    )
                }
            });
        }
        hasil.unwrap_or_else(|| (SALAH.into(), sendiri.term.clone()))
    }

    /// Suku `a` bila `k`, selain itu `b`, tanpa pernyataan di cabangnya.
    pub(super) fn pilih(&mut self, k: &str, a: &Nl, b: &Nl, fakta: &mut Vec<String>) -> Nl {
        match k {
            BENAR => return a.clone(),
            SALAH => return b.clone(),
            _ => {}
        }
        if !self.skalar_smt(&a.ty) {
            return self.gabung_nilai("nilai", k, a, b, fakta);
        }
        let rentang = match a.konstan().is_some() && a.konstan() == b.konstan() {
            true => a.rentang,
            false => rentang_hull(a.batas(), b.batas()),
        };
        let suku = self.pendekkan("nilai", &a.ty, bila(k, &a.term, &b.term));
        Nl::baru(suku, a.ty.clone()).berentang(rentang)
    }

    fn pendekkan(&mut self, dasar: &str, ty: &Ty, suku: String) -> String {
        match suku.len() > BATAS_SUKU {
            true => self.definisi(dasar, ty, suku),
            false => suku,
        }
    }

    /// `jika` di dalam kontrak: cabangnya hanya nilai, jadi hasilnya satu
    /// suku. Cabang yang pasti tidak diambil tidak dihitung.
    pub(super) fn jika_kontrak(&mut self, p: &'a JikaNilai, ty: &Ty, j: &mut Jalur) -> Nl {
        let (Some(maka), Some(lain)) = (&p.maka.nilai, &p.lain.nilai) else {
            return self.jika_nilai(p, ty, j);
        };
        if !p.maka.stmts.is_empty() || !p.lain.stmts.is_empty() {
            return self.jika_nilai(p, ty, j);
        }
        let k = self.eks(&p.kond, j);
        match k.konstan() {
            Some(1) => return self.eks(maka, j),
            Some(0) => return self.eks(lain, j),
            _ => {}
        }
        let mut hasil = Vec::with_capacity(2);
        let mut fakta = Vec::with_capacity(2);
        for (benar, isi) in [(true, maka), (false, lain)] {
            let mut c = j.clone();
            c.pc.push(match benar {
                true => k.term.clone(),
                false => format!("(not {})", k.term),
            });
            persempit(&mut c, &p.kond, benar);
            let sebelum = c.pc.clone();
            hasil.push(self.eks(isi, &mut c));
            fakta.push((c.pc.sama(&sebelum), c.pc));
        }
        if fakta.iter().any(|(sama, _)| !sama) {
            let g: Vec<String> = fakta.iter().map(|(_, pc)| self.penjaga(pc)).collect();
            j.pc.push(format!("(or {} {})", g[0], g[1]));
        }
        let mut fakta = Vec::new();
        let n = self.pilih(&k.term, &hasil[0], &hasil[1], &mut fakta);
        fakta.into_iter().for_each(|f| j.pc.push(f));
        n
    }

    /// Lemma `nama(args)` sebagai pernyataan: `perlu`-nya dibuktikan, lalu
    /// `jamin`-nya diketahui.
    pub(super) fn pakai_lemma(&mut self, nama: &str, args: &'a [Expr], baris: u32, j: &mut Jalur) {
        let Some(&i) = self.indeks_fungsi.get(nama) else {
            return;
        };
        let prog = self.prog;
        let f = &prog.fungsi[i];
        let lama = self.spek_mulai();
        // Argumen lemma bukan bagian definisi fungsi yang memanggilnya.
        let wajib = std::mem::replace(&mut self.bukaan.wajib_turun, false);
        let mut nilai = Vec::with_capacity(args.len());
        for (p, a) in f.params.iter().zip(args) {
            let mut n = self.argumen(a, Some(&p.ty), j);
            if !self.muat(&n) {
                let desk = format!("argumen `{}` muat di `{}`", p.nama, p.ty.sebutan());
                let suku = self.utuh(&n);
                let muat = self.syarat_tipe(&p.ty, &suku);
                let pc = j.pc.clone();
                self.tugas(desk, baris, muat.unwrap_or_else(|| BENAR.into()), &pc);
                n.rentang = None;
                n = self.jadikan_utuh(&n);
            }
            n = self.simpan_atomik(&p.nama, n);
            nilai.push(n);
        }
        let mut jj = Jalur {
            env: Self::env_param(f, &nilai),
            pc: j.pc.clone(),
            hidup: true,
        };
        for e in &f.perlu {
            let t = self.eks(e, &mut jj);
            let desk = format!("prasyarat `{}` saat dipanggil", nama);
            if t.konstan() == Some(1) {
                self.tugas_pasti(desk, baris);
            } else {
                let pc = jj.pc.clone();
                self.tugas(desk, baris, t.term, &pc);
            }
        }
        let mut penjaga = BENAR.to_string();
        if self.sekelompok(i) {
            let turun = self.lebih_kecil(i, &mut jj);
            if self.fungsi.lemma {
                self.catat_turun(i, baris, turun, &jj.pc);
            } else {
                penjaga = turun;
            }
        }
        for c in &f.jamin {
            let t = self.klausa(c, &mut jj);
            if t != BENAR {
                jj.pc.push(match penjaga.as_str() {
                    BENAR => t,
                    p => format!("(=> {} {})", p, t),
                });
            }
        }
        j.pc = jj.pc;
        self.bukaan.wajib_turun = wajib;
        self.spek_selesai(lama);
    }

    /// `susut n` pada lemma tanpa rekursi sendiri: pernyataannya boleh
    /// dianggap benar untuk `n - 1`.
    fn hipotesis(&mut self, j: &mut Jalur) {
        let f = self.fungsi;
        let [ExprKind::Var(n)] = &f.susut.iter().map(|e| &e.kind).collect::<Vec<_>>()[..] else {
            return;
        };
        let Some(p) = f.params.iter().find(|p| p.nama == *n && yg_bulat(&p.ty)) else {
            return;
        };
        let Some(kini) = j.env.get(&p.nama).cloned() else {
            return;
        };
        let mut jj = j.clone();
        jj.env.insert(
            p.nama.clone(),
            Nl {
                term: format!("(- {} 1)", kini.term),
                rentang: None,
                ..kini
            },
        );
        let syarat = self.domain_argumen(f, &mut jj);
        let turun = self.lebih_kecil(self.indeks, &mut jj);
        let penjaga = dan(&syarat, &turun);
        for c in &f.jamin {
            let t = self.klausa(c, &mut jj);
            jj.pc.push(format!("(=> {} {})", penjaga, t));
        }
        j.pc = jj.pc;
    }

    /// Buktikan definisi atau lemma ini sendiri: rekursinya berakhir, dan
    /// `jamin`-nya berlaku untuk nilai matematisnya.
    pub(super) fn jalankan_matematis(&mut self) {
        let f = self.fungsi;
        let info = self.info(self.indeks);
        self.bukaan.matematis = true;
        self.model.struktural = info.struktural;
        let mut j = self.keadaan_awal();
        self.bukaan.ukuran = self.ukuran(self.indeks, &mut j);
        let lama = self.spek_mulai();
        if f.lemma {
            self.hipotesis(&mut j);
        }
        self.bukaan.wajib_turun = !f.lemma && info.rekursif;
        self.blok(&f.badan, &mut j);
        self.bukaan.wajib_turun = false;
        if j.hidup && f.lemma {
            self.periksa_jamin(None, f.span.baris, &mut j);
        }
        self.spek_selesai(lama);
    }

    /// `jamin` di jalur yang selesai dengan nilai `hasil`.
    pub(super) fn periksa_jamin(&mut self, hasil: Option<Nl>, baris: u32, j: &mut Jalur) {
        let f = self.fungsi;
        let info = self.info(self.indeks);
        if let (Some(h), true) = (&hasil, self.bukaan.matematis && info.hasil_muat(f)) {
            // Supaya hasilnya boleh menjadi argumen fungsi lain di kontrak.
            if self.punya_sah(&f.hasil) {
                let desk = format!("hasil muat di `{}`", f.hasil.sebutan());
                let suku = self.utuh(h);
                let syarat = self.syarat_tipe(&f.hasil, &suku);
                let pc = j.pc.clone();
                self.tugas(desk, baris, syarat.unwrap_or_else(|| BENAR.into()), &pc);
            }
        }
        if f.jamin.is_empty() {
            return;
        }
        // Dibuktikan sekali: untuk nilai matematisnya, yang sama dengan nilai
        // yang dikembalikan saat program berjalan.
        let di_sini = match self.bukaan.matematis {
            true => f.lemma || !info.sebagian,
            false => !info.jamin_matematis(),
        };
        if !di_sini {
            return;
        }
        let lama = self.spek_mulai();
        let wajib = std::mem::replace(&mut self.bukaan.wajib_turun, false);
        // Nama parameter berarti parameternya, walau di sini dibayangi.
        let mut jj = j.clone();
        let mut args = Vec::with_capacity(f.params.len());
        for (p, awal) in f.params.iter().zip(&self.params) {
            // Yang tidak dibayangi mungkin sudah lebih sempit rentangnya.
            let kini = j.env.get(&p.nama).filter(|v| v.term == awal.term);
            args.push(kini.unwrap_or(awal).clone());
            if kini.is_none() {
                jj.env.insert(p.nama.clone(), awal.clone());
            }
        }
        if let Some(h) = &hasil {
            // Nilai yang dikembalikan adalah `f(parameter)` itu sendiri.
            if info.dipakai && info.murni {
                let diri = self.sebut(self.indeks, &args, baris, &mut jj);
                self.tautkan_panjang(h);
                let h = self.utuh(h);
                jj.pc.push(format!("(= {} {})", diri.term, h));
            }
            if !f.params.iter().any(|p| p.nama == "hasil") {
                jj.env.insert("hasil".into(), h.clone());
            }
        }
        let desk = match f.lemma {
            true => "jamin lemma",
            false if hasil.is_none() => "jamin (postcondition) di akhir fungsi",
            false => "jamin (postcondition) pada `kembali`",
        };
        for c in &f.jamin {
            let t = self.eks(c, &mut jj);
            let baris = if f.lemma { c.span.baris } else { baris };
            if t.konstan() == Some(1) {
                self.tugas_pasti(desk.into(), baris);
            } else {
                let pc = jj.pc.clone();
                self.tugas(desk.into(), baris, t.term, &pc);
            }
        }
        self.bukaan.wajib_turun = wajib;
        self.spek_selesai(lama);
    }

    /// Fungsi rekursif bertulis `susut` yang badannya bukan definisi: ukurannya
    /// diperiksa pada setiap panggilan saat berjalan.
    pub(super) fn turun_saat_jalan(&mut self, i: usize, args: &[Nl], baris: u32, j: &Jalur) {
        let f = self.fungsi;
        let info = self.info(self.indeks);
        if f.susut.is_empty()
            || self.bukaan.matematis
            || info.definisi.is_ok()
            || self.info(i).kelompok_jalan != info.kelompok_jalan
        {
            return;
        }
        let mut jj = Jalur {
            env: Self::env_param(&self.prog.fungsi[i], args),
            pc: j.pc.clone(),
            hidup: true,
        };
        let turun = self.lebih_kecil(i, &mut jj);
        self.catat_turun(i, baris, turun, &jj.pc);
    }

    pub(super) fn ukuran_awal(&mut self, j: &mut Jalur) {
        if !self.fungsi.susut.is_empty() {
            self.bukaan.ukuran = self.ukuran(self.indeks, j);
        }
    }

    /// Penjelasan yang membantu bila ada tugas yang tidak terbukti.
    pub(super) fn petunjuk(&self) -> Vec<String> {
        let mut hasil = Vec::new();
        for &i in &self.bukaan.buta {
            if let Err(alasan) = self.info(i).definisi {
                hasil.push(format!(
                    "isi `{}` tidak diketahui di dalam kontrak: {}",
                    self.prog.fungsi[i].nama, alasan
                ));
            }
        }
        if self.bukaan.tanpa_ukuran {
            hasil.push(
                "tulis `susut <ukuran>` setelah tanda tangan fungsinya, yaitu bilangan yang mengecil di setiap panggilan rekursif dan tidak dihitung dengan fungsi itu sendiri".into(),
            );
        }
        hasil
    }
}
