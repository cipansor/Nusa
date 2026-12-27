//! Pembentukan skrip SMT-LIB2 dan pemanggilan `z3` dengan batas waktu keras.

use super::*;

/// Kepala skrip: logika, model, batas waktu lunak per pemeriksaan.
const KEPALA: &str = "(set-logic ALL)\n(set-option :produce-models true)\n(set-option :timeout 8000)\n(set-option :smt.arith.solver 6)\n";

/// Batas keras tanpa keluaran dari Z3 (per pemeriksaan) sebelum prosesnya
/// dihentikan. `:timeout` di skrip hanya batas lunak pemecah.
const BATAS_DIAM: std::time::Duration = std::time::Duration::from_secs(30);

const PESAN_ANGGARAN: &str =
    "anggaran waktu verifikasi habis (atur NUSA_BUKTI_DETIK untuk menambah)";

/// Simbol yang ditampilkan paling banyak per contoh penyangkal.
const MAKS_SIMBOL_MODEL: usize = 16;

impl Vc<'_> {
    /// Catat kewajiban bukti: `harus` berlaku di bawah kondisi jalur `pc`.
    /// Pemeriksaan ditulis ke skrip fungsi dan diputuskan sekaligus saat
    /// fungsi selesai dieksekusi (satu proses Z3 per fungsi, inkremental).
    pub(super) fn tugas(&mut self, deskripsi: String, baris: u32, harus: String, pc: &Pc) {
        let penjaga = self.penjaga(pc);
        let k = self.tugas.len();
        let simbol = self.simbol_model(&harus);
        let deskripsi = self.jelaskan(&deskripsi);
        self.skrip
            .push_str(&format!("(echo \"@{}\")\n(push 1)\n", k));
        if penjaga != "true" {
            self.skrip.push_str(&format!("(assert {})\n", penjaga));
        }
        self.skrip
            .push_str(&format!("(assert (not {}))\n(check-sat)\n", harus));
        if !simbol.is_empty() {
            self.skrip
                .push_str(&format!("(get-value ({}))\n", simbol.join(" ")));
        }
        self.skrip.push_str("(pop 1)\n");
        self.tugas.push(Tugas {
            deskripsi,
            baris,
            hasil: Hasil::TidakDiketahui,
            model: None,
        });
    }

    /// Catat kewajiban yang sudah pasti dari analisis interval; tidak
    /// dikirim ke Z3.
    pub(super) fn tugas_pasti(&mut self, deskripsi: String, baris: u32) {
        let deskripsi = self.jelaskan(&deskripsi);
        self.tugas.push(Tugas {
            deskripsi,
            baris,
            hasil: Hasil::Terbukti,
            model: None,
        });
        self.tugas_pasti += 1;
    }

    /// Simbol yang ditampilkan bila `harus` gagal: simbol di dalamnya, lalu
    /// simbol di definisi konstanta segar yang dipakainya.
    fn simbol_model(&self, harus: &str) -> Vec<String> {
        let mut hasil: Vec<String> = Vec::new();
        let mut antre = vec![harus.to_string()];
        while let Some(teks) = antre.pop() {
            for t in teks.split(|c: char| c.is_whitespace() || c == '(' || c == ')') {
                if hasil.len() >= MAKS_SIMBOL_MODEL {
                    return hasil;
                }
                if !self.simbol.contains(t) || hasil.iter().any(|x| x == t) {
                    continue;
                }
                hasil.push(t.to_string());
                if let Some(d) = self.arti.get(t) {
                    antre.push(d.clone());
                }
            }
        }
        hasil
    }

    /// Nama literal penjaga kondisi jalur; simbol yang belum dikirim ditulis
    /// ke skrip lebih dulu (`g_i => g_induk /\ isi_i`).
    pub(super) fn penjaga(&mut self, pc: &Pc) -> String {
        let mut nomor = self.nomor_penjaga;
        let skrip = &mut self.skrip;
        let g = pc.penjaga(&mut nomor, |n, induk, isi| {
            skrip.push_str(&format!("(declare-const g{} Bool)\n", n));
            match induk {
                Some(i) => skrip.push_str(&format!("(assert (=> g{} (and g{} {})))\n", n, i, isi)),
                None => skrip.push_str(&format!("(assert (=> g{} {}))\n", n, isi)),
            }
        });
        self.nomor_penjaga = nomor;
        g
    }

    /// Putuskan semua tugas fungsi ini dengan satu proses Z3.
    fn putuskan(&mut self) {
        if self.tugas.len() == self.tugas_pasti {
            return;
        }
        let mut skrip = String::with_capacity(KEPALA.len() + self.skrip.len());
        skrip.push_str(KEPALA);
        skrip.push_str(&self.skrip);
        let hasil = jalankan_z3(&skrip, self.tugas.len(), self.tenggat);
        for (t, (h, m)) in self.tugas.iter_mut().zip(hasil) {
            // Tugas yang pasti dari interval tidak punya blok pemeriksaan.
            if t.hasil == Hasil::Terbukti {
                continue;
            }
            t.hasil = h;
            t.model = m;
        }
    }

    /// Keadaan di awal badan: parameter bernilai sembarang yang memenuhi
    /// tipenya dan `perlu`.
    pub(super) fn keadaan_awal(&mut self) -> Jalur {
        let f = self.fungsi;
        let mut env = Env::new();
        let mut pc = Pc::default();
        for p in &f.params {
            let s = self.segar(&p.nama, &p.ty);
            let panjang = match &p.ty {
                Ty::Array(_, n) => Some(n.to_string()),
                Ty::Irisan(_) => {
                    let l = self.segar(&format!("{}_len", s), &Ty::Bil);
                    pc.push(rentang_panjang(&l));
                    Some(l)
                }
                lain => self.panjang_segar(&s, lain),
            };
            if let Some(d) = domain(&p.ty, &s) {
                pc.push(d);
            }
            let nilai = Nl {
                term: s,
                ty: p.ty.clone(),
                panjang,
                rentang: None,
            };
            env.insert(p.nama.clone(), nilai.clone());
            self.param_nilai.insert(p.nama.clone(), nilai);
        }
        let mut j = Jalur {
            env,
            pc,
            hidup: true,
        };
        let lama_spek = self.spek_mulai();
        for e in &f.perlu {
            let n = self.eks(e, &mut j);
            j.pc.push(n.term);
            persempit(&mut j, e, true);
        }
        self.spek_selesai(lama_spek);
        j
    }

    /// Buktikan badan fungsi ini sebagai program yang dijalankan.
    pub(super) fn jalankan(&mut self) {
        let f = self.fungsi;
        if ada_lompat(&f.badan) {
            self.lewat = Some("memakai `henti`/`lanjut`; belum dimodelkan".into());
            return;
        }
        let mut j = self.keadaan_awal();
        self.ukuran_awal(&mut j);
        self.blok(&f.badan, &mut j);
        if j.hidup && f.hasil == Ty::Kosong {
            self.periksa_jamin(None, f.span.baris, &mut j);
        }
    }

    /// Putuskan tugas yang terkumpul, lalu tambahkan ke `hasil`.
    pub(super) fn selesai(mut self, hasil: &mut HasilFungsi) {
        if self.lewat.is_none() {
            self.putuskan();
        }
        if self.tugas.iter().any(|t| t.hasil != Hasil::Terbukti) {
            for p in self.petunjuk() {
                if !hasil.catatan.contains(&p) {
                    hasil.catatan.push(p);
                }
            }
        }
        hasil.tugas.append(&mut self.tugas);
        if hasil.dilewati.is_none() {
            hasil.dilewati = self.lewat;
        }
    }
}

/// Jalankan skrip inkremental dan baca hasil `n` pemeriksaan. Tiap
/// pemeriksaan diawali penanda `@k`, sehingga galat Z3 di antara perintah
/// (mis. suku yang tidak dimodelkan) tidak menggeser hasil tugas lain.
pub(super) fn jalankan_z3(
    skrip: &str,
    n: usize,
    tenggat: std::time::Instant,
) -> Vec<(Hasil, Option<String>)> {
    let mut hasil = vec![(Hasil::TidakDiketahui, None); n];
    if std::time::Instant::now() >= tenggat {
        for h in &mut hasil {
            h.1 = Some(PESAN_ANGGARAN.into());
        }
        return hasil;
    }
    if std::env::var("NUSA_SMT").is_ok() {
        errln!("{}", skrip);
    }
    // Query dikirim lewat pipa. Tidak ada berkas sementara yang bisa diganti
    // pengguna lokal lain sebelum dibaca Z3.
    let Some(z3) = crate::kompilasi::alat::z3() else {
        for h in &mut hasil {
            h.1 = Some("z3 tidak ditemukan di PATH".into());
        }
        return hasil;
    };
    let mut anak = match Command::new(z3)
        .args(["-smt2", "-in"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
    {
        Ok(a) => a,
        Err(e) => {
            let _ = writeln!(std::io::stderr(), "nusa: tidak dapat menjalankan z3: {}", e);
            return hasil;
        }
    };
    // Tulis di utas terpisah: skrip besar melebihi penyangga pipa, dan Z3
    // mulai menulis keluaran sebelum selesai membaca (deadlock).
    let penulis = anak.stdin.take().map(|mut masuk| {
        let skrip = skrip.to_string();
        std::thread::spawn(move || {
            let _ = masuk.write_all(skrip.as_bytes());
        })
    });
    // Baca baris lewat utas lain agar Z3 yang macet dapat dihentikan.
    let (kirim, terima) = std::sync::mpsc::channel::<String>();
    let pembaca = anak.stdout.take().map(|keluar| {
        std::thread::spawn(move || {
            use std::io::BufRead;
            for baris in std::io::BufReader::new(keluar).lines() {
                let Ok(baris) = baris else { break };
                if kirim.send(baris).is_err() {
                    break;
                }
            }
        })
    });
    let mut kini: Option<usize> = None;
    let mut model = String::new();
    // Galat Z3 di dalam blok pemeriksaan (pada tujuan atau penjaganya)
    // membuat hasilnya tidak dapat dipercaya: tugas itu "tidak diketahui".
    let mut galat: Option<String> = None;
    let mut ada_hasil = false;
    loop {
        let sisa = tenggat.saturating_duration_since(std::time::Instant::now());
        match terima.recv_timeout(sisa.min(BATAS_DIAM)) {
            Ok(baris) => {
                let b = baris.trim();
                if let Some(k) = b.strip_prefix('@').and_then(|k| k.parse::<usize>().ok()) {
                    selesaikan_model(&mut hasil, kini, &mut model);
                    kini = (k < n).then_some(k);
                    galat = None;
                    ada_hasil = false;
                    continue;
                }
                let Some(k) = kini else { continue };
                if ada_hasil {
                    if hasil[k].0 == Hasil::Gagal && !b.starts_with("(error") {
                        model.push_str(b);
                        model.push(' ');
                    }
                    continue;
                }
                let h = match b {
                    "unsat" => (Hasil::Terbukti, None),
                    "sat" => (Hasil::Gagal, None),
                    "unknown" | "timeout" => (Hasil::TidakDiketahui, Some("z3: unknown".into())),
                    _ => {
                        if b.starts_with("(error") && galat.is_none() {
                            galat = Some(b.to_string());
                        }
                        continue;
                    }
                };
                ada_hasil = true;
                hasil[k] = match galat.take() {
                    Some(g) => (Hasil::TidakDiketahui, Some(g)),
                    None => h,
                };
            }
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                let _ = anak.kill();
                let pesan = if std::time::Instant::now() >= tenggat {
                    PESAN_ANGGARAN
                } else {
                    "z3 melewati batas waktu"
                };
                // Tugas yang sedang diperiksa dan semua sesudahnya belum
                // diputuskan.
                let dari = match (kini, ada_hasil) {
                    (Some(k), false) => k,
                    (Some(k), true) => k + 1,
                    (None, _) => 0,
                };
                for h in hasil.iter_mut().skip(dari) {
                    if h.0 == Hasil::TidakDiketahui && h.1.is_none() {
                        h.1 = Some(pesan.into());
                    }
                }
                break;
            }
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => break,
        }
    }
    selesaikan_model(&mut hasil, kini, &mut model);
    let _ = anak.kill();
    let _ = anak.wait();
    if let Some(p) = penulis {
        let _ = p.join();
    }
    if let Some(p) = pembaca {
        let _ = p.join();
    }
    hasil
}

/// `((x_1 5) (y_2 (- 3)))` menjadi `x_1 = 5, y_2 = -3`.
fn selesaikan_model(
    hasil: &mut [(Hasil, Option<String>)],
    kini: Option<usize>,
    model: &mut String,
) {
    let teks = std::mem::take(model);
    let Some(k) = kini else { return };
    if hasil[k].0 != Hasil::Gagal {
        return;
    }
    let isi = teks.trim();
    let isi = isi
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or(isi);
    let mut pasangan = Vec::new();
    let mut tingkat = 0i32;
    let mut mulai = None;
    for (i, c) in isi.char_indices() {
        match c {
            '(' => {
                if tingkat == 0 {
                    mulai = Some(i + 1);
                }
                tingkat += 1;
            }
            ')' => {
                tingkat -= 1;
                if tingkat == 0 {
                    if let Some(m) = mulai.take() {
                        let p = isi[m..i].trim();
                        if let Some((nama, nilai)) = p.split_once(char::is_whitespace) {
                            let nilai = nilai.trim();
                            let nilai =
                                match nilai.strip_prefix("(- ").and_then(|s| s.strip_suffix(')')) {
                                    Some(angka) => format!("-{}", angka),
                                    None => nilai.to_string(),
                                };
                            pasangan.push(format!("{} = {}", nama, nilai));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    if !pasangan.is_empty() {
        hasil[k].1 = Some(pasangan.join(", "));
    }
}
