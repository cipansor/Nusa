//! Pembentukan skrip SMT-LIB2 dan pemanggilan `z3` dengan batas waktu keras.

use super::*;

impl Vc<'_> {
    pub(super) fn tugas(
        &mut self,
        deskripsi: String,
        baris: u32,
        harus: String,
        asumsi: &[String],
    ) {
        let skrip = self.skrip(&harus, asumsi);
        let (hasil, model) = jalankan_z3(&skrip);
        self.tugas.push(Tugas {
            deskripsi,
            baris,
            hasil,
            model,
        });
    }

    pub(super) fn skrip(&self, harus: &str, asumsi: &[String]) -> String {
        let mut s = String::new();
        s.push_str("(set-logic ALL)\n");
        s.push_str("(set-option :produce-models true)\n");
        s.push_str("(set-option :timeout 8000)\n");
        s.push_str("(set-option :smt.arith.solver 6)\n");
        for d in &self.decl {
            s.push_str(d);
            s.push('\n');
        }
        let mut pre = asumsi.to_vec();
        pre.retain(|x| x != "true");
        if pre.is_empty() {
            s.push_str("(assert (not ");
            s.push_str(harus);
            s.push_str("))\n");
        } else {
            s.push_str("(assert (not (=> (and ");
            for a in &pre {
                s.push_str(a);
                s.push(' ');
            }
            s.push_str(") ");
            s.push_str(harus);
            s.push_str(")))\n");
        }
        s.push_str("(check-sat)\n(get-model)\n");
        s
    }

    pub(super) fn jalankan(&mut self) -> HasilFungsi {
        let f = self.fungsi;
        let mut env = Env::new();
        let mut pc: Vec<String> = Vec::new();
        for p in &f.params {
            let s = self.segar(&p.nama, &p.ty);
            let panjang = match &p.ty {
                Ty::Array(_, n) => Some(n.to_string()),
                Ty::Irisan(_) => {
                    let l = self.segar(&format!("{}_len", s), &Ty::Bil);
                    pc.push(rentang_panjang(&l));
                    Some(l)
                }
                _ => None,
            };
            if let Some(d) = domain(&p.ty, &s) {
                pc.push(d);
            }
            let nilai = Nl {
                term: s,
                ty: p.ty.clone(),
                panjang,
                konstan: None,
            };
            env.insert(p.nama.clone(), nilai.clone());
            self.param_nilai.insert(p.nama.clone(), nilai);
        }
        let mut j = Jalur {
            env,
            pc,
            hidup: true,
        };
        if ada_lompat(&f.badan) {
            return HasilFungsi {
                nama: f.nama.clone(),
                tugas: vec![],
                dilewati: Some("memakai `henti`/`lanjut`; belum dimodelkan".into()),
                catatan: vec![],
            };
        }
        let perlu = f.perlu.clone();
        let lama_spek = self.spek_mulai();
        for e in &perlu {
            let n = self.eks(e, &mut j);
            j.pc.push(n.term);
        }
        self.spek_selesai(lama_spek);
        let badan = f.badan.clone();
        self.blok(&badan, &mut j);
        HasilFungsi {
            nama: f.nama.clone(),
            tugas: std::mem::take(&mut self.tugas),
            dilewati: self.lewat.clone(),
            catatan: std::mem::take(&mut self.catatan),
        }
    }
}

pub(super) fn jalankan_z3(skrip: &str) -> (Hasil, Option<String>) {
    if std::env::var("NUSA_SMT").is_ok() {
        errln!("{}", skrip);
    }
    // Query dikirim lewat pipa. Tidak ada berkas sementara yang bisa diganti
    // pengguna lokal lain sebelum dibaca Z3.
    let Some(z3) = crate::kompilasi::alat::z3() else {
        return (
            Hasil::TidakDiketahui,
            Some("z3 tidak ditemukan di PATH".into()),
        );
    };
    // `:timeout` di skrip hanya batas lunak pemecah; `-T:` adalah batas
    // keras proses agar VC patologis tidak menggantung `nusa bukti`.
    let mut anak = match Command::new(z3)
        .args(["-smt2", "-in", "-T:30"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(a) => a,
        Err(e) => {
            let _ = writeln!(std::io::stderr(), "nusa: tidak dapat menjalankan z3: {}", e);
            return (Hasil::TidakDiketahui, None);
        }
    };
    // Tulis di utas terpisah: skrip besar melebihi penyangga pipa, dan Z3
    // bisa mulai menulis keluaran sebelum selesai membaca (deadlock).
    let penulis = anak.stdin.take().map(|mut masuk| {
        let skrip = skrip.to_string();
        std::thread::spawn(move || masuk.write_all(skrip.as_bytes()))
    });
    let anak = anak.wait_with_output();
    if let Some(Ok(Err(e))) = penulis.map(|p| p.join()) {
        if e.kind() != std::io::ErrorKind::BrokenPipe {
            let _ = writeln!(std::io::stderr(), "nusa: gagal menulis query Z3: {}", e);
        }
    }
    match anak {
        Ok(keluaran) => {
            let teks = String::from_utf8_lossy(&keluaran.stdout).to_string();
            let baris1 = teks.lines().next().unwrap_or("").trim().to_string();
            if baris1 == "unsat" {
                (Hasil::Terbukti, None)
            } else if baris1 == "sat" {
                let model: String = teks
                    .lines()
                    .skip(1)
                    .take(16)
                    .collect::<Vec<_>>()
                    .join(" ")
                    .replace("(define-fun ", "")
                    .replace(" () ", " = ")
                    .replace(['(', ')'], " ");
                (Hasil::Gagal, Some(model.trim().to_string()))
            } else {
                (
                    Hasil::TidakDiketahui,
                    Some(teks.lines().take(3).collect::<Vec<_>>().join(" ")),
                )
            }
        }
        Err(e) => {
            let _ = writeln!(std::io::stderr(), "nusa: z3 gagal: {}", e);
            (Hasil::TidakDiketahui, None)
        }
    }
}
