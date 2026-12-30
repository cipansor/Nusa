//! Bagian program acak yang memakai tipe rekursif dan wadah yang elemennya
//! memiliki heap: pohon, dahan, dan `Daftar<Daftar<bil>>`.
//!
//! Semuanya dipindahkan, tidak pernah digandakan, jadi ukurannya hanya tumbuh
//! sebanyak pernyataan yang dijalankan.

use super::{Generator, T};

const PEMBANTU: &str = "\
enumerasi Pohon { Daun, Simpul(Pohon, teks, bil, Pohon), Cabang(Daftar<Pohon>, bil8) }
struk Dahan { nama: teks, anak: Daftar<Dahan>, sisa: Daftar<Daftar<bil>> }

fungsi tanam(p: &ubah Pohon, s: teks, n: bil) {
    cocok p {
        kasus Daun { p = Pohon::Simpul(Pohon::Daun, s, n, Pohon::Daun) }
        kasus Simpul(kiri, k, m, kanan) {
            jika s < k { tanam(kiri, s, n) } selain jika s == k { m = n } lain { tanam(kanan, s, n) }
        }
        kasus Cabang(d, _) {
            jika panjang(d) == 0 { d.tambah(Pohon::Daun) }
            tanam(&ubah d[(n % 3 + 3) % 3 % panjang(d)], s, n)
        }
    }
}

fungsi putar(p: Pohon) -> Pohon {
    kembali cocok p {
        kasus Simpul(Simpul(a, s, n, b), t, m, c) -> Pohon::Simpul(a, s, n, Pohon::Simpul(b, t, m, c)),
        kasus Simpul(a, s, n, b) -> Pohon::Simpul(b, s, n, a),
        lainnya -> p,
    }
}

fungsi uraikan(p: Pohon, d: &ubah Daftar<Pohon>) {
    cocok p {
        kasus Simpul(a, _, _, b) { d.tambah(a); d.tambah(b) }
        kasus Cabang(e, _) { ubah f = e; selama panjang(f) > 0 { d.sisip(0, f.keluarkan()) } }
        lainnya { }
    }
}

fungsi tera_pohon(p: &Pohon) -> teks {
    kembali cocok p {
        kasus Daun -> \".\",
        kasus Simpul(a, s, n, b) -> \"({tera_pohon(a)}{s}{n}{tera_pohon(b)})\",
        kasus Cabang(d, k) -> {
            ubah h = \"[{k}\";
            untuk x dalam d { h += tera_pohon(x) }
            h + \"]\"
        }
    }
}

fungsi dahan(s: teks) -> Dahan {
    kembali Dahan { nama: s, anak: daftar(), sisa: daftar() }
}

fungsi deretan(n: bil) -> Daftar<bil> {
    ubah d: Daftar<bil> = daftar();
    untuk i dalam 0..(n % 4 + 4) % 4 { d.tambah(n - i) }
    kembali d
}

fungsi telusur(g: &ubah Dahan, s: teks) -> bil {
    ubah n = 1;
    jika panjang(g.nama) < 40 { g.nama = s + g.nama }
    untuk i dalam 0..panjang(g.anak) { n += telusur(&ubah g.anak[i], g.nama[..0] + \"/\") }
    kembali n
}

fungsi tera_dahan(g: &Dahan) -> teks {
    ubah h = g.nama + '<';
    untuk a dalam g.anak { h += tera_dahan(a) }
    untuk r dalam g.sisa { h += '|'; untuk x dalam r { h += \" {x}\" } }
    kembali h + '>'
}

fungsi sulih(a: [Daftar<bil>; 2], n: bil) -> [Daftar<bil>; 2] {
    ubah b = a;
    b[0].tambah(n);
    kembali jika n % 2 == 0 { b } lain { [deretan(n), daftar()] }
}

";

impl Generator<'_> {
    pub(super) fn pembantu_rekursif(&mut self) {
        self.keluar.push_str(PEMBANTU);
    }

    /// Pohon biner dan bercabang: ditumbuhkan lewat `&ubah`, diputar dengan
    /// memindahkan anaknya, dibongkar ke daftar, dibandingkan, dan dibuang.
    pub(super) fn pohon(&mut self) {
        let p = self.baru("pohon");
        self.baris(&format!("ubah {p} = Pohon::Daun;"));
        for _ in 0..3 + self.r.bawah(7) {
            let (e, n) = (self.eks(T::Teks, 1), self.r.bawah(9));
            let baris = match self.r.bawah(15) {
                0..=2 => format!("tanam(&ubah {p}, {e}, {n});"),
                3 => format!("{p} = putar({p});"),
                4 => format!("cetak(tera_pohon(&{p}));"),
                5 => format!("{p} = Pohon::Simpul({p}, {e}, {n}, Pohon::Daun);"),
                6 | 7 => format!("jika benar {{ ubah d: Daftar<Pohon> = daftar(); uraikan({p}, &ubah d); d.tambah(Pohon::Daun); {p} = Pohon::Cabang(d, {n}) }}"),
                8 => format!("cocok &ubah {p} {{ kasus Simpul(a, s, m, b) {{ s += {e}; m = {n}; tetap c = a; a = b; b = c; }} kasus Cabang(d, k) {{ k = 1; d.tambah(Pohon::Daun); d.tukar(0, panjang(d) - 1); d[0] = Pohon::Simpul(Pohon::Daun, {e}, 1, Pohon::Daun); }} lainnya {{ }} }}"),
                9 => format!("cetak({p} == Pohon::Simpul(Pohon::Daun, {e}, {n}, Pohon::Daun), {p} != {p});"),
                10 => format!("cocok {p} {{ kasus Simpul(Daun, s, m, q) {{ cetak(s, m); {p} = q }} kasus Cabang(d, _) {{ ubah f = d; jika panjang(f) > 1 {{ {p} = f.keluarkan(1) }} lain {{ {p} = Pohon::Cabang(f, 2) }} }} lainnya {{ }} }}"),
                11 => format!("{p} = cocok {p} {{ kasus Simpul(a, _, _, _) -> a, kasus Cabang(_, 1) -> Pohon::Daun, lainnya -> Pohon::Simpul(Pohon::Daun, {e}, {n}, Pohon::Cabang(daftar(), 1)) }};"),
                12 => format!("cocok &{p} {{ kasus Simpul(Simpul(_, s, _, _), _, m, _) {{ cetak(s, m) }} kasus Cabang(d, _) {{ untuk x dalam d {{ cetak(tera_pohon(x), x == Pohon::Daun) }} }} lainnya {{ }} }}"),
                13 => format!("jika benar {{ tetap r = &ubah {p}; tetap lama = r; r = Pohon::Simpul(Pohon::Daun, {e}, {n}, lama); tanam(r, \"m\", {n}) }}"),
                _ => format!("cocok Pohon::Simpul(Pohon::Daun, {e}, {n}, putar({p})) {{ kasus Simpul(_, s, _, q) {{ tulis(s); {p} = q }} lainnya {{ {p} = Pohon::Daun }} }}"),
            };
            self.baris(&baris);
        }
        match self.r.bawah(3) {
            0 => self.baris(&format!("{p} = putar({p}); cetak(tera_pohon(&{p}));")),
            1 => self.baris(&format!("cetak(tera_pohon(&{p}));")),
            _ => {}
        }
    }

    /// Struk yang memuat daftar dirinya sendiri dan daftar bersarang.
    pub(super) fn dahan(&mut self) {
        let g = self.baru("dahan");
        let e = self.eks(T::Teks, 1);
        self.baris(&format!("ubah {g} = dahan({e});"));
        for _ in 0..3 + self.r.bawah(7) {
            let (e, x, n) = (self.eks(T::Teks, 1), self.eks(T::Bil, 1), self.r.bawah(9));
            let i = self.indeks(0);
            let baris = match self.r.bawah(18) {
                0 => format!("{g}.anak.tambah(dahan({e}));"),
                1 => format!("jika benar {{ ubah y = dahan({e}); y.anak.tambah({g}); {g} = y }}"),
                2 => format!("jika panjang({g}.anak) > 0 {{ {g} = {g}.anak.keluarkan() }}"),
                3 | 4 => format!("{g}.sisa.tambah(deretan({n}));"),
                5 => format!("{g}.sisa.sisip(0, daftar()); {g}.sisa[0].tambah({x});"),
                6 => format!("jika panjang({g}.sisa) > 1 {{ {g}.sisa.tukar(0, 1); {g}.sisa.hapus(1) }}"),
                7 => format!("untuk y dalam {g}.sisa {{ untuk z dalam y {{ tulis(z, \" \") }} tulis(panjang(y)) }}"),
                8 => format!("cetak(telusur(&ubah {g}, {e}));"),
                9 => format!("jika panjang({g}.sisa) > 0 {{ {g}.sisa[0] = deretan({n}); tetap r = &ubah {g}.sisa[0]; r.tambah({x}); }}"),
                10 => format!("cetak({g} == dahan({e}), {g}.anak == {g}.anak, {g}.sisa != {g}.sisa);"),
                11 => format!("jika benar {{ ubah a = [deretan({n}), deretan(2)]; a[0] = deretan(1); a[1].tambah({x}); untuk y dalam a {{ cetak(panjang(y)) }} a = sulih(a, {n}); cetak(a[0] == a[1], panjang(a[0])); }}"),
                // Indeks sembarang: semua mesin harus berhenti di baris yang sama.
                12 => format!("jika panjang({g}.sisa) > 2 {{ {g}.sisa.tukar(1, {i}) }}"),
                13 => format!("jika panjang({g}.sisa) > 2 {{ cetak(panjang({g}.sisa.keluarkan({i}))) }}"),
                14 => format!("jika panjang({g}.sisa) > 0 {{ tetap y = {g}.sisa.keluarkan(); {g}.sisa.tambah(y) }}"),
                15 => format!("{g}.anak = daftar(); {g}.nama = {e};"),
                16 => format!("jika benar {{ ubah h: Daftar<Dahan> = daftar(); h.tambah({g}); h.tambah(dahan({e})); h.tukar(0, 1); untuk y dalam h {{ cetak(tera_dahan(y)) }} {g} = h.keluarkan({n} % 2) }}"),
                _ => format!("cetak(tera_dahan(&{g}));"),
            };
            self.baris(&baris);
        }
        if self.r.peluang(60) {
            self.baris(&format!("cetak(tera_dahan(&{g}));"));
        }
    }
}
