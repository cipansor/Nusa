//! Bagian program acak yang memakai `Peta` dan `Himpunan`: kunci dan nilai
//! segala tipe, kunci yang dihitung panggilan, dan peta di dalam peta, struk,
//! dan `Daftar`.

use super::{Generator, Var, T};

const KUNCI: [T; 9] = [
    T::Bil,
    T::Bil8,
    T::Nat8,
    T::Log,
    T::Teks,
    T::Teks,
    T::Struk,
    T::Larik,
    T::Rupa,
];
const NILAI: [T; 7] = [
    T::Bil,
    T::Bil8,
    T::Pecah,
    T::Teks,
    T::Struk,
    T::Larik,
    T::Rupa,
];

const PEMBANTU: &str = "\
struk Catatan { nama: teks, hitungan: Peta<teks, bil>, isi: Peta<bil8, Daftar<teks>>, ada: Himpunan<teks> }

fungsi catat(c: &ubah Catatan, s: teks) -> bil {
    c.hitungan[s] = c.hitungan.ambil(s, 0) + 1;
    tetap k = (panjang(s) % 5) sebagai bil8;
    jika bukan c.isi.punya(k) { c.isi[k] = daftar() }
    c.isi[k].tambah(s + c.nama);
    jika c.ada.punya(s) { c.ada.hapus(s) } lain { c.ada.tambah(s) }
    kembali panjang(c.hitungan)
}

fungsi catatan(s: teks) -> Catatan {
    ubah c = Catatan { nama: s, hitungan: peta(), isi: peta(), ada: himpunan() };
    untuk k dalam s.pisah(\"a\") { tetap n = catat(&ubah c, k); jika n > 9 { henti } }
    kembali c
}

fungsi tera_catatan(c: &Catatan) -> teks {
    ubah h = c.nama + '{';
    untuk k, v dalam c.hitungan { h += \"{k}={v},\" }
    untuk k, d dalam c.isi { h += \"{k}\"; untuk i, x dalam d { h += \":{i}{x}\" } }
    untuk k dalam c.ada { h += '&' + k }
    kembali h + '}'
}

";

impl Generator<'_> {
    pub(super) fn pembantu_peta(&mut self) {
        self.keluar.push_str(PEMBANTU);
    }

    /// Cetak yang dapat dicetak dari `x` bertipe `ty`.
    fn tera(&mut self, x: &str, ty: T) -> String {
        match ty {
            T::Struk => format!("tulis({x}.x, {x}.y, {x}.z[1], \" \");"),
            T::Larik => format!("tulis({x}[0], {x}[2], \" \");"),
            T::Rupa => {
                let e = self.eks(T::Rupa, 2);
                format!("tulis({x} == {e}, {x} == {x});")
            }
            _ => format!("tulis({x}, \" \");"),
        }
    }

    /// Kunci untuk peta: biasanya salah satu dari `lama`, supaya sering ada.
    fn pilih_kunci(&mut self, lama: &[String], k: T) -> String {
        match self.r.peluang(80) {
            true => self.r.pilih(lama).clone(),
            false => self.eks(k, 1),
        }
    }

    /// `Peta<K, V>` atau `Himpunan<K>` lokal yang ditambah, dibaca, diulang,
    /// disusutkan, dibandingkan, dan dipindahkan.
    pub(super) fn peta(&mut self, d: usize) {
        let (k, v) = (*self.r.pilih(&KUNCI), *self.r.pilih(&NILAI));
        let mut kunci = Vec::new();
        for _ in 0..2 + self.r.bawah(3) {
            let (n, e) = (self.baru("kunci"), self.eks_simpan(k));
            self.baris(&format!("tetap {n}: {} = {e};", k.nama()));
            self.ikat(n.clone(), k, false);
            kunci.push(n);
        }
        let (p, h) = (self.baru("p"), self.baru("h"));
        let (tk, tv) = (k.nama(), v.nama());
        self.baris(&format!("ubah {p}: Peta<{tk}, {tv}> = peta();"));
        self.baris(&format!("ubah {h}: Himpunan<{tk}> = himpunan();"));
        for _ in 0..4 + self.r.bawah(9) {
            let [a, b] = [0; 2].map(|_| self.pilih_kunci(&kunci, k));
            let e = self.eks(v, 1);
            let x = self.baru("x");
            let jebak = self.r.peluang(self.jebakan);
            let baris = match self.r.bawah(19) {
                0..=3 => format!("{p}[{a}] = {e};"),
                4 => format!("jika {p}.punya({a}) {{ {p}[{b}] = {p}[{a}]; }}"),
                5 => format!("{p}.hapus({a});"),
                6 => format!(
                    "jika {p}.punya({a}) {{ tetap {x} = {p}.keluarkan({a}); {} }}",
                    self.tera(&x, v)
                ),
                7 if jebak => format!("tetap {x} = {p}[{a}]; {}", self.tera(&x, v)),
                7 => format!("{p}[{a}] = {e}; jika benar {{ tetap {x} = &{p}[{a}]; {} }}", self.tera(&x, v)),
                8 => {
                    let t = self.tera(&x, v);
                    format!("tetap {x} = {p}.ambil({a}, {e}); {t}")
                }
                9 => format!("cetak(panjang({p}), {p}.punya({a}), {h}.punya({b}), {p} == {p}, {h}.panjang());"),
                10 | 11 => format!("{h}.tambah({a});"),
                12 => format!("{h}.hapus({a});"),
                13 => format!("jika {p}.punya({a}) {{ tetap r = &ubah {p}[{a}]; r = {e}; }}"),
                14 => format!("jika benar {{ ubah s = {p}; {p} = peta(); s[{a}] = {e}; {p} = s }}"),
                15 => format!("jika benar {{ ubah s: Peta<{tk}, {tv}> = peta(); untuk k, v dalam {p} {{ s[k] = v; }} tulis(s == {p}); s.hapus({a}); s[{b}] = {e}; tulis({p} != s); }}"),
                16 => format!("{p}[{a}] = jika {p}.punya({b}) {{ {p}[{b}] }} lain {{ {e} }};"),
                17 => format!("jika benar {{ ubah s: Himpunan<{tk}> = himpunan(); untuk k dalam {p} {{ s.tambah(k); }} tulis(s == {h}); {h} = s; }}"),
                _ => match v {
                    T::Struk => format!("jika {p}.punya({a}) {{ {p}[{a}].x = 7; {p}[{a}].z[1] -= 1; }}"),
                    T::Larik => format!("jika {p}.punya({a}) {{ {p}[{a}][2] = {p}[{a}][0]; }}"),
                    T::Teks => format!("jika {p}.punya({a}) {{ jika panjang({p}[{a}]) < 50 {{ {p}[{a}] += {e}; }} }}"),
                    _ => format!("jika {p}.punya({a}) {{ {p}[{a}] = {p}[{a}]; }}"),
                },
            };
            self.baris(&baris);
        }
        let (x, y) = (self.baru("x"), self.baru("y"));
        if d < 3 && self.r.peluang(40) {
            // Badan sembarang selama petanya dipinjam.
            self.baris(&format!("untuk {x}, {y} dalam {p} {{"));
            let var = |nama: &String, ty| Var {
                nama: nama.clone(),
                ty,
                tulis: false,
                medan: false,
                rujuk: false,
            };
            self.lingkup.push(vec![var(&x, k), var(&y, v)]);
            self.dalam_loop += 1;
            let n = 1 + self.r.bawah(2);
            self.blok(n, d + 1);
            self.dalam_loop -= 1;
            self.lingkup.pop();
            self.baris("}");
        }
        let (tx, ty) = (self.tera(&x, k), self.tera(&y, v));
        self.baris(&format!("untuk {x}, {y} dalam {p} {{ {tx} {ty} }}"));
        let tx = self.tera(&x, k);
        self.baris(&format!("untuk {x} dalam {h} {{ {tx} }}"));
    }

    /// Struk pemilik tiga wadah berkunci, juga di dalam `Daftar` dan peta.
    pub(super) fn catatan(&mut self) {
        let c = self.baru("c");
        let e = self.eks(T::Teks, 1);
        self.baris(&format!("ubah {c} = catatan({e});"));
        for _ in 0..2 + self.r.bawah(6) {
            let [e, f] = [0; 2].map(|_| self.eks(T::Teks, 1));
            let baris = match self.r.bawah(12) {
                0..=2 => format!("tulis(catat(&ubah {c}, {e}));"),
                3 => format!("jika {c}.isi.punya(1) {{ {c}.isi[1][0] = {e}; {c}.isi[1].tambah({f}); }}"),
                4 => format!("jika {c}.isi.punya(1) {{ tetap r = {c}.isi.keluarkan(1); cetak(satukan(&r)); }}"),
                5 => format!("{c}.hitungan.hapus({e}); {c}.isi.hapus(0);"),
                6 => format!("cetak({c} == catatan({e}), {c}.ada == {c}.ada);"),
                7 => format!("jika benar {{ ubah s: Peta<teks, Catatan> = peta(); s[\"a\"] = {c}; s[{e}] = catatan({f}); tulis(catat(&ubah s[{e}], {f})); {c} = s.keluarkan({e}); untuk k, v dalam s {{ cetak(k, tera_catatan(v)); }} }}"),
                8 => format!("jika benar {{ ubah s: Daftar<Catatan> = daftar(); s.tambah({c}); s.tambah(catatan({e})); s[1].ada.tambah({f}); {c} = s.keluarkan({}); }}", self.r.bawah(2)),
                9 => format!("{c}.ada = himpunan(); {c}.hitungan = peta(); {c}.nama = {e}[..0];"),
                10 => format!("jika benar {{ tetap y = catatan({e}); tetap f = |s: teks| y.ada.punya(s); tulis(f({e}), f({f})); }}"),
                _ => format!("cetak(tera_catatan(&{c}));"),
            };
            self.baris(&baris);
        }
        self.baris(&format!("cetak(tera_catatan(&{c}));"));
    }
}
