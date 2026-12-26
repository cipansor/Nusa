//! Bagian program acak yang memakai fungsi sebagai nilai: closure yang
//! disimpan, diteruskan, dan dikembalikan; closure yang meminjam variabel
//! pemanggilnya; dan `urutkan`.

use super::{Generator, Param, Sig, Var, T};

/// Tipe fungsi yang dipakai [`T::Fungsi`].
pub(super) const TANDA: [(&str, &[T], T); 8] = [
    ("fungsi(bil) -> bil", &[T::Bil], T::Bil),
    ("fungsi(teks) -> teks", &[T::Teks], T::Teks),
    ("fungsi() -> teks", &[], T::Teks),
    ("fungsi(bil, bil) -> log", &[T::Bil, T::Bil], T::Log),
    (
        "fungsi(Titik, bil8) -> Titik",
        &[T::Struk, T::Bil8],
        T::Struk,
    ),
    ("fungsi(Rupa) -> Rupa", &[T::Rupa], T::Rupa),
    ("fungsi(Deret) -> bil8", &[T::Larik], T::Bil8),
    (
        "fungsi(fungsi(bil) -> bil, bil) -> bil",
        &[T::Fungsi(0), T::Bil],
        T::Bil,
    ),
];
/// `TANDA` untuk `urutkan` pada `Daftar<bil>`.
const BANDING: usize = 3;

/// Apa yang boleh dilakukan closure terhadap variabel di luarnya.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Cara {
    /// `fungsi(…)`: menyalin yang dibacanya.
    Milik,
    /// `&fungsi(…)`: membaca di tempat.
    Baca,
    /// `&ubah fungsi(…)`: membaca dan menulis.
    Ubah,
}

const PEMBANTU: &str = "\
struk Alat { nama: teks, f: fungsi(teks) -> teks, g: Daftar<fungsi(bil) -> bil>, dua: [fungsi() -> teks; 2] }
enumerasi Kerja { Nanti, Olah(fungsi(teks) -> teks, teks), Hitung(bil, Daftar<fungsi() -> teks>) }

fungsi rangkai(f: fungsi(teks) -> teks, g: fungsi(teks) -> teks) -> fungsi(teks) -> teks {
    kembali |s| { tetap t = f(s); jika panjang(t) > 60 { kembali t[..3] } g(t) }
}

fungsi lapisi(s: teks, n: bil) -> fungsi(teks) -> teks {
    jika n % 3 == 0 { kembali |x| x + s }
    kembali jika n % 3 == 1 { tetap p = rakit(s, 1); |x| p.nama[..1] + x + p.isi[0] } lain { |x| x }
}

fungsi ulangi(n: bil, f: &ubah fungsi(bil)) -> bil {
    untuk i dalam 0..n { f(i) }
    kembali n
}

fungsi tiap(d: [teks], f: &ubah fungsi(&teks, bil)) {
    untuk i dalam 0..panjang(d) { f(&d[i], i) }
}

fungsi saring(d: Daftar<teks>, f: &fungsi(&teks) -> log) -> Daftar<teks> {
    ubah h: Daftar<teks> = daftar();
    untuk x dalam d { jika f(&x) { h.tambah(x) } }
    kembali h
}

fungsi berlapis(f: &ubah fungsi(bil), n: bil) {
    jika n <= 0 { f(0) } lain { berlapis(|x| { f(x); f(x + n) }, n - 1) }
}

fungsi naikkan(n: &ubah bil, d: &ubah Daftar<teks>, s: teks) -> bil {
    ubah c = 0;
    tetap z = ulangi(3, |i| { n = (n % 100) + i; d.tambah(s + i sebagai teks); c += ulangi(2, |j| n += j) });
    kembali c + z
}

fungsi alat(s: teks, n: bil) -> Alat {
    ubah g: Daftar<fungsi(bil) -> bil> = daftar();
    untuk i dalam 0..n % 4 { g.tambah(|x| x % 1000 + i * n) }
    kembali Alat { dua: [|| s, || s + \"!\"], nama: s, f: lapisi(s, n), g: g }
}

fungsi pakai_alat(a: &Alat, n: bil) -> teks {
    ubah h = n;
    untuk f dalam a.g { h = f(h) }
    kembali a.f(a.nama) + a.dua[0]() + h sebagai teks
}

fungsi asah(a: &ubah Alat, s: teks) {
    tetap f = a.f;
    a.f = |x| f(x)[..0] + s;
    a.dua[0] = a.dua[1];
    a.dua[1] = || s + s;
    a.g.tambah(|x| x - 1);
}

fungsi kerjakan(k: Kerja) -> teks {
    kembali cocok k {
        kasus Nanti -> \"nanti\",
        kasus Olah(f, s) -> f(s) + f(\"\"),
        kasus Hitung(n, d) -> { ubah h = \"{n}\"; untuk f dalam d { h += f() } h }
    }
}

";

impl Generator<'_> {
    pub(super) fn pembantu_fungsi(&mut self) {
        self.keluar.push_str(PEMBANTU);
    }

    /// Dalam loop, closure tidak boleh memanggil fungsi yang tersimpan:
    /// `f = |x| f(x) + f(x)` yang diulang berlipat dua setiap putaran.
    fn dalam_ulang(&self) -> bool {
        self.terulang || self.dalam_loop > 0
    }

    pub(super) fn tipe_fungsi(&mut self) -> T {
        T::Fungsi(self.r.bawah(TANDA.len()))
    }

    /// `|…| …` menurut `TANDA[i]`.
    fn closure(&mut self, i: usize, cara: Cara, d: usize) -> String {
        let (_, params, hasil) = TANDA[i];
        self.closure_isi(params, Some(hasil), cara, d)
    }

    /// Nilai `TANDA[i]` yang tipenya terlihat tanpa konteks.
    pub(super) fn fungsi_pasti(&mut self, i: usize, d: usize) -> String {
        let lama = std::mem::replace(&mut self.sebut, true);
        let e = self.closure(i, Cara::Milik, d);
        self.sebut = lama;
        e
    }

    /// Closure dengan parameter `params`; tanpa `hasil`, badannya pernyataan.
    fn closure_isi(&mut self, params: &[T], hasil: Option<T>, cara: Cara, d: usize) -> String {
        let lama = (
            self.dalam_loop,
            self.tanpa_kembali,
            self.dipinjam,
            self.terulang,
            self.hasil,
            self.lingkup.clone(),
        );
        let ulang = self.dalam_ulang();
        self.terulang = ulang;
        self.dalam_loop = 0;
        let milik = cara == Cara::Milik;
        for l in &mut self.lingkup {
            if milik {
                l.retain(|v| {
                    let pinjaman = v.rujuk || v.nama.starts_with('r');
                    let fungsi = matches!(v.ty, T::Fungsi(_)) && ulang;
                    !(pinjaman || fungsi || matches!(v.ty, T::Daftar | T::Irisan))
                });
            }
            if cara != Cara::Ubah || self.dipinjam {
                l.iter_mut()
                    .for_each(|v| (v.tulis, v.medan) = (false, false));
            }
        }
        self.dipinjam = false;
        let sebut = self.sebut || self.r.peluang(30);
        let mut nama = Vec::new();
        self.lingkup.push(Vec::new());
        for t in params {
            let c = self.baru("c");
            nama.push(match sebut {
                true => format!("{c}: {}", t.nama()),
                false => c.clone(),
            });
            self.ikat(c, *t, false);
        }
        let mut kepala = format!("|{}|", nama.join(", "));
        self.cabang += 1;
        let badan = match hasil {
            Some(t) if self.cabang > 2 || d > 2 || self.r.peluang(45) => {
                let e = self.eks(t, d.max(2));
                match self.sebut {
                    true => format!("-> {} {{ {e} }}", t.nama()),
                    false => e,
                }
            }
            Some(t) => {
                self.hasil = t;
                self.tanpa_kembali = false;
                if sebut {
                    kepala += &format!(" -> {}", t.nama());
                }
                // Isinya sama dengan cabang yang selalu bernilai.
                self.isi_cabang(t, d.max(1), false)
            }
            None => {
                self.tanpa_kembali = true;
                let luar = std::mem::take(&mut self.keluar);
                self.anggaran += 2;
                self.blok(2, d.max(2));
                let isi = std::mem::replace(&mut self.keluar, luar);
                format!("{{ {isi} }}")
            }
        };
        self.cabang -= 1;
        (
            self.dalam_loop,
            self.tanpa_kembali,
            self.dipinjam,
            self.terulang,
            self.hasil,
            self.lingkup,
        ) = lama;
        // Bisa berada di dalam literal teks, jadi harus satu baris.
        let badan = badan.lines().map(str::trim).collect::<Vec<_>>().join(" ");
        format!("{kepala} {badan}")
    }

    /// Nilai bertipe `TANDA[i]` yang dimiliki.
    pub(super) fn eks_fungsi(&mut self, i: usize, d: usize) -> String {
        let v = self.nilai_utuh(T::Fungsi(i));
        if !v.is_empty() && self.r.peluang(40) {
            return self.r.pilih(&v).nama.clone();
        }
        let (_, params, hasil) = TANDA[i];
        let pas = |s: &&Sig| {
            let nilai = |(p, t): (&Param, &T)| matches!(p, Param::Nilai(p) if p == t);
            s.generik.is_none()
                && s.hasil == hasil
                && s.params.len() == params.len()
                && s.params.iter().zip(params).all(nilai)
        };
        let nama: Vec<String> = self
            .fungsi
            .iter()
            .filter(pas)
            .map(|s| s.nama.clone())
            .collect();
        if !nama.is_empty() && self.r.peluang(50) {
            return self.r.pilih(&nama).clone();
        }
        if i == 1 && d < 3 && self.r.peluang(25) {
            if self.r.peluang(50) && !self.dalam_ulang() {
                return format!(
                    "rangkai({}, {})",
                    self.eks_fungsi(1, d + 1),
                    self.eks_fungsi(1, d + 1)
                );
            }
            let (s, n) = (self.eks(T::Teks, d + 1), self.r.bawah(9));
            return format!("lapisi({s}, {n})");
        }
        self.closure(i, Cara::Milik, d)
    }

    /// Argumen untuk `&fungsi(…)` atau `&ubah fungsi(…)`.
    pub(super) fn arg_fungsi(&mut self, i: usize, ubah: bool, d: usize) -> String {
        let v = self.vars(T::Fungsi(i)).into_iter();
        let v: Vec<Var> = v.filter(|v| ubah || !v.nama.starts_with("ru")).collect();
        if !v.is_empty() && self.r.peluang(40) {
            let v = self.r.pilih(&v);
            return match !ubah
                && !v.rujuk
                && !v.nama.starts_with('r')
                && v.nama.len().is_multiple_of(2)
            {
                true => format!("&{}", v.nama),
                false => v.nama.clone(),
            };
        }
        self.closure(i, if ubah { Cara::Ubah } else { Cara::Baca }, d)
    }

    /// Panggilan lewat nilai fungsi yang menghasilkan `ty`.
    pub(super) fn panggil_nilai(&mut self, ty: T, d: usize) -> Option<String> {
        let calon: Vec<(usize, Var)> = (0..TANDA.len())
            .filter(|i| TANDA[*i].2 == ty)
            .flat_map(|i| self.vars(T::Fungsi(i)).into_iter().map(move |v| (i, v)))
            .collect();
        if calon.is_empty() {
            return None;
        }
        let (i, v) = self.r.pilih(&calon).clone();
        // Tempat fungsinya terkunci selama argumennya dihitung.
        let lama = self.kunci(&v.nama);
        let args: Vec<String> = TANDA[i].1.iter().map(|t| self.eks(*t, d + 1)).collect();
        self.buka(&v.nama, lama);
        Some(format!("{}({})", v.nama, args.join(", ")))
    }

    /// `urutkan` pada `Daftar<bil>` yang boleh diubah.
    pub(super) fn urutkan(&mut self, nama: &str) {
        if self.r.peluang(35) {
            return self.baris(&format!("{nama}.urutkan();"));
        }
        // Daftarnya sendiri tidak boleh disentuh pembandingnya.
        let lama = self.lingkup.clone();
        for l in &mut self.lingkup {
            l.retain(|v| v.nama != nama);
        }
        let f = self.arg_fungsi(BANDING, true, 1);
        self.lingkup = lama;
        self.baris(&format!("{nama}.urutkan({f});"));
    }

    /// Pola pemakaian yang tidak muncul dari ekspresi acak: medan dan muatan
    /// berisi fungsi, closure bersarang, dan pengurutan bermacam elemen.
    pub(super) fn nilai_fungsi(&mut self) {
        let a = self.baru("a");
        let (e, n) = (self.eks(T::Teks, 1), self.r.bawah(9));
        self.baris(&format!("ubah {a} = alat({e}, {n});"));
        for _ in 0..2 + self.r.bawah(6) {
            let e = self.eks(T::Teks, 1);
            let (n, m) = (self.r.bawah(9), self.r.bawah(6));
            let baris = match self.r.bawah(22) {
                0 | 1 => format!("cetak(pakai_alat(&{a}, {n}));"),
                2 => format!("asah(&ubah {a}, {e});"),
                3 => {
                    let f = self.eks_fungsi(1, 1);
                    format!("{a}.f = {f};")
                }
                4 => {
                    let f = self.eks_fungsi(0, 1);
                    format!("{a}.g.tambah({f});")
                }
                5 => format!("jika panjang({a}.g) > {m} {{ cetak({a}.g[{m}]({n}), {a}.g.keluarkan({m})({n})) }}"),
                6 => format!("cetak({a}.f({e}), {a}.dua[{m} % 2]());"),
                7 => format!("cetak(kerjakan(Kerja::Olah({a}.f, {e})));"),
                8 => format!("jika benar {{ ubah d: Daftar<fungsi() -> teks> = daftar(); untuk i dalam 0..{m} {{ d.tambah(|| \"{{i}}\" + {e}) }} jika {m} > 2 {{ d.hapus(1); d[0] = d[1] }} cetak(kerjakan(Kerja::Hitung({n}, d))) }}"),
                9 => {
                    let f = self.closure_isi(&[T::Bil], None, Cara::Ubah, 1);
                    format!("cetak(ulangi({m}, {f}));")
                }
                10 => {
                    let f = self.closure_isi(&[T::Bil], None, Cara::Ubah, 1);
                    format!("berlapis({f}, {m} % 4);")
                }
                11 => format!("jika benar {{ ubah n = 0; ubah d: Daftar<teks> = daftar(); cetak(naikkan(&ubah n, &ubah d, {e}), n, d.gabung(\",\")) }}"),
                12 => format!("jika benar {{ ubah s = {e}; tiap([s, {e}], |x, i| {{ jika panjang(s) < 200 {{ s += x + i sebagai teks }} }}); tulis(s) }}"),
                13 => format!("cetak(saring({e}.pisah(\"a\"), |x| x != {e} dan panjang(x) < {n}).gabung(\";\"));"),
                14 => format!("jika benar {{ ubah d = ({e} + \" a b\" + {a}.nama).pisah(\" \"); d.urutkan(); tulis(d.gabung(\"/\")); d.urutkan(|x, y| panjang(x) < panjang(y)); cetak(d.gabung(\"/\")) }}"),
                15 => format!("jika benar {{ ubah d: Daftar<Paket> = daftar(); untuk i dalam 0..{n} {{ d.tambah(rakit({e}[..0] + (i * 5 % 7) sebagai teks, i)) }} ubah c = 0; d.urutkan(|x, y| {{ c += 1; x.nama < y.nama atau x.n > {m} }}); untuk p dalam d {{ tulis(p.nama, panjang(p.isi)) }} cetak(c) }}"),
                16 => format!("jika benar {{ ubah d: Daftar<pecah> = daftar(); untuk i dalam 0..{n} {{ d.tambah((i * 5 % 7) sebagai pecah / {m}.0) }} d.urutkan(); untuk p dalam d {{ tulis(p, \" \") }} }}"),
                17 => format!("jika benar {{ ubah d: Daftar<Titik> = daftar(); ubah c = 0; untuk i dalam 0..{n} * 2 {{ ubah t = {}; t.x = i * 5 % 7; t.z[0] = i; d.tambah(t) }} d.urutkan(|p, q| {{ c += 1; p.x < q.x }}); untuk p dalam d {{ tulis(p.x, p.z[0], \" \") }} cetak(c) }}", self.eks(T::Struk, 1)),
                18 => format!("jika benar {{ ubah d: Daftar<{0}> = daftar(); untuk i dalam 0..{n} * 3 {{ d.tambah((i * 37 % 101) sebagai {0}) }} d.urutkan(); d.urutkan(|p, q| p % 4 < q % 4); untuk p dalam d {{ tulis(p, \" \") }} }}", ["bil", "bil8", "bil32", "nat", "nat8", "bil"][m]),
                19 => format!("jika benar {{ tetap b = {a}; tetap f: fungsi() -> teks = || pakai_alat(&b, {n}); cetak(f(), f()); {a} = alat(f(), {m}) }}"),
                20 => format!("jika benar {{ tetap r = &ubah {a}; asah(r, {e}); r.f = rangkai(r.f, |x| x + {e}[..0]); cetak(ulangi(2, |i| {{ r.nama = \"{{i}}\"; r.g = daftar() }})); }}"),
                _ => format!("cetak((|x: bil, y: teks| y + x sebagai teks)({n}, {e}));"),
            };
            self.baris(&baris);
        }
        self.baris(&format!("cetak(pakai_alat(&{a}, 1));"));
    }
}
