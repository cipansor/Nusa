//! Alat bersama untuk uji acak: PRNG deterministik dan generator program
//! Nusa acak yang (hampir selalu) lolos analisis.
//!
//! Generator menghasilkan program bertipe benar yang pasti berhenti: loop
//! selalu dibatasi penghitung yang tidak ditulis badan loop, dan fungsi
//! hanya memanggil fungsi yang dideklarasikan sebelumnya (tanpa rekursi).
//! Operasi yang bisa luber, membagi nol, atau mengindeks di luar batas tetap
//! dihasilkan dengan sengaja: penafsir dan biner harus berhenti dengan galat
//! yang sama persis pada baris yang sama.

#![allow(dead_code)]

pub mod fungsi;
pub mod generik;
mod peta;
mod rekursif;

/// xorshift64*: deterministik dan cukup untuk pengujian.
pub struct Acak(pub u64);

impl Acak {
    pub fn baru(benih: u64) -> Acak {
        Acak(benih.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    pub fn berikut(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    pub fn bawah(&mut self, n: usize) -> usize {
        if n == 0 {
            0
        } else {
            (self.berikut() % n as u64) as usize
        }
    }

    pub fn peluang(&mut self, persen: usize) -> bool {
        self.bawah(100) < persen
    }

    pub fn pilih<'a, T>(&mut self, v: &'a [T]) -> &'a T {
        &v[self.bawah(v.len())]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum T {
    Bil,
    Bil8,
    Bil32,
    Nat,
    Nat8,
    Log,
    Pecah,
    Teks,
    Struk,
    Larik,
    Daftar,
    /// Enumerasi yang muatannya dapat disalin: struk, larik, teks, enumerasi.
    Rupa,
    /// `[bil]`: hanya sebagai parameter (dibaca, diiterasi, diteruskan).
    Irisan,
    /// Parameter tipe fungsi generik yang sedang dibangkitkan.
    Param,
    /// `fungsi(…) -> …` menurut [`fungsi::TANDA`].
    Fungsi(usize),
}

const BULAT: [T; 5] = [T::Bil, T::Bil8, T::Bil32, T::Nat, T::Nat8];
/// Varian `Bentuk` dan muatannya.
const BENTUK: [(&str, &[T]); 5] = [
    ("Kosong", &[]),
    ("Angka", &[T::Bil]),
    ("Kecil", &[T::Bil8]),
    ("Kata", &[T::Teks]),
    ("Dua", &[T::Teks, T::Bil8]),
];
const SKALAR: [T; 7] = [T::Bil, T::Bil8, T::Bil32, T::Nat, T::Nat8, T::Log, T::Pecah];
/// Tipe yang nilainya dibaca dan diganti utuh lewat pinjaman.
const DIPINJAM: [T; 7] = [
    T::Bil,
    T::Bil8,
    T::Log,
    T::Teks,
    T::Struk,
    T::Larik,
    T::Rupa,
];

impl T {
    fn nama(self) -> &'static str {
        match self {
            T::Bil => "bil",
            T::Bil8 => "bil8",
            T::Bil32 => "bil32",
            T::Nat => "nat",
            T::Nat8 => "nat8",
            T::Log => "log",
            T::Pecah => "pecah",
            T::Teks => "teks",
            T::Struk => "Titik",
            T::Larik => "Deret",
            T::Daftar => "Daftar<bil>",
            T::Rupa => "Rupa",
            T::Irisan => "[bil]",
            T::Param => "T",
            T::Fungsi(i) => fungsi::TANDA[i].0,
        }
    }

    fn bulat(self) -> bool {
        BULAT.contains(&self)
    }

    fn bertanda(self) -> bool {
        matches!(self, T::Bil | T::Bil8 | T::Bil32)
    }

    fn lebar(self) -> u32 {
        match self {
            T::Bil8 | T::Nat8 => 8,
            T::Bil32 => 32,
            _ => 64,
        }
    }
}

#[derive(Clone)]
struct Var {
    nama: String,
    ty: T,
    /// Boleh ditulis generator (penghitung loop dan parameter tidak).
    tulis: bool,
    /// Medannya boleh ditulis (variabel `ubah` atau parameter `&ubah`).
    medan: bool,
    /// Parameter rujukan: hanya boleh diproyeksi (`p.x`, `p[i]`) atau
    /// diiterasi, tidak dipakai sebagai nilai utuh.
    rujuk: bool,
}

struct Sig {
    nama: String,
    params: Vec<Param>,
    hasil: T,
    /// `fungsi f<T>`; `true` bila `T` harus angka.
    generik: Option<bool>,
}

#[derive(Clone, Copy)]
enum Param {
    Nilai(T),
    /// `&ubah Titik`
    RujukStruk,
    /// `&[bil; 3]`
    RujukLarik,
    /// `[bil]`: diisi `&d`, `&a`, `a`, literal, atau irisan lain.
    Irisan,
    /// `&ubah Daftar<bil>`: ditulis lewat pinjaman (`d.tambah`, `d[i] = ..`).
    RujukDaftar,
    /// `&T` atau `&ubah T` (`true`) yang dibaca dan diganti seperti nilai.
    Pinjam(T, bool),
    /// `&fungsi(…)` atau `&ubah fungsi(…)` (`true`).
    Fungsi(usize, bool),
}

pub struct Generator<'a> {
    r: &'a mut Acak,
    keluar: String,
    lingkup: Vec<Vec<Var>>,
    fungsi: Vec<Sig>,
    nomor: usize,
    indent: usize,
    /// Sisa "anggaran" pernyataan agar program tetap kecil.
    anggaran: usize,
    /// Peluang (persen) memasang jebakan: luber, bagi nol, geser tak sah,
    /// indeks di luar batas. Rendah = program berjalan jauh; tinggi =
    /// jalur galat runtime teruji.
    jebakan: usize,
    /// Sedang di dalam blok `takaman`: penjaga mati, jadi indeks harus sah
    /// (akses di luar batas di sana memang tidak aman menurut kontrak).
    takaman: bool,
    /// Jumlah loop yang melingkupi pernyataan saat ini (untuk `henti`/`lanjut`).
    dalam_loop: usize,
    /// Tipe hasil fungsi yang sedang dibangkitkan (untuk `kembali` dini).
    hasil: T,
    /// Titik ini berada di closure atau cabang yang ditulis di dalam loop.
    terulang: bool,
    /// Closure yang ditulis wajib menyebut tipe parameternya.
    sebut: bool,
    /// Berapa `jika`/`cocok` bernilai yang melingkupi titik ini.
    cabang: usize,
    /// Di dalam cabang yang ekspresinya belum selesai: `kembali` dilarang.
    tanpa_kembali: bool,
    /// Argumen lain panggilan ini sedang dipinjam: cabang tidak boleh
    /// menulis variabel di luarnya.
    dipinjam: bool,
    /// Panjang `Deret` (larik) program ini: 3, atau 12 agar larik dan `Titik`
    /// yang memuatnya lewat jalur agregat besar (di memori) pada biner.
    panjang: usize,
    /// `Titik` punya medan `s: teks`, sehingga setiap larik, daftar, dan
    /// struk yang memuatnya ikut memiliki teks dinamis.
    berteks: bool,
    /// Program ini memakai deklarasi generik.
    generik: bool,
    /// Sedang di dalam fungsi generik; `true` bila `T` selalu angka.
    param: Option<bool>,
}

/// Fungsi tetap yang memindahkan, meminjam, dan mengembalikan teks dinamis.
const PEMBANTU_TEKS: &str = "\
struk Paket { nama: teks, isi: Daftar<teks>, dua: [teks; 2], n: bil }

fungsi satukan(r: [teks]) -> teks {
    ubah h = \"\";
    untuk x dalam r { jika panjang(h) < 300 { h += x + \",\" } }
    kembali h
}

fungsi rakit(s: teks, n: bil) -> Paket {
    ubah d: Daftar<teks> = daftar();
    untuk i dalam 0..n % 4 { d.tambah(s + i sebagai teks) }
    kembali Paket { nama: \"<\" + s + '>', isi: d, dua: [s, s + s], n: n % 4 }
}

fungsi habiskan(p: Paket, s: teks) -> teks {
    jika panjang(s) > 40 { kembali s[..5] }
    kembali s + p.nama + satukan(&p.isi) + p.dua[1]
}

fungsi ganti_nama(p: &ubah Paket, s: teks) -> teks {
    tetap lama = p.nama;
    p.nama = s + \"!\";
    p.dua[0] = lama + p.dua[1][..0];
    p.isi.tambah(lama);
    kembali lama
}

// Isi lamanya dibuang, tidak dikembalikan.
fungsi kosongkan(p: &ubah Paket, s: teks) -> teks {
    p.nama = s + p.n sebagai teks;
    p.dua = [p.nama[1..], s];
    p.isi = daftar();
    p.isi.tambah(p.nama);
    p.isi.tambah(s);
    kembali s
}

fungsi hitung(s: teks, d: Daftar<teks>) -> teks {
    kembali panjang(d) sebagai teks + s
}

fungsi telan(s: teks, p: Paket) -> teks {
    kembali s + p.nama
}

fungsi jadikan(s: teks, n: bil) -> Bentuk {
    jika n % 3 == 0 { kembali Bentuk::Angka(n) }
    jika n % 3 == 1 { kembali Bentuk::Kata(s + \"#\") }
    kembali Bentuk::Kata(s)
}

fungsi isi_bentuk(b: Bentuk) -> teks {
    tetap nama = b sebagai teks;
    cocok b {
        kasus Kata(k) { kembali k + nama + k }
        kasus Angka(n) { kembali n sebagai teks }
        lainnya { kembali nama }
    }
}

";

/// Enumerasi yang memiliki heap: muatannya dipindahkan, dirujuk, atau dibuang.
const PEMBANTU_HARTA: &str = "\
fungsi ganti(h: &ubah Harta, s: teks, n: bil) -> bil {
    tetap lama = h;
    jika n % 5 == 0 { h = Harta::Nihil; kembali 0 }
    jika n % 5 == 1 { h = lama; kembali 1 }
    h = cocok lama {
        kasus Bil(a, d) -> { ubah e = d; e.tambah(n); jika n % 2 == 0 { Harta::Bil(a, e) } lain { Harta::Nihil } }
        kasus Paket(p, t) -> Harta::Paket(rakit(p.nama, n), t + s)
        kasus Kata(k, d) -> { ubah l = k; gilir(&ubah l, s); Harta::Kata(l, d) }
        lainnya -> simpan_kata(s)
    };
    kembali n
}

fungsi gilir(d: &ubah Daftar<teks>, s: teks) {
    ubah a = d;
    a.tambah(s);
    d = daftar();
    untuk x dalam a { jika x == \"\" { lanjut } d.tambah(x) }
    a = d;
    d = a;
}

fungsi silang(a: &ubah Harta, b: &ubah Harta) {
    tetap c = a;
    a = b;
    b = c;
}

fungsi ubah_paket(p: &ubah Paket, s: teks) -> bil {
    ubah q = p;
    q.nama += s;
    gilir(&ubah q.isi, s);
    p = q;
    tetap isi = p.isi;
    jika panjang(isi) > 6 { p.isi = daftar(); kembali 0 }
    p.isi = isi;
    { tetap r = &ubah p.nama; r = r[..0] + s; }
    kembali panjang(p.isi)
}

fungsi tukar(h: Harta, n: bil) -> Harta {
    kembali cocok h {
        kasus Bil(_, d) -> { ubah e = d; e.tambah(n); Harta::Bil(n, e) }
        kasus Paket(p, s) -> { ubah q = p; q.nama = s + q.dua[1][..0]; Harta::Paket(q, s[..0] + \"s\") }
        kasus Kata(k, d) -> { ubah l = k; l.tambah(\"n{n}\"); Harta::Kata(l, d) }
        lainnya -> h,
    }
}

fungsi rawat(h: &ubah Harta, s: teks) -> bil {
    cocok h {
        kasus Bil(n, d) { d.tambah(panjang(s)); d[0] = n; kembali panjang(d) }
        kasus Paket(p, _) { tetap l = kosongkan(p, s); jika l != s { kembali 0 } kembali panjang(p.isi) }
        kasus Rupa(r, t) {
            t.z[1] = t.x;
            cocok r {
                kasus Titik(q, y) { q.x = y sebagai bil; q.z[2] = 5 }
                kasus Larik(a, _) { a[0] = panjang(s) }
                lainnya { }
            }
            kembali t.z[1]
        }
        kasus Kata(k, d) { k.tambah(s); d.tambah(panjang(k)); kembali d[0] }
        lainnya { kembali 0 }
    }
}

fungsi tera_rupa(r: &Rupa) -> teks {
    cocok r {
        kasus Hampa -> kembali \"hampa\",
        kasus Titik(t, y) -> kembali \"titik {t.x} {t.y} {t.z[1]} {y}\",
        kasus Larik(a, s) -> kembali \"larik {a[0]} {a[2]} {s}\",
        kasus Dalam(b, l) -> kembali \"dalam {isi_bentuk(b)} {l}\",
    }
}

fungsi tera(h: &Harta) -> teks {
    cocok h {
        kasus Nihil { kembali \"nihil\" }
        kasus Bil(n, d) { kembali \"bil {n} {panjang(d)} {d[panjang(d) - 1]}\" }
        kasus Paket(p, s) { kembali \"paket {p.nama} {satukan(&p.isi)} {p.dua[0]} {s}\" }
        kasus Rupa(r, t) { kembali \"rupa {tera_rupa(&r)} {t.x} {t.z[1]}\" }
        kasus Kata(k, d) { kembali \"kata {satukan(k)} {panjang(d)}\" }
    }
}

fungsi simpan_bil(n: bil) -> Harta {
    ubah d: Daftar<bil> = daftar();
    d.tambah(n);
    kembali Harta::Bil(n, d)
}

fungsi simpan_kata(s: teks) -> Harta {
    kembali Harta::Kata(rakit(s, 2).isi, daftar())
}

";

/// Hasilkan satu program acak lengkap.
pub fn program(r: &mut Acak) -> String {
    let generik = r.peluang(50);
    generik::generik(&berpenanda(r, generik))
}

/// Program acak; yang generik masih berpenanda (lihat [`generik`]).
fn berpenanda(r: &mut Acak, generik: bool) -> String {
    let mut g = Generator {
        r,
        keluar: String::new(),
        lingkup: Vec::new(),
        fungsi: Vec::new(),
        nomor: 0,
        indent: 0,
        anggaran: 0,
        jebakan: 0,
        takaman: false,
        dalam_loop: 0,
        hasil: T::Bil,
        terulang: false,
        sebut: false,
        cabang: 0,
        tanpa_kembali: false,
        dipinjam: false,
        panjang: 3,
        berteks: false,
        generik,
        param: None,
    };
    g.berteks = g.r.peluang(60);
    g.panjang = *g.r.pilih(&[3, 12]);
    g.jebakan = *g.r.pilih(&[0, 1, 2, 4, 8, 15]);
    let deret = format!("[bil; {}]", g.panjang);
    g.keluar.push_str(&format!("jenis Deret = {deret}\n"));
    let (medan, salin) = if g.berteks {
        (", s: teks", "    p.s = q.s + p.s[..0] + \"t\";\n")
    } else {
        ("", "")
    };
    g.keluar.push_str(&format!(
        "struk Titik {{ x: bil, y: bil8, z: Deret{medan} }}\n\n"
    ));
    g.keluar.push_str(
        "enumerasi Bentuk { Kosong, Angka(bil), Kecil(bil8), Kata(teks), Dua(teks, bil8) }\n\n",
    );
    g.keluar.push_str(
        "enumerasi Rupa { Hampa, Titik(Titik, bil8), Larik(Deret, teks), Dalam(Bentuk, log) }\n\
         enumerasi Harta { Nihil, Bil(bil, Daftar<bil>), Paket(Paket, teks), Rupa(Rupa, Titik), Kata(Daftar<teks>, Daftar<bil>) }\n\n",
    );
    g.keluar.push_str(PEMBANTU_TEKS);
    g.keluar.push_str(PEMBANTU_LEMMA);
    g.keluar.push_str(PEMBANTU_HARTA);
    g.pembantu_rekursif();
    g.pembantu_peta();
    g.pembantu_fungsi();
    g.keluar.push_str(
        "fungsi tumbuh(l: &ubah Daftar<Titik>) -> bil {\n    untuk i dalam 0..9 { tambah(l, l[0]) }\n    kembali 1\n}\n\n",
    );
    // Pinjaman per medan dan per elemen: dua medan satu struk dipakai sekaligus.
    g.keluar.push_str(&format!(
        "struk Gudang {{ a: Daftar<bil>, b: Daftar<bil>, t: Titik, u: [Titik; 2], n: bil }}\n\n\
         fungsi isi_dua(p: &ubah Daftar<bil>, q: &ubah Daftar<bil>, e: bil) -> bil {{\n    p.tambah(e);\n    q.tambah(panjang(p));\n    kembali panjang(q)\n}}\n\n\
         fungsi timpa(p: &ubah Titik, q: Titik) -> bil {{\n    p.x = q.y sebagai bil;\n    p.z[1] = q.z[0];\n{salin}    kembali q.x\n}}\n\n",
    ));
    if generik {
        g.pembantu_generik();
    }
    let n_fungsi = g.r.bawah(4);
    for _ in 0..n_fungsi {
        g.fungsi_acak();
    }
    g.utama();
    g.keluar
}

/// Untuk verifier saja: tidak satu pun boleh berpengaruh saat berjalan.
const PEMBANTU_LEMMA: &str = "\
lemma lm1(n: bil) jamin n == n susut n { tegas 1 / 0 == n lm1(n) }
lemma lm2(d: Daftar<bil>, t: teks) jamin panjang(d) >= 0 { jika t == \"a\" { lm1(d[9] / 0) } }

";

impl Generator<'_> {
    /// Hitungan yang gagal bila sampai dijalankan.
    fn hanya_bukti(&mut self, nama: &str) -> String {
        match self.r.bawah(4) {
            0 => format!("{nama} / ({nama} - {nama})"),
            1 => format!("[{nama}, 2][{nama} + 7]"),
            2 => format!(
                "(jika {nama} > 1 {{ {nama} / 0 }} lain {{ {nama} * 9223372036854775807 * 9 }})"
            ),
            _ => format!("({nama} * 2)"),
        }
    }

    fn invarian(&mut self, nama: &str) -> String {
        match self.r.peluang(15) {
            true => format!(" invarian {} >= 0", self.hanya_bukti(nama)),
            false => String::new(),
        }
    }

    /// Pemanggilan lemma. `Daftar` yang diberikan tidak berpindah.
    fn lemma(&mut self) {
        let (bil, daftar) = (self.vars(T::Bil), self.vars(T::Daftar));
        if bil.is_empty() {
            return;
        }
        let n = self.r.pilih(&bil).nama.clone();
        let e = self.hanya_bukti(&n);
        if !daftar.is_empty() && self.r.peluang(50) {
            let d = self.r.pilih(&daftar).clone();
            if !d.rujuk {
                return self.baris(&format!("lm2({}, \"\"[{e}..]);", d.nama));
            }
        }
        self.baris(&format!("lm1({e});"));
    }

    fn baru(&mut self, awalan: &str) -> String {
        self.nomor += 1;
        format!("{}{}", awalan, self.nomor)
    }

    fn baris(&mut self, s: &str) {
        for _ in 0..self.indent {
            self.keluar.push_str("    ");
        }
        self.keluar.push_str(s);
        self.keluar.push('\n');
    }

    fn vars(&self, ty: T) -> Vec<Var> {
        self.lingkup
            .iter()
            .flatten()
            .filter(|v| v.ty == ty)
            .cloned()
            .collect()
    }

    fn tandai_rujukan(&mut self) {
        if let Some(v) = self.lingkup.last_mut().and_then(|l| l.last_mut()) {
            v.rujuk = true;
        }
    }

    /// Larang penulisan `nama` sementara; kembalikan izin lamanya.
    fn kunci(&mut self, nama: &str) -> (bool, bool) {
        for v in self.lingkup.iter_mut().flatten() {
            if v.nama == nama {
                let lama = (v.tulis, v.medan);
                v.tulis = false;
                v.medan = false;
                return lama;
            }
        }
        (false, false)
    }

    fn buka(&mut self, nama: &str, (tulis, medan): (bool, bool)) {
        for v in self.lingkup.iter_mut().flatten() {
            if v.nama == nama {
                v.tulis = tulis;
                v.medan = medan;
            }
        }
    }

    fn nilai_utuh(&self, ty: T) -> Vec<Var> {
        self.vars(ty).into_iter().filter(|v| !v.rujuk).collect()
    }

    fn var_tulis(&self, ty: T) -> Vec<Var> {
        self.vars(ty).into_iter().filter(|v| v.tulis).collect()
    }

    fn ikat(&mut self, nama: String, ty: T, tulis: bool) {
        self.ikat_penuh(nama, ty, tulis, tulis);
    }

    fn ikat_penuh(&mut self, nama: String, ty: T, tulis: bool, medan: bool) {
        if let Some(l) = self.lingkup.last_mut() {
            l.push(Var {
                nama,
                ty,
                tulis,
                medan,
                rujuk: false,
            });
        }
    }

    // ---- ekspresi --------------------------------------------------------

    fn literal_bulat(&mut self, ty: T) -> String {
        let ekstrem: &[&str] = match ty {
            T::Bil => &[
                "9223372036854775807",
                "-9223372036854775807",
                "4611686018427387904",
            ],
            T::Bil32 => &["2147483647", "-2147483647", "65536"],
            T::Bil8 => &["127", "-127", "64"],
            T::Nat => &["18446744073709551615", "9223372036854775808"],
            T::Nat8 => &["255", "128"],
            _ => &["0"],
        };
        if self.r.peluang(self.jebakan) {
            let e = self.r.pilih(ekstrem).to_string();
            // Literal di luar jangkauan `bil` (i64) ditolak pengurai; jaga
            // tetap sah dengan memilih ulang bila perlu.
            if e.parse::<i64>().is_ok() {
                return e;
            }
            return "1".into();
        }
        let n = self.r.bawah(20) as i64;
        if ty.bertanda() && self.r.peluang(30) {
            format!("-{}", n)
        } else {
            n.to_string()
        }
    }

    fn eks(&mut self, ty: T, d: usize) -> String {
        let dalam = d >= 3 || self.r.peluang(25);
        if d < 3 && self.cabang < 3 && self.r.peluang(5) {
            return format!("({})", self.percabangan(ty, d + 1, false));
        }
        if d < 3 && self.generik && ty != T::Daftar && self.r.peluang(12) {
            return self.eks_generik(ty, d);
        }
        if d < 3 && self.r.peluang(15) {
            if let Some(e) = self.panggil_nilai(ty, d) {
                return e;
            }
        }
        match ty {
            T::Fungsi(i) => self.eks_fungsi(i, d),
            T::Param => self.eks_param(d),
            t if t.bulat() => self.eks_bulat(t, d, dalam),
            T::Log => self.eks_log(d, dalam),
            T::Pecah => self.eks_pecah(d, dalam),
            T::Teks => self.eks_teks(d, dalam),
            T::Struk => {
                let v = self.nilai_utuh(T::Struk);
                if !v.is_empty() && self.r.peluang(50) {
                    return self.r.pilih(&v).nama.clone();
                }
                let (x, y) = (self.eks(T::Bil, d + 1), self.eks(T::Bil8, d + 1));
                let z = self.eks(T::Larik, d + 1);
                let s = if self.berteks {
                    format!(", s: {}", self.eks(T::Teks, d + 1))
                } else {
                    String::new()
                };
                format!("Titik {{ x: {x}, y: {y}, z: {z}{s} }}")
            }
            T::Larik => {
                let v = self.nilai_utuh(T::Larik);
                if !v.is_empty() && self.r.peluang(50) {
                    return self.r.pilih(&v).nama.clone();
                }
                let s = self.nilai_utuh(T::Struk);
                if !s.is_empty() && self.r.peluang(30) {
                    return format!("{}.z", self.r.pilih(&s).nama);
                }
                self.literal_deret(d)
            }
            T::Rupa => {
                let v = self.nilai_utuh(T::Rupa);
                if !v.is_empty() && self.r.peluang(50) {
                    return self.r.pilih(&v).nama.clone();
                }
                let pilih = self.r.bawah(5);
                let mut isi = |t| self.eks(t, d + 1);
                match pilih {
                    0 => "Rupa::Hampa".into(),
                    1 => format!("Rupa::Titik({}, {})", isi(T::Struk), isi(T::Bil8)),
                    2 => format!("Rupa::Larik({}, {})", isi(T::Larik), isi(T::Teks)),
                    3 => format!("Rupa::Dalam(Bentuk::Kata({}), benar)", isi(T::Teks)),
                    _ => {
                        let b = format!("Bentuk::Dua({}, {})", isi(T::Teks), isi(T::Bil8));
                        format!("Rupa::Dalam({b}, {})", isi(T::Log))
                    }
                }
            }
            _ => "daftar()".into(),
        }
    }

    /// `eks` untuk nilai yang langsung disimpan atau dikembalikan.
    fn eks_simpan(&mut self, ty: T) -> String {
        if self.cabang < 3 && self.r.peluang(12) {
            return self.percabangan(ty, 0, true);
        }
        self.eks(ty, 0)
    }

    /// `jika`/`cocok` bertipe `ty`, dengan pernyataan berefek samping di
    /// cabangnya. `simpan`: hasilnya langsung disimpan, jadi cabang boleh
    /// melompat keluar; selain itu seluruhnya ditulis dalam satu baris
    /// karena bisa berada di dalam literal teks.
    fn percabangan(&mut self, ty: T, d: usize, simpan: bool) -> String {
        let lama = (
            self.dalam_loop,
            self.tanpa_kembali,
            self.dipinjam,
            self.terulang,
            self.lingkup.clone(),
        );
        self.cabang += 1;
        if !simpan {
            self.terulang |= self.dalam_loop > 0;
            self.dalam_loop = 0;
            self.tanpa_kembali = true;
        }
        let mut h = if self.r.peluang(65) {
            self.nilai_jika(ty, d, simpan)
        } else {
            self.nilai_cocok(ty, d, simpan)
        };
        self.cabang -= 1;
        (
            self.dalam_loop,
            self.tanpa_kembali,
            self.dipinjam,
            self.terulang,
            self.lingkup,
        ) = lama;
        if !simpan {
            h = h.lines().map(str::trim).collect::<Vec<_>>().join(" ");
        }
        h
    }

    fn nilai_jika(&mut self, ty: T, d: usize, simpan: bool) -> String {
        let mut h = String::new();
        for _ in 0..1 + self.r.bawah(3) {
            h += &format!("jika {} ", self.eks(T::Log, d + 1));
            h += &self.isi_cabang(ty, d, simpan);
            h += self.r.pilih(&[" selain ", " lain "]);
        }
        h + &self.isi_cabang(ty, d, false)
    }

    fn nilai_cocok(&mut self, ty: T, d: usize, simpan: bool) -> String {
        if self.r.peluang(25) {
            return self.nilai_cocok_literal(ty, d, simpan);
        }
        let nilai = match self.r.bawah(7) {
            6 => self.bentuk_tetap(),
            4 => format!(
                "Bentuk::Dua({}, {})",
                self.eks(T::Teks, d + 1),
                self.eks(T::Bil8, d + 1)
            ),
            0 => "Bentuk::Kosong".to_string(),
            1 => format!("Bentuk::Angka({})", self.eks(T::Bil, d + 1)),
            2 => format!("Bentuk::Kecil({})", self.eks(T::Bil8, d + 1)),
            _ => {
                let n = self.r.bawah(9);
                format!("jadikan({}, {n})", self.eks(T::Teks, d + 1))
            }
        };
        let mut h = format!("cocok {nilai} {{");
        let mut semua = BENTUK.to_vec();
        let lainnya = self.r.peluang(40);
        if lainnya {
            semua.remove(self.r.bawah(semua.len()));
        }
        for (varian, muatan) in semua {
            for sempit in self.pola_sempit(muatan) {
                self.lingkup.push(Vec::new());
                let sempit = self.ikat_pola(sempit);
                h += &format!(" kasus {varian}({sempit}) -> {},", self.eks(ty, d + 1));
                self.lingkup.pop();
            }
            self.lingkup.push(Vec::new());
            h += &format!(" kasus {varian}{}", self.pola(muatan));
            if self.r.peluang(50) {
                h += &format!(" -> {},", self.eks(ty, d + 1));
            } else {
                h += self.r.pilih(&[" ", " -> "]);
                h += &self.isi_cabang(ty, d, simpan || !lainnya && varian != "Kata");
            }
            self.lingkup.pop();
        }
        if lainnya {
            h += &format!(" lainnya -> {}", self.isi_cabang(ty, d, false));
        }
        h + " }"
    }

    /// Literal pola untuk `ty`, juga dipakai sebagai nilai supaya sering cocok.
    fn literal_pola(&mut self, ty: T) -> String {
        let pilihan: &[&str] = match ty {
            T::Teks => &["\"\"", "\"a\"", "\"ab\"", "\"t\""],
            T::Log => &["benar", "salah"],
            T::Nat | T::Nat8 => &["0", "1", "2", "3"],
            T::Bil8 => &["-128", "-1", "0", "1", "2", "127"],
            _ => &["-1", "0", "1", "2", "3"],
        };
        self.r.pilih(pilihan).to_string()
    }

    /// `Bentuk` bermuatan literal.
    fn bentuk_tetap(&mut self) -> String {
        let (varian, muatan) = *self.r.pilih(&BENTUK);
        let isi: Vec<String> = muatan.iter().map(|t| self.literal_pola(*t)).collect();
        match isi.is_empty() {
            true => format!("Bentuk::{varian}"),
            false => format!("Bentuk::{varian}({})", isi.join(", ")),
        }
    }

    /// Pola yang lebih sempit daripada `V(_, _)`, dari yang tersempit supaya
    /// semuanya tercapai: tiap muatan berupa literal, atau `None`.
    fn pola_sempit(&mut self, tipe: &[T]) -> Vec<Vec<(T, Option<String>)>> {
        if tipe.is_empty() || !self.r.peluang(40) {
            return Vec::new();
        }
        let penuh: Vec<_> = tipe
            .iter()
            .map(|t| (*t, Some(self.literal_pola(*t))))
            .collect();
        let mut sebagian = penuh.clone();
        let bebas = self.r.bawah(tipe.len());
        sebagian[bebas].1 = None;
        match tipe.len() {
            1 => vec![penuh],
            _ if self.r.peluang(50) => vec![sebagian],
            _ => vec![penuh, sebagian],
        }
    }

    /// Tulis satu `pola_sempit`; yang bukan literal diikat atau `_`.
    fn ikat_pola(&mut self, sempit: Vec<(T, Option<String>)>) -> String {
        let isi: Vec<String> = sempit
            .into_iter()
            .map(|(t, literal)| match literal {
                Some(l) => l,
                None if self.r.peluang(20) => "_".into(),
                None => {
                    let n = self.baru("m");
                    self.ikat(n.clone(), t, false);
                    n
                }
            })
            .collect();
        isi.join(", ")
    }

    /// Nilai untuk `cocok` atas literal bertipe `ty`, dan literalnya tanpa
    /// kembar.
    fn soal_literal(&mut self, d: usize) -> (T, String, Vec<String>) {
        let ty = *self
            .r
            .pilih(&[T::Bil, T::Bil8, T::Bil32, T::Nat, T::Nat8, T::Log, T::Teks]);
        let mut nilai = self.eks(ty, d + 1);
        if ty.bulat() && self.r.peluang(70) {
            nilai = format!("({nilai}) % 3");
        }
        let mut literal: Vec<String> = Vec::new();
        for _ in 0..1 + self.r.bawah(6) {
            let l = self.literal_pola(ty);
            if !literal.contains(&l) {
                literal.push(l);
            }
        }
        (ty, nilai, literal)
    }

    fn nilai_cocok_literal(&mut self, ty: T, d: usize, simpan: bool) -> String {
        let (t, nilai, literal) = self.soal_literal(d);
        let mut h = format!("cocok {nilai} {{");
        for l in &literal {
            h += &format!(" kasus {l} -> {},", self.eks(ty, d + 1));
        }
        if t != T::Log || literal.len() < 2 {
            h += &format!(" lainnya -> {}", self.isi_cabang(ty, d, simpan));
        }
        h + " }"
    }

    /// `cocok` atas bilangan, log, atau teks sebagai pernyataan.
    fn cocok_literal(&mut self, d: usize) {
        let (t, nilai, literal) = self.soal_literal(0);
        self.baris(&format!("cocok {nilai} {{"));
        self.indent += 1;
        let mut kepala: Vec<String> = literal.iter().map(|l| format!("kasus {l}")).collect();
        if t != T::Log || literal.len() < 2 {
            kepala.push("lainnya".into());
        }
        for k in kepala {
            self.lingkup.push(Vec::new());
            self.baris(&format!("{k} {{"));
            let n = self.r.bawah(3);
            self.blok(n, d + 1);
            self.lingkup.pop();
            self.baris("}");
        }
        self.indent -= 1;
        self.baris("}");
    }

    /// `(m1, _, m2)` untuk muatan `tipe`; nama-namanya masuk lingkup terdalam.
    fn pola(&mut self, tipe: &[T]) -> String {
        if tipe.is_empty() {
            return String::new();
        }
        let nama: Vec<String> = tipe
            .iter()
            .map(|t| {
                if self.r.peluang(20) {
                    return "_".into();
                }
                let n = self.baru("m");
                self.ikat(n.clone(), *t, false);
                n
            })
            .collect();
        format!("({})", nama.join(", "))
    }

    /// `{ pernyataan.. nilai }`. `lompat`: cabang lain sudah pasti bernilai,
    /// jadi yang ini boleh berakhir tanpa nilai.
    fn isi_cabang(&mut self, ty: T, d: usize, lompat: bool) -> String {
        let luar = std::mem::take(&mut self.keluar);
        let mut lingkup = self.lingkup.clone();
        if self.dipinjam {
            for v in self.lingkup.iter_mut().flatten() {
                (v.tulis, v.medan) = (false, false);
            }
            self.dipinjam = false;
        } else {
            // Isinya tidak berubah; hanya izin tulis yang perlu dipulihkan.
            lingkup.clear();
        }
        self.lingkup.push(Vec::new());
        self.indent += 1;
        for _ in 0..self.r.bawah(3) {
            if self.anggaran > 0 {
                self.anggaran -= 1;
                self.stmt(d + 1);
            }
        }
        if !self.keluar.is_empty() {
            // Nilai yang diawali `(`, `[`, atau `-` tidak boleh menyambung
            // pernyataan sebelumnya.
            let u = self.baru("u");
            self.baris(&format!("tetap {u} = 0;"));
        }
        let akhir = if lompat && self.r.peluang(20) {
            self.lompatan()
        } else if ty == T::Daftar && self.r.peluang(60) {
            let q = self.baru("q");
            let e = self.eks(T::Bil, d + 1);
            self.baris(&format!(
                "ubah {q}: Daftar<bil> = daftar(); {q}.tambah({e});"
            ));
            q
        } else {
            self.eks(ty, d + 1)
        };
        self.baris(&akhir);
        self.indent -= 1;
        self.lingkup.pop();
        if !lingkup.is_empty() {
            self.lingkup = lingkup;
            self.dipinjam = true;
        }
        let isi = std::mem::replace(&mut self.keluar, luar);
        format!("{{\n{isi}{}}}", "    ".repeat(self.indent))
    }

    /// Akhir cabang yang tidak bernilai.
    fn lompatan(&mut self) -> String {
        match self.r.bawah(4) {
            0 | 1 if self.dalam_loop > 0 => self.r.pilih(&["henti", "lanjut"]).to_string(),
            0..=2 if !self.tanpa_kembali => format!("kembali {}", self.eks(self.hasil, 1)),
            _ => "gagal(\"cabang\")".into(),
        }
    }

    /// Literal larik; larik panjang kebanyakan berisi konstanta, kadang
    /// seluruhnya (menjadi data global di biner).
    fn literal_deret(&mut self, d: usize) -> String {
        if self.r.peluang(35) {
            return format!("[{}; {}]", self.eks(T::Bil, d + 1), self.panjang);
        }
        let tetap = self.r.peluang(30);
        let isi: Vec<String> = (0..self.panjang)
            .map(|i| {
                if tetap || i >= 3 {
                    self.r.bawah(100).to_string()
                } else {
                    self.eks(T::Bil, d + 1)
                }
            })
            .collect();
        format!("[{}]", isi.join(", "))
    }

    fn indeks(&mut self, d: usize) -> String {
        // Biasanya sah, kadang di luar batas (keduanya harus gagal sama).
        if self.takaman || !self.r.peluang(self.jebakan) {
            self.r.bawah(3).to_string()
        } else if self.r.peluang(50) {
            self.r.pilih(&["3", "12", "-1", "100"]).to_string()
        } else {
            self.eks(T::Bil, d + 1)
        }
    }

    fn eks_bulat(&mut self, ty: T, d: usize, dalam: bool) -> String {
        let vars = self.vars(ty);
        if dalam {
            if !vars.is_empty() && self.r.peluang(60) {
                return self.r.pilih(&vars).nama.clone();
            }
            return self.literal_bulat(ty);
        }
        let liar = self.r.peluang(self.jebakan * 4);
        match self.r.bawah(10) {
            0..=2 => {
                let op = *self.r.pilih(&["+", "-", "*", "+", "-"]);
                if liar {
                    return format!("({} {} {})", self.eks(ty, d + 1), op, self.eks(ty, d + 1));
                }
                // Jinak: operand kanan literal kecil, dan pengurangan
                // tak bertanda dibuat tidak pernah negatif.
                let k = 1 + self.r.bawah(3);
                let a = self.eks(ty, d + 1);
                match op {
                    "-" if !ty.bertanda() => format!("(({} % 50) + {} - {})", a, k, k),
                    "*" if ty.lebar() == 8 => format!("(({} % 10) * {})", a, k),
                    _ => format!("({} {} {})", a, op, k),
                }
            }
            3 => {
                let op = *self.r.pilih(&["/", "%"]);
                let pembagi = if liar {
                    self.eks(ty, d + 1)
                } else {
                    (1 + self.r.bawah(9)).to_string()
                };
                format!("({} {} {})", self.eks(ty, d + 1), op, pembagi)
            }
            4 => {
                let op = *self.r.pilih(&["<<", ">>"]);
                let w = ty.lebar() as usize;
                let geser = if liar {
                    w.to_string()
                } else if op == "<<" {
                    // `<<` di jaga luber bila bit hilang: geser sedikit saja.
                    "1".to_string()
                } else {
                    self.r.bawah(w).to_string()
                };
                // Operan kanan geser bertipe sama dengan operan kiri.
                let a = self.eks(ty, d + 1);
                if op == "<<" && !liar {
                    return format!("(({} % 16) << {})", a, geser);
                }
                format!("({} {} {})", a, op, geser)
            }
            5 => {
                // Jinak: hanya konversi yang selalu muat.
                let aman: &[T] = match ty {
                    T::Bil => &[T::Bil8, T::Bil32, T::Nat8],
                    T::Bil32 => &[T::Bil8, T::Nat8],
                    T::Nat => &[T::Nat8],
                    _ => &[],
                };
                let dari = if liar || aman.is_empty() {
                    *self.r.pilih(&BULAT)
                } else {
                    *self.r.pilih(aman)
                };
                if !liar && !aman.contains(&dari) {
                    return self.literal_bulat(ty);
                }
                format!("({} sebagai {})", self.eks(dari, d + 1), ty.nama())
            }
            6 if ty == T::Bil => {
                let pilihan = self.r.bawah(5);
                match pilihan {
                    0 => {
                        let s = self.vars(T::Struk);
                        if let Some(v) = s.first() {
                            if self.r.peluang(40) {
                                let i = self.indeks(d);
                                return format!("{}.z[{}]", v.nama, i);
                            }
                            return format!("{}.x", v.nama);
                        }
                        self.literal_bulat(ty)
                    }
                    1 => {
                        let mut l = self.vars(T::Larik);
                        if !self.takaman {
                            // Panjang irisan tidak diketahui: hanya di luar `takaman`.
                            l.extend(self.vars(T::Irisan));
                        }
                        if !l.is_empty() {
                            let v = self.r.pilih(&l).nama.clone();
                            let i = self.indeks(d);
                            return format!("{}[{}]", v, i);
                        }
                        self.literal_bulat(ty)
                    }
                    2 => {
                        let mut l = self.vars(T::Daftar);
                        l.extend(self.vars(T::Irisan));
                        if !l.is_empty() {
                            let v = self.r.pilih(&l).nama.clone();
                            return format!("panjang({})", v);
                        }
                        self.literal_bulat(ty)
                    }
                    3 if !self.takaman => {
                        let l = self.vars(T::Daftar);
                        if !l.is_empty() {
                            let v = self.r.pilih(&l).nama.clone();
                            let i = self.indeks(d);
                            return format!("ambil({}, {})", v, i);
                        }
                        self.literal_bulat(ty)
                    }
                    4 if self.r.peluang(50) => format!("panjang({})", self.eks(T::Teks, d + 1)),
                    4 if !self.takaman => {
                        // Huruf ke-i (bisa di luar batas: galat yang sama).
                        let t = self.eks(T::Teks, d + 1);
                        let i = self.r.bawah(3);
                        format!("({}[{}] sebagai bil)", t, i)
                    }
                    _ => format!("({} sebagai bil)", self.eks(T::Pecah, d + 1)),
                }
            }
            6 if ty == T::Bil8 => {
                let s = self.vars(T::Struk);
                if let Some(v) = s.last() {
                    return format!("{}.y", v.nama);
                }
                self.literal_bulat(ty)
            }
            7 => {
                if let Some(p) = self.panggilan(ty, d) {
                    return p;
                }
                self.literal_bulat(ty)
            }
            8 if ty.bertanda() => format!("(-({}))", self.eks(ty, d + 1)),
            _ => {
                if !vars.is_empty() {
                    return self.r.pilih(&vars).nama.clone();
                }
                self.literal_bulat(ty)
            }
        }
    }

    fn eks_log(&mut self, d: usize, dalam: bool) -> String {
        let vars = self.vars(T::Log);
        if dalam {
            if !vars.is_empty() && self.r.peluang(50) {
                return self.r.pilih(&vars).nama.clone();
            }
            return self.r.pilih(&["benar", "salah"]).to_string();
        }
        match self.r.bawah(8) {
            0..=2 => {
                let t = *self.r.pilih(&BULAT);
                let op = *self.r.pilih(&["==", "!=", "<", "<=", ">", ">="]);
                format!("({} {} {})", self.eks(t, d + 1), op, self.eks(t, d + 1))
            }
            3 => {
                let op = *self.r.pilih(&["dan", "atau"]);
                format!(
                    "({} {} {})",
                    self.eks_log(d + 1, false),
                    op,
                    self.eks(T::Log, d + 1)
                )
            }
            4 => format!("(bukan {})", self.eks(T::Log, d + 1)),
            5 => {
                let op = *self.r.pilih(&["<", "<=", ">", ">=", "==", "!="]);
                format!(
                    "({} {} {})",
                    self.eks(T::Pecah, d + 1),
                    op,
                    self.eks(T::Pecah, d + 1)
                )
            }
            6 if self.r.peluang(40) => {
                let op = *self.r.pilih(&["==", "!=", "<", "<=", ">", ">="]);
                let (a, b) = (self.huruf(d + 1), self.huruf(d + 1));
                format!("({} {} {})", a, op, b)
            }
            6 if self.r.peluang(20) => {
                let t = self.eks_angka(d + 1);
                let f = *self.r.pilih(&["bisa_bil", "bisa_pecah"]);
                format!("{}.{}()", t, f)
            }
            6 => {
                let t = *self.r.pilih(&[T::Teks, T::Struk, T::Larik, T::Rupa]);
                // Teks juga berurutan leksikografis.
                let op = if t == T::Teks {
                    *self.r.pilih(&["==", "!=", "<", "<=", ">", ">="])
                } else {
                    *self.r.pilih(&["==", "!="])
                };
                format!("({} {} {})", self.eks(t, d + 1), op, self.eks(t, d + 1))
            }
            _ => {
                if let Some(p) = self.panggilan(T::Log, d) {
                    return p;
                }
                self.r.pilih(&["benar", "salah"]).to_string()
            }
        }
    }

    fn eks_pecah(&mut self, d: usize, dalam: bool) -> String {
        let vars = self.vars(T::Pecah);
        if dalam {
            if !vars.is_empty() && self.r.peluang(50) {
                return self.r.pilih(&vars).nama.clone();
            }
            return self
                .r
                .pilih(&[
                    "0.0",
                    "1.5",
                    "0.25",
                    "2.0",
                    "100.125",
                    "3.0",
                    "0.1",
                    "1000000.0",
                ])
                .to_string();
        }
        match self.r.bawah(5) {
            0 | 1 => {
                let op = *self.r.pilih(&["+", "-", "*", "/", "%"]);
                format!(
                    "({} {} {})",
                    self.eks(T::Pecah, d + 1),
                    op,
                    self.eks(T::Pecah, d + 1)
                )
            }
            2 => {
                let dari = *self.r.pilih(&BULAT);
                format!("({} sebagai pecah)", self.eks(dari, d + 1))
            }
            3 => format!("(-({}))", self.eks(T::Pecah, d + 1)),
            _ => {
                if let Some(p) = self.panggilan(T::Pecah, d) {
                    return p;
                }
                "0.5".into()
            }
        }
    }

    fn huruf(&mut self, d: usize) -> String {
        if self.r.peluang(50) {
            let i = self.r.bawah(4);
            return format!("({} + \"abcd\")[{}]", self.eks(T::Teks, d), i);
        }
        self.r.pilih(&["'a'", "'h'", "'}'", "' '"]).to_string()
    }

    /// Teks yang sering, tetapi tidak selalu, berisi bilangan.
    fn eks_angka(&mut self, d: usize) -> String {
        match self.r.bawah(6) {
            0 => self.eks(T::Teks, d),
            1 => {
                let t = *self.r.pilih(&SKALAR);
                format!("\"{{({})}}\"", self.eks(t, d))
            }
            2 => format!("\"{{{}}}.5e{}\"", self.eks(T::Bil, d), self.r.bawah(5)),
            3 => format!("({} + '7')", self.eks(T::Teks, d)),
            _ => {
                const ANGKA: [&str; 9] = [
                    "\"12\"",
                    "\"-7\"",
                    "\"+300\"",
                    "\"1.25\"",
                    "\"-0\"",
                    "\"1e3\"",
                    "\"9223372036854775807\"",
                    "\"18446744073709551616\"",
                    "\"x1\"",
                ];
                self.r.pilih(&ANGKA).to_string()
            }
        }
    }

    fn eks_teks(&mut self, d: usize, dalam: bool) -> String {
        let vars = self.vars(T::Teks);
        if dalam {
            if !vars.is_empty() && self.r.peluang(60) {
                return self.r.pilih(&vars).nama.clone();
            }
            return format!(
                "\"{}\"",
                self.r
                    .pilih(&["", "a", "halo", "dunia", "Nusa!", "a,b", "{{}}"])
            );
        }
        match self.r.bawah(14) {
            11 => {
                let t = *self.r.pilih(&[T::Teks, T::Teks, T::Bil, T::Log, T::Pecah]);
                let (a, b) = (self.eks(T::Teks, d + 1), self.eks(t, d + 1));
                match self.r.bawah(3) {
                    0 => format!("\"{{({})}}{{({})}}\"", a, b),
                    1 => format!("\"<{{({})}},{{({})}}>\"", b, a),
                    _ => format!("\"{{({})}}{{{{\"", b),
                }
            }
            12 => {
                let t = self.eks(T::Teks, d + 1);
                let q = self
                    .r
                    .pilih(&["\"a\"", "\"lo\"", "','", "\"\"", "\"aa\"", "\"nia\""])
                    .to_string();
                match self.r.bawah(3) {
                    0 => format!("{}.ganti({}, {})", t, q, self.eks(T::Teks, d + 2)),
                    1 => format!("{}.ganti({}, \"\")", t, q),
                    _ => format!("{}.pisah({}).gabung({})", t, q, self.eks(T::Teks, d + 2)),
                }
            }
            13 => {
                let (a, b) = (self.eks(T::Teks, d + 1), self.eks(T::Teks, d + 1));
                format!("[{}, \"-\", {}].gabung({})", a, b, self.eks(T::Teks, d + 2))
            }
            0..=2 => format!(
                "({} + {})",
                self.eks(T::Teks, d + 1),
                self.eks(T::Teks, d + 1)
            ),
            3 => {
                let t = self.eks(T::Teks, d + 1);
                let h = self.r.pilih(&["'x'", "'('", "\"abc\"[1]"]).to_string();
                if self.r.peluang(50) {
                    format!("({} + {})", t, h)
                } else {
                    format!("({} + {})", h, t)
                }
            }
            4 | 5 => {
                let t = self.eks(T::Teks, d + 1);
                if self.r.peluang(self.jebakan * 4) {
                    let (a, b) = (self.eks(T::Bil, d + 1), self.eks(T::Bil, d + 1));
                    let op = *self.r.pilih(&["..", "..="]);
                    return match self.r.bawah(3) {
                        0 => format!("{}[{}{}{}]", t, a, op, b),
                        1 => format!("{}[{}..]", t, a),
                        _ => format!("{}[{}{}]", t, op, b),
                    };
                }
                let a = self.r.bawah(4);
                let b = a + self.r.bawah(5 - a);
                match self.r.bawah(4) {
                    0 => format!("({} + \"abcd\")[{}..{}]", t, a, b),
                    1 => format!("(\"abcd\" + {})[{}..={}]", t, a, a),
                    2 => format!("(\"abcd\" + {})[{}..]", t, a),
                    _ => format!("({} + \"abcd\")[..{}]", t, b),
                }
            }
            6 => {
                let t = *self.r.pilih(&SKALAR);
                format!("({} sebagai teks)", self.eks(t, d + 1))
            }
            7 if self.berteks => match self.vars(T::Struk).last() {
                Some(v) => format!("{}.s", v.nama),
                None => "\"s\"".into(),
            },
            10 if self.r.peluang(self.jebakan * 3) => {
                // Tanpa `ada_baris`: urutan bacanya di dalam ekspresi, dan
                // kadang masukannya habis.
                "baca_baris()".into()
            }
            8 => {
                let (s, n) = (self.eks(T::Teks, d + 1), self.r.bawah(9));
                match self.r.bawah(4) {
                    0 => format!("isi_bentuk(jadikan({}, {}))", s, n),
                    1 => format!(
                        "habiskan(rakit({}, {}), {})",
                        s,
                        n,
                        self.eks(T::Teks, d + 1)
                    ),
                    2 => format!("rakit({}, {}).nama", s, n),
                    _ => format!("satukan([{}, {}])", s, self.eks(T::Teks, d + 1)),
                }
            }
            _ => match self.panggilan(T::Teks, d) {
                Some(p) => p,
                None if !vars.is_empty() => self.r.pilih(&vars).nama.clone(),
                None => "\"kata\"".into(),
            },
        }
    }

    /// Panggilan ke fungsi yang sudah dideklarasikan dan bertipe hasil `ty`.
    fn panggilan(&mut self, ty: T, d: usize) -> Option<String> {
        let pas = |f: &Sig| {
            f.hasil == ty || f.hasil == T::Param && (f.generik != Some(true) || self.angka(ty))
        };
        let calon: Vec<usize> = (0..self.fungsi.len())
            .filter(|&i| pas(&self.fungsi[i]))
            .collect();
        if calon.is_empty() || d > 2 {
            return None;
        }
        let i = *self.r.pilih(&calon);
        let mut params = self.fungsi[i].params.clone();
        let mut nama = self.fungsi[i].nama.clone();
        let generik = self.fungsi[i].generik;
        let isi = match self.fungsi[i].hasil {
            T::Param => ty,
            _ => generik.map_or(ty, |angka| self.isi_panggilan(angka)),
        };
        // Cukup satu argumen yang memastikan `T`.
        let pasti = params
            .iter()
            .position(|p| matches!(p, Param::Nilai(T::Param)));
        if generik.is_some() {
            nama += &format!("@.{{{}}}", isi.nama());
            for p in &mut params {
                if let Param::Nilai(t @ T::Param) = p {
                    *t = isi;
                }
            }
        }
        // Argumen nilai dibuat dulu; pinjaman `&ubah` memilih variabel yang
        // tidak disebut argumen lain (aturan peminjaman).
        let mut args: Vec<Option<String>> = Vec::new();
        let dipinjam = self.dipinjam;
        // Satu closure `&ubah` boleh menulis variabel yang tidak dipinjam
        // argumen lain; argumen nilai sudah selesai dihitung sebelumnya.
        let fungsi = |p: &&Param| matches!(p, Param::Fungsi(..));
        let nilai = |p: &Param| matches!(p, Param::Nilai(_) | Param::Fungsi(..));
        self.dipinjam |= !params.iter().all(nilai) || params.iter().filter(fungsi).count() > 1;
        for (k, p) in params.iter().enumerate() {
            args.push(match p {
                Param::Nilai(t) if generik.is_some() && pasti == Some(k) => {
                    Some(self.eks_pasti(*t, d + 1))
                }
                Param::Nilai(t) if self.cabang < 3 && self.r.peluang(5) => {
                    Some(self.percabangan(*t, d + 1, false))
                }
                Param::Nilai(t) => Some(self.eks(*t, d + 1)),
                Param::RujukLarik => {
                    let v = self.nilai_utuh(T::Larik);
                    if v.is_empty() {
                        self.dipinjam = dipinjam;
                        return None;
                    }
                    Some(format!("&{}", self.r.pilih(&v).nama))
                }
                Param::Irisan => Some(self.arg_irisan(d)),
                Param::Fungsi(i, ubah) => Some(self.arg_fungsi(*i, *ubah, d + 1)),
                Param::Pinjam(t, false) => {
                    let v = self.nilai_utuh(*t);
                    if v.is_empty() {
                        self.dipinjam = dipinjam;
                        return None;
                    }
                    Some(self.pinjam_atau_teruskan(&v, "&"))
                }
                Param::RujukStruk | Param::RujukDaftar | Param::Pinjam(..) => None,
            });
        }
        self.dipinjam = dipinjam;
        let mut terpakai: Vec<String> = Vec::new();
        for (k, p) in params.iter().enumerate() {
            let ty = match p {
                Param::RujukStruk => Some(T::Struk),
                Param::Pinjam(t, true) => Some(*t),
                _ => None,
            };
            if let Some(ty) = ty {
                let lain: Vec<&String> = args.iter().flatten().collect();
                let v: Vec<Var> = self
                    .var_tulis(ty)
                    .into_iter()
                    .filter(|v| {
                        !terpakai.contains(&v.nama) && !lain.iter().any(|a| menyebut(a, &v.nama))
                    })
                    .collect();
                if v.is_empty() {
                    return None;
                }
                let v = [self.r.pilih(&v).clone()];
                terpakai.push(v[0].nama.clone());
                args[k] = Some(self.pinjam_atau_teruskan(&v, "&ubah "));
            }
            if let Param::RujukDaftar = p {
                let lain: Vec<&String> = args.iter().flatten().collect();
                // Daftar lokal yang boleh ditulis, atau parameter `&ubah`
                // yang tidak sedang diiterasi (diteruskan sebagai pinjaman ulang).
                let v: Vec<Var> = self
                    .vars(T::Daftar)
                    .into_iter()
                    .filter(|v| if v.rujuk { v.medan } else { v.tulis })
                    .filter(|v| {
                        !terpakai.contains(&v.nama) && !lain.iter().any(|a| menyebut(a, &v.nama))
                    })
                    .collect();
                if v.is_empty() {
                    return None;
                }
                let v = self.r.pilih(&v).clone();
                terpakai.push(v.nama.clone());
                args[k] = Some(if v.rujuk {
                    v.nama
                } else {
                    format!("&ubah {}", v.nama)
                });
            }
        }
        let args: Vec<String> = args.into_iter().flatten().collect();
        Some(format!("{}({})", nama, args.join(", ")))
    }

    /// `&x`, atau `x` saja bila `x` sendiri pinjaman `&ubah`.
    fn pinjam_atau_teruskan(&mut self, v: &[Var], tanda: &str) -> String {
        let v = self.r.pilih(v).clone();
        match v.nama.starts_with("ru") && self.r.peluang(50) {
            true => v.nama,
            false => format!("{tanda}{}", v.nama),
        }
    }

    /// Argumen untuk parameter `[bil]`.
    fn arg_irisan(&mut self, d: usize) -> String {
        let mut calon: Vec<String> = Vec::new();
        for v in self.vars(T::Daftar) {
            calon.push(if v.rujuk && self.r.peluang(50) {
                v.nama.clone()
            } else {
                format!("&{}", v.nama)
            });
        }
        for v in self.vars(T::Larik) {
            calon.push(if v.rujuk || self.r.peluang(50) {
                v.nama.clone()
            } else {
                format!("&{}", v.nama)
            });
        }
        for v in self.vars(T::Irisan) {
            calon.push(v.nama.clone());
        }
        if calon.is_empty() || self.r.peluang(15) {
            let n = 1 + self.r.bawah(3);
            let isi: Vec<String> = (0..n).map(|_| self.eks(T::Bil, d + 1)).collect();
            return format!("[{}]", isi.join(", "));
        }
        self.r.pilih(&calon).clone()
    }

    // ---- pernyataan ------------------------------------------------------

    fn blok(&mut self, n: usize, d: usize) {
        self.lingkup.push(Vec::new());
        self.indent += 1;
        for _ in 0..n {
            if self.anggaran == 0 {
                break;
            }
            self.anggaran -= 1;
            self.stmt(d);
        }
        self.indent -= 1;
        self.lingkup.pop();
    }

    /// `x op= e` pada variabel, medan, atau elemen bilangan bulat.
    fn tugas_majemuk(&mut self) {
        let ty = *self.r.pilih(&BULAT);
        let v = self.var_tulis(ty);
        let medan: Vec<Var> = self
            .vars(T::Struk)
            .into_iter()
            .filter(|v| v.medan)
            .collect();
        let larik = self.var_tulis(T::Larik);
        let (target, ty) = match self.r.bawah(3) {
            1 if !medan.is_empty() => {
                let n = self.r.pilih(&medan).nama.clone();
                if self.r.peluang(50) {
                    let i = self.indeks(0);
                    (format!("{}.z[{}]", n, i), T::Bil)
                } else {
                    (format!("{}.x", n), T::Bil)
                }
            }
            2 if !larik.is_empty() => {
                let n = self.r.pilih(&larik).nama.clone();
                let i = self.indeks(0);
                (format!("{}[{}]", n, i), T::Bil)
            }
            _ if !v.is_empty() => (self.r.pilih(&v).nama.clone(), ty),
            _ => return self.deklarasi(),
        };
        let liar = self.r.peluang(self.jebakan * 4);
        let op = *self.r.pilih(&["+=", "-=", "*=", "/=", "%=", "<<=", ">>="]);
        let nilai = if liar {
            self.eks(ty, 1)
        } else {
            match op {
                "<<=" | ">>=" => self.r.bawah(2).to_string(),
                "/=" | "%=" => (1 + self.r.bawah(5)).to_string(),
                "-=" if !ty.bertanda() => "0".into(),
                _ => self.r.bawah(3).to_string(),
            }
        };
        self.baris(&format!("{} {} {}", target, op, nilai));
    }

    /// `cocok` lengkap atas `Bentuk` yang baru dibangun.
    fn cocok(&mut self, d: usize) {
        if self.r.peluang(30) {
            return self.cocok_literal(d);
        }
        let nilai = match self.r.bawah(5) {
            3 => format!(
                "Bentuk::Dua({}, {})",
                self.eks(T::Teks, 1),
                self.eks(T::Bil8, 1)
            ),
            0 => "Bentuk::Kosong".to_string(),
            1 => format!("Bentuk::Angka({})", self.eks(T::Bil, 1)),
            2 if self.r.peluang(50) => format!("Bentuk::Kecil({})", self.eks(T::Bil8, 1)),
            2 => self.bentuk_tetap(),
            _ => format!("Bentuk::Kata({})", self.eks(T::Teks, 1)),
        };
        let v = self.baru("b");
        self.baris(&format!("ubah {}: Bentuk = {};", v, nilai));
        if self.r.peluang(40) {
            // Cetak hanya membaca: nilai tetap boleh dicocokkan sesudahnya.
            self.baris(&format!("cetak({})", v));
        }
        let nilai = *self.r.pilih(&["", "&", "&ubah "]);
        self.baris(&format!("cocok {nilai}{v} {{"));
        self.indent += 1;
        for (varian, muatan) in BENTUK {
            for sempit in self.pola_sempit(muatan) {
                self.lingkup.push(Vec::new());
                let sempit = self.ikat_pola(sempit);
                self.baris(&format!("kasus {varian}({sempit}) {{"));
                let n = self.r.bawah(2);
                self.blok(n, d + 1);
                self.lingkup.pop();
                self.baris("}");
            }
            self.lingkup.push(Vec::new());
            let pola = self.pola(muatan);
            self.baris(&format!("kasus {varian}{pola} {{"));
            let n = self.r.bawah(3);
            self.blok(n, d + 1);
            self.lingkup.pop();
            self.baris("}");
        }
        self.indent -= 1;
        self.baris("}");
    }

    /// `cocok` atas `Rupa`: nilai sementara, variabel, atau rujukannya.
    /// Cabangnya bebas menulis variabel itu selama tidak merujuk muatannya.
    fn cocok_rupa(&mut self, d: usize) {
        let ubah = self.r.peluang(35);
        if self.var_tulis(T::Rupa).is_empty() && self.r.peluang(70) {
            let (n, e) = (self.baru("v"), self.eks_simpan(T::Rupa));
            self.baris(&format!("ubah {n}: Rupa = {e};"));
            self.ikat(n, T::Rupa, true);
        }
        let v = if ubah {
            self.var_tulis(T::Rupa)
        } else {
            self.nilai_utuh(T::Rupa)
        };
        let (akar, rujuk, nilai) = if v.is_empty() || self.r.peluang(20) {
            let e = self.eks(T::Rupa, 1);
            (String::new(), "", e)
        } else {
            let n = self.r.pilih(&v).nama.clone();
            let rujuk = match self.r.peluang(50) {
                _ if ubah => "&ubah ",
                true => "&",
                false => "",
            };
            (n.clone(), rujuk, format!("{rujuk}{n}"))
        };
        self.baris(&format!("cocok {nilai} {{"));
        self.indent += 1;
        // Kasus yang lebih sempit mendahului yang umum; `None` diikat.
        type Muatan = Vec<(T, Option<String>)>;
        let mut semua: Vec<(&str, Muatan)> = vec![("Hampa", vec![])];
        for (varian, a, b) in [("Titik", T::Struk, T::Bil8), ("Larik", T::Larik, T::Teks)] {
            if self.r.peluang(35) {
                let l = self.literal_pola(b);
                semua.push((varian, vec![(a, None), (b, Some(l))]));
            }
            semua.push((varian, vec![(a, None), (b, None)]));
        }
        for (varian, muatan) in [
            ("Dalam(Dua", vec![T::Teks, T::Bil8]),
            ("Dalam(Kata", vec![T::Teks]),
            ("Dalam(Angka", vec![T::Bil]),
        ] {
            if self.r.peluang(30) {
                let mut isi: Muatan = muatan.into_iter().map(|t| (t, None)).collect();
                if self.r.peluang(40) {
                    let i = self.r.bawah(isi.len());
                    isi[i].1 = Some(self.literal_pola(isi[i].0));
                }
                semua.push((varian, isi));
            }
        }
        semua.push(("Dalam", vec![]));
        for (varian, muatan) in semua {
            let lama = self.lingkup.clone();
            self.lingkup.push(Vec::new());
            let (bentuk, l) = (self.baru("m"), self.baru("m"));
            let pola = if varian == "Dalam" {
                self.ikat(l.clone(), T::Log, false);
                format!("({bentuk}, {l})")
            } else if muatan.is_empty() {
                String::new()
            } else {
                format!("({})", self.ikat_pola(muatan))
            };
            // Bagian luar pola bersarang: log yang diuji, diikat, atau `_`.
            let luar = match self.r.bawah(3) {
                _ if !varian.contains('(') => String::new(),
                0 => ", benar)".into(),
                1 => ", _)".into(),
                _ => {
                    self.ikat(l.clone(), T::Log, false);
                    format!(", {l})")
                }
            };
            let pola = pola + &luar;
            let terikat = self.lingkup.last().cloned().unwrap_or_default();
            let agregat = |v: &Var| matches!(v.ty, T::Struk | T::Larik);
            // Cabang yang menulis salah satu namanya merujuk semuanya.
            let ditulis = rujuk == "&ubah " && !terikat.is_empty() && self.r.peluang(50);
            let dirujuk = varian == "Dalam"
                || ditulis
                || terikat.iter().any(agregat)
                || rujuk == "&" && terikat.iter().any(|v| v.ty == T::Teks);
            if rujuk == "&ubah " && dirujuk {
                // Selama muatannya dirujuk, `akar` tidak boleh disebut.
                for l in &mut self.lingkup {
                    l.retain(|v| v.nama != akar);
                }
                for v in self.lingkup.last_mut().into_iter().flatten() {
                    v.rujuk = agregat(v) && !ditulis;
                    v.medan = v.ty == T::Struk;
                    v.tulis = ditulis;
                }
            } else if rujuk == "&" && dirujuk {
                self.kunci(&akar);
            }
            self.baris(&format!("kasus {varian}{pola} {{"));
            if varian == "Dalam" {
                self.baris(&format!(
                    "    cocok {bentuk} {{ kasus Dua(s, n) -> cetak(s, n, {l}), kasus Kata(s) -> tulis(s), lainnya {{ }} }}"
                ));
            }
            if ditulis {
                let v = self.r.pilih(&terikat).clone();
                let e = self.eks(v.ty, 1);
                self.baris(&format!("    {} = {e};", v.nama));
            }
            for v in terikat.iter().filter(|_| rujuk == "&ubah ") {
                if v.ty == T::Larik {
                    let e = self.eks(T::Bil, 1);
                    self.baris(&format!("    {}[1] = {e};", v.nama));
                }
            }
            let n = self.r.bawah(3);
            self.blok(n, d + 1);
            for v in &terikat {
                match v.ty {
                    T::Struk => self.baris(&format!("    cetak({0}.x, {0}.z[1]);", v.nama)),
                    T::Larik => self.baris(&format!("    cetak({}[1]);", v.nama)),
                    _ => self.baris(&format!("    cetak({});", v.nama)),
                }
            }
            self.baris("}");
            self.lingkup = lama;
        }
        self.indent -= 1;
        self.baris("}");
        if !akar.is_empty() {
            self.baris(&format!("cetak(tera_rupa(&{akar}));"));
        }
    }

    /// Elemen `Daftar<Rupa>` dicocokkan di tempatnya, juga sambil ditulis.
    fn daftar_rupa(&mut self) {
        let l = self.baru("l");
        self.baris(&format!("ubah {l}: Daftar<Rupa> = daftar();"));
        for _ in 0..2 + self.r.bawah(3) {
            let e = self.eks(T::Rupa, 1);
            self.baris(&format!("{l}.tambah({e});"));
        }
        let e = self.eks(T::Rupa, 1);
        let baris = match self.r.bawah(4) {
            0 => format!("cocok {l}[0] {{ kasus Titik(t, _) {{ {l}[0] = {e}; {l}.tambah({l}[1]); cetak(t.x, t.z[1]); }} kasus Larik(a, s) {{ {l}[0] = Rupa::Hampa; cetak(a[2], s); }} lainnya {{ {l}[1] = {e} }} }}"),
            1 => format!("cocok &ubah {l}[1] {{ kasus Titik(t, _) {{ t.x += 1; t.z = [t.y sebagai bil; {}]; }} lainnya {{ {l}[1] = {e} }} }}", self.panjang),
            2 => format!("cocok &{l}[1] {{ kasus Larik(a, _) {{ cetak({l}[0] == {l}[1], a[1]); }} lainnya {{ {l}.tambah({e}) }} }}"),
            _ => format!("cetak({l}[0] == {e}, {l}[0] != {l}[1]);"),
        };
        self.baris(&baris);
        self.baris(&format!(
            "untuk x dalam {l} {{ cocok x {{ kasus Hampa {{ lanjut }} kasus Dalam(b, _) {{ jika b == Bentuk::Dua(\"a\", 1) {{ henti }} }} lainnya {{ }} }} cetak(x, tera_rupa(&x)); }}"
        ));
    }

    /// Enumerasi pemilik heap: diganti, dirujuk, dan dipindahkan per cabang.
    fn harta(&mut self, d: usize) {
        let h = self.baru("h");
        let nilai = match self.r.bawah(6) {
            0 => "Harta::Nihil".to_string(),
            1 => format!("simpan_bil({})", self.eks(T::Bil, 1)),
            2 => format!("simpan_kata({})", self.eks(T::Teks, 1)),
            3 => format!(
                "Harta::Rupa({}, {})",
                self.eks(T::Rupa, 1),
                self.eks(T::Struk, 1)
            ),
            _ => {
                let (a, b) = (self.eks(T::Teks, 1), self.eks(T::Teks, 1));
                format!("Harta::Paket(rakit({a}, {}), {b})", self.r.bawah(5))
            }
        };
        self.baris(&format!("ubah {h}: Harta = {nilai};"));
        for _ in 0..1 + self.r.bawah(4) {
            let (e, n) = (self.eks(T::Teks, 1), self.r.bawah(9));
            let baris = match self.r.bawah(20) {
                9 | 10 => format!("cetak(ganti(&ubah {h}, {e}, {n}));"),
                11 => format!("jika benar {{ ubah lain_ = simpan_kata({e}); silang(&ubah {h}, &ubah lain_); cetak(tera(&lain_)); }}"),
                12 => format!("jika benar {{ tetap r = &ubah {h}; tetap y = r; jika {n} % 2 == 0 {{ r = y }} lain {{ r = tukar(y, {n}) }} cetak(ganti(r, \"g\", {n})); }}"),
                13 => format!("cocok &ubah {h} {{ kasus Bil(a, d) {{ a = a % 7 + {n}; tetap y = d; d = y; }} kasus Paket(p, s) {{ s += {e}; cetak(ubah_paket(p, s)); }} kasus Kata(k, _) {{ gilir(k, {e}); }} kasus Rupa(r, t) {{ r = Rupa::Titik(t, 3); t.x = {n}; }} lainnya {{ }} }}"),
                14 => format!("cocok &ubah {h} {{ kasus Rupa(r, _) {{ r = Rupa::Hampa; }} kasus Paket(p, s) {{ p = rakit(s, {n}); s = p.nama; }} lainnya {{ }} }}"),
                15 => format!("cocok {h} {{ kasus Paket(p, \"a\") {{ cetak(habiskan(p, \"z\")); }} kasus Rupa(Dalam(Kata(s), _), t) {{ cetak(s, t.x); }} kasus Kata(_, d) {{ {h} = Harta::Bil({n}, d); }} lainnya {{ }} }} {h} = simpan_kata({e});"),
                16 => format!("cocok &ubah {h} {{ kasus Rupa(Dalam(Dua(s, k), benar), t) {{ s += {e}; k = 3; t.x = {n}; }} kasus Rupa(Dalam(b, k), _) {{ b = Bentuk::Dua({e}, 1); k = benar; }} kasus Rupa(Larik(a, \"a\"), _) {{ a[1] = {n}; }} kasus Bil(0, d) {{ d.tambah({n}); }} kasus Rupa(r, _) {{ r = Rupa::Dalam(Bentuk::Kata({e}), salah); }} lainnya {{ }} }}"),
                17 => format!("cocok &{h} {{ kasus Rupa(Titik(t, 1), _) {{ cetak(t.x); }} kasus Rupa(Titik(_, k), t) {{ cetak(k, t.x); }} kasus Rupa(Dalam(Dua(\"a\", k), l), _) {{ cetak(k, l); }} kasus Paket(p, \"ab\") {{ cetak(p.nama); }} kasus Bil(-1, _) {{ {h} = Harta::Nihil; }} lainnya {{ {h} = Harta::Bil(-1, daftar()); }} }}"),
                18 => format!("{h} = cocok {h} {{ kasus Rupa(Dalam(b, benar), t) -> Harta::Rupa(Rupa::Dalam(b, salah), t), kasus Rupa(Dalam(_, _), t) -> Harta::Rupa(Rupa::Titik(t, 1), t), kasus Bil(1, d) -> Harta::Bil(2, d), kasus Bil(_, d) -> Harta::Bil(1, d), kasus Paket(p, \"\") -> Harta::Paket(p, {e}), lainnya -> {h} }};"),
                19 => format!("{h} = Harta::Rupa(Rupa::Dalam(Bentuk::Dua(\"a\", {n}), {n} > 4), Titik {{ x: {n}, y: 1, z: [0; {}]{} }});", self.panjang, if self.berteks { ", s: \"q\"" } else { "" }),
                0 => format!("{h} = tukar({h}, {n});"),
                1 => format!("cetak(rawat(&ubah {h}, {e}));"),
                2 => format!("{h} = cocok {h} {{ kasus Bil(a, d) -> Harta::Bil(a % 9 + {n}, d), kasus Kata(k, _) -> Harta::Kata(k, daftar()), lainnya -> {h} }};"),
                3 => format!("cocok &{h} {{ kasus Paket(p, s) {{ cetak(p.nama, s); }} kasus Rupa(_, t) {{ cetak(t.x); }} lainnya {{ {h} = simpan_kata({e}); }} }}"),
                4 => format!("cocok &ubah {h} {{ kasus Paket(p, s) {{ p.isi.tambah(s); p.nama = {e}; }} kasus Bil(_, d) {{ d[0] = {n}; }} lainnya {{ {h} = Harta::Nihil; }} }}"),
                5 => format!("cocok {h} {{ kasus Bil(a, _) {{ {h} = simpan_bil(a); }} kasus Paket(_, s) {{ {h} = Harta::Nihil; cetak(s); }} lainnya {{ }} }}"),
                6 => format!("cocok tukar({h}, {n}) {{ kasus Paket(p, _) {{ {h} = Harta::Paket(p, {e}); }} kasus Kata(_, d) {{ {h} = Harta::Bil(1, d); }} lainnya {{ {h} = Harta::Nihil; }} }}"),
                7 => format!("cetak({h} == simpan_kata({e}), {h} != {h});"),
                _ => format!("cocok {h} {{ kasus Paket(p, s) {{ cetak(habiskan(p, s)); }} kasus Kata(k, d) {{ cetak(hitung({e}, k), panjang(d)); }} lainnya {{ }} }} {h} = simpan_bil({n});"),
            };
            self.baris(&baris);
            if self.r.peluang(50) {
                self.baris(&format!("cetak(tera(&{h}));"));
            }
        }
        // Akhirnya: dibiarkan, atau dipindahkan di sebagian cabang saja.
        match self.r.bawah(3) {
            0 => self.baris(&format!("cetak({h}, tera(&{h}));")),
            1 => self.baris(&format!("cetak(rawat(&ubah {h}, \"r\"), tera(&{h}));")),
            _ => {
                let (b, m) = (self.baru("m"), self.baru("m"));
                self.baris(&format!("cocok {h} {{"));
                self.indent += 1;
                self.baris(&format!("kasus Bil({b}, {m}) {{"));
                self.lingkup.push(Vec::new());
                self.ikat(b, T::Bil, false);
                self.ikat(m, T::Daftar, false);
                let n = 1 + self.r.bawah(2);
                self.blok(n, d + 1);
                self.lingkup.pop();
                self.baris("}");
                self.baris("kasus Paket(p, _) { cetak(habiskan(p, \"h\")); }");
                self.baris("lainnya { cetak(\"lain\"); }");
                self.indent -= 1;
                self.baris("}");
            }
        }
    }

    fn deklarasi(&mut self) {
        let fungsi = self.tipe_fungsi();
        let ty = *self.r.pilih(&[
            if self.param.is_some() {
                T::Param
            } else {
                T::Bil
            },
            if self.param.is_some() {
                T::Param
            } else {
                T::Bil
            },
            T::Bil,
            T::Bil,
            T::Bil8,
            T::Bil32,
            T::Nat,
            T::Nat8,
            T::Log,
            T::Pecah,
            T::Teks,
            T::Struk,
            T::Larik,
            T::Daftar,
            T::Rupa,
            fungsi,
            fungsi,
        ]);
        let nama = self.baru("v");
        let nilai = self.eks_simpan(ty);
        self.baris(&format!("ubah {}: {} = {};", nama, ty.nama(), nilai));
        self.ikat(nama, ty, true);
    }

    /// Tulis salah satu medan `Titik` di tempat `t`.
    fn tugas_medan(&mut self, t: &str) {
        let (m, e) = match self.r.bawah(if self.berteks { 6 } else { 4 }) {
            4 => ("s".to_string(), self.eks(T::Teks, 0)),
            // Kadang tumbuh dari isinya sendiri, tetapi tidak berlipat.
            5 => (
                "s".to_string(),
                format!("{t}.s[..0] + {}", self.eks(T::Teks, 1)),
            ),
            0 => ("x".to_string(), self.eks(T::Bil, 0)),
            1 => ("y".to_string(), self.eks(T::Bil8, 0)),
            2 => ("z".to_string(), self.eks(T::Larik, 0)),
            _ => (format!("z[{}]", self.indeks(0)), self.eks(T::Bil, 0)),
        };
        self.baris(&format!("{}.{} = {}", t, m, e));
    }

    /// Tulis lewat pinjaman lokal: `tetap r = &ubah t; r.x = 1`.
    fn lewat_pinjaman(&mut self) {
        let v = self.var_tulis(T::Struk);
        if v.is_empty() {
            return self.deklarasi();
        }
        let nama = self.r.pilih(&v).nama.clone();
        let r = self.baru("r");
        self.baris("jika benar {");
        self.indent += 1;
        self.baris(&format!("tetap {} = &ubah {};", r, nama));
        // Asal pinjaman tidak boleh disebut selama `r` hidup.
        let lama = (std::mem::take(&mut self.lingkup), self.param.take());
        for _ in 0..1 + self.r.bawah(3) {
            self.tugas_medan(&r);
        }
        (self.lingkup, self.param) = lama;
        self.indent -= 1;
        self.baris("}");
        self.baris(&format!("cetak({}.x, \" \", {}.z[1])", nama, nama));
    }

    /// `{ tetap r = &ubah x; … }`: di dalamnya `r` dipakai seperti `x`, yang
    /// sendirinya tidak boleh disebut. Kadang lewat larik pinjaman.
    fn nilai_dipinjam(&mut self, d: usize) {
        let ty = *self.r.pilih(&DIPINJAM);
        let v: Vec<Var> = self.var_tulis(ty);
        if v.is_empty() {
            return self.deklarasi();
        }
        let x = self.r.pilih(&v).nama.clone();
        let lama = self.lingkup.clone();
        for l in &mut self.lingkup {
            l.retain(|v| v.nama != x);
        }
        let r = self.baru("ru");
        let (asal, nama) = match self.r.bawah(6) {
            0 => (format!("[&ubah {x}]"), format!("{r}[0]")),
            _ => (format!("&ubah {x}"), r.clone()),
        };
        self.baris(&format!("jika benar {{ tetap {r} = {asal};"));
        self.lingkup.push(Vec::new());
        self.ikat(nama.clone(), ty, true);
        if self.r.peluang(40) {
            let y = self.baru("v");
            self.baris(&format!("    ubah {y} = {nama};"));
            self.ikat(y, ty, true);
        }
        let n = 1 + self.r.bawah(3);
        self.blok(n, d + 1);
        if self.r.peluang(60) {
            let e = self.eks(ty, 1);
            self.baris(&format!("    {nama} = {e};"));
        }
        self.baris("}");
        self.lingkup = lama;
        match ty {
            T::Struk => self.baris(&format!("cetak({x}.x, {x}.z[1]);")),
            T::Larik => self.baris(&format!("cetak({x}[0], {x}[2]);")),
            T::Rupa => self.baris(&format!("cetak(tera_rupa(&{x}));")),
            _ => self.baris(&format!("cetak({x});")),
        }
    }

    /// `Daftar<Titik>`: salin antar elemen, tulis menembus elemen (kadang
    /// dengan indeks yang menumbuhkan daftarnya), lalu cetak semuanya.
    fn daftar_struk(&mut self) {
        let l = self.baru("l");
        self.baris(&format!("ubah {}: Daftar<Titik> = daftar();", l));
        for _ in 0..1 + self.r.bawah(3) {
            let e = self.eks(T::Struk, 1);
            self.baris(&format!("{}.tambah({})", l, e));
        }
        self.baris(&format!("{}.tambah({}[0])", l, l));
        for _ in 0..1 + self.r.bawah(3) {
            match self.r.bawah(4) {
                0 => {
                    let t = format!("{}[{}]", l, self.r.bawah(2));
                    self.tugas_medan(&t);
                }
                1 => {
                    let e = self.eks(T::Bil, 0);
                    let i = self.indeks(0);
                    self.baris(&format!("{}[tumbuh(&ubah {})].z[{}] = {}", l, l, i, e));
                }
                2 => {
                    let e = self.eks(T::Bil, 0);
                    self.baris(&format!("{}[0].z[tumbuh(&ubah {})] = {}", l, l, e));
                }
                _ => {
                    let i = if self.takaman {
                        "0".into()
                    } else {
                        self.indeks(0)
                    };
                    self.baris(&format!("{}[1] = {}[{}]", l, l, i));
                }
            }
        }
        let e = self.baru("e");
        self.baris(&format!("untuk {} dalam {} {{", e, l));
        self.baris(&format!(
            "    cetak({}.x, \" \", {}.y, \" \", {}.z[1], \" \", {} == {}[0])",
            e, e, e, e, l
        ));
        self.baris("}");
    }

    /// Pinjaman medan dan elemen: `g.a.tambah(..)`, `f(&ubah g.a, &ubah g.b)`,
    /// `tetap r = &ubah g.u[1]` sambil medan lain tetap dipakai.
    fn pinjam_medan(&mut self) {
        let g = self.baru("g");
        let (t, u) = (self.eks(T::Struk, 1), self.eks(T::Struk, 1));
        self.baris(&format!(
            "ubah {g} = Gudang {{ a: daftar(), b: daftar(), t: {t}, u: [{u}; 2], n: 3 }};"
        ));
        self.baris(&format!("{g}.a.tambah(7);"));
        for _ in 0..2 + self.r.bawah(4) {
            let e = self.eks(T::Bil, 1);
            let i = self.r.bawah(2);
            let baris = match self.r.bawah(10) {
                0 => format!("{g}.a.tambah({e});"),
                1 => format!("{g}.b.tambah({g}.a[0] % 9 + panjang({g}.b));"),
                2 => format!("{g}.n = isi_dua(&ubah {g}.a, &ubah {g}.b, {e});"),
                3 => format!("{g}.n = timpa(&ubah {g}.t, {g}.u[{i}]);"),
                4 => format!("{g}.n = timpa(&ubah {g}.u[{i}], {g}.t);"),
                5 => format!("{g}.n = timpa(&ubah {g}.u[{i}], {g}.u[{}]);", 1 - i),
                6 => format!(
                    "untuk x dalam {g}.a {{ {g}.b.tambah(x); {g}.n = x % 7 + panjang({g}.b) }}"
                ),
                7 => format!(
                    "jika benar {{ tetap r = &ubah {g}.a; {g}.b.tambah(1); r.tambah({e}); {g}.n = r[0]; r[0] = {i} }}"
                ),
                8 => format!(
                    "jika benar {{ tetap r = &ubah {g}.u[{i}]; r.x = {g}.n; {g}.t.z[1] = 5; r.z[2] = {g}.t.z[1] }}"
                ),
                _ => format!(
                    "jika benar {{ tetap r = &ubah {g}; r.b.tambah(r.n); r.u[{i}].x = {e}; r.n = timpa(&ubah r.t, r.u[{i}]) }}"
                ),
            };
            self.baris(&baris);
        }
        self.baris(&format!("untuk x dalam {g}.a {{ tulis(x, \" \") }}"));
        self.baris(&format!("untuk x dalam &{g}.b {{ tulis(x, \" \") }}"));
        self.baris(&format!(
            "cetak({g}.n, \" \", {g}.t.x, \" \", {g}.t.z[1], \" \", {g}.u[0].x, \" \", {g}.u[1].z[1], \" \", {g}.u[0] == {g}.u[1])"
        ));
    }

    /// `Daftar<teks>`: tumbuh, disisip, dihapus, ditimpa, lalu dipinjam atau
    /// dipindahkan ke fungsi.
    fn daftar_teks(&mut self) {
        let l = self.baru("k");
        self.baris(&format!("ubah {l}: Daftar<teks> = daftar();"));
        for _ in 0..2 {
            let e = self.eks(T::Teks, 1);
            self.baris(&format!("{l}.tambah({e});"));
        }
        for _ in 0..1 + self.r.bawah(4) {
            let i = self.r.bawah(2);
            let e = self.eks(T::Teks, 1);
            let baris = match self.r.bawah(9) {
                7 => format!("jika panjang({e}) < 90 {{ {l}[{i}] = {l}.gabung({e}); }}"),
                8 => format!(
                    "untuk pecahan dalam {l}[{i}].pisah({}) {{ tulis(\"[{{pecahan}}]\"); }}",
                    self.r.pilih(&["\"a\"", "','", "\"\""])
                ),
                0 => format!("{l}.tambah({l}[{i}] + {e});"),
                1 => format!("{l}.sisip({i}, {l}[{}]);", 1 - i),
                2 => format!("jika panjang({l}) > 2 {{ {l}.hapus({i}); }}"),
                3 => format!("{l}[{i}] = {e} + {l}[{}][..0];", 1 - i),
                4 => format!(
                    "jika panjang({l}[{i}]) < 90 {{ {l}[{i}] += {l}[{}]; }}",
                    1 - i
                ),
                5 => format!("{l}[{i}] = {l}[{i}];"),
                _ => format!("{l}[{i}] = satukan(&{l});"),
            };
            self.baris(&baris);
        }
        let x = self.baru("x");
        self.baris(&format!(
            "untuk {x} dalam {l} {{ jika {x} == {l}[1] {{ lanjut }} tulis({x}, \"|\"); }}"
        ));
        let e = self.eks(T::Teks, 1);
        if self.r.peluang(40) {
            self.baris(&format!("cetak({l}[0] + hitung({l}[1] + {e}, {l}));"));
            return;
        }
        self.baris(&format!(
            "cetak(habiskan(Paket {{ nama: {l}[0], isi: {l}, dua: [{e}, \"z\"], n: 1 }}, {e}));"
        ));
    }

    /// Struk pemilik `Daftar<teks>` dan teks: medannya diubah lewat pinjaman
    /// di tengah ekspresi yang sudah membacanya, disalin, lalu dipindahkan.
    fn paket(&mut self) {
        let g = self.baru("g");
        let (s, n) = (self.eks(T::Teks, 1), self.r.bawah(8));
        self.baris(&format!("ubah {g} = rakit({s}, {n});"));
        for _ in 0..1 + self.r.bawah(4) {
            let e = self.eks(T::Teks, 1);
            let i = self.r.bawah(2);
            let baris = match self.r.bawah(14) {
                12 => format!("cetak(ubah_paket(&ubah {g}, {e}));"),
                13 => format!("jika benar {{ tetap r = &ubah {g}; ubah y = r; y.isi.tambah({e}); r = y; gilir(&ubah r.isi, r.nama); }}"),
                8 => format!("cetak({g}.nama + kosongkan(&ubah {g}, {e}) + {g}.dua[{i}]);"),
                9 => format!(
                    "{g}.nama = satukan([{g}.nama, {g}.dua[{i}], kosongkan(&ubah {g}, {g}.nama + {e})]);"
                ),
                10 => format!(
                    "cetak({g}.nama < kosongkan(&ubah {g}, {g}.nama + 'k'), {g}.dua == [kosongkan(&ubah {g}, {e}), {g}.nama]);"
                ),
                11 => format!("tulis([{g}.nama, {e}, kosongkan(&ubah {g}, {e})][{i}]);"),
                0 => format!("cetak({g}.nama + ganti_nama(&ubah {g}, {e}) + {g}.nama);"),
                1 => format!("{g}.nama = ganti_nama(&ubah {g}, {g}.dua[{i}] + {e})[..0] + {e};"),
                2 => format!("{g}.dua = [{g}.dua[{i}], {e}];"),
                3 => format!("{g}.isi.tambah({g}.nama + {e});"),
                4 => format!("{g}.dua[{i}] = {g}.dua[{}];", 1 - i),
                5 => format!("{g} = rakit({g}.dua[{i}][..0] + {e}, {n} + {i});"),
                6 => format!("tulis([{g}.dua, {g}.dua][1][{i}], panjang(rakit({e}, 3).isi));"),
                _ => format!(
                    "untuk c dalam {g}.nama + {e} {{ jika c == 'a' {{ henti }} tulis(c); }}"
                ),
            };
            self.baris(&baris);
        }
        let x = self.baru("x");
        match self.r.bawah(5) {
            0 => self.baris(&format!("cetak(habiskan({g}, \"p\"));")),
            4 => self.baris(&format!("cetak({g}.nama + telan({g}.dua[1], {g}));")),
            1 => {
                self.baris(&format!("tetap {x} = {g}.isi;"));
                self.baris(&format!("cetak({g}.nama, satukan(&{x}), {g}.dua[0]);"));
            }
            2 => self.baris(&format!(
                "untuk {x} dalam rakit({g}.nama, 3).isi {{ tulis({x}) }}"
            )),
            _ => self.baris(&format!(
                "cetak({g}.nama, satukan(&{g}.isi), satukan({g}.dua));"
            )),
        }
    }

    fn stmt(&mut self, d: usize) {
        if self.r.peluang(5) {
            return self.lemma();
        }
        if self.generik && self.r.peluang(12) {
            return self.stmt_generik(d);
        }
        match self.r.bawah(57) {
            50 | 51 => self.nilai_fungsi(),
            53 | 54 => self.peta(d),
            55 | 56 => self.catatan(),
            41..=43 if d < 3 => self.nilai_dipinjam(d),
            45 | 46 => self.pohon(),
            47 | 48 => self.dahan(),
            35 | 36 if d < 3 => self.cocok_rupa(d),
            37 => self.daftar_rupa(),
            38 | 39 if d < 3 => self.harta(d),
            27 | 28 => self.daftar_teks(),
            29 | 30 => self.paket(),
            31 => {
                let v = self.var_tulis(T::Teks);
                if v.is_empty() {
                    return self.deklarasi();
                }
                let n = self.r.pilih(&v).nama.clone();
                let e = self.eks(T::Teks, 0);
                let op = *self.r.pilih(&["=", "+="]);
                // Batas panjang: `s += s` di dalam loop berlipat dua.
                self.baris(&format!("jika panjang({n}) < 200 {{ {n} {op} {e} }}"));
            }
            24 => self.lewat_pinjaman(),
            25 => self.daftar_struk(),
            26 => self.pinjam_medan(),
            0..=2 => self.deklarasi(),
            3 | 4 => {
                // Penugasan ke variabel, medan, atau elemen.
                let fungsi = self.tipe_fungsi();
                let ty = *self.r.pilih(&[
                    T::Bil,
                    T::Bil8,
                    T::Bil32,
                    T::Nat,
                    T::Nat8,
                    T::Log,
                    T::Pecah,
                    T::Struk,
                    T::Larik,
                    T::Rupa,
                    fungsi,
                ]);
                let medan: Vec<Var> = self
                    .vars(T::Struk)
                    .into_iter()
                    .filter(|v| v.medan)
                    .collect();
                if ty == T::Struk && !medan.is_empty() && self.r.peluang(60) {
                    let nama = self.r.pilih(&medan).nama.clone();
                    self.tugas_medan(&nama);
                    return;
                }
                let v = self.var_tulis(ty);
                if v.is_empty() {
                    return self.deklarasi();
                }
                let nama = self.r.pilih(&v).nama.clone();
                match ty {
                    T::Struk if self.r.peluang(60) => {
                        self.tugas_medan(&nama);
                    }
                    T::Larik if self.r.peluang(70) => {
                        let i = self.indeks(0);
                        let e = self.eks(T::Bil, 0);
                        self.baris(&format!("{}[{}] = {}", nama, i, e));
                    }
                    _ => {
                        let e = self.eks_simpan(ty);
                        self.baris(&format!("{} = {}", nama, e));
                    }
                }
            }
            5 | 6 => {
                let n = 1 + self.r.bawah(3);
                let mut bagian = Vec::new();
                for _ in 0..n {
                    let ty = *self.r.pilih(&[
                        T::Bil,
                        T::Bil8,
                        T::Bil32,
                        T::Nat,
                        T::Nat8,
                        T::Log,
                        T::Pecah,
                        T::Teks,
                    ]);
                    bagian.push(self.eks(ty, 0));
                }
                let f = if self.r.peluang(85) { "cetak" } else { "tulis" };
                self.baris(&format!("{}({})", f, bagian.join(", \" \", ")));
            }
            7 if d < 3 => {
                let k = self.eks(T::Log, 0);
                self.baris(&format!("jika {} {{", k));
                let n = 1 + self.r.bawah(3);
                self.blok(n, d + 1);
                if self.r.peluang(50) {
                    self.baris("} selain {");
                    let n = 1 + self.r.bawah(3);
                    self.blok(n, d + 1);
                }
                self.baris("}");
            }
            8 if d < 3 => {
                let i = self.baru("i");
                let batas = 1 + self.r.bawah(4);
                self.baris(&format!("ubah {}: bil = 0;", i));
                self.ikat(i.clone(), T::Bil, false);
                let bukti = self.invarian(&i);
                self.baris(&format!("selama {} < {}{bukti} {{", i, batas));
                // Penghitung naik di awal badan agar `lanjut` tetap berhenti.
                self.indent += 1;
                self.baris(&format!("{} = {} + 1", i, i));
                self.indent -= 1;
                let n = 1 + self.r.bawah(3);
                self.dalam_loop += 1;
                self.blok(n, d + 1);
                self.dalam_loop -= 1;
                self.baris("}");
            }
            9 if d < 3 => {
                let j = self.baru("j");
                let a = self.r.bawah(3);
                let b = a + self.r.bawah(4);
                let op = if self.r.peluang(50) { ".." } else { "..=" };
                let bukti = self.invarian(&j);
                self.baris(&format!("untuk {} dalam {}{}{}{bukti} {{", j, a, op, b));
                self.lingkup.push(vec![Var {
                    nama: j,
                    ty: T::Bil,
                    tulis: false,
                    medan: false,
                    rujuk: false,
                }]);
                let n = 1 + self.r.bawah(3);
                self.dalam_loop += 1;
                self.blok(n, d + 1);
                self.dalam_loop -= 1;
                self.lingkup.pop();
                self.baris("}");
            }
            10 if d < 3 => {
                let wadah: Vec<Var> = self
                    .vars(T::Larik)
                    .into_iter()
                    .chain(self.vars(T::Daftar))
                    .chain(self.vars(T::Irisan))
                    .collect();
                if wadah.is_empty() {
                    return self.deklarasi();
                }
                let pilihan = self.r.pilih(&wadah);
                let w = pilihan.nama.clone();
                // Kadang diiterasi lewat pinjaman (`&w`): penafsir dulu
                // mengulang koleksi kosong untuk pinjaman tempat.
                let pinjam = !pilihan.rujuk
                    && matches!(pilihan.ty, T::Larik | T::Daftar)
                    && self.r.peluang(30);
                let e = self.baru("e");
                let amp = if pinjam { "&" } else { "" };
                self.baris(&format!("untuk {} dalam {}{} {{", e, amp, w));
                // Wadah yang sedang diiterasi tidak boleh diubah di badan.
                let lama = self.kunci(&w);
                self.lingkup.push(vec![Var {
                    nama: e,
                    ty: T::Bil,
                    tulis: false,
                    medan: false,
                    rujuk: false,
                }]);
                let n = 1 + self.r.bawah(2);
                self.dalam_loop += 1;
                self.blok(n, d + 1);
                self.dalam_loop -= 1;
                self.lingkup.pop();
                self.buka(&w, lama);
                self.baris("}");
            }
            11 => {
                let v = self.var_tulis(T::Daftar);
                if v.is_empty() {
                    return self.deklarasi();
                }
                let nama = self.r.pilih(&v).nama.clone();
                // Panjang daftar tidak diketahui: di `takaman` hanya `tambah`.
                let pilih = if self.takaman { 0 } else { self.r.bawah(7) };
                match pilih {
                    5 | 6 => self.urutkan(&nama),
                    0..=2 => {
                        let e = self.eks(T::Bil, 0);
                        self.baris(&format!("tambah(&ubah {}, {})", nama, e));
                    }
                    3 => {
                        let i = self.indeks(0);
                        let e = self.eks(T::Bil, 0);
                        self.baris(&format!("sisip(&ubah {}, {}, {})", nama, i, e));
                    }
                    _ => {
                        let i = self.indeks(0);
                        self.baris(&format!("hapus(&ubah {}, {})", nama, i));
                    }
                }
            }
            12 => {
                let t = *self.r.pilih(&SKALAR);
                if let Some(p) = self.panggilan(t, 0) {
                    // Hasil wajib dipakai (E0317): simpan ke variabel baru.
                    let nama = self.baru("v");
                    self.baris(&format!("ubah {}: {} = {};", nama, t.nama(), p));
                    self.ikat(nama, t, true);
                } else {
                    self.deklarasi();
                }
            }
            13 if self.r.peluang(20) => {
                let k = self.eks(T::Log, 0);
                self.baris(&format!("tegas {}, \"cek acak\"", k));
            }
            15 if self.dalam_loop > 0 => {
                let k = self.eks(T::Log, 0);
                let lompat = if self.r.peluang(50) {
                    "henti"
                } else {
                    "lanjut"
                };
                self.baris(&format!("jika {} {{ {} }}", k, lompat));
            }
            16 if d > 0 && !self.tanpa_kembali => {
                // `kembali` dini dari dalam percabangan/loop.
                let k = self.eks(T::Log, 0);
                let e = self.eks_simpan(self.hasil);
                self.baris(&format!("jika {} {{", k));
                self.indent += 1;
                self.baris(&format!("kembali {}", e));
                self.indent -= 1;
                self.baris("}");
            }
            17 if d < 3 => {
                let i = self.baru("i");
                let batas = 1 + self.r.bawah(4);
                self.baris(&format!("ubah {}: bil = 0;", i));
                self.ikat(i.clone(), T::Bil, false);
                self.baris("ulang {");
                self.indent += 1;
                self.baris(&format!("{} += 1;", i));
                self.baris(&format!("jika {} > {} {{ henti }}", i, batas));
                self.indent -= 1;
                let n = 1 + self.r.bawah(3);
                self.dalam_loop += 1;
                self.blok(n, d + 1);
                self.dalam_loop -= 1;
                self.baris("}");
            }
            18 => self.tugas_majemuk(),
            19 if d < 3 => self.cocok(d),
            20 => {
                // Interpolasi teks di `cetak`/`tulis`.
                let skalar: Vec<Var> = self
                    .lingkup
                    .iter()
                    .flatten()
                    .filter(|v| SKALAR.contains(&v.ty) || v.ty == T::Teks)
                    .cloned()
                    .collect();
                if skalar.is_empty() {
                    return self.deklarasi();
                }
                let a = self.r.pilih(&skalar).nama.clone();
                let b = self.r.pilih(&skalar).nama.clone();
                self.baris(&format!(
                    "cetak(\"<{{{}}}|{{{} + 0 == 0}}|{{{}}}>\")",
                    a, "1", b
                ));
            }
            33 => {
                let e = self.eks(T::Teks, 1);
                let baris = match self.r.bawah(6) {
                    0 => format!("jika ada_baris() {{ cetak(\"[\", baca_baris({e}), \"]\"); }}"),
                    1 => {
                        let n = self.baru("b");
                        let v = Var {
                            nama: n.clone(),
                            ty: T::Teks,
                            tulis: true,
                            medan: true,
                            rujuk: false,
                        };
                        self.lingkup.last_mut().unwrap().push(v);
                        format!("ubah {n} = {e}; jika ada_baris() {{ {n} = baca_baris(); }}")
                    }
                    2 => "jika ada_baris() { baca_baris('?'); }".into(),
                    3 => format!(
                        "untuk b dalam ({e} + \"\\r\\n\" + {e} + \"\\n\").baris() {{ tulis(\"<{{b}}>\"); }}"
                    ),
                    4 => format!("cetak(ada_baris(), bisa_baca({e}));"),
                    _ => "jika bisa_baca(\"Cargo.toml\") { cetak(panjang(baca_berkas(\"Cargo.toml\").baris())); }".into(),
                };
                self.baris(&baris);
            }
            34 => {
                // Hanya berkas yang ditunjuk ujinya (argumen pertama) yang
                // pernah ditulis.
                let j = "argumen()[0]";
                let e = self.eks(T::Teks, 1);
                let baris = match self.r.bawah(8) {
                    0 => format!("tulis_berkas({j}, {e});"),
                    1 | 2 => format!("tambah_berkas({j}, {e});"),
                    3 => format!("tambah_berkas({j}, 'h'); cetak(baca_berkas({j}));"),
                    4 => format!("cetak(bisa_tulis({j}), bisa_baca({j}), bisa_tulis(\"tidak/ada\"));"),
                    5 => format!("cetak(argumen().gabung({e})[panjang({j})..]);"),
                    6 if self.r.peluang(self.jebakan * 3) => {
                        format!("cetak(baca_berkas({j}), argumen()[{}]);", self.r.bawah(4))
                    }
                    _ => "untuk a dalam argumen() { jika a.bisa_bil() { cetak(a sebagai bil + 1); } }".into(),
                };
                self.baris(&baris);
            }
            32 => {
                // Baca angka dari teks; tanpa penjaga hanya sebagai jebakan.
                let t = self.eks_angka(1);
                let (n, ty) = (self.baru("t"), *self.r.pilih(&BULAT));
                self.baris(&format!("tetap {n} = {t};"));
                let jebak = !self.takaman && self.r.peluang(self.jebakan);
                let ty = if jebak { ty } else { T::Bil };
                let badan = format!("cetak({n} sebagai {});", ty.nama());
                self.baris(&match jebak {
                    true => badan,
                    false => format!("jika {n}.bisa_bil() {{ {badan} }}"),
                });
                self.baris(&format!(
                    "jika {n}.bisa_pecah() {{ cetak({n} sebagai pecah); }}"
                ));
            }
            21..=23 => {
                // Tulis lewat parameter `&ubah Daftar<bil>` yang tidak
                // sedang diiterasi.
                let v: Vec<Var> = self
                    .vars(T::Daftar)
                    .into_iter()
                    .filter(|v| v.rujuk && v.medan)
                    .collect();
                if v.is_empty() {
                    return self.deklarasi();
                }
                let n = self.r.pilih(&v).nama.clone();
                // Panjangnya tidak diketahui: di `takaman` hanya `tambah`.
                let pilih = if self.takaman { 0 } else { self.r.bawah(5) };
                match pilih {
                    4 => self.urutkan(&n),
                    0 | 1 => {
                        let e = self.eks(T::Bil, 0);
                        self.baris(&format!("{}.tambah({})", n, e));
                    }
                    2 => {
                        let e = self.eks(T::Bil, 0);
                        let i = self.indeks(0);
                        self.baris(&format!("{}[{}] = {}", n, i, e));
                    }
                    _ => {
                        let i = self.indeks(0);
                        let e = self.r.bawah(3);
                        self.baris(&format!("{}[{}] += {}", n, i, e));
                    }
                }
            }
            14 if !self.takaman && d < 3 && self.r.peluang(30) => {
                // Luber membungkus, geser ekstrem terdefinisi, bagi nol
                // tetap galat: penafsir dan biner harus sepakat.
                self.baris("takaman {");
                self.takaman = true;
                let n = 1 + self.r.bawah(3);
                self.blok(n, d + 1);
                self.takaman = false;
                self.baris("}");
            }
            _ => self.deklarasi(),
        }
    }

    fn fungsi_acak(&mut self) {
        let nama = self.baru("f");
        let hasil = if self.r.peluang(35) {
            T::Teks
        } else if self.r.peluang(12) {
            T::Rupa
        } else if self.r.peluang(12) {
            self.tipe_fungsi()
        } else {
            *self.r.pilih(&SKALAR)
        };
        let mut params = Vec::new();
        let mut teks_param = Vec::new();
        self.lingkup.push(Vec::new());
        let generik = (self.generik && self.r.peluang(50)).then(|| self.r.peluang(50));
        self.param = generik;
        let hasil = match generik {
            Some(_) if self.r.peluang(60) => T::Param,
            _ => hasil,
        };
        if generik.is_some() {
            for _ in 0..1 + self.r.bawah(2) {
                let p = self.baru("p");
                teks_param.push(format!("{p}: T"));
                self.ikat(p, T::Param, false);
                params.push(Param::Nilai(T::Param));
            }
        }
        // Kadang bertanda tangan persis salah satu tipe fungsi, supaya namanya
        // dapat dipakai sebagai nilai.
        let tanda = self.r.pilih(&fungsi::TANDA).1.iter().copied();
        let tetap: Option<Vec<T>> =
            (generik.is_none() && self.r.peluang(35)).then(|| tanda.collect());
        let banyak = self.r.bawah(4);
        for i in 0..tetap.as_ref().map_or(banyak, Vec::len) {
            let p = self.baru("p");
            let jenis = match self.r.bawah(19) {
                _ if tetap.is_some() => Param::Nilai(tetap.as_ref().unwrap()[i]),
                15 => Param::Nilai(self.tipe_fungsi()),
                16 => Param::Fungsi(self.r.bawah(fungsi::TANDA.len()), false),
                17 | 18 => Param::Fungsi(self.r.bawah(fungsi::TANDA.len()), true),
                11 | 12 => Param::Pinjam(*self.r.pilih(&DIPINJAM), true),
                13 | 14 => Param::Pinjam(*self.r.pilih(&DIPINJAM), false),
                9 => Param::Nilai(T::Teks),
                10 => Param::Nilai(*self.r.pilih(&[T::Struk, T::Larik, T::Rupa])),
                0 => Param::RujukStruk,
                1 => Param::RujukLarik,
                2 | 3 => Param::Irisan,
                4 => Param::RujukDaftar,
                _ => Param::Nilai(*self.r.pilih(&SKALAR)),
            };
            match jenis {
                Param::Nilai(t) => {
                    teks_param.push(format!("{}: {}", p, t.nama()));
                    self.ikat(p, t, false);
                }
                Param::RujukStruk => {
                    teks_param.push(format!("{}: &ubah Titik", p));
                    // Medan rujukan boleh ditulis; variabelnya sendiri tidak.
                    self.ikat_penuh(p, T::Struk, false, true);
                    self.tandai_rujukan();
                }
                Param::RujukLarik => {
                    teks_param.push(format!("{}: &Deret", p));
                    self.ikat(p, T::Larik, false);
                    self.tandai_rujukan();
                }
                Param::Pinjam(t, ubah) => {
                    let (tanda, p) = match ubah {
                        true => ("&ubah ", p.replacen('p', "ru", 1)),
                        false => ("&", p.replacen('p', "rb", 1)),
                    };
                    teks_param.push(format!("{p}: {tanda}{}", t.nama()));
                    self.ikat(p, t, ubah);
                }
                Param::Fungsi(i, ubah) => {
                    let (tanda, awalan) = match ubah {
                        true => ("&ubah ", "ru"),
                        false => ("&", "rb"),
                    };
                    let p = p.replacen('p', awalan, 1);
                    teks_param.push(format!("{p}: {tanda}{}", T::Fungsi(i).nama()));
                    self.ikat(p, T::Fungsi(i), false);
                    self.tandai_rujukan();
                }
                Param::Irisan => {
                    teks_param.push(format!("{}: [bil]", p));
                    self.ikat(p, T::Irisan, false);
                    self.tandai_rujukan();
                }
                Param::RujukDaftar => {
                    teks_param.push(format!("{}: &ubah Daftar<bil>", p));
                    // Variabelnya tetap; isinya boleh diubah lewat pinjaman.
                    self.ikat_penuh(p, T::Daftar, false, true);
                    self.tandai_rujukan();
                }
            }
            params.push(jenis);
        }
        self.baris(&format!(
            "fungsi {}{}({}) -> {} {{",
            nama,
            if generik.is_some() { "@!{T}" } else { "" },
            teks_param.join(", "),
            hasil.nama()
        ));
        self.anggaran = 8;
        self.hasil = hasil;
        let n = 1 + self.r.bawah(4);
        self.blok(n, 1);
        self.indent += 1;
        let e = self.eks_simpan(hasil);
        self.baris(&format!("kembali {}", e));
        self.indent -= 1;
        self.baris("}");
        self.baris("");
        self.lingkup.pop();
        self.param = None;
        self.fungsi.push(Sig {
            nama,
            params,
            hasil,
            generik,
        });
    }

    fn utama(&mut self) {
        self.baris("fungsi utama() -> bil {");
        self.anggaran = 30;
        self.hasil = T::Bil;
        let n = 4 + self.r.bawah(12);
        self.blok(n, 0);
        self.indent += 1;
        self.baris("kembali 0");
        self.indent -= 1;
        self.baris("}");
    }
}

/// Argumen program acak sesudah jalur berkas yang boleh ditulisnya.
pub const ARGUMEN: [&str; 2] = ["a,b", "-7"];

/// Masukan (stdin) acak untuk sebuah program: kadang kosong, dengan segala
/// ujung baris.
pub fn masukan(r: &mut Acak) -> Vec<u8> {
    let mut m = Vec::new();
    for _ in 0..r.bawah(80) {
        let isi: &[&[u8]] = &[
            b"12",
            b"-7",
            b"halo, dunia",
            b"",
            b"a a a",
            b"1.5",
            b"\xff\0",
            b"\r",
        ];
        m.extend_from_slice(r.pilih(isi));
        let ujung: &[&[u8]] = &[b"\n", b"\n", b"\r\n", b""];
        m.extend_from_slice(r.pilih(ujung));
    }
    m
}

/// Apakah `teks` menyebut pengenal `nama` sebagai kata utuh.
fn menyebut(teks: &str, nama: &str) -> bool {
    let b = teks.as_bytes();
    let mut i = 0;
    while let Some(p) = teks[i..].find(nama) {
        let a = i + p;
        let z = a + nama.len();
        let kiri = a == 0 || !(b[a - 1].is_ascii_alphanumeric() || b[a - 1] == b'_');
        let kanan = z >= b.len() || !(b[z].is_ascii_alphanumeric() || b[z] == b'_');
        if kiri && kanan {
            return true;
        }
        i = z;
    }
    false
}
