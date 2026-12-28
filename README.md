# Nusa

[![CI](https://github.com/cipansor/Nusa/actions/workflows/ci.yml/badge.svg)](https://github.com/cipansor/Nusa/actions/workflows/ci.yml)

**Bahasa pemrograman sistem berbahasa Indonesia dengan backend LLVM —
bisa dikompilasi *dan* ditafsirkan, dari sumber `berkas.ns` yang sama.**

Nusa dirancang untuk satu tujuan: membuat perangkat lunak sistem yang **aman
memori**, **aman tipe**, **cepat**, **kecil**, dan **dapat diverifikasi formal** —
tanpa mengorbankan kemudahan menulis kode.

| Janji | Mekanisme di Nusa |
|---|---|
| Aman memori | Tanpa pointer mentah & tanpa aritmetika pointer. Kepemilikan (ownership) + peminjaman (borrowing) diperiksa saat kompilasi; tidak ada *use-after-free*, *double-free*, atau data race. Tanpa *garbage collector*. |
| Aman tipe | Tipe statis dengan inferensi lokal, bilangan bertanda/tak bertanda berukuran tetap, `teks` terpisah dari `Daftar<huruf>`, dan konversi wajib eksplisit (`sebagai`). |
| Aman runtime | Setiap operasi berisiko (indeks larik, luber bilangan, bagi nol) punya **penjaga** (`jaga`) yang menyala saat jalan — kecuali terbukti aman oleh pembuktian otomatis. |
| Cepat | Kode mesin native lewat LLVM (`opt` + `llc -O2`), setara C pada tolok ukur. Penafsirnya pun lebih cepat daripada Python (lihat §7). |
| Kecil | Runtime hanya ±1.550 baris C, biner "halo dunia" ±17 KB, kompiler+penafsir ±2,7 MB, tanpa dependensi Rust pihak ketiga. |
| Dapat diverifikasi | Kontrak `perlu`/`jamin`, invarian loop, dan `tegas` diterjemahkan menjadi **kondisi verifikasi SMT-LIB2** dan dibuktikan **Z3**. Dengan `--bebas-jaga`, biner hanya dibangun bila *semua* tugas terbukti. |
| Dua cara eksekusi | `nusa berkas.ns` **menafsirkan** sumber langsung (tanpa biner, untuk iterasi cepat); `nusa bangun` **mengompilasi** ke mesin lewat LLVM (untuk rilis). Keduanya berbagi semantik, penjaga runtime, dan pesan galat yang sama — diuji setara pada ribuan program acak (§9). |
| Ergonomis | Kata kunci bahasa Indonesia, tanda kurung opsional, `ubah`/`tetap`, `selama`/`untuk`/`jika`/`selain`, kontrak di atas fungsi, dan pesan galat berbahasa Indonesia dengan kode stabil. |

> Status: **v0.1** — cukup lengkap untuk program nyata berskala kecil
> (lihat `contoh/`), dengan batasan yang didaftar jujur di §10.

---

## 1. Pasang dan pakai

```bash
# Butuh: rustc/cargo, llc (LLVM 19) atau clang, cc, dan z3 (untuk `bukti`)
cargo build --release

./target/release/nusa contoh/halo.ns           # langsung ditafsirkan
./target/release/nusa bangun contoh/halo.ns -o halo && ./halo   # dikompilasi
```

```
Halo, Nusantara!
```

Perintah:

```bash
nusa berkas.ns                      # jalankan (penafsir, tanpa alat luar)
nusa berkas.ns a "b c" -- -v        # sama, dengan argumen untuk programnya (3.14)
nusa -e 'cetak("Halo, {2 + 3}")'    # potongan kode langsung
nusa repl                           # coba-coba interaktif (atau cukup `nusa`)
nusa baru proyek                    # buat proyek baru dari templat
nusa jalan    berkas.ns             # EKSEKUSI 1: penafsir (sama dengan `nusa berkas.ns`)
nusa bangun   berkas.ns [-o keluar] # EKSEKUSI 2: kompilasi ke biner native
nusa jalankan berkas.ns             # kompilasi lalu jalankan binernya
nusa periksa  berkas.ns             # tipe + kepemilikan + peminjaman (cepat)
nusa ir       berkas.ns             # cetak LLVM IR
nusa bukti    berkas.ns             # buktikan kontrak dengan Z3 (nama lain: --smt)
nusa bantuan [perintah]             # bantuan umum atau per perintah
```

Opsi: `--opt 0..3`/`-O0..-O3` (bawaan 2), `-o`, `--simpan-ir`, `--bebas-jaga`
(buang penjaga runtime saat kompilasi; **ditolak** bila ada tugas yang belum
terbukti), `--boleh-takaman` (izin eksplisit untuk blok `takaman`), dan
`-q`/`--senyap`. Opsi yang salah ketik ditolak dengan saran terdekat.
Ekstensi berkas sumber Nusa adalah **`.ns`**.

Variabel lingkungan:

| Variabel | Fungsi |
|---|---|
| `NUSA_OPT` | jalur `opt` (bawaan: pasangan `llc` di direktori yang sama); kosongkan (`NUSA_OPT=`) untuk melewati tahap ini |
| `NUSA_LLC`, `NUSA_CC`, `NUSA_Z3` | jalur `llc`/`clang`, kompiler C penaut, dan `z3` (bawaan: dicari di `PATH`) |
| `NUSA_CACHE` | direktori cache objek runtime (bawaan `$XDG_CACHE_HOME/nusa` atau `~/.cache/nusa`) |
| `NUSA_TANPA_CACHE=1` | matikan cache objek runtime |
| `NUSA_SMT=1` | cetak skrip SMT-LIB2 yang dikirim ke Z3 |
| `NUSA_BUKTI_DETIK` | anggaran waktu total `nusa bukti` dalam detik (bawaan 300; tiap fungsi tetap dibatasi 60 detik) |
| `NO_COLOR` | diagnostik tanpa warna |

Pipeline internal:

```
berkas.ns
   │  sintaks/lex.rs   → token
   │  sintaks/urai.rs  → AST (pengurai Pratt)
   │  analisis/        → tipe, kepemilikan, peminjaman, kontrak
   │  bukti/           → VC (SMT-LIB2) → z3          [nusa bukti / --bebas-jaga]
   ├── tafsir/         → turunkan AST ke kode berslot → mesin penafsir [nusa jalan]
   └── llvm/           → LLVM IR tekstual
          │  opt -O2      → bitcode teroptimasi (dilewati bila `opt` tidak ada)
          │  llc -O2      → berkas objek
          │  cc + runtime → biner native               [nusa bangun]
          ▼
        biner
```

---

## 2. Dua cara eksekusi

| | `nusa jalan` (penafsir) | `nusa bangun` (kompiler) |
|---|---|---|
| Keluaran | tidak ada biner | biner ELF native |
| Mulai jalan | langsung (parse → tipe → eksekusi) | parse → tipe → IR → llc → tautan |
| Kecepatan program | ±10× lebih lambat dari native, lebih cepat dari Python | setara C (LLVM `-O2`) |
| Waktu mulai | ±3 ms, tidak perlu LLVM | ±50 ms termasuk `llc` + `cc` |
| Cocok untuk | belajar, uji cepat, *scripting*, demo | rilis, tolok ukur, sistem terbenam |
| Semantik | **sama**: penjaga batas/luber/bagi-nol, pesan `Nusa: …`, kode keluar | **sama** |
| Kontrak `perlu`/`jamin` | diperiksa & dibuktikan seperti biasa; `tegas` tetap dicek saat jalan | idem, dan penjaga bisa dibuang dengan `--bebas-jaga` |

Contoh, keluaran identik dari kedua mode:

```console
$ nusa jalan contoh/pencarian.ns
cari 10 -> 4
cari 7  -> -1
terurut  -> benar

$ nusa bangun contoh/pencarian.ns -o cari && ./cari
cari 10 -> 4
cari 7  -> -1
terurut  -> benar
```

Jaminan kesetaraan ini diuji otomatis dua lapis. Pertama, uji diferensial
(`tests/diferensial.rs`) membangkitkan program acak bertipe — termasuk luber,
bagi nol, geser ekstrem, indeks di luar batas, dan blok `takaman` — lalu
menuntut kode keluar, keluaran, dan pesan galat yang identik dari penafsir dan
biner. Kedua, `uji/jalankan.sh` menjalankan setiap
contoh lewat **kedua** mode dan membandingkan keluarannya dengan berkas
harapan yang sama (`uji/harapan/*.txt`), termasuk kasus penjaga runtime
(`contoh/jaga.ns` menangkap indeks di luar batas di kedua mode) serta
`contoh/padu.ns` yang memakai struk, enumerasi, `huruf`, `nat`, `pecah`,
`Daftar<T>`, dan `teks` sekaligus, serta `contoh/muatan.ns` dan
`contoh/pesanan.ns` untuk enumerasi bermuatan dan `cocok` dengan pengikatan
nilai, `contoh/robot.ns` untuk pola bersarang dan pola literal,
`contoh/wadah.ns` untuk generik, `contoh/pohon.ns` untuk tipe rekursif,
`contoh/diskon.ns` untuk fungsi sebagai nilai, `contoh/kamus.ns` untuk `Peta`
dan `Himpunan`, `contoh/induksi.ns` untuk
kontrak yang dibuktikan dengan induksi dan lemma, `contoh/bentuk.ns` untuk
struk, enumerasi, dan pohon yang terbukti, dan `contoh/rekening.ns` untuk
kontrak fungsi yang mengubah datanya di tempat.

Penafsir sengaja **tidak** melonggarkan keamanan: ia selalu memeriksa batas
indeks, luber, dan pembagian nol walau `--bebas-jaga` diberikan — pembuangan
penjaga hanya berlaku pada biner yang sudah terbukti.

---

## 2.1 REPL: coba-coba tanpa berkas

Untuk pemula, `nusa repl` (atau cukup `nusa`) membuka sesi interaktif. Tidak
perlu membuat berkas, tidak perlu `fungsi utama`, dan tidak perlu langkah
kompilasi: tulis pernyataan atau ekspresi, tekan Enter, langsung lihat hasilnya.

```console
$ nusa repl
Selamat datang di Nusa — mode coba-coba (REPL).
Tulis pernyataan atau ekspresi, lalu tekan Enter. Contoh:
    ubah nama = "Nusantara"
    cetak("Halo, ", nama)
    2 + 3
Ketik :bantuan untuk daftar perintah, :keluar untuk keluar.
nusa> ubah nama = "Nusantara"
nusa> cetak("Halo, ", nama)
Halo, Nusantara
nusa> ubah d: Daftar<bil> = daftar()
nusa> tambah(&ubah d, 5)
nusa> tambah(&ubah d, 7)
nusa> d
[5, 7]
nusa> fungsi kuadrat(n: bil) -> bil {
  ...>     kembali n * n
  ...> }
ok: fungsi `kuadrat`
nusa> kuadrat(9)
81
nusa> :keluar
```

Hal yang membuatnya ramah pemula:

* **Ekspresi otomatis ditampilkan.** `2 + 3` langsung mencetak `5`; larik,
  `Daftar<T>`, dan struk ditampilkan dalam bentuk yang mudah dibaca.
* **Nilai variabel bertahan** dari satu baris ke baris berikutnya:
  nilainya disimpan di antara dua masukan, jadi masukan yang mahal hanya
  dijalankan sekali.
* **Modul bisa dicoba langsung.** `impor "geometri"` berlaku seperti di berkas;
  isinya dibaca sekali per sesi, dan `:bersih` membacanya lagi.
* **Tetap aman.** Setiap masukan melewati pemeriksaan tipe, kepemilikan, dan
  peminjaman yang sama dengan kompilasi. Kesalahan ditolak sebelum dijalankan,
  sesi tidak rusak, dan masukan yang gagal tidak masuk riwayat.
* **Penjaga runtime tetap menyala.** Indeks di luar batas atau luber
  dilaporkan dengan pesan jelas, lalu sesi lanjut.
* **Saran cerdas.** Salah ketik nama menghasilkan *"mungkin maksud Anda …"*.
* **Satu masukan = satu pernyataan.** Masukan baru tidak menyambung
  ekspresi sebelumnya, jadi `-2` setelah `ubah x = 10` tetap bernilai negatif
  dua, dan `[1, 2]` setelah sebuah nilai tetap menjadi larik.
* **Blok multi-baris.** Kurung `{ … }` yang belum ditutup membuat REPL
  menunggu dengan prompt `...>`. Ketik `:batal` untuk membatalkan entri yang
  tertunda; `:bersih` mengosongkan sesi sekaligus membatalkan entri.
* **Komentar blok aman.** Baris di dalam `/* … */` diperlakukan sebagai teks
  sumber, jadi `:bersih` atau `:keluar` yang ikut tersalin tidak mengubah sesi.
  Untuk membatalkan komentar yang belum ditutup, ketik `:paksa-batal`.

Perintah sesi: `:bantuan`, `:bersih` (kosongkan sesi), `:batal` (batalkan entri
tertunda), `:paksa-batal` (batalkan walau di dalam komentar blok), `:keluar`.

Untuk melihat variabel, keputusan, perulangan, fungsi, dan daftar dalam satu
program utuh, buka `contoh/pemula.ns`.

---

## 3. Tur bahasa

### 3.1 Halo dunia

```
fungsi utama() -> bil {
    cetak("Halo, Nusantara!")
    kembali 0
}
```

Tanpa titik koma: akhir baris sudah memisahkan pernyataan (seperti Go).

### 3.2 Kata kunci

| Nusa | Arti |
|---|---|
| `fungsi` | function |
| `struk` | struct |
| `enumerasi` | enum |
| `ubah` / `tetap` | var (mutable) / let (immutable) |
| `jika` / `selain` | if / else |
| `selama` | while |
| `untuk … dalam …` | for-in / for-range |
| `kembali` | return |
| `henti` / `lanjut` | break / continue |
| `tegas` | assert |
| `perlu` / `jamin` | precondition / postcondition |
| `invarian` | loop invariant |
| `lemma` | pernyataan yang dibuktikan `nusa bukti` dan tidak pernah dijalankan (§5.2) |
| `susut` | ukuran yang mengecil di setiap panggilan rekursif (§5.2) |
| `sebagai` | cast |
| `impor` / `dari` | import modul / nama dari modul |
| `jenis` | alias tipe |
| `<T>` sesudah nama deklarasi | parameter tipe (generik) |
| `\|x\| …` | closure (fungsi tanpa nama) |
| `pilihan` / `cocok` / `kasus` | enum berlabel / match / case |
| `takaman` | blok tidak aman (perlu `--boleh-takaman`) |
| `benar` / `salah` | true / false |
| `dan` / `atau` / `bukan` | and / or / not |

`lemma` dan `susut` hanya bermakna khusus di tempatnya; di tempat lain keduanya
tetap boleh menjadi nama biasa.

### 3.3 Tipe

| Tipe | Isi | Ukuran |
|---|---|---|
| `bil` | bilangan bulat bertanda | 64-bit |
| `bil32`, `bil8` | bertanda lebih kecil | 32 / 8-bit |
| `nat`, `nat8` | tak bertanda | 64 / 8-bit |
| `pecah` | pecahan IEEE-754 | 64-bit |
| `log` | boolean | 1-bit |
| `huruf` | satu byte (`'a'`) | 8-bit |
| `teks` | deretan byte tak berubah (`"..."`), boleh disambung dan dipotong | 24 byte |
| `[T; N]` | larik tetap | N × sizeof(T) |
| `[T]` | irisan (slice) | 16 byte |
| `Daftar<T>` | vektor dinamis di heap | 24 byte |
| `Peta<K, V>`, `Himpunan<T>` | nilai menurut kunci, atau kuncinya saja (§3.17) | 8 byte, isinya di heap |
| `&T`, `&ubah T` | pinjaman | 8 byte |
| `struk N { … }` | rekaman bernama | sesuai medan |
| `enumerasi E { … }` | varian bernomor, boleh bermuatan | 4 byte; bila bermuatan, 8 byte + varian terbesarnya (kelipatan 8) |
| `Kotak<bil>` | struk atau enumerasi generik (§3.15) | sama dengan versi yang ditulis tangan |
| `fungsi(A, B) -> C` | fungsi atau closure yang disimpan (§3.16) | 16 byte, ditambah tangkapannya di heap bila ada |
| `&fungsi(…)`, `&ubah fungsi(…)` | fungsi yang dipinjam, hanya untuk parameter | 16 byte |

Nama `struk` dan `enumerasi` boleh dirujuk sebelum deklarasinya di berkas yang
sama. Tipe boleh memuat dirinya sendiri lewat varian enumerasi atau `Daftar`
(§3.7); yang nilainya tidak mungkin pernah dibuat ditolak dengan `E0204`.

Literal bulat menyesuaikan tipe target bila muat (`tetap x: bil8 = 7`,
`ubah m: nat8 = 1 << 3`) dan menyesuaikan operand lain dalam operasi biner
(`0 - x`, `1 < n`, `2 * v` untuk `v: bil8`), tetapi nilai tidak pernah
menyempit diam-diam dari variabel — pakai `sebagai`.

`huruf` dan `teks` juga berurutan: `c >= 'a' dan c <= 'z'` membandingkan kode
byte, dan teks dibandingkan leksikografis.

Presedensi operator, dari yang paling kuat (sama dengan Rust):

| Tingkat | Operator |
|---|---|
| pasca | `f(..)`, `a[i]`, `s[a..b]`, `a.medan` |
| uner | `-x`, `bukan x` / `!x`, `&x`, `&ubah x` |
| konversi | `x sebagai T` (jadi `-1 sebagai pecah` = `(-1) sebagai pecah`) |
| perkalian | `*`, `/`, `%` |
| penjumlahan | `+` (juga menyambung `teks`), `-` |
| geser | `<<`, `>>` |
| perbandingan | `==`, `!=`, `<`, `<=`, `>`, `>=` |
| logika | `dan`, lalu `atau` |

### 3.4 Variabel, mutabilitas, dan cakupan

```
ubah hitungan: bil = 0;      // boleh diubah
tetap nama: teks = "Nusa";   // tidak boleh diubah (diperiksa kompilator)
```

Inferensi tipe lokal: `ubah x = 5` (tipe `bil`). Deklarasi tanpa tipe untuk
`daftar()` wajib anotasi.

Penugasan majemuk `+= -= *= /= %= <<= >>=` tersedia untuk variabel, medan,
dan elemen. Indeks tujuan dievaluasi **sekali**: `a[f()] += 1` memanggil `f`
satu kali.

### 3.5 Kendali alur

```
jika x > 0 {
    cetak("positif")
} selain jika x < 0 {
    cetak("negatif")
} selain {
    cetak("nol")
}

untuk i dalam 0..10 { … }        // 0..9
untuk i dalam 0..=10 { … }       // 0..=10
untuk x dalam larik { … }        // setiap elemen
untuk x dalam p { … }            // juga lewat rujukan, mis. `p: &[bil; 3]`
untuk i, x dalam larik { … }     // letak dan isinya; untuk `Peta`: kunci dan nilai

selama i < n {
    i = i + 1
}

ulang { … }                      // ulangi terus; keluar dengan `henti`
```

`jika` dan `cocok` juga menghasilkan nilai: ekspresi terakhir di cabangnya.

```
tetap besar = jika a > b { a } lain { b };
tetap n = jika t.bisa_bil() { t sebagai bil } lain { 0 };
kembali cocok b {
    kasus Lingkaran(r) -> 3.0 * r * r,
    kasus Kotak(s) -> { tetap luas = s * s; luas }
    lainnya -> 0.0,
}
cetak("{n} {jika n == 1 { "berkas" } lain { "berkas-berkas" }}")
```

- `lain` wajib ada (E0124) dan semua cabang harus bertipe sama (E0401).
  Literal dan `daftar()` mengikuti tipe cabang lain: `jika k { x } lain { 0 }`.
- Cabang boleh berisi pernyataan lain sebelum nilainya. Titik koma sesudah
  nilainya boleh ada, boleh tidak.
- Cabang boleh berakhir tanpa nilai bila tidak pernah sampai ujungnya:
  `gagal("…")` di mana saja, atau `kembali`, `henti`, `lanjut` bila hasilnya
  langsung disimpan atau dikembalikan
  (`tetap x = jika i < 0 { lanjut } lain { a[i] };`). Di tengah ekspresi lain
  lompatan itu ditolak (E0403).
- Nilainya dipindahkan atau disalin keluar cabang; pinjaman tidak bisa (E0402).
- `x = jika k { x[i] = 1; x } lain { x }` tidak menyalin `x`, sebesar apa pun.

Contoh lengkapnya ada di `contoh/pilihan.ns`.

### 3.6 Fungsi dan kontrak

```
fungsi cari(a: [bil], kunci: bil) -> bil
    perlu panjang(a) > 0
    perlu panjang(a) <= 1000000
    jamin hasil >= -1
    jamin hasil < panjang(a)
{
    …
}
```

`hasil` menamai nilai kembalian di dalam `jamin`. Kontrak dibuktikan oleh `nusa
bukti`, tidak dijalankan, dan boleh memanggil fungsi lain (§5.2).

Parameter `&ubah` adalah pinjaman eksklusif, `&T` pinjaman bersama.

**`lama(x)`.** Fungsi yang mengubah parameter `&ubah` menjelaskan perubahannya
dengan membandingkan isi sesudah dan sebelumnya:

```
fungsi tarik(r: &ubah Rekening, uang: bil) -> log
    perlu uang >= 0 dan r.saldo >= 0
    jamin hasil == (lama(r).saldo >= uang)
    jamin r.saldo == (jika hasil { lama(r).saldo - uang } lain { lama(r).saldo })
{
    jika r.saldo < uang { kembali salah }
    r.saldo -= uang
    kembali benar
}
```

| Di dalam | `r` berarti | `lama(r)` |
|---|---|---|
| `perlu`, `susut` | isinya saat fungsi dipanggil | tidak perlu, jadi ditolak (`E0422`) |
| `jamin` | isinya saat fungsi selesai | isinya saat fungsi dipanggil |
| `invarian`, argumen lemma | isinya saat itu | isinya saat fungsi dipanggil |

- Yang ditulis di dalam kurung selalu nama parameternya: `lama(r).saldo`, bukan
  `lama(r.saldo)`.
- `lama` bukan kata kunci. Variabel boleh tetap bernama `lama`, dan fungsi
  `lama` buatan sendiri didahulukan.
- Kontrak hanya melihat: `&ubah`, fungsi yang menerimanya, dan metode yang
  mengubah isinya ditolak di sana (`E0423`).

Contoh lengkapnya ada di `contoh/rekening.ns`.

**Nilai utuh lewat pinjaman.** Di dalam fungsi, `x: &ubah T` dibaca dan ditulis
seperti variabel bertipe `T`; tidak ada operator khusus untuk membukanya, dan
pemanggil melihat hasilnya:

```
fungsi naik(x: &ubah bil) { x = x + 1 }

fungsi tukar(a: &ubah Lampu, b: &ubah Lampu) {
    tetap lama = a;
    a = b;
    b = lama
}

ubah n = 1;
naik(&ubah n);
cetak(n)          // 2
```

- `ubah y = x` mengambil nilainya, begitu pula `tetap y = x` bila
  `x: &ubah T`. Bila `x: &T`, `tetap y = x` tetap menunjuk tempat yang sama
  sehingga tidak ada yang disalin.
- Nilai yang memuat `Daftar` berpindah, tidak disalin. Tempat asalnya wajib
  diisi lagi sebelum pinjamannya berakhir (`c = daftar();`), di setiap jalur
  termasuk `kembali` dini. Kalau tidak, ditolak dengan `E0377`. Dari pinjaman
  baca `&T` nilai seperti itu tidak dapat diambil, begitu pula dari elemen
  (`c[i]`); untuk elemen `Daftar` pakai `c.keluarkan(i)` (§3.8).
- `x: &ubah T` diterima untuk parameter `&T`. Pinjaman atas pinjaman (`&&T`)
  tidak ada (`E0126`), karena satu `&` selalu cukup.

Contoh lengkapnya ada di `contoh/lampu.ns`.

### 3.7 Struk dan enumerasi

```
struk Titik { x: bil, y: bil }
enumerasi Arah { Utara, Selatan, Timur, Barat }

ubah t: Titik = Titik { x: 0, y: 1 };
cetak(t.x, " ", Arah::Timur)     // mencetak nama varian: "Timur"

pilihan Status { Aktif, Nonaktif }

cocok s {
    kasus Aktif    { cetak("aktif") }
    kasus Nonaktif { cetak("nonaktif") }
}
```

Struk dan enumerasi dibandingkan menurut isinya, juga di dalam kondisi:
`jika t == Titik { x: 0, y: 1 } { … }`.

Isi kasus yang pendek boleh ditulis tanpa kurung: `kasus Aktif -> cetak("aktif"),`.
`cocok` harus menangani semua kemungkinan atau memakai `lainnya`; varian yang
hilang (`E0382`) dan varian asing (`E0380`) ditolak saat periksa. Selain
enumerasi, yang dapat dicocokkan ialah bilangan bulat, `huruf`, `log`, dan `teks`:

```
fungsi hari(n: bil) -> teks {
    kembali cocok n { kasus 6 -> "Sabtu", kasus 7 -> "Minggu", lainnya -> "kerja" }
}

cocok perintah {                       // perintah: teks
    kasus "mulai" { cetak("jalan") }
    kasus "henti" { cetak("selesai") }
    lainnya { cetak("tidak dikenal") }
}
```

Varian boleh membawa **muatan**: satu atau beberapa nilai bertipe apa saja yang
memiliki isinya sendiri, termasuk struk, larik, `Daftar<T>`, dan enumerasi lain:

```
struk Titik { x: pecah, y: pecah }
enumerasi Bentuk {
    Lingkaran(Titik, pecah),
    Kurva(Daftar<Titik>, teks),
    Kosong
}

fungsi luas(b: &Bentuk) -> pecah {
    cocok b {
        kasus Lingkaran(_, r) { kembali 3.0 * r * r }
        lainnya { kembali 0.0 }
    }
}

tetap b = Bentuk::Lingkaran(Titik { x: 0.0, y: 0.0 }, 2.0);
cetak(luas(&b))   // 12
```

`kasus Varian(a, _, c)` memberi nama pada muatan yang dipakai dan `_` pada yang
tidak; `kasus Varian` tanpa kurung mengabaikan semuanya. Jumlah nama yang tidak
sama dengan jumlah muatannya ditolak (`E0390`), begitu pula muatan yang kurang
atau berlebih saat varian dibangun (`E0387`, `E0388`). Pinjaman (`&T`, `[T]`)
tidak boleh menjadi muatan (`E0386`).

Yang diterima nama itu bergantung pada nilai yang dicocokkan:

| Bentuk | Muatan yang dapat disalin | Muatan yang memuat `Daftar` |
|---|---|---|
| `cocok p` | nilainya | berpindah ke nama itu |
| `cocok &p`, atau `p: &E` | nilainya | `&T`: dilihat di tempatnya |
| `cocok &ubah p`, atau `p: &ubah E` | struk, larik, dan enumerasi bermuatan menjadi `&ubah T`; sisanya nilainya, kecuali di cabang yang menulisnya (lihat di bawah) | `&ubah T`: diubah di tempatnya |
| `cocok f()` | nilainya | berpindah; sisanya dibuang sesudah `cocok` |

Cabang `cocok &ubah` yang menulis salah satu namanya mengubah muatan itu di
tempatnya, termasuk angka dan teks. Cabang yang tidak menulisnya boleh mengganti
`p` seluruhnya:

```
cocok p {                              // p: &ubah Pesan
    kasus Angka(n) { n += 1 }          // muatan di dalam `p` bertambah
    kasus Kata(t)  { p = Pesan::Angka(panjang(t)) }
    lainnya { }
}
```

Membaca muatan besar tidak menyalinnya: selama cabangnya tidak menyebut `p`,
nama itu langsung menunjuk isi `p`. Bila `p` ditulis ulang di dalam cabang, nama
itu tetap memegang nilai lamanya.

Enumerasi yang semua muatannya dapat disalin juga dapat disalin, sama seperti
struk. Selain itu nilainya berpindah, tetapi hanya di cabang yang memberi nama
pada muatan ber-`Daftar`-nya; cabang lain membiarkan `p` utuh:

```
p = cocok p {
    kasus Kurva(titik, nama) -> Bentuk::Kurva(titik, nama + "!"),  // berpindah, tidak disalin
    lainnya -> p,
};
```

`==`/`!=` membandingkan varian beserta seluruh muatannya. `cetak` mencetak nama
variannya saja; REPL menampilkan muatannya juga. Contoh lengkapnya ada di
`contoh/pesanan.ns`.

**Pola bersarang.** Di tempat nama muatan boleh ditulis pola lagi, sedalam yang
diperlukan. Satu `kasus` dapat memeriksa beberapa hal sekaligus:

```
enumerasi Arah { Kiri, Kanan }
enumerasi Perintah { Maju(bil), Putar(Arah, bil), Ucap(teks) }

cocok p {                              // p: &Perintah
    kasus Maju(0) -> cetak("diam"),
    kasus Maju(n) -> cetak("maju {n}"),
    kasus Putar(_, 0) -> cetak("tidak berputar"),
    kasus Putar(Kiri, n) -> cetak("ke kiri {n} kali"),
    kasus Putar(a, _) -> cetak("ke {a}"),
    kasus Ucap("") { }
    kasus Ucap(s) -> cetak(s),
}
```

| Pola | Cocok dengan |
|---|---|
| `_` | apa saja, isinya tidak dipakai |
| `nama` | apa saja, isinya diberi nama (di dalam varian; di luar, tulis `lainnya`) |
| `Varian`, `Varian(pola, …)`, `Enumerasi::Varian(…)` | varian itu, dengan muatan yang cocok |
| `3`, `-128`, `'a'`, `benar`, `"teks"` | nilai yang sama persis |

* `kasus` dicoba dari atas; yang pertama cocok dipakai. `kasus` yang tidak
  mungkin tercapai karena sudah ditangani sebelumnya ditolak (`E0381`).
* Yang belum ditangani disebut dengan contohnya, juga jauh di dalam:
  `` `cocok` belum menangani: `Putar(Kiri, _)`, `Ucap(_)` ``.
* Nama yang sama dengan varian berarti varian itu. Nama berhuruf besar yang
  bukan varian ditolak (`E0380`), jadi `Kri` yang salah ketik tidak diam-diam
  menjadi nama yang cocok dengan apa saja. Awali nama muatan dengan huruf kecil.
* Yang dipindahkan, dilihat, atau diubah hanya bagian yang diberi nama, dengan
  aturan yang sama seperti tabel di atas. Menguji sebuah bagian tidak
  memindahkannya.
* `pecah`, struk, larik, dan `Daftar` tidak dapat diuji; beri nama, lalu periksa
  isinya. Rentang (`1..5`), `atau` di dalam pola, dan syarat `jika` pada `kasus`
  belum ada (`E0127`).

Semua `kasus` diterjemahkan menjadi satu pohon keputusan: tiap bagian diuji
paling banyak sekali, seribu pola angka atau teks hanya butuh belasan
perbandingan, dan penafsir serta biner memakai pohon yang sama.
Contohnya ada di `contoh/robot.ns`.

Pemindahan di dalam loop ditolak dengan `E0320` bila iterasi berikutnya dapat
memakai nilai tanpa inisialisasi ulang. Cabang yang berakhir `henti`/`kembali` tidak membawa pemindahannya ke
iterasi berikutnya; pemindahan pada cabang `henti` tetap tercatat pada keadaan
keluar loop, sehingga pemakaian setelah loop tetap ditolak.

**Tipe rekursif.** Varian boleh memuat enumerasinya sendiri, jadi pohon dan
senarai ditulis apa adanya, tanpa pointer atau penanda khusus:

```
enumerasi Pohon { Daun, Simpul(Pohon, bil, Pohon) }

fungsi pasang(p: &ubah Pohon, x: bil) {
    cocok p {
        kasus Daun { p = Pohon::Simpul(Pohon::Daun, x, Pohon::Daun) }
        kasus Simpul(kiri, y, kanan) {
            jika x < y { pasang(kiri, x) } lain { pasang(kanan, x) }
        }
    }
}

fungsi jumlah(p: &Pohon) -> bil {
    kembali cocok p {
        kasus Daun -> 0,
        kasus Simpul(kiri, x, kanan) -> jumlah(kiri) + x + jumlah(kanan),
    }
}
```

- Muatan yang kembali ke tipenya sendiri disimpan di heap dan dimiliki
  variannya: berpindah bersamanya dan dibebaskan bersamanya. Muatan lain tetap
  disimpan langsung di dalam nilainya.
- Lingkarannya boleh melewati struk, larik, enumerasi lain, dan tipe generik
  (`enumerasi Senarai<T> { Kosong, Sambung(T, Senarai<T>) }`). Struk juga boleh
  memuat dirinya lewat `Daftar`: `struk Folder { nama: teks, isi: Daftar<Folder> }`.
- Yang nilai pertamanya memerlukan nilai lain yang sudah jadi ditolak dengan
  `E0204`: `struk A { a: A }`, atau enumerasi tanpa varian penutup.
- `==` dan pembebasan memorinya tidak memakai rekursi, jadi senarai sejuta
  simpul aman. Fungsi rekursif buatan sendiri tetap dibatasi tumpukan (§6).

Contoh lengkapnya ada di `contoh/pohon.ns`.

Setiap cabang `cocok` diperiksa dari keadaan kepemilikan yang sama. Hasil
gabungan memakai keadaan cabang yang melanjutkan, sehingga beberapa cabang
boleh memindahkan nilai yang sama dan inisialisasi ulang di setiap cabang
diterima; pemakaian setelah `cocok` tetap ditolak bila ada cabang yang
melanjutkan tanpa mengisi ulang nilai yang dipindahkan.

Blok `takaman { … }` mematikan penjaga runtime untuk isinya. Karena itu blok
ini **tidak** termasuk jaminan aman-memori bawaan: program ditolak dengan
`E0385` kecuali dijalankan dengan `--boleh-takaman`, dan setiap pemakaian
sebaiknya diberi alasan serta dikurung seluas mungkin.

Di dalam `takaman`, aritmetika tetap **terdefinisi** dan sama di kedua mesin
(tidak ada *undefined behaviour* LLVM yang bocor ke optimasi):

| Operasi | Di dalam `takaman` |
|---|---|
| luber `+ - *` | membungkus (*wrapping*) pada lebar tipenya |
| geser `<<`/`>>` | dihitung pada 64 bit lalu dipotong; jumlah geser di luar `0..64` memberi 0 |
| `pecah sebagai` bulat | jenuh lalu dipotong; NaN menjadi 0 |
| `sebagai` antar-tanda | membungkus |
| bagi/sisa nol, `MIN / -1` | **tetap** dihentikan dengan galat |
| `teks sebagai` bilangan yang tidak sah atau tidak muat | **tetap** dihentikan dengan galat |
| potongan `teks` di luar batas | **tetap** dihentikan dengan galat |
| indeks di luar batas | tidak dicek: inilah bagian yang benar-benar tidak aman |

Cakupannya **leksikal**: fungsi yang dipanggil dari dalam blok `takaman` tetap
berjalan dengan penjaga penuh.

### 3.8 Larik, irisan, dan `Daftar<T>`

```
tetap tabel: [bil; 4] = [1, 2, 3, 4];
cetak(tabel[2], panjang(tabel))

fungsi jumlah(a: [bil]) -> bil {
    ubah s: bil = 0;
    untuk x dalam a { s += x }
    kembali s
}

ubah d: Daftar<bil> = daftar();
tambah(&ubah d, 42);            // meminjam secara eksklusif
ubah e: Daftar<bil> = daftar();
e.tambah(7); e.tambah(8);       // bentuk metode (penerima harus `ubah`)
e.hapus(0);                     // menghapus elemen; setara hapus(&ubah e, 0)
cetak(ambil(d, 0), panjang(d), e.panjang())
cetak(jumlah(tabel), jumlah(&tabel), jumlah(&e))  // larik atau pinjaman daftar

ubah saring = [benar; 1000001]; // satu nilai diulang sejuta kali
ubah papan = [[0; 8]; 8];       // boleh bersarang
papan[2][3] = 1;
```

`[nilai; N]` membuat larik berisi `N` salinan `nilai`; `nilai` dievaluasi
sekali, dan `N` berupa angka bulat positif (E0113). Satu nilai larik atau
struk paling besar 8 MiB (E0203); untuk data yang lebih besar, atau yang
panjangnya baru diketahui saat jalan, pakai `Daftar<T>`. Nilai yang memuat
`Daftar` tidak dapat diulang karena tidak dapat disalin (E0373).

Elemennya boleh memiliki heap sendiri, misalnya `Daftar<Daftar<T>>`, daftar
struk yang memuat `Daftar`, atau larik berisi `Daftar`:

```
ubah kisi: Daftar<Daftar<bil>> = daftar()
untuk i dalam 0..3 {
    ubah baris: Daftar<bil> = daftar()
    untuk j dalam 0..=i { baris.tambah(i * j) }
    kisi.tambah(baris)              // `baris` berpindah ke dalam `kisi`
}
kisi[2][1] = 7
untuk b dalam kisi { cetak(b.panjang()) }   // `b` melihat, tidak menyalin
kisi.tukar(0, 2)                    // menukar letak dua elemen
tetap akhir = kisi.keluarkan()      // mengambil elemen terakhir
tetap awal = kisi.keluarkan(0)      // atau elemen ke-0
```

- Elemen seperti itu dilihat dan diubah di tempatnya, dan `untuk b dalam kisi`
  memberi `b: &Daftar<bil>`. `tetap x = kisi[0]` ditolak (`E0377`) karena akan
  meninggalkan lubang di dalam daftarnya.
- `keluarkan` memindahkan elemennya ke pemanggil. Tanpa indeks ia mengambil
  yang terakhir dan selesai seketika; dengan indeks, elemen sesudahnya digeser,
  sama seperti `hapus`. `tukar` selalu seketika.
- Menimpa atau menghapus elemen membebaskan seluruh isi lamanya.

`urutkan` mengurutkan di tempat. Tanpa argumen, angka, `huruf`, dan `teks`
diurutkan dari yang terkecil; dengan pembanding, elemen apa saja:

```
d.urutkan()                                   // 1, 2, 3
d.urutkan(|a, b| b < a)                       // 3, 2, 1
siswa.urutkan(|a, b| a.nama < b.nama)         // benar bila `a` harus lebih dulu
```

Urutannya stabil: elemen yang setara tetap pada urutan semula. Pembandingnya
dipanggil paling banyak n·(⌈log₂ n⌉ + 1) kali untuk isi apa pun, dan pembanding
yang tidak konsisten hanya memberi urutan yang tidak berarti, tidak pernah
merusak isinya.

Irisan `[T]` adalah pandangan hanya-baca ke elemen milik pihak lain:

- Parameter `[T]` menerima larik sebagai nilai (disalin), atau pinjaman
  `&a`/`&d` dari larik maupun `Daftar<T>` (tanpa salinan, langsung ke
  elemennya). Meneruskan `d` tanpa `&` akan memindahkannya; galat E0355
  menyarankan `&d`.
- Irisan boleh disalin di dalam fungsi, tetapi tidak boleh hidup lebih lama
  dari pemiliknya: tidak boleh disimpan di medan struk (E0372) atau di
  `Daftar<T>` (E0203), dan hanya parameter irisan yang boleh dikembalikan
  (E0371). Fungsi yang mengembalikan irisan tidak menerima pinjaman daftar
  (E0355), karena isi daftar dapat berpindah saat ditumbuhkan.
- Variabel irisan dan larik berisi pinjaman boleh ditugaskan ulang selama
  pemilik nilai barunya hidup setidaknya selama variabel itu. Kalau tidak
  terjamin (mis. `a = [i]` di dalam loop, dengan `a: [bil]` dari luar loop),
  ditolak dengan E0370.
- Elemen, medan, dan seluruh isinya dapat ditulis lewat pinjaman `&ubah`,
  misalnya `d[0].x = 40`, `l[i] += 1`, atau `d = daftar()` dengan
  `d: &ubah Daftar<Titik>`; lewat pinjaman baca `&` ditolak (E0306).

### 3.9 Teks

```
tetap s: teks = "nusantara";
cetak(panjang(s))        // 9
cetak(s[0] == 'n')       // benar
cetak(s == "nusantara")  // perbandingan isi, bukan alamat
cetak(s < "nusantaraz")  // urutan leksikografis
```

Teks baru dibuat dengan menyambung, memotong, atau mengubah nilai menjadi teks:

```
ubah s = "padi" + ' ' + "sawah";  // teks + teks, teks + huruf, huruf + teks
s += "!";
cetak(s[0..4])                    // padi      (batas akhir tidak ikut)
cetak(s[5..])                     // sawah!    (juga s[..4], s[..=3], s[..])
cetak("umur: " + 17 sebagai teks) // umur: 17  (angka, log, huruf, enumerasi)
tetap baris = "umur {17}";        // umur 17   (lihat 3.12)

ubah kata: Daftar<teks> = daftar();
kata.tambah(s[..4]); kata.tambah("jagung");
kata[0] += "-padian";
untuk k dalam kata { cetak(k) }
```

- Isi sebuah `teks` **tidak pernah berubah**: `s += "x"` memberi `s` teks baru,
  dan salinan lama tetap seperti semula. `s[0] = 'x'` ditolak.
- Menyalin `teks` murah (24 byte, isinya dipakai bersama), jadi `teks` bebas
  disalin, disimpan di struk, larik, enumerasi, atau `Daftar`, dan
  dikembalikan dari fungsi. Memorinya dihitung rujukannya dan dibebaskan
  tepat waktu, tanpa *garbage collector*. Karena isinya tidak bisa berubah dan
  tidak memuat rujukan lain, siklus tidak mungkin terjadi.
- `s[a..b]` tidak menyalin apa pun. Konsekuensinya, potongan kecil menahan
  seluruh teks asalnya selama potongan itu hidup.
- Menambah di ekor **atau** di depan berbiaya sebanding dengan yang ditambah,
  jadi membangun teks sejuta huruf satu per satu tetap linear.
- `teks` berisi byte, jadi `panjang`, indeks, dan potongan menghitung byte,
  bukan aksara Unicode.
- Batas potongan selalu diperiksa saat jalan (`potongan teks di luar batas`),
  juga di dalam `takaman`. Yang dipotong harus `teks` (E0394), batasnya
  bilangan bulat (E0335), dan `..=` wajib punya batas akhir (E0123).
- `"n: " + 5` ditolak (E0327) dengan saran `5 sebagai teks`: tidak ada konversi
  diam-diam.

Metode bawaannya; di mana pun `teks` dicari, `huruf` juga boleh:

| Metode | Hasil |
|---|---|
| `s.cari(q)` | letak pertama `q` di dalam `s`, atau `-1` |
| `s.pisah(q)` | `Daftar<teks>`: potongan `s` di antara setiap `q`; `q` kosong memisah per byte |
| `s.baris()` | `Daftar<teks>`: baris-baris `s` (lihat 3.13) |
| `s.ganti(q, r)` | `s` dengan setiap `q` diganti `r`; `q` kosong tidak mengubah apa pun |
| `d.gabung(q)` | isi `Daftar<teks>`, `[teks; N]`, atau `[teks]` disambung dengan sela `q` |
| `s.bisa_bil()` | benar bila `s sebagai bil` akan berhasil |
| `s.bisa_pecah()` | benar bila `s sebagai pecah` akan berhasil |

```
untuk a dalam "12, 30, gagal".pisah(", ") {
    jika a.bisa_bil() { total += a sebagai bil }
}
tetap i = s.cari("=");
jika i >= 0 { cetak(s[i + 1..]) }
```

- Tidak satu pun menyalin isi `s` tanpa perlu: `pisah` menghasilkan potongan,
  dan `ganti` yang tidak menemukan apa-apa mengembalikan `s` sendiri.
- Semuanya **linear untuk isi apa pun**: pencariannya memakai algoritme
  dua arah, jadi `"aaaa…"` dicari `"aaa…b"` pun tidak menjadi kuadratik.
- `s sebagai bil` (juga `bil8`, `bil32`, `nat`, `nat8`) menerima angka dengan
  tanda `+`/`-` di depan; `s sebagai pecah` juga menerima `1.5` dan `2e-3`.
  Spasi, `1.`, `inf`, dan `nan` ditolak. Konversi ini selalu diperiksa saat
  jalan, juga di dalam `takaman`: `teks bukan bilangan` bila isinya bukan
  angka, `luber bilangan` bila tidak muat.
- Verifier mengenal `bisa_bil`, jadi `jika a.bisa_bil() { a sebagai bil }`
  terbukti aman.

Contoh lengkapnya ada di `contoh/kata.ns`.

### 3.10 Metode, alias, dan modul

Bentuk metode hanya mengubah gula sintaks: `d.tambah(x)` setara
`tambah(&ubah d, x)`, `d.hapus(i)` setara `hapus(&ubah d, i)`, dan
`d.panjang()` setara `panjang(d)`. `keluarkan`, `tukar`, dan `urutkan` hanya ada
sebagai metode. Penerima boleh berupa medan, elemen, atau
pinjaman `&ubah`; yang tidak boleh diubah ditolak dengan `E0383`.

```
struk Kelas { siswa: Daftar<Siswa>, nilai: Daftar<bil>, jumlah: bil }

fungsi catat(k: &ubah Kelas, n: bil) {
    k.nilai.tambah(n);          // setara tambah(&ubah k.nilai, n)
    k.jumlah += 1;
}
```

Alias tipe dideklarasikan dengan `jenis Nama = Tipe;`; alias hanya nama lain
untuk tipe yang sudah dikenal dan tidak membuat tipe nominal baru.

Setiap berkas `.ns` adalah modul dengan ruang namanya sendiri. Ada tiga cara
memakai isi modul lain; jalurnya relatif terhadap berkas yang mengimpor dan
ditulis tanpa ekstensi:

```
impor "geometri"                              // semua isinya: luas(t) atau geometri::luas(t)
impor "geometri" sebagai g                    // hanya lewat nama itu: g::luas(t), g::Titik
impor luas, Titik sebagai T dari "geometri"   // hanya nama yang disebut
```

- Nama yang sama di dua berkas tidak bentrok. Nama milik berkas sendiri
  didahulukan, lalu yang diimpor satu per satu, lalu isi modul yang diimpor
  utuh. Bila dua modul utuh sama-sama punya nama itu, galat baru muncul saat
  namanya dipakai (`E0215`), dan nama modulnya selalu bisa disebut.
- Impor tidak menular: sebuah berkas hanya melihat yang diimpornya sendiri.
  Bila nama yang dipakai ada di modul lain, pesannya menyebut impor yang
  kurang.
- Awalan modul berlaku untuk fungsi, struk, enumerasi, dan alias, juga di pola:
  `g::Titik { x: 1 }`, `kasus g::Bentuk::Kotak(a, b)`.
- Modul boleh saling mengimpor, dan setiap berkas dimuat sekali.
- `nusa periksa` dan `nusa bukti` menerima modul tanpa `utama`. Modul juga boleh
  punya `utama` sendiri; yang dijalankan hanya milik berkas yang disebut di
  baris perintah.
- Galat runtime di dalam modul menyebut berkasnya:
  `indeks di luar batas pada baris 7 (toko/barang.ns)`.

Contoh lengkapnya ada di `contoh/toko.ns` dengan dua modul di `contoh/toko/`.

### 3.11 Cetak

`cetak(a, b, c)` mencetak semua argumen lalu satu baris baru; `tulis(...)`
tanpa baris baru. Nilai `log` dicetak sebagai `benar`/`salah`, `enumerasi`
sebagai nama variannya.

### 3.12 Interpolasi teks

Setiap teks literal boleh memuat `{ekspresi}`:

```
tetap nama = "Nusantara"
tetap t = Titik { x: 3, y: 4 }
cetak("Halo, {nama}!")                 // Halo, Nusantara!
tetap s = "titik = {t.x}, {t.y}"       // titik = 3, 4
tegas t.x > 0, "x harus positif, bukan {t.x}"
cetak("daftar: {kata.gabung(", ")}")   // tanda kutip boleh di dalam `{…}`
```

Ini hanya gula sintaks: `"titik = {t.x}"` sama dengan
`"titik = " + t.x sebagai teks`, jadi yang boleh di dalamnya adalah semua yang
bisa diubah `sebagai teks`, dengan pemeriksaan dan penjaga yang sama. Di
`cetak`/`tulis`, bagian-bagiannya langsung dicetak tanpa membuat teks baru.

- Kurung kurawal biasa ditulis `{{` dan `}}`.
- Isi yang *dimulai* dengan teks literal perlu dikurung: `"{("a" + b)}"`.
  Tanpa kurung, `"{"` dibaca sebagai teks yang interpolasinya belum ditutup
  (E0118).
- Interpolasi bersarang paling dalam 8 tingkat.

### 3.13 Masukan: papan ketik dan berkas

```
tetap nama = baca_baris("Siapa nama Anda? ")
cetak("Halo, {nama}!")

ubah total = 0
selama ada_baris() {                       // sampai masukan habis (Ctrl+D)
    tetap s = baca_baris()
    jika s.bisa_bil() { total += s sebagai bil } lain { cetak("bukan angka: {s}") }
}

jika bisa_baca("data.txt") {
    untuk b dalam baca_berkas("data.txt").baris() { cetak(b) }
}
```

| Fungsi | Hasil |
|---|---|
| `baca_baris()` | baris berikutnya dari papan ketik (stdin), tanpa ujung barisnya |
| `baca_baris("Nama: ")` | sama, setelah mencetak pertanyaannya |
| `ada_baris()` | benar bila masih ada baris; menunggu bila belum diketik |
| `baca_berkas(jalur)` | seluruh isi berkas sebagai `teks` |
| `bisa_baca(jalur)` | benar bila `jalur` berkas biasa yang boleh dibuka |
| `s.baris()` | `Daftar<teks>` berisi baris-baris `s` |

- Pasangannya sama dengan `bisa_bil` dan `sebagai bil`: tanyakan dulu lewat
  `ada_baris`/`bisa_baca`. Tanpa itu, masukan yang habis atau berkas yang tidak
  ada **menghentikan program** dengan pesan yang jelas, bukan memberi teks
  kosong yang membuat loop berputar selamanya.
- Baris boleh berakhir dengan `\n` atau `\r\n` (berkas dari Windows). Baris
  terakhir tidak harus punya ujung, dan `"a\n".baris()` berisi satu baris, bukan
  dua seperti `"a\n".pisah("\n")`.
- `baca_baris()` boleh berdiri sendiri, untuk menunggu Enter atau melewati
  baris judul.
- Keluaran selalu tampil sebelum program menunggu masukan, jadi
  `tulis("Nama: ")` lalu `baca_baris()` bekerja seperti yang diharapkan.
- Isinya byte apa adanya (tidak harus UTF-8). Satu baris atau satu berkas
  paling besar 1 GiB; berkas yang lebih besar dibaca baris demi baris lewat
  stdin.
- Di REPL, baris yang diketik sesudah `baca_baris()` menjadi jawabannya. Bila
  sesi perlu dipulihkan setelah galat, jawaban lama dipakai lagi: Anda tidak
  ditanya dua kali.

Contoh lengkapnya ada di `contoh/kas.ns`.

### 3.14 Menulis berkas dan argumen baris perintah

```
fungsi utama() {
    tetap a = argumen()                       // nusa salin.ns asal.txt tujuan.txt
    jika panjang(a) != 2 {
        cetak("pemakaian: <asal> <tujuan>")
        kembali
    }
    jika bisa_baca(a[1]) { cetak("{a[1]} sudah ada, ditimpa") }
    tulis_berkas(a[1], baca_berkas(a[0]))
    tambah_berkas("riwayat.txt", "{a[0]} ke {a[1]}\n")
}
```

| Fungsi | Hasil |
|---|---|
| `tulis_berkas(jalur, isi)` | buat berkas, atau **ganti seluruh isinya** |
| `tambah_berkas(jalur, isi)` | buat berkas, atau sambung di ujungnya |
| `bisa_tulis(jalur)` | benar bila berkas itu boleh ditulis, atau boleh dibuat di direktorinya |
| `argumen()` | `Daftar<teks>` berisi argumen program, tanpa nama programnya |

- Gagal menulis **selalu menghentikan program** dengan sebabnya (direktorinya
  tidak ditemukan, akses ditolak, ruang penyimpanan habis, ..), tidak pernah
  diam-diam. Izin bisa ditanyakan lebih dulu lewat `bisa_tulis`; penyimpanan
  yang penuh baru ketahuan saat menulis.
- Isinya ditulis apa adanya, tanpa baris baru tambahan. Tulis `"{s}\n"` untuk
  sebaris, atau `d.gabung("\n")` untuk `Daftar<teks>`.
- Begitu fungsinya selesai, isinya bisa langsung dibaca lagi: tidak ada berkas
  yang harus dibuka atau ditutup. Untuk ribuan potongan kecil, kumpulkan dulu
  dengan `isi += …` lalu tulis sekali; itu jauh lebih cepat.
- `tulis_berkas` mengosongkan isi lama lebih dulu. Bila penyimpanannya penuh di
  tengah jalan, isi lama itu sudah hilang; simpan salinannya bila penting.
- Di baris perintah, kata sesudah nama berkas adalah argumen program, juga
  bilangan negatif. Yang berawalan `-` lainnya ditulis sesudah `--`, supaya
  salah ketik opsi `nusa` tetap ketahuan. Biner hasil `nusa bangun` menerima
  argumennya langsung: `./salin asal.txt tujuan.txt`.
- Di REPL, sesi yang dipulihkan setelah galat tidak menulis berkas dua kali.

Contoh lengkapnya ada di `contoh/catatan.ns`: buku catatan yang tersimpan di
berkas.

### 3.15 Generik

Satu fungsi, struk, atau enumerasi dapat dipakai untuk banyak tipe. Tulis nama
parameter tipenya di dalam `<…>` sesudah nama deklarasi:

```
struk Kotak<T> { isi: T, label: teks }
enumerasi Mungkin<T> { Ada(T), Tidak }

fungsi terbesar<T>(d: &Daftar<T>) -> Mungkin<T> {
    jika d.panjang() == 0 { kembali Mungkin::Tidak }
    ubah m = d[0]
    untuk x dalam d { jika x > m { m = x } }
    kembali Mungkin::Ada(m)
}

fungsi jumlah<T>(d: [T]) -> T {
    ubah total: T = 0                             // 0 mengikuti T
    untuk x dalam d { total += x }
    kembali total
}

fungsi utama() {
    ubah d: Daftar<teks> = daftar()
    d.tambah("apel"); d.tambah("jeruk")
    cocok terbesar(&d) { kasus Ada(s) -> cetak(s), kasus Tidak -> cetak("kosong") }
    cetak(jumlah([1, 2, 3]), " ", jumlah([0.5, 0.25]))      // 6 0.75
    tetap k = Kotak { isi: 7, label: "tujuh" }              // Kotak<bil>
    tetap m: Mungkin<bil> = Mungkin::Tidak
}
```

- **Tipenya disimpulkan, tidak ditulis.** Yang dilihat ialah argumen, isi
  medan, atau muatannya, lalu tipe yang diharapkan di tempat itu. Bila
  keduanya tidak cukup (`tetap m = Mungkin::Tidak`), pesannya memberi contoh
  anotasi yang harus ditambahkan (`E0411`).
- **Tidak ada syarat yang harus ditulis.** Badannya boleh menyalin,
  membandingkan, menghitung, dan mencetak nilai bertipe `T`. Selebihnya
  (medan, indeks, metode) langsung ditolak di deklarasinya, walau fungsinya
  belum pernah dipanggil.
- **Setiap tipe yang dipakai diperiksa sendiri.** Bila `T` tidak mendukung
  sesuatu di badannya, galatnya muncul sekali, di panggilan yang Anda tulis:

  ```console
  $ nusa periksa titik.ns
  galat[E0412]: `maks` tidak dapat dipakai untuk `T` = `Titik`: operator `>` memerlukan dua nilai bertipe sama (angka, huruf, atau teks), bukan `Titik` dan `Titik`
    --> titik.ns:7:15
    |
  7 |     tetap m = maks(Titik { x: 1, y: 2 }, Titik { x: 3, y: 4 })
    |               ^^^^^
    bantuan: sebabnya di baris 3, di badan `maks`
  ```

- **Tanpa biaya saat jalan.** Kompiler membuat satu salinan khusus untuk
  setiap susunan tipe, dan salinan yang sama dipakai bersama, jadi kode
  mesinnya sama dengan fungsi yang ditulis tangan. Banyaknya salinan dibatasi
  (§7.1).
- `nusa bukti` membuktikan setiap salinan sendiri-sendiri, dan menyebut fungsi
  generik yang belum pernah dipanggil sebagai *dilewati*.
- `T` boleh diisi tipe apa saja yang memiliki nilainya, termasuk
  `Daftar<bil>` dan `Kotak<Mungkin<teks>>`, tetapi bukan pinjaman (`&T`) atau
  irisan. Badan yang menyalin nilai bertipe `T` tidak berlaku untuk `T` yang
  memuat `Daftar` (`E0412`).
- `jenis` tidak dapat menerima parameter tipe, tetapi boleh memberi nama pada
  isi yang sudah pasti: `jenis KotakBil = Kotak<bil>`.

Contoh lengkapnya ada di `contoh/wadah.ns`.

### 3.16 Fungsi sebagai nilai

Fungsi dapat diteruskan, disimpan, dan dikembalikan seperti nilai lain. Tulis
nama fungsinya, atau buat di tempat dengan `|parameter| isi`:

```
fungsi pakai(f: &fungsi(bil) -> bil, x: bil) -> bil { kembali f(f(x)) }
fungsi tambah_satu(x: bil) -> bil { kembali x + 1 }

fungsi utama() {
    cetak(pakai(tambah_satu, 5))              // 7
    tetap kali = 3
    cetak(pakai(|x| x * kali, 5))             // 45
    ubah total = 0
    setiap(&barang, |b| { total += b.harga }) // `total` di luar ikut berubah
}
```

Tipe parameternya menentukan apa yang boleh dilakukan closure dengan variabel
di luarnya:

| Tipe parameter | Closure boleh | Biaya |
|---|---|---|
| `&fungsi(A) -> B` | membaca variabel di luarnya | tanpa alokasi |
| `&ubah fungsi(A) -> B` | membaca dan mengubahnya di tempat | tanpa alokasi |
| `fungsi(A) -> B` | membaca salinannya sendiri; `Daftar` berpindah ke dalamnya | satu alokasi bila ada yang ditangkap |

Bentuk ketiga adalah yang dapat disimpan di variabel, medan, `Daftar`, atau
muatan varian, dan dikembalikan dari fungsi:

```
struk Aturan { nama: teks, potong: fungsi(bil) -> bil }

fungsi persen(p: bil) -> fungsi(bil) -> bil { kembali |x| x * p / 100 }

ubah aturan: Daftar<Aturan> = daftar()
aturan.tambah(Aturan { nama: "hemat", potong: persen(10) })
cetak(aturan[0].potong(5000))                 // 500
```

- Tipe parameter closure disimpulkan dari tempat pakainya. Bila tidak ada yang
  menentukannya, tulis sendiri: `tetap f = |x: bil| x * 2` (`E0414`).
- Isinya satu ekspresi atau blok `{ … }` yang nilainya ekspresi terakhirnya.
  `kembali` keluar dari closure-nya; `henti` dan `lanjut` tidak dapat
  menghentikan loop di luarnya. `_` menandai parameter yang tidak dipakai.
- Closure yang dipinjamkan mengikuti aturan pinjaman biasa. Selama panggilan
  itu, variabel yang diubahnya tidak dapat dipakai lewat jalan lain:
  `setiap(&d, |x| d.tambah(x))` ditolak dengan `E0333`.
- Closure yang disimpan mengambil nilai saat dibuat, jadi mengubah variabel
  aslinya sesudah itu tidak berpengaruh. Pinjaman tidak dapat ikut disimpan
  (`E0413`).
- `fungsi(…)` boleh disalin berapa kali pun; salinannya berbagi tangkapan yang
  sama dan tangkapan itu dibebaskan bersama pemakai terakhirnya. Fungsi tidak
  dapat dicetak atau dibandingkan (`E0415`).
- Closure tidak dapat memanggil dirinya sendiri lewat namanya; untuk rekursi
  pakai `fungsi` biasa.
- Argumen, medan struk, dan muatan varian dihitung menurut urutan ditulis,
  lalu closure di antaranya dibuat paling akhir.
- `(` di awal baris memulai pernyataan baru, bukan memanggil nilai di akhir
  baris sebelumnya.

Contoh lengkapnya ada di `contoh/diskon.ns`.

### 3.17 `Peta<K, V>` dan `Himpunan<T>`

`Peta` menyimpan nilai menurut kuncinya, `Himpunan` hanya kuncinya:

```
ubah umur: Peta<teks, bil> = peta()
umur["ani"] = 30                    // menambah, atau mengganti yang lama
umur["budi"] = 25
umur["ani"] += 1                    // mengubah di tempat
cetak(umur["ani"], umur.punya("cici"), panjang(umur))   // 31 salah 2
cetak(umur.ambil("cici", 0))        // 0: nilai bawaan bila kuncinya tidak ada
untuk nama, u dalam umur { cetak("{nama}: {u}") }
umur.hapus("ani")

ubah dilihat: Himpunan<bil> = himpunan()
dilihat.tambah(7)
jika !dilihat.punya(8) { dilihat.tambah(8) }
untuk x dalam dilihat { cetak(x) }
```

| Tulis | Arti |
|---|---|
| `p[k] = v` | simpan `v`; kunci baru ditambahkan di akhir urutan |
| `p[k]`, `&p[k]`, `&ubah p[k]`, `p[k].x = …`, `p[k] += …` | nilai yang sudah ada; bila kuncinya tidak ada, program berhenti (§6) |
| `p.punya(k)` | `log`: kuncinya ada? |
| `p.ambil(k, bawaan)` | salinan nilainya, atau `bawaan` |
| `p.hapus(k)` | buang; tidak berbuat apa-apa bila tidak ada |
| `p.keluarkan(k)` | buang dan ambil nilainya; berhenti bila tidak ada |
| `h.tambah(x)`, `h.punya(x)`, `h.hapus(x)` | untuk `Himpunan` |
| `panjang(p)`, `p == q` | banyaknya isi; kesamaan isinya tanpa melihat urutan |

- **Urutannya pasti**: isinya diulang menurut urutan ditambahkan, sama di
  penafsir dan di biner. Mengganti nilai tidak memindahkan kuncinya; menghapus
  lalu menambahkan lagi memindahkannya ke akhir. Untuk urutan lain, salin
  kuncinya ke `Daftar` lalu `urutkan`.
- Kuncinya boleh `teks`, `huruf`, `log`, bilangan bulat, serta larik, struk,
  dan enumerasi yang isinya hanya itu. `pecah`, `Daftar`, `Peta`, fungsi,
  pinjaman, dan tipe rekursif tidak dapat menjadi kunci (`E0203`).
- Nilainya boleh apa saja kecuali pinjaman, termasuk `Peta<K, Daftar<V>>` dan
  peta di dalam peta. Yang memuat wadah dilihat di tempatnya atau
  dipindahkan dengan `keluarkan`, seperti elemen `Daftar` (§3.8).
- Petanya sendiri berpindah seperti `Daftar` (§4), dan selama `untuk` ia hanya
  dapat dibaca. Untuk mengubahnya sambil mengulang, kumpulkan dulu kuncinya.
- `peta()` dan `himpunan()` memerlukan tipe dari anotasi, medan, atau parameter
  (`E0358`). Keduanya bukan kata kunci: fungsi buatan Anda yang bernama sama
  tetap dipakai.

Setiap operasi rata-rata berbiaya tetap untuk isi apa pun. Kunci hash-nya acak
di setiap proses (SipHash), jadi masukan dari luar tidak dapat disusun supaya
semuanya bertabrakan.

`untuk i, x dalam d` dengan dua nama juga berlaku untuk larik, irisan,
`Daftar`, dan `teks`: `i` letaknya, `x` isinya.

Contoh lengkapnya ada di `contoh/kamus.ns`.

---

## 4. Keamanan memori

Nusa tidak punya pointer mentah, `malloc`, atau aritmetika pointer di permukaan
bahasa. Yang ada hanya nilai, pinjaman, dan aturan pemilikannya:

1. **Kepemilikan tunggal.** `Daftar<T>`, `Peta<K, V>`, `Himpunan<T>`, dan nilai
   yang memuatnya hanya punya satu pemilik. Menyerahkannya ke fungsi lain berarti **memindahkan** (move) —
   pemilik lama tidak boleh dipakai lagi. `cetak`, `==`, dan `!=` hanya
   membaca, jadi tidak memindahkan. `teks` tidak berpindah: isinya tidak bisa
   berubah sehingga aman dipakai bersama (§3.9).
2. **Peminjaman.** `&ubah x` memberi akses eksklusif; `&x` memberi akses baca.
   Tidak boleh ada dua peminjaman eksklusif, atau eksklusif bersamaan dengan
   bersama. Pinjaman tidak boleh keluar dari fungsi (anti referensi menggantung).
   Karena fungsi tidak pernah mengembalikan pinjaman, pinjaman yang dibuat untuk
   argumen berakhir bersama panggilannya, dan `&ubah` argumen baru aktif setelah
   semua argumen dievaluasi (*dua fase*, seperti Rust):

   ```
   tambah(&ubah d, panjang(d))          // sah: `d` hanya dibaca sebelum diubah
   cetak(isi(&ubah d), " ", panjang(d)) // sah: pinjaman berakhir setelah `isi`
   f(&ubah d, &d)                       // ditolak: E0333, dua jalan ke `d`
   d.tambah(g(d))                       // ditolak: E0331, penerima dipindahkan
   d == isi(&ubah d)                    // ditolak: E0333, ruas kiri masih dibaca
   ```

   `&ubah` yang disimpan (`tetap r = &ubah d`, atau parameter `&ubah`) boleh
   diteruskan langsung ke fungsi; itu dicatat sebagai *pinjaman ulang*, jadi
   aturan yang sama berlaku: `f(r, r)`, `h(&r, r)`, dan `r[g(r)]` ditolak
   (E0333). `tetap q = r` dan `[r]` mengambil *nilai* di tempat yang ditunjuk
   `r` (§3.6), bukan pinjamannya; menyimpan pinjamannya sendiri di tempat kedua
   (`tetap q: &ubah T = r`) ditolak (E0370), dan `Daftar<&ubah T>` tidak
   diizinkan. Dengan begitu tidak pernah ada dua
   jalan tulis ke data yang sama, termasuk saat sebuah loop `untuk` sedang
   membaca penyangga daftar.

   Pinjaman dicatat **per medan**, jadi dua medan satu struk boleh dipakai
   bersamaan. Semua elemen satu larik atau daftar dihitung sebagai satu
   tempat:

   ```
   tukar(&ubah s.kiri, &ubah s.kanan)     // sah: medan berbeda
   untuk x dalam s.d { s.jumlah += x }    // sah: hanya `s.d` yang dipinjam
   untuk x dalam s.d { s.d.tambah(x) }    // ditolak: E0336
   tukar(&ubah a[0], &ubah a[1])          // ditolak: E0333
   ```

   Pinjaman yang disimpan di dalam nilai lain (`[&a, &b]`, `Daftar<&T>`,
   irisan) tetap dilacak: pemiliknya terkunci selama penyimpannya hidup.
   Closure yang diteruskan sebagai `&fungsi` atau `&ubah fungsi` dihitung
   meminjam semua variabel yang disebutnya selama panggilan itu, dan closure
   yang disimpan memiliki tangkapannya sendiri (§3.16).
3. **Pemeriksaan batas.** Setiap `a[i]` punya kewajiban `0 <= i < panjang(a)`.
   Bila terbukti oleh Z3, penjaga dibuang. Bila tidak, penjaga tetap ada dan
   menghentikan program dengan pesan jelas (bukan *undefined behaviour*).
4. **Pembebasan otomatis.** Pemilik `Daftar` atau `Peta` membebaskan memorinya di akhir
   cakupan — tepat sekali, tanpa *leak* dan tanpa `double free`. Pemindahan
   mengosongkan nilai sumber, sehingga pembebasan ganda mustahil. Semua yang
   dimiliki nilai itu ikut dibebaskan: `Daftar` di dalam `Daftar`, struk, dan
   larik, serta simpul tipe rekursif, sedalam apa pun, karena pembebasannya
   memakai antrean dan bukan rekursi. `teks` dibebaskan begitu pemakai
   terakhirnya selesai, termasuk teks sementara di tengah ekspresi.

Semua pelanggaran ditolak saat kompilasi dengan kode galat stabil. Satu salah
tulis dilaporkan sekali: pemakaian lain yang ikut rusak karenanya, dan sisa
baris yang sintaksnya salah, tidak menambah galat susulan.

```console
$ nusa periksa uji/tolak/pindah.ns
galat[E0320]: `d` sudah dipindahkan (move); nilai tidak boleh dipakai lagi
  --> uji/tolak/pindah.ns:8:19
```

| Kode | Arti |
|---|---|
| `E0123` | potongan `..=` tanpa batas akhir |
| `E0124` | `jika` sebagai nilai tanpa `lain` |
| `E0125` | tidak ada cabang `jika`/`cocok` yang menghasilkan nilai |
| `E0126` | pinjaman atas pinjaman (`&&T`) |
| `E0127` | bentuk yang tidak dapat menjadi pola `kasus` (rentang, `atau`, `pecah`, struk, …) |
| `E0131` | `untuk` dengan dua variabel atas sebuah rentang |
| `E0128` | parameter tipe di tempat yang tidak mungkin, misalnya `f<bil>(x)`, `jenis K<T>`, atau `<T: syarat>` |
| `E0203` | tipe yang tidak dikenal, atau yang tidak boleh ada di tempat itu: `Daftar` berisi irisan atau `&ubah`, kunci `Peta` yang tidak dapat dibandingkan dengan pasti, nilai di atas 8 MiB, … |
| `E0204` | tipe yang nilainya tidak pernah dapat dibuat karena memuat dirinya sendiri, atau alias `jenis` yang melingkar |
| `E0213` | `utama` punya parameter |
| `E0215` | nama atau modul yang rancu: ada di lebih dari satu modul yang diimpor utuh |
| `E0216` | modul tidak punya nama itu, atau namanya bukan jenis yang dimaksud |
| `E0217` | modul belum diimpor di berkas ini |
| `E0218` | nama yang diimpor bentrok dengan nama lain di berkas ini |
| `E0219` | nama ada di modul lain yang belum diimpor berkas ini |
| `E0306` | menulis ke variabel `tetap`, atau lewat pinjaman baca `&T` |
| `E0319` | bilangan tidak muat dalam tipenya, juga di pola |
| `E0320` | memakai nilai yang sudah dipindahkan |
| `E0327` | operasi pada tipe yang tidak cocok |
| `E0333` | peminjaman eksklusif ganda (termasuk pinjaman ulang `&ubah`) |
| `E0335` | indeks atau batas potongan bukan bilangan bulat |
| `E0336` | memakai atau mengubah tempat yang sedang dipinjam |
| `E0355` | argumen tidak cocok dengan tipe parameter |
| `E0358` | `daftar()`, `peta()`, atau `himpunan()` tanpa anotasi tipe |
| `E0370` | menyalin atau memindahkan pinjaman `&ubah` ke tempat lain, atau menyimpan pinjaman yang tidak terjamin hidup selama penyimpannya |
| `E0371` | mengembalikan pinjaman atau irisan non-parameter (referensi menggantung) |
| `E0372` | medan struk berisi pinjaman atau irisan |
| `E0373` | `[nilai; N]` atas nilai yang tidak dapat disalin |
| `E0377` | memindahkan isi dari pinjaman baca atau dari elemen, atau tidak mengisi lagi tempat `&ubah` yang isinya sudah diambil |
| `E0379` | `cocok` atas nilai yang tidak dapat dicocokkan (`pecah`, struk, larik, …) |
| `E0380` | varian yang tidak ada di enumerasinya |
| `E0381` | `kasus` yang tidak pernah tercapai |
| `E0382` | `cocok` belum menangani semua kemungkinan |
| `E0386` | muatan varian berupa pinjaman, irisan, atau `kosong` |
| `E0387` | jumlah muatan tidak sesuai saat varian dibangun |
| `E0388` | varian tanpa muatan diberi muatan |
| `E0390` | jumlah pola di `kasus Varian(…)` tidak sama dengan jumlah muatannya |
| `E0394` | memotong (`x[a..b]`) nilai yang bukan `teks` |
| `E0395` | pesan `tegas` bukan `teks` |
| `E0396` | metode teks (`cari`, `pisah`, `gabung`, …) dipanggil pada tipe lain |
| `E0397` | jumlah argumen metode teks salah |
| `E0398` | argumen metode teks bukan `teks` atau `huruf` |
| `E0399` | `perlu`, `jamin`, `susut`, `invarian`, atau isi `lemma` menyentuh papan ketik, berkas, atau argumen, atau memanggil `gagal` |
| `E0400` | satu cabang `jika`/`cocok` tidak menghasilkan nilai |
| `E0401` | cabang-cabang `jika`/`cocok` bertipe beda |
| `E0402` | cabang `jika`/`cocok` menghasilkan pinjaman |
| `E0403` | `kembali`/`henti`/`lanjut` dari tengah ekspresi yang belum selesai |
| `E0404` | memanggil `luar fungsi`, yang belum didukung |
| `E0405` | pola yang jenisnya lain dari nilainya, atau yang cocok dengan apa saja di tempat `lainnya` |
| `E0406` | pola-pola satu `cocok` terlalu saling tumpang tindih |
| `E0407` | banyaknya isi `<…>` tidak sama dengan parameter tipenya |
| `E0408` | nama tipe generik beserta isinya lebih dari 512 huruf |
| `E0409` | salinan generik terlalu banyak untuk program sepanjang itu |
| `E0410` | parameter tipe yang tidak dipakai |
| `E0411` | parameter tipe yang tidak dapat disimpulkan |
| `E0412` | badan fungsi atau tipe generik tidak berlaku untuk tipe yang diminta |
| `E0413` | closure yang disimpan menangkap pinjaman |
| `E0414` | tipe parameter closure tidak dapat disimpulkan |
| `E0415` | membandingkan fungsi, atau nilai yang memuatnya |
| `E0416` | `urutkan()` tanpa pembanding atas elemen yang tidak punya urutan |
| `E0129` | klausa kontrak di tempat yang salah, mis. dua `susut` atau `lemma` yang punya hasil |
| `E0417` | lemma dipakai sebagai nilai |
| `E0418` | pernyataan yang tidak berlaku di dalam `lemma`, mis. loop atau `cetak` |
| `E0419` | `susut` bukan bilangan bulat |
| `E0420` | kunci `Peta`/`Himpunan`, atau nilai bawaan `ambil`, bertipe lain |
| `E0421` | `p.ambil(k, bawaan)` atas nilai yang tidak dapat disalin |
| `E0422` | `lama(…)` di luar `jamin`, `invarian`, dan argumen lemma, atau isinya bukan nama parameter `&ubah` |
| `E0423` | kontrak atau lemma mengubah sesuatu: `&ubah x`, fungsi yang menerima `&ubah`, atau metode seperti `tambah` |
| `E0211` | ada jalur yang tidak mengembalikan nilai |

### 4.1 Contoh: peminjaman eksklusif

```
ubah d: Daftar<bil> = daftar();
tetap p = &ubah d
tambah(&ubah d, 1)      // ditolak: E0333 (p masih meminjam)
```

```
fungsi jumlahkan(d: Daftar<bil>) -> bil { … }   // mengambil alih kepemilikan

ubah d: Daftar<bil> = daftar();
tambah(&ubah d, 1)
cetak(jumlahkan(d))     // d dipindahkan ke fungsi
cetak(panjang(d))       // ditolak: E0320
```

---

## 5. Verifikasi formal

### 5.1 Cara kerja

Setiap fungsi yang tipenya dapat dimodelkan (bilangan bulat, `log`, `teks`,
larik, irisan, struk, dan enumerasi, juga yang rekursif) diterjemahkan menjadi
**kondisi verifikasi** (VC) dalam SMT-LIB2:

* parameter menjadi simbol dengan batas domain tipe (`i64::MIN ≤ x ≤ i64::MAX`,
  `0 ≤ len ≤ i64::MAX`); nilai lokal yang di-*havoc* juga dibatasi domain tipenya;
* `perlu` menjadi asumsi;
* setiap operasi berisiko menjadi **kewajiban**: `-2^63 ≤ a+b ≤ 2^63-1`,
  `b ≠ 0`, `¬(a = MIN ∧ b = -1)` untuk `/` dan `%` bertanda,
  `0 ≤ i < panjang(a)` (juga untuk indeks `teks`), dan
  `0 ≤ a ≤ b ≤ panjang(s)` untuk potongan `s[a..b]`, dan "isinya bilangan yang
  muat" untuk `s sebagai bil`;
* `teks` dimodelkan lewat **panjangnya** — `panjang(s + t)` diketahui sebagai
  jumlah keduanya, `panjang(s[a..b])` sebagai `b - a`, dan `s.cari(q)` sebagai
  `-1` atau letak yang masih memuat `q` — serta **nilai bilangannya**, yang
  diketahui lewat `bisa_bil`, literal, dan `n sebagai teks`. Isi selebihnya
  tidak dimodelkan;
* struk dan enumerasi dimodelkan **sampai ke isinya**: medan, varian, dan
  muatannya masing-masing punya nilai sendiri, jadi mengubah `p.x` tidak
  menghapus yang diketahui tentang `p.y`, dan `a == b` berarti semua isinya
  sama;
* nilai yang **tidak dimodelkan** (`pecah`, isi teks, isi `Daftar` dan `Peta`,
  hasil bawaan koleksi, semua yang dibaca dari papan ketik, berkas, atau argumen)
  menjadi simbol segar tanpa batasan selain rentang
  tipenya — tidak pernah diganti konstanta seperti `0`, sehingga verifier
  tidak dapat "membuktikan" sesuatu yang bergantung pada isinya;
  operasi yang belum dimodelkan sama sekali (mis. `sisip`, `hapus`,
  `keluarkan`, dan `tukar` pada `Daftar`, atau membaca `p[k]`) membuat fungsinya
  dilaporkan *dilewati*;
* parameter `&T` dimodelkan seperti nilainya, dan parameter `x: &ubah T` seperti
  variabel berisi nilai itu yang dapat berubah; `lama(x)` adalah isi awalnya;
* `tetap r = &ubah x.y` adalah **nama lain** untuk `x.y`: yang ditulis lewat `r`
  langsung diketahui di `x`, dan sebaliknya bagian lain dari `x` tetap diketahui.
  Begitu pula ikatan di `cocok &ubah x`. Pinjaman yang disimpan di dalam nilai
  lain (mis. `[&ubah a, &ubah b]`) atau lebih dari 128 lapis dalamnya tidak
  dilacak: isi tempat asalnya menjadi simbol segar sejak dipinjam;
* `f(&ubah x)` mengganti isi `x` dengan simbol segar yang hanya diketahui lewat
  `jamin` milik `f`; bila yang dipinjam satu medan atau elemen, hanya bagian itu.
  Jadi yang tidak disebut di `jamin` dianggap mungkin berubah;
* sisi kanan `dan`/`atau` diperlakukan sebagai cabang: kewajibannya boleh
  memakai sisi kiri (`i < panjang(a) dan a[i] > 0`), dan faktanya tidak
  bocor ke luar;
* `jika`/`selain` memecah jalur (nilai digabung dengan `ite`), juga saat
  dipakai sebagai nilai: efek cabangnya berlaku sesudahnya, dan cabang yang
  berakhir `gagal`/`kembali` tidak ikut digabung;
* `cocok` memecah jalur per kasus: di dalam `kasus Satu(n)`, nilainya diketahui
  bervarian `Satu` dengan muatan `n`, dan kasus-kasus sebelumnya diketahui
  tidak cocok;
* loop rentang/koleksi dengan batas atau panjang tetap yang kecil dibuka per
  iterasi agar bukti luber dan indeks tidak kehilangan nilai awal; loop lain,
  dan setiap loop yang punya **invarian**, dibuktikan dengan induksi: invarian
  harus berlaku saat masuk dan dipertahankan oleh badannya, lalu diandaikan
  sesudahnya. Di `untuk i dalam a..b`, invarian boleh menyebut `i`; di akhir
  loop `i` bernilai `b` (`b + 1` untuk `a..=b`), atau `a` bila rentangnya
  kosong;
* `kembali` memeriksa `jamin` (dengan `hasil` = nilai kembali, dan nama
  parameter = parameternya, walau di sana sudah dibayangi);
* pemanggilan fungsi memeriksa `perlu`-nya dan **mengandaikan** `jamin`-nya,
  apa pun tipe hasilnya, tanpa melihat badannya — jadi verifikasi tetap modular.

Sebelum bertanya ke Z3, **analisis interval** menghitung rentang tiap nilai
bulat (dipersempit oleh `perlu`, kondisi `jika`/`selama`, dan batas loop
rentang). Kewajiban yang sudah pasti dari interval — `i` di `0..3` untuk
larik berpanjang 3, `k + 1` setelah `perlu k < 100`, pembagi positif — langsung
*terbukti* tanpa memanggil Z3. Ini membuat ratusan `jika` berurutan selesai
dalam milidetik alih-alih menit.

Untuk sisa kewajiban, Nusa menanyakan `(assert (not (=> (and asumsi…) tugas)))`
ke Z3:

* `unsat` → **terbukti** (tidak ada jalan melanggar),
* `sat` → **tak terbukti**, disertai contoh penyangkal dari model Z3,
* `timeout` atau anggaran waktu habis → **tidak diketahui**.

Ekspresi spesifikasi (`perlu`, `jamin`, `invarian`) diperlakukan sebagai
**aritmetika matematis** (tanpa pembungkusan), sehingga kontrak tidak pernah
"meluap" saat dibuktikan.

Kontrak hanya **melihat** nilainya, tidak pernah memindahkannya. Karena itu satu
nilai boleh disebut berkali-kali, dan nilai sementara boleh dipinjam di sana:

```
enumerasi Status { Baru, Dibayar(bil), Batal }
struk Pesanan { nomor: bil, harga: bil, status: Status }

fungsi bayar(p: Pesanan, uang: bil) -> Pesanan
    jamin hasil == p
        atau hasil == Pesanan { nomor: p.nomor, harga: p.harga, status: Status::Dibayar(uang) }
{
    jika p.status != Status::Baru atau uang < p.harga { kembali p }
    ubah baru = p
    baru.status = Status::Dibayar(uang)
    kembali baru
}

fungsi kembalian(p: &Pesanan) -> bil
    perlu p.harga >= 0
    jamin cocok p.status {
        kasus Dibayar(uang) { hasil >= 0 dan (uang < p.harga atau p.harga + hasil == uang) }
        lainnya { hasil == 0 }
    }
{ … }
```

### 5.2 Fungsi di dalam kontrak, induksi, dan lemma

Kontrak boleh memanggil fungsi lain. Fungsi yang sederhana menjadi **definisi**
matematis, dan fungsi yang cepat dijamin sama dengannya:

```
fungsi fib(n: bil) -> bil
    perlu n >= 0 dan n <= 80
{
    jika n < 2 { kembali n }
    kembali fib(n - 1) + fib(n - 2)
}

fungsi fib_cepat(n: bil) -> bil
    perlu n >= 0 dan n <= 80
    jamin hasil == fib(n)
{
    jika n == 0 { kembali 0 }
    ubah lalu = 0
    ubah kini = 1
    untuk i dalam 1..n
        invarian lalu == fib(i - 1)
        invarian kini == fib(i)
    {
        tetap baru = lalu + kini
        lalu = kini
        kini = baru
    }
    kembali kini
}
```

**Induksi** berjalan sendiri: saat membuktikan `jamin` sebuah fungsi rekursif,
`jamin` panggilan rekursifnya boleh dipakai, asalkan ukurannya terbukti
mengecil dan tidak negatif. Biasanya ukuran itu satu parameter dan ditemukan
sendiri, jadi ini terbukti tanpa anotasi tambahan:

```
fungsi jumlah(n: bil) -> bil
    perlu n >= 0 dan n <= 1000000
    jamin hasil == n * (n + 1) / 2
{
    jika n == 0 { kembali 0 }
    kembali n + jumlah(n - 1)
}
```

Bila bukan, tulis ukurannya dengan `susut`: `susut panjang(a) - i` untuk indeks
yang naik, atau beberapa ukuran seperti `susut m, n` yang dibandingkan dari
kiri.

Untuk nilai bertipe rekursif, ukurannya adalah nilai itu sendiri: anak sebuah
pohon selalu lebih kecil daripada pohonnya, jadi `cermin(kiri)` di bawah ini
boleh memakai `jamin`-nya:

```
enumerasi Pohon { Daun, Cabang(Pohon, bil, Pohon) }

fungsi cermin(p: &Pohon) -> Pohon
    jamin tinggi(&hasil) == tinggi(p)
{
    kembali cocok p {
        kasus Daun { Pohon::Daun }
        kasus Cabang(kiri, n, kanan) { Pohon::Cabang(cermin(kanan), n, cermin(kiri)) }
    }
}
```

**Lemma** adalah pernyataan yang dibuktikan sekali, lalu dipakai di mana saja
dengan memanggilnya. Isinya hanya petunjuk pembuktian: `jika`, `cocok`, `tetap`,
`tegas` sebagai langkah antara, dan pemanggilan lemma. Memanggil dirinya sendiri dengan
ukuran yang lebih kecil berarti memakai hipotesis induksi; untuk satu ukuran
`susut n`, hipotesis itu sudah diandaikan sendiri, jadi isinya sering kosong:

```
lemma lebih_besar(n: bil)
    perlu n >= 0 dan n <= 62
    jamin pangkat2(n) > n
    susut n
{ }

fungsi ruang(bit: bil) -> bil
    perlu bit >= 0 dan bit <= 62
    jamin hasil >= 0
{
    lebih_besar(bit)
    kembali pangkat2(bit) - bit - 1
}
```

Lemma tentang pohon memanggil dirinya untuk setiap anak:

```
lemma cermin_dua_kali(p: &Pohon)
    jamin cermin(&cermin(p)) == p
{
    cocok p {
        kasus Cabang(kiri, _, kanan) {
            cermin_dua_kali(kiri)
            cermin_dua_kali(kanan)
        }
        lainnya { }
    }
}
```

Lemma tidak pernah dijalankan, termasuk argumennya: tidak ada yang tersisa di
biner maupun di penafsir, dan nilai yang diberikan kepadanya tidak berpindah.
Contoh lengkapnya ada di `contoh/induksi.ns` dan `contoh/bentuk.ns`.

Yang perlu diketahui saat membaca laporannya:

* **Modular.** `[ok]` sebuah fungsi berlaku asalkan fungsi dan lemma yang
  dipakainya juga `[ok]`. Karena itu `--bebas-jaga` menuntut semuanya terbukti.
* **Selesai atau tidak.** Fungsi yang dipakai di dalam kontrak wajib terbukti
  selalu selesai. Untuk fungsi rekursif lain tanpa `susut`, `[ok]` berarti
  hasilnya benar *bila* ia selesai; tulis `susut` agar itu ikut dibuktikan.
* **Definisi** hanya boleh berisi `tetap`, `jika`, `cocok`, `kembali`, `tegas`,
  dan panggilan ke definisi lain, dengan parameter dan hasil bilangan bulat,
  `log`, `teks`, struk, atau enumerasi (parameternya juga boleh larik, irisan,
  atau `&T`). Fungsi lain — berloop,
  memakai `ubah`, atau mengembalikan larik — tidak diketahui apa-apanya di dalam
  kontrak, termasuk `jamin`-nya, karena belum tentu selesai. Jadi sebutlah versi
  definisinya, seperti `fib` di atas. Bila sebuah bukti gagal karena ini,
  laporannya menyebutkan fungsi mana dan sebabnya.
* **Kontrak yang berputar ditolak.** Lemma tidak dapat membuktikan dirinya
  sendiri tanpa ukuran yang mengecil, dan `jamin` fungsi yang dapat berakhir
  dengan `gagal` tidak dipakai sebagai fakta di dalam kontrak.

### 5.3 Apa yang dibuktikan pada contoh `contoh/pencarian.ns`

```console
$ nusa bukti contoh/pencarian.ns
verifikasi formal Nusa (SMT-LIB2 + Z3)
  [ok] cari
          terbukti  baris 11   tidak luber pada `-`
          terbukti  baris 15   tidak luber pada `+`
          terbukti  baris 12   invarian berlaku saat masuk loop
          …
          terbukti  baris 22   indeks dalam batas (0 <= i < a_1_len)
  [ok] terurut
  …
ringkasan: 34 tugas, 34 terbukti, 0 tak terbukti, 0 tidak diketahui, 0 fungsi dilewati
```

Artinya: untuk **semua** panjang larik `1 ≤ len ≤ 10^6` dan **semua** isi
larik, pencarian biner tidak pernah membaca di luar batas, tidak pernah
meluap, dan memenuhi `-1 ≤ hasil < panjang(a)`.

Bila kewajiban tidak terbukti — misalnya karena kontrak kurang kuat —
laporannya jujur dan menyertakan contoh penyangkal:

```console
$ nusa bukti contoh/jaga.ns
  [!!] ambil_bebas
          TAK TERBUKTI baris 3    indeks dalam batas (0 <= i < a_1_len)
                    contoh penyangkal: a_1_len = 0  i_1 = -1
```

### 5.4 `--bebas-jaga`: menghapus penjaga hanya bila aman

```console
$ nusa bangun contoh/jaga.ns -o jaga --bebas-jaga
nusa: `--bebas-jaga` ditolak: masih ada tugas yang belum terbukti
```

Ini model **gagal-aman**: pemeriksaan runtime hanya boleh dibuang jika
pembuktian formal berhasil untuk seluruh program. Untuk kode yang terbukti,
biayanya nol.

---

## 6. Penjaga runtime

| Situasi | Tanpa bukti | Dengan bukti |
|---|---|---|
| `a[i]` di luar batas | `Nusa: indeks di luar batas pada baris 3`, keluar kode 1 | penjaga dihapus |
| `a + b` luber | `Nusa: luber bilangan (overflow)` | penjaga dihapus |
| `a / 0` | `Nusa: pembagian dengan nol` | penjaga dihapus |
| `s[a..b]` di luar teks | `Nusa: potongan teks di luar batas pada baris 3` | penjaga tetap ada |
| `p[k]` atau `p.keluarkan(k)` tanpa kuncinya | `Nusa: kunci tidak ada di peta pada baris 3` | penjaga tetap ada |
| `s sebagai bil`, `s` bukan angka | `Nusa: teks bukan bilangan pada baris 3` | penjaga tetap ada |
| `baca_baris()` saat masukan habis | `Nusa: masukan habis pada baris 3` | penjaga tetap ada |
| `baca_berkas(j)` gagal | ``Nusa: berkas `data.txt` tidak bisa dibaca (tidak ditemukan) pada baris 3`` | penjaga tetap ada |
| `tulis_berkas(j, s)` gagal | ``Nusa: berkas `x/hasil.txt` tidak bisa ditulis (direktorinya tidak ditemukan) pada baris 3`` | penjaga tetap ada |
| `x << n`, `n` di luar lebar | `Nusa: geser tidak sah` | penjaga dihapus |
| `x sebagai T` tidak muat (termasuk negatif ke `nat`, NaN ke bulat) | `Nusa: luber bilangan (overflow)` | penjaga dihapus |
| `tegas salah` | ``Nusa: `tegas` gagal pada baris N: <pesan>`` | — |
| `gagal("…")` | `Nusa: <pesan>` | — |
| rekursi tak berujung | `Nusa: rekursi terlalu dalam` (penafsir dan biner) | — |

Penjaga memakai `llvm.sadd.with.overflow` / `icmp`, bukan trap perangkat
keras, sehingga pesan galat konsisten dan portabel. Keluaran yang sudah
dicetak selalu disiram ke stdout sebelum pesan galat. `pecah` dicetak seperti
`%g` di C, dan NaN selalu tampil sebagai `nan` (tanda bit NaN bergantung pada
perangkat keras, jadi tidak dibiarkan bocor).

---

## 7. Kinerja dan ukuran

Tolok ukur `bench/prima.ns` (hitung bilangan prima < 200.000, percobaan
bagi) di mesin yang sama:

| Mode | Waktu | Keterangan |
|---|---|---|
| **Nusa dikompilasi** (`nusa bangun`, `opt` + `llc -O2`) | **20,7 ms** | penjaga batas & luber tetap aktif di `prima(k)` |
| C (`cc -O2`) | 20,1 ms | tanpa pemeriksaan apa pun |
| **Nusa ditafsirkan** (`nusa jalan`) | **238 ms** | dulu 5,5 s (penafsir pohon), kini ±23× lebih cepat |
| Python 3 | 336 ms | — |

(Waktu terbaik dari 5 kali jalan, mesin yang sama, termasuk waktu mulai proses.)

Kode Nusa yang dikompilasi berjalan **setara C** — keduanya turun ke mesin
lewat LLVM — dan ±15× lebih cepat daripada Python untuk beban ini. Penafsir
kini **lebih cepat daripada Python** walau semua penjaga tetap menyala, berkat:

* AST diturunkan **sekali** ke kode berslot (`tafsir/turun.rs`): nama
  variabel menjadi indeks slot, panggilan menjadi indeks fungsi, tipe bulat
  menjadi deskriptor lebar/tanda yang sudah dihitung;
* nilai disimpan langsung di tumpukan bingkai; sel bersama hanya dibuat bila
  identitas variabel memang dibutuhkan (`&x`, argumen rujukan);
* jalur cepat bilangan bulat yang membaca operand daun di tempat, galat
  sebesar satu penunjuk (`Hasil<i64>` muat di dua register), dan keluaran
  bertampung.

Penafsir berjalan di utas bertumpukan besar (1 GiB, turun ke 256/32 MiB bila
ditolak sistem) dengan penjaga anggaran tumpukan, sehingga rekursi dalam
(ratusan ribu tingkat) berjalan, sedangkan rekursi tak berujung berhenti
rapi dengan `rekursi terlalu dalam` alih-alih *stack overflow*. Biner
memakai cara yang sama: program berjalan di tumpukan 256 MiB sendiri (dipetakan
malas), hanya fungsi yang ikut siklus panggilan yang memeriksa sisa tumpukan
(satu perbandingan), dan bingkai raksasa yang melewati batas mengenai halaman
penjaga yang dilaporkan dengan pesan yang sama.

Biner menyimpan larik/struk berisi lebih dari 8 skalar **di memori**: membaca
satu elemen tidak menyalin seluruhnya, argumen nilai diteruskan lewat alamat,
dan literal konstan menjadi data statis.

Ukuran:

| Artefak | Ukuran |
|---|---|
| kompiler+penafsir `nusa` (release, tanpa dependensi luar) | 2,7 MB |
| biner "halo dunia" (tanpa `strip`) | 17,2 KB |
| biner tolok ukur prima | 17,4 KB |
| runtime C (sumber) | ±1.550 baris |
| total sumber kompiler + penafsir | ±40.850 baris Rust |

Waktu kompilasi `contoh/pencarian.ns` (parse → tipe → IR → llc → tautan):
±50 ms; objek runtime C dirakit sekali lalu di-cache. Pembuktian 34
kewajiban SMT: ±0,7 detik.

Memori: biner Nusa tidak membawa *runtime* bahasa (tanpa GC, tanpa mesin
virtual); penggunaan memori hanya milik program itu sendiri + libc. Mode
`nusa jalan` memakai memori proses kompiler (beberapa MB) dan tidak
menghasilkan berkas apa pun.
`Daftar<T>` tumbuh 4 → 8 → 16 … sehingga alokasi ulang jarang terjadi.

`Peta` setara `HashMap` milik Rust: 5 juta penyimpanan dan 5 juta pembacaan
acak pada sejuta kunci `bil` selesai dalam ±0,9 detik (Rust ±0,8 detik), dan
40 juta operasi pada seribu kunci dalam ±0,4 detik (sama). Beban yang pertama
memakan ±3,2 detik di penafsir dan ±3,4 detik di Python 3.

### 7.1 Tahan terhadap masukan patologis

Setiap tahap kompilator berjalan dalam waktu dan memori **linear** (atau
hampir linear) terhadap ukuran program, termasuk untuk masukan yang sengaja
dibuat jahat. Bila sebuah konstruksi secara inheren mahal, Nusa menolaknya
dengan batas yang jelas alih-alih macet atau kehabisan tumpukan:

| Konstruksi | Perlakuan |
|---|---|
| sarang blok/ekspresi/tipe/pola | maks. 64 tingkat (`E0115`) |
| pola yang saling tumpang tindih di banyak muatan | kelengkapannya secara umum eksponensial, jadi pohon keputusannya beranggaran 32 langkah per pola ditambah 65.536 per `cocok` dan paling banyak sejuta per program (`E0406`): 24 kasus atas 24 muatan `log` yang saling bersilang masih diterima (terbangun ±0,4 detik), yang lebih rumit ditolak dalam ±10 ms |
| ribuan `kasus` | 40.000 pola angka diperiksa dalam ±0,1 detik; 20.000 pola teks menjadi satu tabel dengan pencarian biner (`llc` ±0,7 detik, bukan ±6 detik) |
| rantai `selain jika` | maks. 1000 cabang (`E0115`), juga sebagai nilai: setiap cabang menulis langsung ke tujuan akhirnya, jadi rantainya tidak menyalin berulang |
| ekspresi biner yang sangat panjang (`1 + 1 + …`) | tinggi pohon maks. 1000 (`E0121`) |
| rantai akses (`a.b[0].c…`, `x sebagai …`) | maks. 256 langkah (`E0122`) |
| salinan generik | dibuat sekali per susunan tipe, dan 40.000 tipe berbeda diperiksa dalam ±1,2 detik. Banyaknya salinan paling besar 16 kali ukuran programnya ditambah 100.000 simpul (`E0409`), dan nama tipe paling panjang 512 huruf (`E0408`), jadi fungsi yang terus memanggil dirinya dengan tipe baru ditolak dalam ±0,15 detik |
| pinjaman hidup bersamaan pada satu akar | maks. 256 (`E0392`) |
| medan yang dipindahkan satu per satu dari satu akar | maks. 256 (`E0393`) |
| tempat `&ubah` yang isinya sedang dipindahkan serentak | maks. 256 (`E0393`) |
| modul | paling banyak 511 berkas selain berkas utama; mencari nama tidak memindai modul atau nama lain: 400 modul yang saling mengimpor semuanya dengan 60.000 deklarasi diperiksa dalam ±0,9 detik |
| rantai alias `jenis` | linear, 100.000 alias berantai ±0,3 detik; hasilnya paling dalam 64 tingkat (`E0115`), dan yang melingkar ditolak (`E0204`) |
| diagnostik | dicetak paling banyak 100, sisanya diringkas; saran "mungkin maksud Anda" hanya untuk 64 galat pertama dan nama ≤ 64 karakter |
| struk/enumerasi besar, struk bersarang berbentuk DAG | sifat dan ukuran tipe dimemo; IR memakai satu fungsi bantu `@nusa.lepas.S`/`@nusa.sama.S` per struk atau enumerasi sehingga ukurannya tidak berlipat |
| tipe yang saling memuat | siklusnya dicari sekali dengan Tarjan: 40.000 tipe dalam satu lingkaran diperiksa dalam ±0,5 detik |
| struktur yang sangat dalam | `==` dan pembebasan memakai antrean, bukan rekursi: dua senarai sejuta simpul dibuat, dibandingkan, dan dibebaskan dalam ±0,1 detik di biner dan ±0,6 detik di penafsir. Menyentuh simpul yang dalam tidak menelusuri ulang jalurnya dari akar |
| suku SMT | suku lebih dari 256 karakter diikat ke konstanta segar; loop dibuka paling banyak 64 iterasi dengan anggaran 256 per fungsi |
| nilai larik, struk, atau enumerasi | maks. 8 MiB (`E0203`); IR untuk `[nilai; N]` berukuran tetap, tidak sebanding dengan `N` |
| closure | biaya membuatnya sebanding dengan banyaknya variabel yang ditangkap, dan memanggilnya tidak bergantung pada itu; satu closure yang menangkap 32.000 variabel diperiksa dan ditafsirkan dalam ±0,5 detik, dan menjadi IR dalam ±1,1 detik |
| `urutkan` | gabung dari bawah: paling banyak n·(⌈log₂ n⌉ + 1) perbandingan untuk isi dan pembanding apa pun, dan isi yang sudah terurut hanya ±n |
| rantai closure yang saling menangkap | dibebaskan lewat antrean: sejuta mata rantai tanpa rekursi |
| `Peta` dan `Himpunan` | rata-rata tetap per operasi: kunci hash acak per proses, dan lubang bekas hapusan dilewati sekali langkah, jadi 400.000 kali mengambil lalu membuang isi pertama selesai dalam ±0,06 detik di biner dan ±0,2 detik di penafsir. Mengulang peta yang hampir kosong tidak bergantung pada ukuran terbesarnya |
| `teks` yang dibangun sedikit demi sedikit | penyangganya tumbuh dua kali lipat di kedua ujung: sejuta `s += "x"` atau `s = "(" + s + ")"` di bawah 0,1 detik di penafsir dan 0,03 detik di biner; potongan tidak menyalin |
| `cari`, `pisah`, `ganti`, `gabung`, `teks sebagai bil` | linear untuk isi apa pun (pencarian dua arah Crochemore–Perrin); teks 8 MB selesai di bawah 0,5 detik di kedua mesin |
| membaca masukan | linear terhadap byte yang dibaca; 3 juta baris dijumlahkan dalam ±0,1 detik di biner dan ±0,7 detik di penafsir. Berkas tanpa ujung seperti `/dev/zero` berhenti di batas 1 GiB |
| menulis berkas, `argumen()` | linear terhadap byte yang ditulis atau panjang argumennya |
| teks literal penuh `{` atau `"` | sarang interpolasi maks. 8 tingkat, jadi lexer tetap linear |
| definisi dan lemma di `nusa bukti` | isi sebuah definisi dibuka paling banyak sekali per panggilan yang disebut; definisi di dalamnya berjatah 512 simpul per panggilan dan 16.384 per fungsi, jadi rantai panjang dan definisi yang bercabang dua di setiap lapis tidak meledak |
| Z3 | 60 detik per fungsi dan anggaran total `NUSA_BUKTI_DETIK` (bawaan 300 detik); setelah habis, sisa kewajiban dilaporkan *tidak diketahui* |
| `opt`/`llc` (super-linear terhadap ukuran satu fungsi) | IR di atas 512 KB hanya melewati pass linear per fungsi; fungsi di atas 30.000 baris IR atau 3.000 blok diturunkan tanpa optimasi (`optnone`); blok lurus dipecah setiap 64 panggilan |
| program yang sedang berjalan | akses medan/elemen tidak menyalin wadahnya, begitu pula `x = jika k { x } lain { … }` (penafsir dan biner); `cocok` memakai tabel/`switch` dan melihat muatan besar tanpa menyalinnya; `Daftar` tumbuh dua kali lipat |
| sesi REPL | setiap masukan hanya *memeriksa* ulang riwayat (±0,5 ms per masukan pada sesi 800 masukan), tidak menjalankannya lagi |

Kode Nusa sendiri tentu tetap bisa ditulis dengan algoritme kuadratik; yang
dijamin di sini ialah bahasa dan alatnya tidak menambahkan biaya tersembunyi.

Contoh angka di mesin pengembangan: literal larik 20.000 elemen dari 15 detik
menjadi ±40 ms saat `bangun`; 4.000 `jika` dalam satu fungsi dari lebih dari
semenit menjadi ±1,7 detik; 20.000 nama salah ketik diperiksa dalam
±0,05 detik; struk 16.000 medan dari 29 detik menjadi ±0,5 detik; struk
bersarang sedalam 25 dari 4,3 detik menjadi 4 ms (IR dari 15,7 MB menjadi
8 KB); 400 `jika` berurutan di `nusa bukti` dari 93 detik menjadi ±10 ms.
Uji `tests/skala.rs` mengunci semua batas ini dengan tenggat waktu.

Variabel lokal hidup di tumpukan 256 MiB milik program. Fungsi yang seluruh
variabel lariknya melebihi itu berhenti dengan pesan yang sama dengan rekursi
terlalu dalam, bukan dengan kerusakan memori.

---

## 8. Arsitektur

Nusa adalah crate pustaka (`nusa`) dengan biner tipis di atasnya, sehingga
setiap tahap bisa dipakai dan diuji langsung dari Rust.

| Modul | Isi | Baris |
|---|---|---|
| `src/sintaks/` | `lex.rs` (lexer, kata kunci Indonesia), `ast.rs`, `salin.rs` (penyalin deklarasi generik), `urai/` (pengurai presedensi dengan batas kedalaman: `deklarasi`, `pernyataan`, `pola`, `ekspresi`, `interpolasi`) | ±5.250 |
| `src/ruang.rs` | ruang nama per berkas: impor, alias, penggabungan modul menjadi satu program | ±1.540 |
| `src/analisis/` | pemeriksa semantik: `deklarasi` (aturan tipe), `rekursif` (tipe yang memuat dirinya), `alur`, `kepemilikan` (pindah, pinjaman, tempat), `pernyataan`, `ekspresi`, `percabangan` (`jika`/`cocok` sebagai nilai), `pola` (pohon keputusan `cocok`), `panggilan` (dua fase, pinjaman ulang), `generik` (penyimpulan tipe, salinan per tipe, anggarannya), `closure` (tangkapan, tipe parameter), `kontrak` (`perlu`/`jamin`/`susut` dan `lemma`), `peta` (aturan kunci dan metodenya) | ±10.340 |
| `src/tafsir/` | `turun.rs` (AST → kode berslot), `kode.rs`, `nilai.rs`, `teks.rs` (penyangga teks), `sistem.rs` (papan ketik, berkas, argumen), `peta.rs` (tabel hash berurutan), `sajian.rs` (keluaran bertampung), `mesin/` (penafsir: `ekspresi`, `tempat`, `panggilan`, `pernyataan`, `pustaka`, `peta`, `sistem`) | ±6.630 |
| `src/llvm/` | pembangkit LLVM IR tekstual (SSA via alloca): `pernyataan`, `percabangan`, `pola`, `ekspresi`, `tempat` (penjaga, irisan), `agregat` (nilai besar lewat alamat), `banding`, `enumerasi`, `panggilan`, `teks` (hitungan rujukan), `pustaka` (juga fungsi sistem), `fungsi` (closure, panggilan lewat nilai, `urutkan`), `peta` | ±6.660 |
| `src/bukti/` | pembangkit VC + SMT-LIB2: `bentuk` (struk, enumerasi, dan kesamaannya), `cocok`, `lingkup` (arti setiap nama: variabel, bayangan, pinjaman), `tempat` (membaca dan menulis bagian nilai), `pernyataan`, `ekspresi`, `pengulangan` (unroll/havok), `diubah` (yang ditulis sebuah loop), `logika` (fungsi mana yang menjadi definisi, ukuran rekursinya), `definisi` (fakta definisi, induksi, lemma), `teks`, `contoh` (contoh penyangkal), `z3` (batas waktu keras) | ±7.480 |
| `src/pustaka.rs` | metode `teks` yang dipakai bersama semua tahap: nama, tipe, pencarian dua arah, pembaca bilangan | ±450 |
| `src/sistem.rs` | fungsi yang menyentuh papan ketik, berkas, dan argumen: nama, argumen, tipe | ±110 |
| `src/kompilasi/` | pemuat modul (`impor`), pencarian alat, perakitan & penautan, cache runtime, berkas sementara privat | ±1.020 |
| `src/cli/` | pengurai argumen ketat dengan saran, perintah | ±910 |
| `src/repl.rs` | REPL interaktif: sesi, pemetaan galat lokal | ±630 |
| `src/diag.rs` | diagnostik berwarna dengan kode stabil | ±140 |
| `runtime/nusa_rt.c` | pencetakan, pelanggaran, vektor dengan cek luber ukuran, penyangga dan pustaka teks, masukan, berkas, pembebasan dan perbandingan tanpa rekursi, pengurutan, tabel hash `Peta`, tumpukan program | ±1.550 |

IR yang dihasilkan memakai satu `alloca` per variabel (gaya `-O0`) dan
menyerahkan seluruh optimasi (termasuk *mem2reg*) ke LLVM — sederhana untuk
dibangkitkan, tetap cepat karena `llc -O2`.

---

## 9. Uji

```bash
cargo test                 # unit, 196 regresi, pinjaman, nilai_utuh, percabangan, muatan, pola, modul, generik, rekursif, closure, peta, lemma, bentuk, ubah_bukti, teks, masukan, berkas, skala, dan enam uji acak
./uji/jalankan.sh          # uji ujung-ke-ujung + kesetaraan dua mesin
```

Enam uji berbasis program acak, tanpa dependensi luar:

* **`tests/diferensial.rs`** — program acak yang sah dan pasti berhenti
  (fungsi, struk, larik, `Daftar`, `Peta`, `Himpunan`, enumerasi bermuatan, tipe rekursif, `teks`, loop, rujukan,
  `jika`/`cocok` bernilai yang cabangnya berefek samping, generik, closure,
  `urutkan`, `takaman`) dijalankan
  penafsir dan biner; kode keluar, stdout, dan galat runtime harus identik.
  Uji ini menemukan dan mengunci belasan bug backend dan penafsir.
* **`tests/fuzz.rs`** — mutasi korpus (contoh, uji tolak, program regresi) dan
  program hasil generator melewati urai, analisis, IR, VC SMT, dan penafsir
  berbatas langkah; tidak boleh ada yang panik atau macet. Ditambah masukan
  patologis (sarang sangat dalam, rantai `selain jika` panjang, Unicode) dan
  program banyak berkas yang sebagian impornya dirusak.
* **`tests/modul.rs`** — program acak dipecah menjadi beberapa berkas dengan
  gaya impor acak dan nama kembar yang artinya lain; perilakunya harus sama
  dengan versi satu berkas. Ditambah tabel galat impor: satu kesalahan, satu
  galat.
* **`tests/generik.rs`** — program generik acak dibandingkan dengan program yang
  sama tetapi setiap salinannya ditulis tangan; keluarannya harus sama persis.
  Ditambah tabel galat generik: satu kesalahan, satu galat, di tempat yang
  ditulis pemakai.
* **`tests/kesehatan_bukti.rs`** — verifier tidak boleh membuktikan hal yang
  salah. Isi semua variabel direkam di satu titik program acak yang sungguh
  dicapai, lalu verifier diminta membuktikan bahwa keadaan itu mustahil;
  kalau ia berhasil, ada efek yang dilupakannya. Ditambah tabel program yang
  melanggar penjaga saat jalan dan tidak boleh dinyatakan aman.
* **`tests/lemma_acak.rs`** — fungsi rekursif, loop berinvarian, dan lemma acak
  dengan klaim yang hampir benar. Setiap klaim yang dinyatakan terbukti
  dicocokkan dengan penghitung terpisah pada ratusan masukan; satu saja yang
  salah menggagalkan uji.
* **`tests/bentuk_acak.rs`** — hal yang sama untuk struk, enumerasi, `cocok`,
  dan pohon: keadaan yang sungguh tercapai tidak boleh dinyatakan mustahil, dan
  klaim yang dinyatakan terbukti dijalankan pada ratusan masukan acak. Fungsi
  acak berparameter `&ubah` juga dijalankan: perubahan yang sungguh terjadi pada
  parameternya tidak boleh dinyatakan mustahil, baik di fungsinya (dengan
  `lama`) maupun di pemanggilnya.

`tests/pinjaman.rs` memuat tabel program sah dan tidak sah untuk aturan
pinjaman; yang sah dijalankan di kedua mesin. `tests/teks.rs` menjalankan
program `teks` di penafsir, biner biasa, dan biner ber-AddressSanitizer +
LeakSanitizer: hasilnya harus sama, tanpa bocor. `tests/masukan.rs` melakukan
hal yang sama untuk `baca_baris` dan `baca_berkas`, dengan ujung baris di
sekitar batas penyangga, byte bukan UTF-8, dan berkas yang tidak bisa dibaca;
`tests/berkas.rs` untuk penulisan berkas dan argumen, termasuk isi berkas yang
ditinggalkan, penyimpanan penuh, dan REPL yang memutar ulang riwayat;
`tests/percabangan.rs` untuk `jika` dan `cocok` sebagai nilai, termasuk cabang
yang mengubah nilai yang sedang dibaca atau melompat keluar; `tests/muatan.rs`
untuk muatan varian yang dilihat, diubah, dan dipindahkan per cabang;
`tests/pola.rs` membandingkan tipe, pola, dan nilai acak dengan pencocokan naif
satu per satu: kasus yang terpilih, isi yang diikat dan ditulis, kasus yang
percuma, dan contoh nilai yang belum ditangani harus sama persis;
`tests/nilai_utuh.rs` untuk membaca, mengganti, dan memindahkan nilai utuh lewat
pinjaman; `tests/rekursif.rs` untuk pohon, senarai, dan `Daftar` di dalam
`Daftar`, termasuk struktur sedalam 200.000 simpul, juga dengan AddressSanitizer;
`tests/closure.rs` untuk fungsi sebagai nilai, dan untuk `urutkan` yang hasil
serta banyaknya perbandingan dicocokkan dengan pembanding acuan;
`tests/peta.rs` untuk `Peta` dan `Himpunan`, dengan ribuan operasi acak pada
lima tipe kunci sekaligus yang setiap keluarannya dicocokkan dengan rujukan
polos;
`tests/lemma.rs` untuk induksi, `susut`, dan lemma, termasuk pembuktian yang
berputar atau tidak berdasar, yang wajib tetap tak terbukti; `tests/bentuk.rs`
untuk struk, enumerasi, `cocok`, dan pohon di `nusa bukti`, dan
`tests/ubah_bukti.rs` untuk parameter `&ubah`, `lama`, dan pinjaman lokal,
keduanya dengan klaim benar dan klaim hampir benar yang berpasangan.

Sesi panjang (benih dicetak agar temuan bisa diulang; program yang berbeda
disimpan di `target/tmp/diferensial-<benih>/beda*.ns`):

```bash
NUSA_DIF_ITER=2000 NUSA_DIF_BENIH=7 cargo test --release --test diferensial -- --nocapture
NUSA_FUZZ_ITER=200000 NUSA_FUZZ_BENIH=7 cargo test --release --test fuzz -- --nocapture
NUSA_MODUL_ITER=500 NUSA_MODUL_BENIH=7 cargo test --release --test modul acak -- --nocapture
NUSA_GENERIK_ITER=500 NUSA_GENERIK_BENIH=7 cargo test --release --test generik acak -- --nocapture
NUSA_PETA_ITER=500 NUSA_PETA_BENIH=7 cargo test --release --test peta acak
NUSA_BUKTI_ITER=2000 NUSA_BUKTI_BENIH=7 cargo test --release --test kesehatan_bukti -- --nocapture
NUSA_LEMMA_ITER=2000 NUSA_LEMMA_BENIH=7 cargo test --release --test lemma_acak -- --nocapture
NUSA_BENTUK_ITER=2000 NUSA_BENTUK_BENIH=7 cargo test --release --test bentuk_acak -- --nocapture
```

CI di `.github/workflows/ci.yml` menjalankan format, Clippy, uji di Linux dan
macOS, verifikasi Z3, cakupan, audit dependensi, ShellCheck, dokumentasi, dan
artifact release; setiap minggu juga sesi fuzz, diferensial, lemma acak,
bentuk acak, dan peta acak yang panjang dengan benih baru.

```
test result: ok. 29 passed; 0 failed          (unit)
test result: ok. 1 passed; 0 failed           (diferensial)
test result: ok. 3 passed; 0 failed           (fuzz)
test result: ok. 196 passed; 0 failed         (regresi)
test result: ok. 8 passed; 0 failed           (pinjaman)
test result: ok. 7 passed; 0 failed           (nilai_utuh)
test result: ok. 6 passed; 0 failed           (percabangan)
test result: ok. 9 passed; 0 failed           (muatan)
test result: ok. 9 passed; 0 failed           (pola)
test result: ok. 11 passed; 0 failed          (modul)
test result: ok. 12 passed; 0 failed          (generik)
test result: ok. 9 passed; 0 failed           (rekursif)
test result: ok. 12 passed; 0 failed          (closure)
test result: ok. 11 passed; 0 failed          (peta)
test result: ok. 15 passed; 0 failed          (lemma)
test result: ok. 1 passed; 0 failed           (lemma_acak)
test result: ok. 11 passed; 0 failed          (bentuk)
test result: ok. 13 passed; 0 failed          (ubah_bukti)
test result: ok. 3 passed; 0 failed           (bentuk_acak)
test result: ok. 3 passed; 0 failed           (kesehatan_bukti)
test result: ok. 14 passed; 0 failed          (teks)
test result: ok. 8 passed; 0 failed           (masukan)
test result: ok. 8 passed; 0 failed           (berkas)
test result: ok. 43 passed; 0 failed          (skala)
ringkasan uji: 125 lulus, 0 gagal
```

Cakupan: 26 program contoh (periksa + bangun + tafsir), **kesetaraan penafsir
dengan biner** pada 25 contoh dan satu program unit (bilangan bertipe sempit,
`sebagai`, `lanjut`/`henti`, teks, larik), verifikasi formal (semua terbukti
vs. jujur tak terbukti), penjaga runtime di kedua mode, penolakan
`--bebas-jaga`, dan 8 program tidak aman yang **wajib** ditolak dengan kode
galat tertentu — termasuk saat dijalankan lewat penafsir. Uji Rust menambahkan
regresi untuk literal `i64::MIN`, `MIN / -1` dan `MIN % -1`, penulisan elemen
larik tetap, lingkup blok/iterasi, peminjaman wadah `untuk ... dalam`, impor
modul dengan posisi sumber sama, penolakan `--bebas-jaga` saat ada fungsi
dilewati, serta keluarnya loop yang tidak vakum di verifikator, konversi
`pecah`↔bulat (termasuk NaN/luar rentang), geser di luar lebar,
`takaman`/`--boleh-takaman`, kelengkapan `cocok`, penerima metode `tetap`,
batas kedalaman parser, batas rekursi penafsir, impor modul/duplikasi (di
kedua mesin), serta pinjaman dan pemindahan medan struk. Interpolasi teks diuji
untuk ekspresi, medan, indeks, kurung literal, kesetaraan dua mesin, dan
penolakan `{`/`}` yang tidak berpasangan. REPL punya uji tersendiri: ekspresi
terakhir dicetak, variabel bertahan antar-baris, galat tidak menghentikan sesi,
saran nama terdekat muncul, dan galat runtime tidak masuk riwayat.

---

## 10. Batasan v0.1 dan peta jalan

Yang **sudah** ada: tipe dasar + larik/irisan/`Daftar<T>`, `Peta<K, V>` dan
`Himpunan<T>`, struk, enumerasi
dengan muatan apa saja, `cocok` dengan pola bersarang dan pemeriksaan kelengkapan, `jika` dan
`cocok` sebagai nilai, fungsi, struk, dan enumerasi generik, tipe rekursif dan
`Daftar` bersarang, fungsi sebagai nilai (closure) dan `urutkan`, alias `jenis`, modul dengan ruang nama sendiri dan impor selektif, kontrol alur lengkap, kontrak
+ invarian + `tegas`, verifikasi SMT untuk bilangan bulat, larik, struk,
enumerasi, `cocok`, dan perubahan lewat `&ubah`, dengan induksi dan lemma, penjaga runtime, `teks` yang bisa disambung, dipotong, dicari, dipisah, dan diubah ke
angka, `Daftar<teks>`, papan ketik, berkas, argumen baris perintah,
`--bebas-jaga`, blok `takaman` yang wajib diaktifkan eksplisit, pesan
galat berbahasa Indonesia dengan saran "mungkin maksud Anda", interpolasi di
setiap teks literal, **tiga cara menjalankan (REPL + penafsir + kompiler)**, dan
CLI lengkap.

Yang **belum** (dan tidak diklaim ada):

* rentang, `atau`, dan syarat di pola `kasus`, serta pola untuk struk dan larik;
* alias `cacah32` saat ini dipetakan ke `nat` (u64), bukan lebar u32; tipe
  nominal berlebar tetap untuk alias belum ada;
* `teks` belum mengenal aksara Unicode (semua ukuran dalam byte), dan
  interpolasi belum punya pengatur format (lebar kolom, jumlah desimal);
* mengelola berkas selain membaca dan menulis isinya (menghapus, mengganti
  nama, menjelajahi direktori);
* syarat atau metode buatan sendiri untuk parameter tipe (trait/`impl`);
* closure yang memanggil dirinya sendiri, dan metode siap pakai seperti
  `saring` atau `petakan` (mudah ditulis sendiri, lihat `contoh/diskon.ns`);
* verifikasi untuk `pecah`, isi `teks` (selain panjang dan nilai bilangannya),
  isi `Daftar<T>` dan `Peta<K, V>`, `henti`/`lanjut`, serta fungsi sebagai
  nilai (dilaporkan sebagai "dilewati" atau tak terbukti, bukan diklaim
  terbukti);
* deklarasi privat: semua isi modul dapat diimpor; pengelola paket dan jalur
  pustaka bersama juga belum ada, jadi `impor` selalu menunjuk berkas;
* di dalam kontrak: `untuk semua`/`ada` atas isi larik (mis. "larik ini
  terurut"; tulis dulu sebagai fungsi rekursif), dan isi larik yang dihasilkan
  sebuah fungsi;
* pada penafsir: `--bebas-jaga` diabaikan (penjaga tetap menyala demi
  keamanan);
* literal bulat dibatasi jangkauan `bil` (i64); nilai `nat` di atas
  `9223372036854775807` harus dihitung, belum bisa ditulis langsung;
* rantai `selain jika` dibatasi 1000 cabang (`E0115`);
  pakai `cocok` atau tabel untuk percabangan sebesar itu.

Seluruh bahasa yang dijelaskan di README ini berperilaku sama di penafsir dan di
biner.

Peta jalan: isi dan panjang `Daftar` di `bukti`. Sesudah itu, menulis pengurai
Nusa dalam Nusa sendiri; `Peta` dan `Himpunan` adalah bagian terakhir yang
diperlukannya.

---

## 11. Lisensi

Apache-2.0 (lihat `LICENSE` di akar repositori).
