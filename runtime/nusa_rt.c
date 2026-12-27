/* Runtime Nusa: pemeriksaan runtime, pencetakan, masukan, berkas, teks,
 * Daftar, dan Peta. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <errno.h>
#include <time.h>
#if defined(__unix__) || defined(__APPLE__)
#define NUSA_POSIX 1
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#ifndef MAP_ANONYMOUS
#define MAP_ANONYMOUS MAP_ANON
#endif
#ifndef MAP_NORESERVE
#define MAP_NORESERVE 0
#endif
#endif

/* Kode 5 dipakai runtime sendiri (bukan pembangkit IR). */
#define NUSA_MEMORI_HABIS 5
/* Batas potongan teks `s[a..b]`, diperiksa pembangkit IR. */
#define NUSA_POTONGAN 6
/* `teks sebagai bil` untuk teks yang bukan bilangan. */
#define NUSA_BUKAN_BILANGAN 7
/* `baca_baris()`. */
#define NUSA_MASUKAN_HABIS 8
#define NUSA_MASUKAN_RUSAK 9
#define NUSA_BARIS_PANJANG 10
/* `p[k]` dan `p.keluarkan(k)`, diperiksa pembangkit IR. */
#define NUSA_TANPA_KUNCI 11

/* Letak galat: nomor baris di 22 bit bawah, nomor modul di atasnya. Modul 0
 * adalah berkas utama, yang namanya tidak disebut. */
static const char *const *nusa_nama_berkas;

void nusa_atur_berkas(const char *const *nama) { nusa_nama_berkas = nama; }

static void nusa_pada(int32_t letak) {
    int modul = letak >> 22, baris = letak & ((1 << 22) - 1);
    if (baris > 0) fprintf(stderr, " pada baris %d", baris);
    if (modul > 0 && nusa_nama_berkas) fprintf(stderr, " (%s)", nusa_nama_berkas[modul]);
}

_Noreturn void nusa_gagal(int32_t kode, int32_t letak) {
    const char *pesan = "pelanggaran runtime";
    switch (kode) {
    case 1: pesan = "luber bilangan (overflow)"; break;
    case 2: pesan = "indeks di luar batas"; break;
    case 3: pesan = "pembagian dengan nol"; break;
    case 4: pesan = "geser tidak sah"; break;
    case NUSA_MEMORI_HABIS: pesan = "memori habis"; break;
    case NUSA_POTONGAN: pesan = "potongan teks di luar batas"; break;
    case NUSA_BUKAN_BILANGAN: pesan = "teks bukan bilangan"; break;
    case NUSA_MASUKAN_HABIS: pesan = "masukan habis"; break;
    case NUSA_MASUKAN_RUSAK: pesan = "masukan tidak bisa dibaca"; break;
    case NUSA_BARIS_PANJANG: pesan = "satu baris masukan lebih dari 1 GiB"; break;
    case NUSA_TANPA_KUNCI: pesan = "kunci tidak ada di peta"; break;
    default: break;
    }
    /* Keluaran program selalu mendahului pesan galat, seperti penafsir. */
    fflush(stdout);
    fprintf(stderr, "Nusa: %s", pesan);
    nusa_pada(letak);
    fputc('\n', stderr);
    fflush(stderr);
    exit(1);
}

void nusa_tegas(const char *pesan, int64_t len, int32_t letak) {
    fflush(stdout);
    fputs("Nusa: `tegas` gagal", stderr);
    nusa_pada(letak);
    if (pesan) {
        fputs(": ", stderr);
        fwrite(pesan, 1, (size_t)len, stderr);
    }
    fputc('\n', stderr);
    fflush(stderr);
    exit(1);
}

void nusa_panic(const char *pesan, int64_t len) {
    fflush(stdout);
    fputs("Nusa: ", stderr);
    fwrite(pesan, 1, (size_t)len, stderr);
    fputc('\n', stderr);
    exit(1);
}

/* Tumpukan program.
 *
 * Program berjalan di utas dengan tumpukan sendiri (256 MiB, dipetakan malas)
 * supaya kedalaman rekursi tidak bergantung pada `ulimit -s`. Setiap fungsi
 * rekursif membandingkan penunjuk tumpukannya dengan `nusa_batas_tumpukan`
 * dan berhenti dengan pesan yang sama dengan penafsir. Bingkai yang lebih
 * besar dari sisa cadangan mengenai halaman penjaga; penangan sinyal
 * melaporkannya dengan pesan yang sama. */
int64_t nusa_batas_tumpukan = 0;

void nusa_rekursi(void) {
    fflush(stdout);
    fputs("Nusa: rekursi terlalu dalam\n", stderr);
    fflush(stderr);
    exit(1);
}

#ifdef NUSA_POSIX
#define NUSA_CADANGAN ((size_t)256 << 10)

static char *nusa_tumpukan;
static size_t nusa_penjaga;
static char nusa_tumpukan_sinyal[64 << 10];

static void nusa_segv(int sinyal, siginfo_t *info, void *konteks) {
    (void)konteks;
    char *a = (char *)info->si_addr;
    if (nusa_tumpukan && a >= nusa_tumpukan && a < nusa_tumpukan + nusa_penjaga) {
        static const char pesan[] = "Nusa: rekursi terlalu dalam\n";
        fflush(stdout);
        if (write(2, pesan, sizeof pesan - 1) < 0) _exit(1);
        _exit(1);
    }
    /* Bukan tumpukan: biarkan sistem melaporkannya seperti biasa. */
    signal(sinyal, SIG_DFL);
    raise(sinyal);
}

static void *nusa_jalankan(void *arg) {
    stack_t ss, lama;
    memset(&ss, 0, sizeof ss);
    ss.ss_sp = nusa_tumpukan_sinyal;
    ss.ss_size = sizeof nusa_tumpukan_sinyal;
    int terpasang = sigaltstack(&ss, &lama) == 0;
    if (terpasang) {
        struct sigaction sa;
        memset(&sa, 0, sizeof sa);
        sa.sa_sigaction = nusa_segv;
        sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
        sigemptyset(&sa.sa_mask);
        sigaction(SIGSEGV, &sa, NULL);
        sigaction(SIGBUS, &sa, NULL);
    }
    int32_t (**masuk)(void) = arg;
    int32_t hasil = (*masuk)();
    /* Pulihkan sebelum utas berakhir: ASan membebaskan tumpukan sinyal yang
     * masih terpasang seolah-olah miliknya. */
    if (terpasang) sigaltstack(&lama, NULL);
    return (void *)(intptr_t)hasil;
}
#endif

/* Argumen baris perintah tanpa nama programnya, untuk `argumen()`. */
static char **nusa_argv;
static int32_t nusa_argc;

int32_t nusa_mulai(int32_t (*masuk)(void), int32_t argc, char **argv) {
    if (argc > 1) {
        nusa_argc = argc - 1;
        nusa_argv = argv + 1;
    }
#ifdef NUSA_POSIX
    static const size_t ukuran[] = {(size_t)256 << 20, (size_t)64 << 20, (size_t)16 << 20};
    nusa_penjaga = (size_t)1 << 20;
    for (size_t i = 0; i < sizeof ukuran / sizeof *ukuran; i++) {
        size_t n = ukuran[i];
        char *p = mmap(NULL, n, PROT_READ | PROT_WRITE,
                       MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        if (p == MAP_FAILED) continue;
        pthread_attr_t at;
        pthread_t utas;
        void *hasil = NULL;
        if (mprotect(p, nusa_penjaga, PROT_NONE) == 0 && pthread_attr_init(&at) == 0) {
            nusa_tumpukan = p;
            nusa_batas_tumpukan = (int64_t)(intptr_t)(p + nusa_penjaga + NUSA_CADANGAN);
            if (pthread_attr_setstack(&at, p + nusa_penjaga, n - nusa_penjaga) == 0 &&
                pthread_create(&utas, &at, nusa_jalankan, &masuk) == 0) {
                pthread_attr_destroy(&at);
                pthread_join(utas, &hasil);
                return (int32_t)(intptr_t)hasil;
            }
            pthread_attr_destroy(&at);
            nusa_tumpukan = NULL;
            nusa_batas_tumpukan = 0;
        }
        munmap(p, n);
    }
#endif
    return masuk();
}

/* Daftar<T>: { T* data, i64 panjang, i64 kapasitas } */

/* Pastikan ada ruang untuk satu elemen lagi. Kapasitas berlipat dua; luber
 * pada perhitungan ukuran dianggap memori habis, bukan dibiarkan membungkus
 * menjadi alokasi kecil yang lalu ditulisi melewati batas. */
static void nusa_daftar_ruang(void **data, int64_t *len, int64_t *cap, int64_t ukuran) {
    if (*len < *cap) return;
    int64_t baru, byte;
    if (ukuran <= 0) ukuran = 1;
    if (*cap == 0) baru = 4;
    else if (__builtin_mul_overflow(*cap, (int64_t)2, &baru)) nusa_gagal(NUSA_MEMORI_HABIS, 0);
    if (__builtin_mul_overflow(baru, ukuran, &byte) || (uint64_t)byte > (uint64_t)SIZE_MAX)
        nusa_gagal(NUSA_MEMORI_HABIS, 0);
    void *p = realloc(*data, (size_t)byte);
    if (!p) nusa_gagal(NUSA_MEMORI_HABIS, 0);
    *data = p;
    *cap = baru;
}

void nusa_daftar_tambah(void **data, int64_t *len, int64_t *cap, void *elemen, int64_t ukuran) {
    nusa_daftar_ruang(data, len, cap, ukuran);
    memcpy((char *)(*data) + (*len) * ukuran, elemen, (size_t)ukuran);
    (*len)++;
}

void nusa_daftar_sisip(void **data, int64_t *len, int64_t *cap, int64_t idx, void *elemen, int64_t ukuran) {
    if (idx < 0 || idx > *len) nusa_gagal(2, 0);
    nusa_daftar_ruang(data, len, cap, ukuran);
    memmove((char *)(*data) + (idx + 1) * ukuran, (char *)(*data) + idx * ukuran, (size_t)((*len - idx) * ukuran));
    memcpy((char *)(*data) + idx * ukuran, elemen, (size_t)ukuran);
    (*len)++;
}

/* `buang` (boleh null) menerima salinan elemen yang dihapus. */
void nusa_daftar_hapus(void **data, int64_t *len, int64_t idx, void *buang, int64_t ukuran) {
    if (idx < 0 || idx >= *len) nusa_gagal(2, 0);
    if (buang) memcpy(buang, (char *)(*data) + idx * ukuran, (size_t)ukuran);
    memmove((char *)(*data) + idx * ukuran,
            (char *)(*data) + (idx + 1) * ukuran,
            (size_t)((*len - idx - 1) * ukuran));
    (*len)--;
}

void nusa_daftar_tukar(void **data, int64_t len, int64_t i, int64_t j, int64_t ukuran) {
    if (i < 0 || i >= len || j < 0 || j >= len) nusa_gagal(2, 0);
    if (i == j) return;
    char *a = (char *)(*data) + i * ukuran, *b = (char *)(*data) + j * ukuran, t[256];
    for (int64_t sisa = ukuran; sisa > 0;) {
        size_t n = sisa < (int64_t)sizeof t ? (size_t)sisa : sizeof t;
        memcpy(t, a, n);
        memcpy(a, b, n);
        memcpy(b, t, n);
        a += n, b += n, sisa -= (int64_t)n;
    }
}

void nusa_daftar_bebas(void *p) { free(p); }

/* Struktur bersarang (`Daftar<Daftar<T>>`, pohon, senarai berantai) dilepas
 * dan dibandingkan lewat antrean, bukan rekursi: senarai sejuta simpul tidak
 * menghabiskan tumpukan. Antreannya paling banyak sepanjang jalur dari akar ke
 * daun, bukan sebanyak simpulnya, dan dipakai ulang selama program. */

/* Kotak untuk muatan varian yang memuat enumerasinya sendiri. */
void *nusa_kotak(int64_t ukuran) {
    void *p = malloc(ukuran > 0 ? (size_t)ukuran : 1);
    if (!p) nusa_gagal(NUSA_MEMORI_HABIS, 0);
    return p;
}

/* Pastikan `antre` muat satu butir lagi sesudah `n`. */
static void *nusa_antre_ruang(void *antre, int64_t n, int64_t *kap, size_t butir) {
    if (n < *kap) return antre;
    int64_t baru = *kap ? *kap * 2 : 64;
    void *p = (uint64_t)baru > SIZE_MAX / butir ? NULL : realloc(antre, (size_t)baru * butir);
    if (!p) nusa_gagal(NUSA_MEMORI_HABIS, 0);
    *kap = baru;
    return p;
}

typedef struct {
    void *blok; /* dibebaskan sesudah isinya */
    char *isi;
    int64_t sisa, ukuran;
    void (*lepas)(void *);
} nusa_lepasan;

/* Lepas `n` nilai berukuran `ukuran` di `blok` dengan `lepas`, lalu bloknya. */
void nusa_lepas_isi(void *blok, int64_t n, int64_t ukuran, void (*lepas)(void *)) {
    static nusa_lepasan *antre;
    static int64_t banyak, kap;
    static int berjalan;
    if (!blok || n <= 0) {
        free(blok);
        return;
    }
    antre = nusa_antre_ruang(antre, banyak, &kap, sizeof *antre);
    antre[banyak++] = (nusa_lepasan){blok, blok, n, ukuran, lepas};
    /* Dipanggil dari `lepas` di bawah: dikerjakan loop itu. */
    if (berjalan) return;
    berjalan = 1;
    while (banyak > 0) {
        nusa_lepasan *k = &antre[banyak - 1], ini = *k;
        /* Butir terakhir dikeluarkan lebih dulu: senarai tidak menumpuk. */
        if (ini.sisa == 1) {
            banyak--;
        } else {
            k->isi += ini.ukuran;
            k->sisa--;
        }
        ini.lepas(ini.isi);
        if (ini.sisa == 1) free(ini.blok);
    }
    berjalan = 0;
}

/* Lingkungan closure di heap; tangkapannya menyusul. `lepas` null bila tidak
 * ada tangkapan yang perlu dilepas. */
typedef struct {
    int64_t acuan;
    void (*lepas)(void *);
} nusa_env;

/* Closure dapat menangkap closure lain, jadi pelepasannya ikut antrean. */
void nusa_env_bebas(nusa_env *e) {
    if (e->lepas)
        nusa_lepas_isi(e, 1, 0, e->lepas);
    else
        free(e);
}

typedef struct {
    char *a, *b;
    int64_t sisa, ukuran;
    int32_t (*sama)(void *, void *);
} nusa_pasangan;

/* Apakah `na` nilai di `a` sama dengan `nb` nilai di `b` menurut `sama`? Yang
 * dipanggil dari dalam `sama` hanya diantrekan dan dijawab 1; jawaban
 * sebenarnya dikembalikan panggilan terluar. */
int32_t nusa_sama_isi(void *a, int64_t na, void *b, int64_t nb, int64_t ukuran,
                      int32_t (*sama)(void *, void *)) {
    static nusa_pasangan *antre;
    static int64_t banyak, kap;
    static int berjalan;
    if (na != nb) return 0;
    if (na <= 0) return 1;
    antre = nusa_antre_ruang(antre, banyak, &kap, sizeof *antre);
    antre[banyak++] = (nusa_pasangan){a, b, na, ukuran, sama};
    if (berjalan) return 1;
    berjalan = 1;
    int32_t hasil = 1;
    while (banyak > 0) {
        nusa_pasangan *k = &antre[banyak - 1], ini = *k;
        if (ini.sisa == 1) {
            banyak--;
        } else {
            k->a += ini.ukuran;
            k->b += ini.ukuran;
            k->sisa--;
        }
        if (!ini.sama(ini.a, ini.b)) {
            hasil = 0;
            banyak = 0;
        }
    }
    berjalan = 0;
    return hasil;
}

int32_t nusa_banding_memori(const void *a, const void *b, int64_t n) {
    int r = memcmp(a, b, (size_t)n);
    return (r > 0) - (r < 0);
}

int32_t nusa_teks_sama(const char *a, int64_t la, const char *b, int64_t lb) {
    return la == lb && (la == 0 || memcmp(a, b, (size_t)la) == 0);
}

int32_t nusa_teks_banding(const char *a, int64_t la, const char *b, int64_t lb) {
    int64_t n = la < lb ? la : lb;
    int r = n ? memcmp(a, b, (size_t)n) : 0;
    if (r != 0) return (r > 0) - (r < 0);
    return (la > lb) - (la < lb);
}

/* ---- `d.urutkan()` ---- */

/* 1 bila `a` harus mendahului `b`. */
typedef int32_t (*nusa_mendahului)(void *a, void *b, void *env);

#define NUSA_ELEMEN(p) (tunjuk ? *(void **)(p) : (void *)(p))

/* Urutkan `n` elemen berukuran `u` di `a`, dengan `b` sebagai ruang kerja;
 * hasilnya salah satu dari keduanya. `tunjuk`: elemennya penunjuk ke nilainya.
 *
 * Perbandingannya sama persis dengan `urut_gabung` di penafsir, sebab
 * pembandingnya boleh mencetak atau menghitung. Banyaknya selalu O(n log n),
 * dan letak yang disentuh tidak bergantung pada jawabannya: pembanding yang
 * tidak konsisten hanya menghasilkan urutan yang aneh. */
static inline __attribute__((always_inline)) char *nusa_urut_gabung(char *a, char *b, int64_t n,
                                                                   size_t u, int tunjuk,
                                                                   nusa_mendahului f, void *env) {
    for (int64_t lebar = 1; lebar < n; lebar *= 2) {
        for (int64_t awal = 0; awal < n; awal += 2 * lebar) {
            int64_t tengah = awal + lebar < n ? awal + lebar : n;
            int64_t akhir = awal + 2 * lebar < n ? awal + 2 * lebar : n;
            char *p = a + (size_t)awal * u, *pt = a + (size_t)tengah * u;
            char *q = pt, *qa = a + (size_t)akhir * u, *k = b + (size_t)awal * u;
            if (q < qa && f(NUSA_ELEMEN(q), NUSA_ELEMEN(q - u), env)) {
                while (p < pt && q < qa) {
                    char **dari = f(NUSA_ELEMEN(q), NUSA_ELEMEN(p), env) ? &q : &p;
                    memcpy(k, *dari, u);
                    *dari += u;
                    k += u;
                }
                memcpy(k, q, (size_t)(qa - q));
                k += qa - q;
                qa = pt;
            }
            memcpy(k, p, (size_t)(qa - p));
        }
        char *t = a;
        a = b;
        b = t;
    }
    return a;
}

static void *nusa_ruang_kerja(int64_t n, size_t ukuran) {
    size_t byte;
    if (__builtin_mul_overflow((uint64_t)n, ukuran, &byte)) nusa_gagal(NUSA_MEMORI_HABIS, 0);
    return nusa_kotak((int64_t)byte);
}

void nusa_urutkan(char *data, int64_t n, int64_t ukuran, nusa_mendahului f, void *env) {
    if (n < 2) return;
    size_t u = (size_t)ukuran;
    char *b = nusa_ruang_kerja(n, u), *hasil;
    switch (u) {
    case 1: hasil = nusa_urut_gabung(data, b, n, 1, 0, f, env); break;
    case 4: hasil = nusa_urut_gabung(data, b, n, 4, 0, f, env); break;
    case 8: hasil = nusa_urut_gabung(data, b, n, 8, 0, f, env); break;
    case 16: hasil = nusa_urut_gabung(data, b, n, 16, 0, f, env); break;
    case 24: hasil = nusa_urut_gabung(data, b, n, 24, 0, f, env); break;
    default: {
        /* Elemen besar cukup dipindahkan sekali, setelah urutannya jadi. */
        char **t = nusa_ruang_kerja(n, 2 * sizeof *t);
        for (int64_t i = 0; i < n; i++) t[i] = data + (size_t)i * u;
        char *urut = nusa_urut_gabung((char *)t, (char *)(t + n), n, sizeof *t, 1, f, env);
        for (int64_t i = 0; i < n; i++) memcpy(b + (size_t)i * u, ((char **)urut)[i], u);
        free(t);
        hasil = b;
    }
    }
    if (hasil != data) memcpy(data, hasil, (size_t)n * u);
    free(b);
}

/* Tanpa pembanding tidak ada yang mengamati urutan perbandingannya. Pilihannya
 * tanpa cabang, sebab pada data acak cabangnya tidak dapat ditebak. */
#define NUSA_RUAS 12
#define NUSA_URUT(nama, tipe, kecil)                                                 \
    static void nama(tipe *data, int64_t n) {                                        \
        for (int64_t awal = 0; awal < n; awal += NUSA_RUAS) {                        \
            int64_t akhir = n - awal < NUSA_RUAS ? n : awal + NUSA_RUAS;             \
            for (int64_t i = awal + 1; i < akhir; i++) {                             \
                tipe x = data[i];                                                    \
                int64_t j = i;                                                       \
                for (; j > awal && kecil(x, data[j - 1]); j--) data[j] = data[j - 1]; \
                data[j] = x;                                                         \
            }                                                                        \
        }                                                                            \
        if (n <= NUSA_RUAS) return;                                                  \
        tipe *b0 = nusa_ruang_kerja(n, sizeof *b0), *a = data, *b = b0;              \
        for (int64_t lebar = NUSA_RUAS; lebar < n; lebar *= 2) {                     \
            for (int64_t awal = 0; awal < n; awal += 2 * lebar) {                    \
                int64_t pt = awal + lebar < n ? awal + lebar : n;                    \
                int64_t qa = awal + 2 * lebar < n ? awal + 2 * lebar : n;            \
                int64_t p = awal, q = pt, k = awal;                                  \
                if (q < qa && kecil(a[q], a[q - 1])) {                               \
                    while (p < pt && q < qa) {                                       \
                        int dari_q = kecil(a[q], a[p]);                              \
                        b[k++] = a[dari_q ? q : p];                                  \
                        q += dari_q;                                                 \
                        p += !dari_q;                                                \
                    }                                                                \
                    memcpy(b + k, a + q, (size_t)(qa - q) * sizeof *a);              \
                    k += qa - q;                                                     \
                    qa = pt;                                                         \
                }                                                                    \
                memcpy(b + k, a + p, (size_t)(qa - p) * sizeof *a);                  \
            }                                                                        \
            tipe *t = a;                                                             \
            a = b;                                                                   \
            b = t;                                                                   \
        }                                                                            \
        if (a != data) memcpy(data, a, (size_t)n * sizeof *a);                       \
        free(b0);                                                                    \
    }

typedef struct {
    const char *p;
    int64_t n;
    void *pemilik;
} nusa_teks_urut;

#define NUSA_KECIL(x, y) ((x) < (y))
#define NUSA_TEKS_KECIL(x, y) (nusa_teks_banding((x).p, (x).n, (y).p, (y).n) < 0)
NUSA_URUT(nusa_urut_bil, int64_t, NUSA_KECIL)
NUSA_URUT(nusa_urut_nat, uint64_t, NUSA_KECIL)
NUSA_URUT(nusa_urut_bil32, int32_t, NUSA_KECIL)
NUSA_URUT(nusa_urut_pecah, double, NUSA_KECIL)
NUSA_URUT(nusa_urut_teks, nusa_teks_urut, NUSA_TEKS_KECIL)

/* `acak` membalik bit tanda untuk `bil8`, supaya urutannya seperti tak
 * bertanda. */
static void nusa_urut_byte(uint8_t *data, int64_t n, uint8_t acak) {
    int64_t banyak[256] = {0};
    for (int64_t i = 0; i < n; i++) banyak[data[i] ^ acak]++;
    for (int b = 0; b < 256; b++) {
        if (banyak[b]) memset(data, b ^ acak, (size_t)banyak[b]);
        data += banyak[b];
    }
}

static int32_t nusa_pecah_mendahului(void *a, void *b, void *env) {
    (void)env;
    return *(double *)a < *(double *)b;
}

/* Dari yang terkecil; `jenis` menurut `Codegen::urutkan`. */
void nusa_urutkan_biasa(void *data, int64_t n, int32_t jenis) {
    if (n < 2) return;
    switch (jenis) {
    case 0: nusa_urut_bil(data, n); break;
    case 1: nusa_urut_nat(data, n); break;
    case 2: nusa_urut_bil32(data, n); break;
    case 3: nusa_urut_byte(data, n, 0x80); break;
    case 4: nusa_urut_byte(data, n, 0); break;
    case 5:
        /* NaN tidak punya urutan: hasilnya harus sama dengan penafsir. */
        for (int64_t i = 0; i < n; i++) {
            double x = ((double *)data)[i];
            if (x != x) {
                nusa_urutkan(data, n, sizeof x, nusa_pecah_mendahului, NULL);
                return;
            }
        }
        nusa_urut_pecah(data, n);
        break;
    default: nusa_urut_teks(data, n); break;
    }
}

void nusa_baris(void) { putchar('\n'); }

/* Teks: { byte, panjang, pemilik }. Pemiliknya null untuk teks tetap.
 *
 * Isi teks tidak pernah berubah, jadi salinan dan potongan berbagi
 * penyangga. Sambungan memakai ruang kosong di ujung penyangga bila teksnya
 * memang berakhir di sana; teks lain yang berbagi penyangga itu hanya
 * melihat byte yang lebih awal. Ruang kosongnya sebanding panjang isi,
 * sehingga `s += x` berulang linear. Aturannya sama dengan penafsir
 * (`src/tafsir/teks.rs`). */
typedef struct {
    int64_t acuan; /* harus pertama: dihitung langsung oleh kode IR */
    int64_t kap;
    int64_t awal, akhir; /* isi: byte[awal..akhir] */
    /* Dibuat dengan ruang di depan/belakang: penggantinya juga. */
    int32_t depan, belakang;
    char byte[];
} nusa_penyangga;

typedef struct { const char *p; int64_t n; nusa_penyangga *pemilik; } nusa_teks;

/* Nomor teks yang sama di `t`, `k` buah terurut menurut byte; -1 bila tidak
 * ada. */
int64_t nusa_teks_pilih(const char *p, int64_t n, const nusa_teks *t, int64_t k) {
    int64_t a = 0;
    while (a < k) {
        int64_t m = a + (k - a) / 2;
        int32_t r = nusa_teks_banding(p, n, t[m].p, t[m].n);
        if (r == 0) return m;
        if (r < 0) k = m;
        else a = m + 1;
    }
    return -1;
}

#define NUSA_RUANG_MIN 16

void nusa_teks_bebas(void *p) { free(p); }

static nusa_penyangga *nusa_penyangga_baru(int64_t awal, int64_t panjang, int64_t ruang) {
    int64_t kap, total;
    if (__builtin_add_overflow(awal, panjang, &kap) || __builtin_add_overflow(kap, ruang, &kap) ||
        __builtin_add_overflow(kap, (int64_t)sizeof(nusa_penyangga), &total) ||
        (uint64_t)total > (uint64_t)SIZE_MAX)
        nusa_gagal(NUSA_MEMORI_HABIS, 0);
    nusa_penyangga *b = malloc((size_t)total);
    if (!b) nusa_gagal(NUSA_MEMORI_HABIS, 0);
    b->acuan = 1;
    b->kap = kap;
    b->awal = awal;
    b->akhir = awal + panjang;
    b->depan = awal > 0;
    b->belakang = ruang > 0;
    return b;
}

static void nusa_teks_isi(nusa_teks *hasil, const char *p, int64_t n) {
    nusa_penyangga *b = nusa_penyangga_baru(0, n, 0);
    if (n > 0) memcpy(b->byte, p, (size_t)n);
    *hasil = (nusa_teks){b->byte, n, b};
}

static void nusa_teks_bagi(nusa_teks *hasil, const char *p, int64_t n, nusa_penyangga *b) {
    if (b) b->acuan++;
    *hasil = (nusa_teks){p, n, b};
}

/* `x + y`: satu acuan baru untuk pemanggil. */
void nusa_teks_sambung(nusa_teks *hasil, const char *xp, int64_t xn, nusa_penyangga *x,
                       const char *yp, int64_t yn, nusa_penyangga *y) {
    if (yn == 0) {
        nusa_teks_bagi(hasil, xp, xn, x);
        return;
    }
    if (xn == 0) {
        nusa_teks_bagi(hasil, yp, yn, y);
        return;
    }
    int64_t n;
    if (__builtin_add_overflow(xn, yn, &n)) nusa_gagal(NUSA_MEMORI_HABIS, 0);
    if (x && xp + xn == x->byte + x->akhir && x->kap - x->akhir >= yn) {
        /* Tujuannya di luar isi penyangga, jadi tidak menimpa `y`. */
        memcpy(x->byte + x->akhir, yp, (size_t)yn);
        x->akhir += yn;
        nusa_teks_bagi(hasil, xp, n, x);
        return;
    }
    if (y && yp == y->byte + y->awal && y->awal >= xn) {
        memcpy(y->byte + y->awal - xn, xp, (size_t)xn);
        y->awal -= xn;
        nusa_teks_bagi(hasil, y->byte + y->awal, n, y);
        return;
    }
    /* Penyangga baru: ruang kosong di sisi teks yang lebih pendek, dan di
     * sisi lain bila teks yang panjang pernah tumbuh ke sana juga. */
    int depan, belakang;
    if (xn >= yn) {
        depan = x && x->depan && xp == x->byte + x->awal;
        belakang = 1;
    } else {
        depan = 1;
        belakang = y && y->belakang && yp + yn == y->byte + y->akhir;
    }
    int64_t ruang = n > NUSA_RUANG_MIN ? n : NUSA_RUANG_MIN;
    nusa_penyangga *b = nusa_penyangga_baru(depan ? ruang : 0, n, belakang ? ruang : 0);
    char *q = b->byte + b->awal;
    memcpy(q, xp, (size_t)xn);
    memcpy(q + xn, yp, (size_t)yn);
    *hasil = (nusa_teks){q, n, b};
}

void nusa_teks_bil(nusa_teks *hasil, int64_t v) {
    char s[32];
    nusa_teks_isi(hasil, s, snprintf(s, sizeof s, "%lld", (long long)v));
}

void nusa_teks_nat(nusa_teks *hasil, int64_t v) {
    char s[32];
    nusa_teks_isi(hasil, s, snprintf(s, sizeof s, "%llu", (unsigned long long)v));
}

void nusa_teks_pecah(nusa_teks *hasil, double v) {
    char s[64];
    /* Bentuknya sama dengan `nusa_tulis_pecah`. */
    if (v != v) nusa_teks_isi(hasil, "nan", 3);
    else nusa_teks_isi(hasil, s, snprintf(s, sizeof s, "%g", v));
}

/* Pustaka teks. Hasilnya sama dengan `src/pustaka.rs` untuk penafsir. */

/* Pola yang siap dicari berkali-kali dengan algoritma *two-way* (Crochemore
 * dan Perrin): waktu linear untuk pola dan teks apa pun, tanpa memori
 * tambahan. `memmem` tidak dipakai karena di sebagian sistem kuadratis. */
typedef struct {
    const unsigned char *q;
    int64_t m;
    int64_t kanan; /* awal paruh kanan pada faktorisasi kritis */
    int64_t geser; /* setelah paruh kanan cocok tetapi paruh kirinya tidak */
    int64_t ingat; /* awalan yang pasti cocok setelah geseran itu */
} nusa_pola;

/* Awal akhiran terbesar menurut urutan byte (atau kebalikannya). */
static int64_t nusa_akhiran_maks(const unsigned char *q, int64_t m, int balik, int64_t *periode) {
    int64_t i = 0, j = 1, k = 0, p = 1;
    while (j + k < m) {
        unsigned char a = q[i + k], b = q[j + k];
        if (a == b) {
            if (k + 1 == p) {
                j += p;
                k = 0;
            } else {
                k++;
            }
        } else if ((a > b) != balik) {
            j += k + 1;
            k = 0;
            p = j - i;
        } else {
            i = j++;
            k = 0;
            p = 1;
        }
    }
    *periode = p;
    return i;
}

/* `m` > 0. */
static nusa_pola nusa_pola_baru(const char *s, int64_t m) {
    const unsigned char *q = (const unsigned char *)s;
    int64_t p1, p2;
    int64_t k1 = nusa_akhiran_maks(q, m, 0, &p1);
    int64_t k2 = nusa_akhiran_maks(q, m, 1, &p2);
    int64_t kanan = k2 > k1 ? k2 : k1, p = k2 > k1 ? p2 : p1;
    if (kanan + p <= m && memcmp(q, q + p, (size_t)kanan) == 0)
        return (nusa_pola){q, m, kanan, p, m - p};
    int64_t sisa = m - kanan + 1;
    return (nusa_pola){q, m, kanan, kanan > sisa ? kanan : sisa, 0};
}

/* Kemunculan pertama yang mulai pada `pos` atau sesudahnya, atau -1. */
static int64_t nusa_pola_cari(const nusa_pola *a, const char *s, int64_t n, int64_t pos) {
    const unsigned char *h = (const unsigned char *)s, *q = a->q;
    int64_t m = a->m, kanan = a->kanan, ingat = 0;
    while (n - pos >= m) {
        if (ingat == 0) {
            /* Lompat ke tempat byte pertama paruh kanan cocok. */
            const unsigned char *t = memchr(h + pos + kanan, q[kanan], (size_t)(n - m - pos + 1));
            if (!t) return -1;
            pos = t - h - kanan;
        }
        int64_t k = kanan > ingat ? kanan : ingat;
        while (k < m && q[k] == h[pos + k]) k++;
        if (k < m) {
            pos += k - kanan + 1;
            ingat = 0;
            continue;
        }
        k = kanan;
        while (k > ingat && q[k - 1] == h[pos + k - 1]) k--;
        if (k <= ingat) return pos;
        pos += a->geser;
        ingat = a->ingat;
    }
    return -1;
}

int64_t nusa_teks_cari(const char *p, int64_t n, const char *q, int64_t m) {
    if (m == 0) return 0;
    if (m > n) return -1;
    nusa_pola pola = nusa_pola_baru(q, m);
    return nusa_pola_cari(&pola, p, n, 0);
}

typedef struct { void *data; int64_t panjang, kap; } nusa_daftar;

/* Bagian-bagiannya berbagi penyangga dengan teks asalnya. */
void nusa_teks_pisah(nusa_daftar *hasil, const char *p, int64_t n, nusa_penyangga *pemilik,
                     const char *q, int64_t m) {
    nusa_daftar d = {NULL, 0, 0};
    nusa_teks t;
    if (m == 0) {
        for (int64_t i = 0; i < n; i++) {
            t = (nusa_teks){p + i, 1, pemilik};
            nusa_daftar_tambah(&d.data, &d.panjang, &d.kap, &t, sizeof t);
        }
    } else {
        nusa_pola pola = nusa_pola_baru(q, m);
        int64_t awal = 0, i;
        while ((i = nusa_pola_cari(&pola, p, n, awal)) >= 0) {
            t = (nusa_teks){p + awal, i - awal, pemilik};
            nusa_daftar_tambah(&d.data, &d.panjang, &d.kap, &t, sizeof t);
            awal = i + m;
        }
        t = (nusa_teks){p + awal, n - awal, pemilik};
        nusa_daftar_tambah(&d.data, &d.panjang, &d.kap, &t, sizeof t);
    }
    if (pemilik) pemilik->acuan += d.panjang;
    *hasil = d;
}

/* Baris-baris `p` tanpa `\n` atau `\r\n` penutupnya. */
void nusa_teks_baris(nusa_daftar *hasil, const char *p, int64_t n, nusa_penyangga *pemilik) {
    nusa_daftar d = {NULL, 0, 0};
    const char *akhir = p + n;
    while (p < akhir) {
        const char *q = memchr(p, '\n', (size_t)(akhir - p));
        int64_t k = (q ? q : akhir) - p;
        nusa_teks t = {p, q && k > 0 && q[-1] == '\r' ? k - 1 : k, pemilik};
        nusa_daftar_tambah(&d.data, &d.panjang, &d.kap, &t, sizeof t);
        p += q ? k + 1 : k;
    }
    if (pemilik) pemilik->acuan += d.panjang;
    *hasil = d;
}

/* Semua `q` di `p` menjadi `b`. */
void nusa_teks_ganti(nusa_teks *hasil, const char *p, int64_t n, nusa_penyangga *pemilik,
                     const char *q, int64_t m, const char *b, int64_t bn) {
    int64_t ada = 0, i = 0, awal = 0, total;
    nusa_pola pola;
    if (m > 0) {
        pola = nusa_pola_baru(q, m);
        while ((i = nusa_pola_cari(&pola, p, n, i)) >= 0) {
            ada++;
            i += m;
        }
    }
    if (ada == 0) {
        nusa_teks_bagi(hasil, p, n, pemilik);
        return;
    }
    if (__builtin_mul_overflow(ada, bn, &total) || __builtin_add_overflow(total, n - ada * m, &total))
        nusa_gagal(NUSA_MEMORI_HABIS, 0);
    nusa_penyangga *baru = nusa_penyangga_baru(0, total, 0);
    char *t = baru->byte;
    while ((i = nusa_pola_cari(&pola, p, n, awal)) >= 0) {
        memcpy(t, p + awal, (size_t)(i - awal));
        t += i - awal;
        memcpy(t, b, (size_t)bn);
        t += bn;
        awal = i + m;
    }
    memcpy(t, p + awal, (size_t)(n - awal));
    *hasil = (nusa_teks){baru->byte, total, baru};
}

/* Sambungan `d[0..n]` dengan `q` di antaranya. */
void nusa_teks_gabung(nusa_teks *hasil, const nusa_teks *d, int64_t n, const char *q, int64_t m) {
    if (n == 1) {
        nusa_teks_bagi(hasil, d->p, d->n, d->pemilik);
        return;
    }
    int64_t total = 0;
    if (n > 1 && __builtin_mul_overflow(n - 1, m, &total)) nusa_gagal(NUSA_MEMORI_HABIS, 0);
    for (int64_t i = 0; i < n; i++)
        if (__builtin_add_overflow(total, d[i].n, &total)) nusa_gagal(NUSA_MEMORI_HABIS, 0);
    nusa_penyangga *baru = nusa_penyangga_baru(0, total, 0);
    char *t = baru->byte;
    for (int64_t i = 0; i < n; i++) {
        if (i > 0) {
            memcpy(t, q, (size_t)m);
            t += m;
        }
        memcpy(t, d[i].p, (size_t)d[i].n);
        t += d[i].n;
    }
    *hasil = (nusa_teks){baru->byte, total, baru};
}

static int64_t nusa_angka(const char *p, int64_t n, int64_t i) {
    while (i < n && p[i] >= '0' && p[i] <= '9') i++;
    return i;
}

static int64_t nusa_tanda(const char *p, int64_t n, int64_t i) {
    return i + (i < n && (p[i] == '+' || p[i] == '-'));
}

/* Baca `[+-]?angka+` di rentang [lo, hi]; `hi` pola bit tanpa tanda.
 * Hasilnya 0 atau kode galat. */
static int32_t nusa_baca_bulat(const char *p, int64_t n, int64_t lo, uint64_t hi, int64_t *hasil) {
    int64_t i = nusa_tanda(p, n, 0);
    if (i == n || nusa_angka(p, n, i) != n) return NUSA_BUKAN_BILANGAN;
    int negatif = p[0] == '-';
    uint64_t v = 0, batas = negatif ? (uint64_t)0 - (uint64_t)lo : hi;
    for (; i < n; i++) {
        if (__builtin_mul_overflow(v, (uint64_t)10, &v) ||
            __builtin_add_overflow(v, (uint64_t)(p[i] - '0'), &v) || v > batas)
            return 1;
    }
    *hasil = (int64_t)(negatif ? (uint64_t)0 - v : v);
    return 0;
}

int64_t nusa_teks_ke_bulat(const char *p, int64_t n, int64_t lo, int64_t hi, int32_t baris) {
    int64_t v = 0;
    int32_t galat = nusa_baca_bulat(p, n, lo, (uint64_t)hi, &v);
    if (galat) nusa_gagal(galat, baris);
    return v;
}

int32_t nusa_teks_bisa_bil(const char *p, int64_t n) {
    int64_t v;
    return nusa_baca_bulat(p, n, INT64_MIN, INT64_MAX, &v) == 0;
}

/* `[+-]?angka+(.angka+)?([eE][+-]?angka+)?` */
int32_t nusa_teks_bisa_pecah(const char *p, int64_t n) {
    int64_t awal = nusa_tanda(p, n, 0), i = nusa_angka(p, n, awal);
    if (i == awal) return 0;
    if (i < n && p[i] == '.') {
        awal = i + 1;
        i = nusa_angka(p, n, awal);
        if (i == awal) return 0;
    }
    if (i < n && (p[i] == 'e' || p[i] == 'E')) {
        awal = nusa_tanda(p, n, i + 1);
        i = nusa_angka(p, n, awal);
        if (i == awal) return 0;
    }
    return i == n;
}

/* Angka bermakna yang menentukan pembulatan `double` tidak lebih dari 768;
 * sisanya cukup diwakili satu angka bukan nol. Dengan begitu `strtod` menerima
 * teks pendek tanpa titik desimal: waktunya tidak bergantung pada panjang
 * teks, dan hasilnya tidak bergantung pada lokal. */
#define NUSA_ANGKA_BERMAKNA 800

double nusa_teks_ke_pecah(const char *p, int64_t n, int32_t baris) {
    if (!nusa_teks_bisa_pecah(p, n)) nusa_gagal(NUSA_BUKAN_BILANGAN, baris);
    char s[NUSA_ANGKA_BERMAKNA + 32];
    int ada = 0, sisa = 0, pecahan = 0;
    int64_t pangkat = 0, e = 0, i = nusa_tanda(p, n, 0);
    for (; i < n && p[i] != 'e' && p[i] != 'E'; i++) {
        if (p[i] == '.') {
            pecahan = 1;
            continue;
        }
        if ((ada > 0 || p[i] != '0') && ada < NUSA_ANGKA_BERMAKNA) {
            s[ada++] = p[i];
            pangkat -= pecahan;
        } else if (ada == 0) {
            pangkat -= pecahan;
        } else {
            sisa |= p[i] != '0';
            pangkat += !pecahan;
        }
    }
    if (sisa) {
        s[ada++] = '1';
        pangkat--;
    }
    if (i < n) {
        int minus = p[i + 1] == '-';
        for (i = nusa_tanda(p, n, i + 1); i < n; i++)
            if (e < INT64_MAX / 100) e = e * 10 + (p[i] - '0');
        pangkat += minus ? -e : e;
    }
    if (pangkat > 99999) pangkat = 99999;
    if (pangkat < -99999) pangkat = -99999;
    double v = 0;
    if (ada > 0) {
        snprintf(s + ada, sizeof s - (size_t)ada, "e%lld", (long long)pangkat);
        v = strtod(s, NULL);
    }
    return p[0] == '-' ? -v : v;
}

void nusa_tulis_varian(int32_t tag, const nusa_teks *tabel, int32_t n) {
    if (tag >= 0 && tag < n) fwrite(tabel[tag].p, 1, (size_t)tabel[tag].n, stdout);
    else printf("<varian %d>", (int)tag);
}

void nusa_cetak_varian(int32_t tag, const nusa_teks *tabel, int32_t n) {
    nusa_tulis_varian(tag, tabel, n);
    putchar('\n');
}

/* Dunia luar: papan ketik (stdin), berkas, dan argumen baris perintah. Aturan
 * dan pesannya sama dengan penafsir (`src/tafsir/sistem.rs`). */

/* Batas satu kali baca, supaya berkas tanpa ujung (`/dev/zero`) berakhir
 * dengan galat, bukan dengan memori mesin yang habis. */
#define NUSA_BACA_MAKS ((int64_t)1 << 30)
#define NUSA_JALUR_MAKS 4096

static char nusa_masukan[64 << 10];
static size_t nusa_masukan_awal, nusa_masukan_akhir;
static int nusa_masukan_habis;

/* Masih ada byte di penyangga masukan; diisi ulang bila kosong. Keluaran
 * hanya disiram bila memang akan menunggu, jadi menyaring berkas besar
 * lewat pipa tetap cepat. */
static int nusa_masukan_isi(int32_t baris) {
    if (nusa_masukan_awal < nusa_masukan_akhir) return 1;
    if (nusa_masukan_habis) return 0;
    fflush(stdout);
    size_t ada = 0;
#ifdef NUSA_POSIX
    ssize_t n;
    do n = read(0, nusa_masukan, sizeof nusa_masukan);
    while (n < 0 && errno == EINTR);
    /* Stdin yang ditutup sama dengan masukan kosong. */
    if (n < 0 && errno != EBADF) nusa_gagal(NUSA_MASUKAN_RUSAK, baris);
    if (n > 0) ada = (size_t)n;
#else
    int c;
    while (ada < sizeof nusa_masukan && (c = getchar()) != EOF) {
        nusa_masukan[ada++] = (char)c;
        if (c == '\n') break;
    }
    if (ferror(stdin)) nusa_gagal(NUSA_MASUKAN_RUSAK, baris);
#endif
    nusa_masukan_awal = 0;
    nusa_masukan_akhir = ada;
    nusa_masukan_habis = ada == 0;
    return ada > 0;
}

int32_t nusa_ada_baris(int32_t baris) { return nusa_masukan_isi(baris); }

/* Penyangga `b` (boleh NULL) dengan ruang sedikitnya `butuh` byte. */
static nusa_penyangga *nusa_penyangga_tumbuh(nusa_penyangga *b, int64_t butuh) {
    if (b && b->kap >= butuh) return b;
    int64_t kap = b && b->kap * 2 > butuh ? b->kap * 2 : butuh;
    nusa_penyangga *c = realloc(b, sizeof *c + (size_t)kap);
    if (!c) nusa_gagal(NUSA_MEMORI_HABIS, 0);
    if (!b) {
        c->acuan = 1;
        c->awal = c->akhir = 0;
        c->depan = c->belakang = 0;
    }
    c->kap = kap;
    return c;
}

void nusa_baca_baris(nusa_teks *hasil, const char *tanya, int64_t tn, int32_t baris) {
    if (tn > 0) fwrite(tanya, 1, (size_t)tn, stdout);
    if (!nusa_masukan_isi(baris)) nusa_gagal(NUSA_MASUKAN_HABIS, baris);
    nusa_penyangga *b = NULL;
    do {
        const char *p = nusa_masukan + nusa_masukan_awal;
        const char *q = memchr(p, '\n', nusa_masukan_akhir - nusa_masukan_awal);
        int64_t k = (q ? q : nusa_masukan + nusa_masukan_akhir) - p;
        nusa_masukan_awal += (size_t)k + (q != NULL);
        if (!b && q) {
            /* Seluruh barisnya ada di penyangga masukan. */
            nusa_teks_isi(hasil, p, k > 0 && q[-1] == '\r' ? k - 1 : k);
            return;
        }
        int64_t n = b ? b->akhir : 0;
        if (k > NUSA_BACA_MAKS - n) nusa_gagal(NUSA_BARIS_PANJANG, baris);
        b = nusa_penyangga_tumbuh(b, n + k);
        memcpy(b->byte + n, p, (size_t)k);
        b->akhir = n + k;
        if (q) {
            if (b->akhir > 0 && b->byte[b->akhir - 1] == '\r') b->akhir--;
            break;
        }
    } while (nusa_masukan_isi(baris));
    *hasil = (nusa_teks){b->byte, b->akhir, b};
}

/* Bukan `errno`: jalur kosong atau memuat byte nol. */
#define NUSA_NAMA_SALAH (-1)

_Noreturn static void nusa_gagal_berkas(const char *p, int64_t n, int galat, int tulis,
                                        int32_t baris) {
    const char *sebab = NULL;
    switch (galat) {
    case 0: sebab = "lebih dari 1 GiB"; break;
    case ENOENT:
    case ENOTDIR: sebab = tulis ? "direktorinya tidak ditemukan" : "tidak ditemukan"; break;
    case EACCES:
    case EPERM: sebab = "akses ditolak"; break;
    case EISDIR: sebab = "itu direktori"; break;
    case ENAMETOOLONG: sebab = "nama terlalu panjang"; break;
    case ENOSPC: sebab = "ruang penyimpanan habis"; break;
#ifdef EDQUOT
    case EDQUOT: sebab = "ruang penyimpanan habis"; break;
#endif
#ifdef EROFS
    case EROFS: sebab = "penyimpanannya hanya bisa dibaca"; break;
#endif
    case NUSA_NAMA_SALAH: sebab = "nama tidak sah"; break;
    default: break;
    }
    fflush(stdout);
    fputs("Nusa: berkas `", stderr);
    fwrite(p, 1, (size_t)(n < 256 ? n : 256), stderr);
    fputs(tulis ? "` tidak bisa ditulis (" : "` tidak bisa dibaca (", stderr);
    if (sebab) fputs(sebab, stderr);
    else fprintf(stderr, "galat sistem %d", galat);
    fputc(')', stderr);
    nusa_pada(baris);
    fputc('\n', stderr);
    fflush(stderr);
    exit(1);
}

/* Salin jalur menjadi string C; hasilnya 0 atau kode galat. */
static int nusa_jalur(char *ke, const char *p, int64_t n) {
    if (n > NUSA_JALUR_MAKS) return ENAMETOOLONG;
    if (n == 0 || memchr(p, 0, (size_t)n)) return ENOENT;
    memcpy(ke, p, (size_t)n);
    ke[n] = 0;
    return 0;
}

#ifdef NUSA_POSIX
/* Tutup `fd`; 1 bila ia terbuka dan berupa berkas biasa. */
static int32_t nusa_berkas_biasa(int fd) {
    struct stat st;
    if (fd < 0) return 0;
    int32_t biasa = fstat(fd, &st) == 0 && S_ISREG(st.st_mode);
    close(fd);
    return biasa;
}
#endif

int32_t nusa_bisa_baca(const char *p, int64_t n) {
    char jalur[NUSA_JALUR_MAKS + 1];
    if (nusa_jalur(jalur, p, n)) return 0;
#ifdef NUSA_POSIX
    /* Dibuka dulu, baru diperiksa: berkasnya tidak dapat ditukar di antara
     * keduanya. Tanpa menunggu, supaya pipa bernama tidak menggantung. */
    int fd = open(jalur, O_RDONLY | O_NONBLOCK | O_NOCTTY);
    return nusa_berkas_biasa(fd);
#else
    FILE *f = fopen(jalur, "rb");
    if (!f) return 0;
    fclose(f);
    return 1;
#endif
}

void nusa_baca_berkas(nusa_teks *hasil, const char *p, int64_t n, int32_t baris) {
    char jalur[NUSA_JALUR_MAKS + 1];
    int galat = nusa_jalur(jalur, p, n);
    if (galat) nusa_gagal_berkas(p, n, galat, 0, baris);
    FILE *f = fopen(jalur, "rb");
    if (!f) nusa_gagal_berkas(p, n, errno, 0, baris);
    int64_t kira = 4096;
#ifdef NUSA_POSIX
    struct stat st;
    /* Satu byte lebih, supaya ujungnya ketahuan tanpa memperbesar. */
    if (fstat(fileno(f), &st) == 0 && S_ISREG(st.st_mode) && st.st_size > 0) {
        if (st.st_size > NUSA_BACA_MAKS) nusa_gagal_berkas(p, n, 0, 0, baris);
        kira = (int64_t)st.st_size + 1;
    }
#endif
    nusa_penyangga *b = nusa_penyangga_tumbuh(NULL, kira);
    for (;;) {
        size_t ruang = (size_t)(b->kap - b->akhir);
        errno = 0;
        size_t k = fread(b->byte + b->akhir, 1, ruang, f);
        b->akhir += (int64_t)k;
        if (b->akhir > NUSA_BACA_MAKS) nusa_gagal_berkas(p, n, 0, 0, baris);
        if (k == ruang) {
            b = nusa_penyangga_tumbuh(b, b->kap + 1);
            continue;
        }
        if (ferror(f)) nusa_gagal_berkas(p, n, errno, 0, baris);
        break;
    }
    fclose(f);
    *hasil = (nusa_teks){b->byte, b->akhir, b};
}

/* Buat berkas atau ganti isinya; dengan `tambah`, sambung di ujungnya. */
void nusa_tulis_berkas(const char *p, int64_t n, const char *isi, int64_t m, int32_t tambah,
                       int32_t baris) {
    char jalur[NUSA_JALUR_MAKS + 1];
    int galat = nusa_jalur(jalur, p, n);
    if (galat) nusa_gagal_berkas(p, n, galat == ENOENT ? NUSA_NAMA_SALAH : galat, 1, baris);
    FILE *f = fopen(jalur, tambah ? "ab" : "wb");
    if (!f) nusa_gagal_berkas(p, n, errno, 1, baris);
    /* Tanpa penyangga: `m` byte ditulis sekaligus, jadi tambahan dari dua
     * program ke satu berkas tidak saling menyela. */
    setvbuf(f, NULL, _IONBF, 0);
#ifdef NUSA_POSIX
    /* `/dev/stderr` atau terminal: yang dicetak lebih dulu tampil lebih dulu. */
    struct stat st;
    if (fstat(fileno(f), &st) != 0 || !S_ISREG(st.st_mode)) fflush(stdout);
#endif
    errno = 0;
    if (m > 0 && fwrite(isi, 1, (size_t)m, f) != (size_t)m) nusa_gagal_berkas(p, n, errno, 1, baris);
    if (fclose(f) != 0) nusa_gagal_berkas(p, n, errno, 1, baris);
}

/* Tanpa mengubah apa pun: berkas yang ada dibuka tanpa dikosongkan, dan
 * direktori diuji dengan berkas percobaan yang langsung dihapus (izin saja
 * tidak cukup: penyimpanannya bisa hanya-baca). */
int32_t nusa_bisa_tulis(const char *p, int64_t n) {
    char jalur[NUSA_JALUR_MAKS + 64];
    if (nusa_jalur(jalur, p, n)) return 0;
#ifdef NUSA_POSIX
    int fd = open(jalur, O_WRONLY | O_NONBLOCK | O_NOCTTY);
    if (fd >= 0) return nusa_berkas_biasa(fd);
    if (errno != ENOENT) return 0;
    long nomor = (long)getpid();
#else
    FILE *ada = fopen(jalur, "r+b");
    if (ada) {
        fclose(ada);
        return 1;
    }
    long nomor = 0;
#endif
    size_t awal = (size_t)n;
    while (awal > 0 && jalur[awal - 1] != '/') awal--;
    if (awal == (size_t)n) return 0;
    for (int ke = 0; ke < 16; ke++) {
        snprintf(jalur + awal, sizeof jalur - awal, ".nusa-%ld-%d", nomor, ke);
        FILE *f = fopen(jalur, "wbx");
        if (f) {
            fclose(f);
            return remove(jalur) == 0;
        }
        if (errno != EEXIST) return 0;
    }
    return 0;
}

/* Isinya milik sistem dan hidup selama program: tanpa pemilik, seperti
 * literal. */
void nusa_argumen(nusa_daftar *hasil) {
    nusa_daftar d = {NULL, 0, 0};
    for (int32_t i = 0; i < nusa_argc; i++) {
        nusa_teks t = {nusa_argv[i], (int64_t)strlen(nusa_argv[i]), NULL};
        nusa_daftar_tambah(&d.data, &d.panjang, &d.kap, &t, sizeof t);
    }
    *hasil = d;
}

void nusa_cetak_bil(int64_t v) { printf("%lld\n", (long long)v); }
void nusa_tulis_bil(int64_t v) { printf("%lld", (long long)v); }
void nusa_cetak_nat(int64_t v) { printf("%llu\n", (unsigned long long)v); }
void nusa_tulis_nat(int64_t v) { printf("%llu", (unsigned long long)v); }
/* NaN selalu dicetak "nan": tanda bit NaN bergantung pada perangkat keras
   dan pelipatan konstanta, jadi tidak boleh bocor ke keluaran. */
void nusa_tulis_pecah(double v) {
    if (v != v) {
        fputs("nan", stdout);
    } else {
        printf("%g", v);
    }
}
void nusa_cetak_pecah(double v) {
    nusa_tulis_pecah(v);
    putchar('\n');
}
void nusa_cetak_log(int32_t v) { printf("%s\n", v ? "benar" : "salah"); }
void nusa_tulis_log(int32_t v) { printf("%s", v ? "benar" : "salah"); }
void nusa_cetak_huruf(int8_t v) { putchar((unsigned char)v); putchar('\n'); }
void nusa_tulis_huruf(int8_t v) { putchar((unsigned char)v); }
void nusa_cetak_teks(const char *p, int64_t n) { fwrite(p, 1, (size_t)n, stdout); putchar('\n'); }
void nusa_tulis_teks(const char *p, int64_t n) { fwrite(p, 1, (size_t)n, stdout); }

/* ---- `Peta<K, V>` dan `Himpunan<T>` ----
 *
 * Isinya deretan entri `{ hash, kunci, nilai }` menurut urutan ditambahkan,
 * dan `indeks` memetakan hash ke letaknya. Penunjuk null berarti kosong.
 *
 * Bit teratas `hash` entri yang hidup selalu 1. Entri yang dihapus menjadi
 * lubang sampai tabelnya penuh, dan deretan lubang mencatat panjangnya di
 * kedua ujungnya, jadi dilewati dalam satu langkah: mengambil lalu menghapus
 * isi pertama berulang kali tetap linear.
 *
 * Aturannya sama dengan penafsir (`src/tafsir/peta.rs`). */

typedef struct {
    int64_t hidup; /* harus pertama: dibaca langsung oleh kode IR */
    int64_t terpakai, kap;
    char *entri;
    uint64_t *indeks; /* 2 * kap slot; 40 bit letak + 1, selebihnya hash */
} nusa_peta;

/* Keadaan SipHash-1-3, satu kata 64-bit per putaran. */
typedef struct { uint64_t v0, v1, v2, v3; } nusa_sip;

/* Seperti apa entri sebuah peta; dibuat pembangkit IR. */
typedef struct {
    int64_t langkah;      /* ukuran satu entri */
    int64_t kunci, nilai; /* letaknya di entri */
    int64_t ukuran;       /* ukuran kunci */
    int64_t macam;        /* 1, 4, 8: satu kata; 0: teks; -1: `serap` dan `sama` */
    void (*serap)(void *kunci, nusa_sip *s);
    int32_t (*sama)(void *a, void *b);
} nusa_jenis;

#define NUSA_HIDUP ((uint64_t)1 << 63)
#define NUSA_LETAK (((uint64_t)1 << 40) - 1)
#define NUSA_SEBARIS static inline __attribute__((always_inline))
#define NUSA_PUTAR(x, b) ((x) << (b) | (x) >> (64 - (b)))

/* Kunci hash acak, dipilih sekali per proses: masukan dari luar tidak dapat
 * disusun supaya semuanya bertabrakan. */
static uint64_t nusa_acak[2];

static void nusa_siapkan_acak(void) {
    static int siap;
    if (siap) return;
    siap = 1;
    FILE *f = fopen("/dev/urandom", "rb");
    if (f) {
        setvbuf(f, NULL, _IONBF, 0);
        size_t n = fread(nusa_acak, sizeof nusa_acak, 1, f);
        fclose(f);
        if (n == 1) return;
    }
    nusa_acak[0] = (uint64_t)time(NULL) ^ (uint64_t)(uintptr_t)&f;
    nusa_acak[1] = (uint64_t)clock() ^ (uint64_t)(uintptr_t)f ^ (uint64_t)(uintptr_t)&siap << 20;
}

NUSA_SEBARIS void nusa_sip_putaran(nusa_sip *s) {
    s->v0 += s->v1, s->v2 += s->v3;
    s->v1 = NUSA_PUTAR(s->v1, 13) ^ s->v0;
    s->v3 = NUSA_PUTAR(s->v3, 16) ^ s->v2;
    s->v0 = NUSA_PUTAR(s->v0, 32);
    s->v2 += s->v1, s->v0 += s->v3;
    s->v1 = NUSA_PUTAR(s->v1, 17) ^ s->v2;
    s->v3 = NUSA_PUTAR(s->v3, 21) ^ s->v0;
    s->v2 = NUSA_PUTAR(s->v2, 32);
}

NUSA_SEBARIS void nusa_sip_kata(nusa_sip *s, uint64_t w) {
    s->v3 ^= w;
    nusa_sip_putaran(s);
    s->v0 ^= w;
}

/* Byte `p[0..n]`; kata terakhirnya memuat panjangnya. */
NUSA_SEBARIS void nusa_sip_byte(nusa_sip *s, const char *p, int64_t n) {
    uint64_t w = (uint64_t)n << 56, x = 0;
    for (; n >= 8; p += 8, n -= 8) {
        memcpy(&x, p, 8);
        nusa_sip_kata(s, x);
    }
    x = 0;
    if (n & 4) {
        uint32_t a, b;
        memcpy(&a, p, 4);
        memcpy(&b, p + n - 4, 4);
        x = (uint64_t)b << (8 * (n - 4)) | a;
    } else if (n > 0) {
        x = (uint64_t)(uint8_t)p[0] | (uint64_t)(uint8_t)p[n / 2] << (8 * (n / 2)) |
            (uint64_t)(uint8_t)p[n - 1] << (8 * (n - 1));
    }
    nusa_sip_kata(s, w | x);
}

/* Bagian kunci bertingkat, dipanggil dari `serap`. */
void nusa_serap(nusa_sip *s, int64_t w) { nusa_sip_kata(s, (uint64_t)w); }

void nusa_serap_teks(nusa_sip *s, const char *p, int64_t n) {
    nusa_sip_kata(s, (uint64_t)n);
    nusa_sip_byte(s, p, n);
}

NUSA_SEBARIS uint64_t nusa_kata(const void *p, int64_t macam) {
    uint8_t a;
    uint32_t b;
    uint64_t c;
    switch (macam) {
    case 1: memcpy(&a, p, 1); return a;
    case 4: memcpy(&b, p, 4); return b;
    default: memcpy(&c, p, 8); return c;
    }
}

NUSA_SEBARIS uint64_t nusa_cincang(const nusa_jenis *j, const void *k, int64_t macam) {
    nusa_sip s = {
        nusa_acak[0] ^ 0x736f6d6570736575u,
        nusa_acak[1] ^ 0x646f72616e646f6du,
        nusa_acak[0] ^ 0x6c7967656e657261u,
        nusa_acak[1] ^ 0x7465646279746573u,
    };
    if (macam > 0) {
        nusa_sip_kata(&s, nusa_kata(k, macam));
    } else if (macam == 0) {
        const nusa_teks *t = k;
        nusa_sip_byte(&s, t->p, t->n);
    } else {
        j->serap((void *)k, &s);
    }
    s.v2 ^= 0xff;
    nusa_sip_putaran(&s);
    nusa_sip_putaran(&s);
    nusa_sip_putaran(&s);
    return (s.v0 ^ s.v1 ^ s.v2 ^ s.v3) | NUSA_HIDUP;
}

NUSA_SEBARIS int nusa_kunci_sama(const nusa_jenis *j, const void *a, const void *b, int64_t macam) {
    if (macam > 0) return nusa_kata(a, macam) == nusa_kata(b, macam);
    if (macam < 0) return j->sama((void *)a, (void *)b);
    const nusa_teks *x = a, *y = b;
    return nusa_teks_sama(x->p, x->n, y->p, y->n);
}

/* Entri berkunci `k` yang hash-nya `h`, atau null. */
NUSA_SEBARIS char *nusa_letak(const nusa_peta *p, const nusa_jenis *j, const void *k, uint64_t h,
                              int64_t macam) {
    uint64_t topeng = 2 * (uint64_t)p->kap - 1, potongan = NUSA_PUTAR(h, 20) & ~NUSA_LETAK;
    for (uint64_t s = h & topeng, isi; (isi = p->indeks[s]) != 0; s = (s + 1) & topeng) {
        if ((isi & ~NUSA_LETAK) != potongan) continue;
        char *e = p->entri + (int64_t)((isi & NUSA_LETAK) - 1) * j->langkah;
        if (nusa_kata(e, 8) == h && nusa_kunci_sama(j, e + j->kunci, k, macam)) return e;
    }
    return NULL;
}

/* Jalankan `f` yang disisipkan dengan `macam` tetap, supaya jalur kunci yang
 * lazim tidak bercabang per langkah. */
#define NUSA_MENURUT_MACAM(j, f)        \
    switch ((j)->macam) {               \
    case 0: return f(0);                \
    case 1: return f(1);                \
    case 4: return f(4);                \
    case 8: return f(8);                \
    default: return f(-1);              \
    }

void *nusa_peta_cari(const nusa_peta *p, const nusa_jenis *j, const void *k) {
    if (!p || p->hidup == 0) return NULL;
#define NUSA_CARI(m) nusa_letak(p, j, k, nusa_cincang(j, k, m), m)
    NUSA_MENURUT_MACAM(j, NUSA_CARI)
}

static void nusa_tautkan(nusa_peta *p, uint64_t h, int64_t i) {
    uint64_t topeng = 2 * (uint64_t)p->kap - 1, s = h & topeng;
    while (p->indeks[s]) s = (s + 1) & topeng;
    p->indeks[s] = (NUSA_PUTAR(h, 20) & ~NUSA_LETAK) | ((uint64_t)i + 1);
}

/* Beri tempat untuk satu entri lagi: buang lubangnya bila cukup banyak, atau
 * lipat duakan tabelnya. Biayanya terbagi ke kap/4 penambahan atau lebih. */
static void nusa_peta_sediakan(nusa_peta *p, const nusa_jenis *j) {
    int64_t u = j->langkah;
    if (p->hidup < p->terpakai) {
        char *ke = p->entri;
        for (int64_t i = 0; i < p->terpakai; i++) {
            char *dari = p->entri + i * u;
            if (!(nusa_kata(dari, 8) & NUSA_HIDUP)) continue;
            if (ke != dari) memcpy(ke, dari, (size_t)u);
            ke += u;
        }
        p->terpakai = p->hidup;
    }
    if (p->hidup >= p->kap / 4 * 3) {
        int64_t baru = p->kap ? p->kap * 2 : 4, byte;
        if (baru > (int64_t)(NUSA_LETAK / 2) || __builtin_mul_overflow(baru, u, &byte) ||
            (uint64_t)byte > SIZE_MAX || (uint64_t)baru > SIZE_MAX / (2 * sizeof *p->indeks))
            nusa_gagal(NUSA_MEMORI_HABIS, 0);
        char *entri = realloc(p->entri, (size_t)byte);
        if (!entri) nusa_gagal(NUSA_MEMORI_HABIS, 0);
        p->entri = entri;
        free(p->indeks);
        p->indeks = malloc((size_t)baru * 2 * sizeof *p->indeks);
        if (!p->indeks) nusa_gagal(NUSA_MEMORI_HABIS, 0);
        p->kap = baru;
    }
    memset(p->indeks, 0, (size_t)p->kap * 2 * sizeof *p->indeks);
    for (int64_t i = 0; i < p->terpakai; i++) nusa_tautkan(p, nusa_kata(p->entri + i * u, 8), i);
}

NUSA_SEBARIS int32_t nusa_masuk(nusa_peta *p, const nusa_jenis *j, const void *k, char **entri,
                                int64_t macam) {
    uint64_t h = nusa_cincang(j, k, macam);
    if (p->hidup > 0 && (*entri = nusa_letak(p, j, k, h, macam)) != NULL) return 0;
    if (p->terpakai == p->kap) nusa_peta_sediakan(p, j);
    int64_t i = p->terpakai++;
    char *e = *entri = p->entri + i * j->langkah;
    memcpy(e, &h, 8);
    memcpy(e + j->kunci, k, (size_t)(macam > 0 ? macam : j->ukuran));
    p->hidup++;
    nusa_tautkan(p, h, i);
    return 1;
}

/* Entri untuk kunci `k`. Bila baru ditambahkan (hasilnya 1), nilainya belum
 * diisi. */
int32_t nusa_peta_masuk(nusa_peta **pp, const nusa_jenis *j, const void *k, char **entri) {
    nusa_peta *p = *pp;
    if (!p) {
        nusa_siapkan_acak();
        p = *pp = calloc(1, sizeof *p);
        if (!p) nusa_gagal(NUSA_MEMORI_HABIS, 0);
    }
#define NUSA_MASUK(m) nusa_masuk(p, j, k, entri, m)
    NUSA_MENURUT_MACAM(j, NUSA_MASUK)
}

/* Jadikan entri berkunci `k` lubang. Isinya masih dapat dibaca pemanggil
 * sampai ada kunci yang ditambahkan; null bila kuncinya tidak ada. */
void *nusa_peta_hapus(nusa_peta *p, const nusa_jenis *j, const void *k) {
    char *e = nusa_peta_cari(p, j, k);
    if (!e) return NULL;
    uint64_t kiri = 0, kanan = 0, h;
    if (e > p->entri) {
        h = nusa_kata(e - j->langkah, 8);
        if (!(h & NUSA_HIDUP)) kiri = h;
    }
    if (e + j->langkah < p->entri + p->terpakai * j->langkah) {
        h = nusa_kata(e + j->langkah, 8);
        if (!(h & NUSA_HIDUP)) kanan = h;
    }
    h = kiri + kanan + 1;
    memcpy(e, &h, 8);
    memcpy(e - (int64_t)kiri * j->langkah, &h, 8);
    memcpy(e + (int64_t)kanan * j->langkah, &h, 8);
    p->hidup--;
    return e;
}

/* Entri hidup sesudah `e` (null: yang pertama), atau null bila habis. */
void *nusa_peta_maju(const nusa_peta *p, int64_t langkah, char *e) {
    if (!p) return NULL;
    char *akhir = p->entri + p->terpakai * langkah;
    e = e ? e + langkah : p->entri;
    if (e < akhir) {
        uint64_t h = nusa_kata(e, 8);
        if (!(h & NUSA_HIDUP)) e += (int64_t)h * langkah;
    }
    return e < akhir ? e : NULL;
}

/* Isinya sama, dalam urutan apa pun? `sama` membandingkan nilainya (null untuk
 * `Himpunan`). */
int32_t nusa_peta_sama(const nusa_peta *a, const nusa_peta *b, const nusa_jenis *j,
                       int32_t (*sama)(void *, void *)) {
    int64_t n = a ? a->hidup : 0;
    if (n != (b ? b->hidup : 0)) return 0;
    if (n == 0) return 1;
    for (char *e = NULL; (e = nusa_peta_maju(a, j->langkah, e)) != NULL;) {
        char *f = nusa_letak(b, j, e + j->kunci, nusa_kata(e, 8), j->macam);
        if (!f) return 0;
        if (sama && !nusa_sama_isi(e + j->nilai, 1, f + j->nilai, 1, 0, sama)) return 0;
    }
    return 1;
}

/* `lepas` (boleh null) melepas isi satu entri, dan melewati lubang. */
void nusa_peta_lepas(nusa_peta *p, int64_t langkah, void (*lepas)(void *)) {
    if (!p) return;
    char *entri = p->entri;
    int64_t n = p->terpakai;
    free(p->indeks);
    free(p);
    if (lepas)
        nusa_lepas_isi(entri, n, langkah, lepas);
    else
        free(entri);
}
