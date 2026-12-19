//! Penafsir (interpreter) Nusa.
//!
//! Program diturunkan sekali menjadi kode terselesaikan ([`kode`]): nama
//! variabel menjadi slot bingkai, tipe numerik menjadi deskriptor, dan
//! pemanggilan menjadi indeks. Mesin ([`mesin`]) lalu menjalankannya tanpa
//! pencarian nama atau tabel hash di jalur panas.
//!
//! Penjaga runtime, semantik bilangan, dan keluarannya dibuat sama dengan
//! hasil kompilasi LLVM, sehingga `nusa jalan` dan `nusa bangun` memberi
//! perilaku yang setara (diuji oleh `uji/jalankan.sh`).

mod kode;
mod mesin;
mod nilai;
mod sajian;
mod turun;

use crate::analisis::Sema;
use crate::sintaks::ast::Prog;
use std::io::Write;

/// Batas kedalaman panggilan fungsi penafsir.
pub const KEDALAMAN_MAKS: usize = mesin::KEDALAMAN_MAKS;

/// Ukuran tumpukan utas penafsir yang dicoba, dari yang terbesar. Hanya
/// ruang alamat yang dipesan; halaman fisik dipakai sesuai kedalaman nyata.
const UKURAN_TUMPUKAN: [usize; 3] = [1 << 30, 256 << 20, 32 << 20];

/// Cadangan tumpukan di luar anggaran mesin: bingkai pemanggil dan satu
/// ruas rekursi tanpa panggilan fungsi (blok/ekspresi dibatasi 64 tingkat
/// oleh pengurai).
const CADANGAN: usize = 4 << 20;

/// Jalankan `utama()` program yang sudah lolos pemeriksaan. Hasilnya kode
/// keluar proses: nilai kembalian `utama` (mod 256), atau 1 bila terjadi
/// galat runtime (pesannya ditulis ke stderr).
pub fn jalan(prog: &Prog, sema: &Sema) -> i32 {
    dalam_utas(&|anggaran| {
        let kode = turun::turunkan(prog, sema);
        let mut m = mesin::Mesin::baru(&kode, sema, anggaran);
        let hasil = m.mulai();
        selesai(&mut m, hasil)
    })
}

/// Jalankan satu sesi REPL. `jumlah_riwayat` pernyataan pertama `utama`
/// adalah riwayat sesi (diputar ulang tanpa mengulang keluarannya),
/// sedangkan sesudahnya masukan baru. Bila pernyataan terakhir berupa
/// ekspresi dan `cetak_terakhir` benar, nilainya dicetak. `peta_baris`
/// memetakan baris global program sintetis ke baris lokal potongan masukan,
/// sehingga galat runtime menunjuk kode pengguna.
pub fn jalan_sesi(
    prog: &Prog,
    sema: &Sema,
    jumlah_riwayat: usize,
    cetak_terakhir: bool,
    peta_baris: &[(u32, u32)],
) -> i32 {
    dalam_utas(&|anggaran| {
        let kode = turun::turunkan(prog, sema);
        let mut m = mesin::Mesin::baru(&kode, sema, anggaran);
        m.atur_peta_baris(peta_baris);
        let hasil = m.mulai_sesi(jumlah_riwayat, cetak_terakhir).map(|_| 0);
        selesai(&mut m, hasil)
    })
}

/// Jalankan `kerja` di utas sendiri dengan tumpukan yang ukurannya
/// diketahui, sehingga anggaran rekursi mesin tepat apa pun utas
/// pemanggilnya.
fn dalam_utas(kerja: &(dyn Fn(usize) -> i32 + Sync)) -> i32 {
    std::thread::scope(|cakupan| {
        for ukuran in UKURAN_TUMPUKAN {
            let dibuat = std::thread::Builder::new()
                .name("nusa-tafsir".into())
                .stack_size(ukuran)
                .spawn_scoped(cakupan, move || kerja(ukuran - CADANGAN));
            if let Ok(utas) = dibuat {
                return utas.join().unwrap_or(101);
            }
        }
        let _ = writeln!(
            std::io::stderr().lock(),
            "Nusa: gagal membuat utas penafsir (memori tidak cukup)"
        );
        2
    })
}

fn selesai(m: &mut mesin::Mesin<'_>, hasil: mesin::Hasil<i32>) -> i32 {
    // Keluaran program selalu mendahului pesan galat.
    m.keluar.siram();
    match hasil {
        Ok(kode) => kode,
        Err(e) => {
            let _ = writeln!(std::io::stderr().lock(), "Nusa: {}", e.pesan());
            1
        }
    }
}
