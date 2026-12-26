//! # Nusa
//!
//! Kompiler dan penafsir bahasa pemrograman sistem berbahasa Indonesia:
//! aman memori, aman tipe, cepat, kecil, dan dapat diverifikasi formal.
//!
//! Crate ini adalah pustaka. Biner `nusa` hanya lapisan tipis di atas
//! [`cli::utama`]. Urutan pipeline:
//!
//! ```text
//! berkas.ns
//!    │  sintaks::lex     → token
//!    │  sintaks::urai    → AST (Pratt parser)
//!    │  ruang            → nama tiap berkas, digabung menjadi satu program
//!    │  analisis         → tipe, kepemilikan, peminjaman
//!    │  bukti            → VC (SMT-LIB2) → z3        [opsional]
//!    ├── tafsir          → turunkan AST ke kode slot → jalankan   [nusa jalan]
//!    └── llvm            → LLVM IR → llc → tautan                  [nusa bangun]
//! ```
//!
//! Titik masuk yang nyaman untuk pemakai pustaka adalah
//! [`kompilasi::muat`] (memuat berkas beserta modul `impor`) dan
//! [`kompilasi::muat_teks`] (memuat sumber dari memori).

// Pencetakan yang tidak panik bila stdout/stderr ditutup lebih dulu
// (mis. `nusa ir x.ns | head` atau `2>&1 | head`). Makro bawaan `println!`
// dan `eprintln!` panik pada EPIPE, yang dengan `panic = "abort"` berarti
// proses mati dengan SIGABRT.
macro_rules! out {
    ($($t:tt)*) => {{
        use std::io::Write as _;
        let _ = write!(std::io::stdout().lock(), $($t)*);
    }};
}
macro_rules! outln {
    ($($t:tt)*) => {{
        use std::io::Write as _;
        let _ = writeln!(std::io::stdout().lock(), $($t)*);
    }};
}
macro_rules! errln {
    ($($t:tt)*) => {{
        use std::io::Write as _;
        let _ = writeln!(std::io::stderr().lock(), $($t)*);
    }};
}

pub mod analisis;
pub mod bukti;
pub mod cli;
pub mod diag;
mod graf;
pub mod kompilasi;
pub mod llvm;
pub mod pustaka;
pub mod repl;
pub mod ruang;
pub mod sintaks;
pub mod sistem;
pub mod tafsir;

/// Versi Nusa (sama dengan versi crate).
pub const VERSI: &str = env!("CARGO_PKG_VERSION");
