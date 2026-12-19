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
//!    │  analisis         → tipe, kepemilikan, peminjaman
//!    │  bukti            → VC (SMT-LIB2) → z3        [opsional]
//!    ├── tafsir          → turunkan AST ke kode slot → jalankan   [nusa jalan]
//!    └── llvm            → LLVM IR → llc → tautan                  [nusa bangun]
//! ```
//!
//! Titik masuk yang nyaman untuk pemakai pustaka adalah
//! [`kompilasi::muat`] (memuat berkas beserta modul `impor`) dan
//! [`kompilasi::muat_teks`] (memuat sumber dari memori).

pub mod analisis;
pub mod bukti;
pub mod cli;
pub mod diag;
pub mod kompilasi;
pub mod llvm;
pub mod repl;
pub mod sintaks;
pub mod tafsir;

/// Versi Nusa (sama dengan versi crate).
pub const VERSI: &str = env!("CARGO_PKG_VERSION");
