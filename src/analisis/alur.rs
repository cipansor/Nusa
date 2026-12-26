//! Analisis alur kendali: apakah blok selalu `kembali`, bisa jatuh ke
//! ujung, atau keluar lewat `henti`/`lanjut`.

use super::*;

#[derive(Clone, Copy, Default)]
pub(super) struct Alur {
    pub(super) jatuh: bool,
    pub(super) henti: bool,
    pub(super) lanjut: bool,
    pub(super) kembali: bool,
    pub(super) gagal: bool,
}

const JATUH: Alur = Alur {
    jatuh: true,
    henti: false,
    lanjut: false,
    kembali: false,
    gagal: false,
};

pub(super) fn alur_gabung(a: Alur, b: Alur) -> Alur {
    Alur {
        jatuh: a.jatuh || b.jatuh,
        henti: a.henti || b.henti,
        lanjut: a.lanjut || b.lanjut,
        kembali: a.kembali || b.kembali,
        gagal: a.gagal || b.gagal,
    }
}

pub(super) fn alur_stmt(s: &Stmt) -> Alur {
    match s {
        Stmt::Ikat { nilai, .. } | Stmt::Tugas { nilai, .. } => alur_nilai(nilai),
        Stmt::Kembali(nilai, _) => {
            let a = nilai.as_ref().map_or(JATUH, alur_nilai);
            Alur {
                jatuh: false,
                kembali: a.kembali || a.jatuh,
                ..a
            }
        }
        Stmt::Henti(_) => Alur {
            henti: true,
            ..Default::default()
        },
        Stmt::Lanjut(_) => Alur {
            lanjut: true,
            ..Default::default()
        },
        Stmt::Blok(b) | Stmt::Takaman(b) => alur_blok(b),
        Stmt::Jika { maka, lain, .. } => {
            let a = alur_blok(maka);
            match lain {
                Some(l) => alur_gabung(a, alur_blok(l)),
                None => alur_gabung(a, JATUH),
            }
        }
        Stmt::Cocok { kasus, lainnya, .. } => {
            let mut a = Alur::default();
            for k in kasus {
                a = alur_gabung(a, alur_blok(&k.badan));
            }
            if let Some(l) = lainnya {
                a = alur_gabung(a, alur_blok(l));
            }
            a
        }
        Stmt::Selama { badan, .. }
        | Stmt::UntukRentang { badan, .. }
        | Stmt::UntukIsi { badan, .. } => {
            let b = alur_blok(badan);
            Alur {
                jatuh: true,
                kembali: b.kembali,
                gagal: b.gagal,
                ..Default::default()
            }
        }
        Stmt::Ekspresi(e) if e.panggil_gagal() => Alur {
            gagal: true,
            ..Default::default()
        },
        Stmt::Ekspresi(_) | Stmt::Tegas { .. } => JATUH,
    }
}

/// Alur ekspresi yang hasilnya langsung disimpan atau dikembalikan. Hanya di
/// sana cabang `jika`/`cocok` boleh keluar lewat `kembali`, `henti`, atau
/// `lanjut` (E0403), jadi ekspresi lain selalu jatuh ke pernyataan berikutnya.
pub(super) fn alur_nilai(e: &Expr) -> Alur {
    match &e.kind {
        ExprKind::Jika(p) => alur_gabung(alur_blok(&p.maka), alur_blok(&p.lain)),
        ExprKind::Cocok(p) => p
            .blok()
            .fold(Alur::default(), |a, b| alur_gabung(a, alur_blok(b))),
        _ => JATUH,
    }
}

pub(super) fn alur_blok(b: &Block) -> Alur {
    let mut a = JATUH;
    let mut lanjutkan = |x: Alur| {
        a = Alur {
            jatuh: x.jatuh,
            ..alur_gabung(a, x)
        };
        x.jatuh
    };
    if b.stmts.iter().all(|s| lanjutkan(alur_stmt(s))) {
        if let Some(n) = &b.nilai {
            lanjutkan(alur_nilai(n));
        }
    }
    a
}

/// Apakah blok tidak dapat mencapai ujungnya?
pub fn selalu_kembali(b: &Block) -> bool {
    !alur_blok(b).jatuh
}
