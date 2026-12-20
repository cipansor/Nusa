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
        Stmt::Kembali(..) => Alur {
            kembali: true,
            ..Default::default()
        },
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
                None => alur_gabung(
                    a,
                    Alur {
                        jatuh: true,
                        ..Default::default()
                    },
                ),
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
        Stmt::Ekspresi(e) => match &e.kind {
            ExprKind::Panggil { nama, .. } if nama == "gagal" => Alur {
                gagal: true,
                ..Default::default()
            },
            _ => Alur {
                jatuh: true,
                ..Default::default()
            },
        },
        _ => Alur {
            jatuh: true,
            ..Default::default()
        },
    }
}

pub(super) fn alur_blok(b: &Block) -> Alur {
    let mut a = Alur {
        jatuh: true,
        ..Default::default()
    };
    for s in &b.stmts {
        if !a.jatuh {
            break;
        }
        let x = alur_stmt(s);
        a.henti |= x.henti;
        a.lanjut |= x.lanjut;
        a.kembali |= x.kembali;
        a.gagal |= x.gagal;
        a.jatuh = x.jatuh;
    }
    a
}

/// Apakah blok tidak dapat mencapai ujungnya?
pub fn selalu_kembali(b: &Block) -> bool {
    !alur_blok(b).jatuh
}
