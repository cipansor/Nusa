//! Interpolasi teks `"Halo, {nama}!"`.

use super::*;
use crate::sintaks::lex::{tutup_interpolasi, SARANG_INTERPOLASI_MAKS};

/// Literal ini memuat `{` atau `}`, jadi bukan sekadar teks tetap.
pub(super) fn berinterpolasi(s: &str) -> bool {
    s.contains(['{', '}'])
}

impl Pengurai<'_> {
    /// Literal berinterpolasi sebagai ekspresi `teks`. Murni gula sintaks:
    /// `"a{x}b"` sama dengan `"a" + (x sebagai teks) + "b"`, jadi semantik dan
    /// penjaga kedua mesin tidak perlu mengenalnya.
    pub(super) fn interpolasi(&mut self, s: String, span: Span) -> Expr {
        let Some(bagian) = self.pecah_interpolasi(&s, span) else {
            return self.teks_expr(s, span);
        };
        let mut hasil: Option<Expr> = None;
        for b in bagian {
            let b = match b.kind {
                ExprKind::Teks(_) => b,
                _ => Expr {
                    id: self.id_baru(),
                    span: b.span,
                    kind: ExprKind::Sebagai {
                        nilai: Box::new(b),
                        ty: Ty::Teks,
                    },
                },
            };
            let Some(kiri) = hasil else {
                hasil = Some(b);
                continue;
            };
            let e = Expr {
                id: self.id_baru(),
                span,
                kind: ExprKind::Biner(BinOp::Tambah, Box::new(kiri), Box::new(b)),
            };
            if self.terlalu_tinggi(&e) {
                return e;
            }
            hasil = Some(e);
        }
        hasil.unwrap_or_else(|| self.teks_expr(String::new(), span))
    }

    /// Bagian-bagian literal menurut urutannya: teks tetap dan ekspresi di
    /// dalam `{...}`. `None` bila tidak sah (galatnya sudah dicatat).
    pub(super) fn pecah_interpolasi(&mut self, s: &str, span: Span) -> Option<Vec<Expr>> {
        let chars: Vec<char> = s.chars().collect();
        let mut hasil = Vec::new();
        let mut lit = String::new();
        let mut i = 0;
        while i < chars.len() {
            match chars[i] {
                '{' if i + 1 < chars.len() && chars[i + 1] == '{' => {
                    lit.push('{');
                    i += 2;
                }
                '}' if i + 1 < chars.len() && chars[i + 1] == '}' => {
                    lit.push('}');
                    i += 2;
                }
                '{' => {
                    if !lit.is_empty() {
                        hasil.push(self.teks_expr(std::mem::take(&mut lit), span));
                    }
                    let Some(j) = tutup_interpolasi(&chars, i, false, SARANG_INTERPOLASI_MAKS)
                    else {
                        let mut pesan = "interpolasi `{` tidak ditutup dengan `}`; tulis `{{` untuk kurung kurawal biasa".to_string();
                        // `"{"a" + x}"`: kutip kedua menutup literalnya.
                        if chars[i + 1..].iter().all(|c| *c == ' ') {
                            pesan += ", atau `{(\"a\" + b)}` bila isinya dimulai dengan teks";
                        }
                        self.diag
                            .push(Diagnostik::galat(self.berkas, span, pesan, "E0118"));
                        return None;
                    };
                    let mentah: String = chars[i + 1..j].iter().collect();
                    let kiri = mentah.chars().count() - mentah.trim_start().chars().count();
                    let isi = mentah.trim();
                    let isp = Span::baru(
                        span.baris,
                        span.kol + i as u32 + 2 + kiri as u32,
                        isi.chars().count() as u32,
                    );
                    let e = self.ekspresi_interpolasi(isi, isp)?;
                    hasil.push(e);
                    i = j + 1;
                }
                '}' => {
                    self.diag.push(Diagnostik::galat(
                        self.berkas,
                        span,
                        "`}` tanpa pasangan di dalam teks; tulis `}}` untuk kurung kurawal biasa"
                            .into(),
                        "E0120",
                    ));
                    return None;
                }
                c => {
                    lit.push(c);
                    i += 1;
                }
            }
        }
        if !lit.is_empty() {
            hasil.push(self.teks_expr(lit, span));
        }
        Some(hasil)
    }

    fn ekspresi_interpolasi(&mut self, isi: &str, span: Span) -> Option<Expr> {
        if isi.is_empty() {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                span,
                "interpolasi kosong; tulis `{nama}`".into(),
                "E0119",
            ));
            return None;
        }
        if isi.contains('\n') || isi.contains('\r') {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                span,
                "interpolasi tidak boleh memuat baris baru".into(),
                "E0119",
            ));
            return None;
        }
        if isi
            .chars()
            .last()
            .map(|c| ".+-*/%,([=<>!&|".contains(c))
            .unwrap_or(false)
        {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                span,
                "interpolasi belum lengkap; tulis ekspresi Nusa yang utuh di dalam `{...}`".into(),
                "E0119",
            ));
            return None;
        }

        let mut h = crate::sintaks::lex::lentik(isi, self.berkas);
        for (_, sp) in &mut h.token {
            sp.baris = span.baris;
            sp.kol = span.kol + sp.kol.saturating_sub(1);
        }
        for d in &mut h.diag {
            d.span.baris = span.baris;
            d.span.kol = span.kol + d.span.kol.saturating_sub(1);
        }
        if h.diag.iter().any(|d| d.tingkat == Tingkat::Galat) {
            self.diag.extend(h.diag);
            return None;
        }

        let mut sub = Pengurai {
            tok: &h.token,
            pos: 0,
            berkas: self.berkas,
            diag: Vec::new(),
            id: self.id,
            larang_struk_lit: self.larang_struk_lit,
            larang_compound: self.larang_compound,
            nomor_angkat: self.nomor_angkat,
            kedalaman: self.kedalaman,
            rantai_jika: self.rantai_jika,
            abaikan_titik_koma: false,
            modul: self.modul,
            tinggi: HashMap::new(),
        };
        let e = sub.ekspresi();
        self.id = sub.id;

        let mut diags = h.diag;
        diags.append(&mut sub.diag);
        let galat = diags.iter().any(|d| d.tingkat == Tingkat::Galat);
        self.diag.extend(diags);
        if galat {
            return None;
        }
        if let Some((_, sp)) = sub
            .tok
            .iter()
            .skip(sub.pos)
            .find(|(t, _)| !matches!(t, Tok::Selesai))
        {
            self.diag.push(Diagnostik::galat(
                self.berkas,
                *sp,
                "interpolasi harus satu ekspresi".into(),
                "E0119",
            ));
            return None;
        }
        Some(e)
    }
}
