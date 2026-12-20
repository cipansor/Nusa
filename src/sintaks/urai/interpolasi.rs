//! Interpolasi teks `"Halo, {nama}!"` pada argumen `cetak`/`tulis`.

use super::*;

impl Pengurai<'_> {
    /// Ganti argumen teks berisi `{...}` pada `cetak`/`tulis` menjadi beberapa
    /// argumen biasa. Murni gula sintaks: semantik, penjaga, dan keluaran
    /// kedua mesin tidak berubah.
    pub(super) fn perluas_interpolasi(&mut self, args: Vec<Expr>) -> Vec<Expr> {
        let mut hasil = Vec::with_capacity(args.len());
        for a in args {
            let ganti = match &a.kind {
                ExprKind::Teks(s) if s.contains('{') || s.contains('}') => {
                    self.pecah_interpolasi(s, a.span)
                }
                _ => None,
            };
            match ganti {
                Some(v) => hasil.extend(v),
                None => hasil.push(a),
            }
        }
        hasil
    }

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
                    let mut j = i + 1;
                    let mut depth = 1u32;
                    let mut dalam_teks = false;
                    let mut dalam_huruf = false;
                    while j < chars.len() {
                        let c = chars[j];
                        if dalam_teks {
                            if c == '\\' {
                                j += 2;
                                continue;
                            }
                            if c == '"' {
                                dalam_teks = false;
                            }
                            j += 1;
                            continue;
                        }
                        if dalam_huruf {
                            if c == '\\' {
                                j += 2;
                                continue;
                            }
                            if c == '\'' {
                                dalam_huruf = false;
                            }
                            j += 1;
                            continue;
                        }
                        match c {
                            '"' => dalam_teks = true,
                            '\'' => dalam_huruf = true,
                            '{' => depth += 1,
                            '}' => {
                                depth -= 1;
                                if depth == 0 {
                                    break;
                                }
                            }
                            _ => {}
                        }
                        j += 1;
                    }
                    if j >= chars.len() {
                        self.diag.push(Diagnostik::galat(
                            self.berkas,
                            span,
                            "interpolasi `{` tidak ditutup dengan `}`; tulis `{{` untuk kurung kurawal biasa".into(),
                            "E0118",
                        ));
                        return None;
                    }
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
                        "`}` tanpa pasangan di teks cetak; tulis `}}` untuk kurung kurawal biasa"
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

    pub(super) fn ekspresi_interpolasi(&mut self, isi: &str, span: Span) -> Option<Expr> {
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
