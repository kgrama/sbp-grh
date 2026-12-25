//! Integration tests verifying Rocq 9.1.1 golden vectors, IEEE boundary behavior,
//! operator-overloaded `SbpWord`/`SbpPolar`, and width-tiered line arithmetic.

use std::collections::BTreeMap;
use std::str::FromStr;

use sbp_sdk::*;

#[derive(Debug, Clone, PartialEq, Eq)]
enum JsonValue {
    Null,
    Bool(bool),
    Number(String),
    String(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn expect(&mut self, ch: u8) -> Result<(), String> {
        self.skip_ws();
        if self.bytes.get(self.pos).copied() == Some(ch) {
            self.pos += 1;
            Ok(())
        } else {
            Err(format!("expected '{}' at byte {}", ch as char, self.pos))
        }
    }

    fn parse_value(&mut self) -> Result<JsonValue, String> {
        match self.peek() {
            Some(b'{') => self.parse_object(),
            Some(b'[') => self.parse_array(),
            Some(b'"') => self.parse_string().map(JsonValue::String),
            Some(b't') => self.consume_literal(b"true", JsonValue::Bool(true)),
            Some(b'f') => self.consume_literal(b"false", JsonValue::Bool(false)),
            Some(b'n') => self.consume_literal(b"null", JsonValue::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_number().map(JsonValue::Number),
            Some(c) => Err(format!("unexpected byte '{}' at {}", c as char, self.pos)),
            None => Err("unexpected end of JSON input".to_string()),
        }
    }

    fn consume_literal(&mut self, lit: &[u8], val: JsonValue) -> Result<JsonValue, String> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid literal at byte {}", self.pos))
        }
    }

    fn parse_object(&mut self) -> Result<JsonValue, String> {
        self.expect(b'{')?;
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            let key = self.parse_string()?;
            self.expect(b':')?;
            let val = self.parse_value()?;
            map.insert(key, val);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err(format!("expected ',' or '}}' at byte {}", self.pos)),
            }
        }
        Ok(JsonValue::Object(map))
    }

    fn parse_array(&mut self) -> Result<JsonValue, String> {
        self.expect(b'[')?;
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err(format!("expected ',' or ']' at byte {}", self.pos)),
            }
        }
        Ok(JsonValue::Array(items))
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect(b'"')?;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                let esc = *self
                    .bytes
                    .get(self.pos)
                    .ok_or_else(|| "unterminated escape".to_string())?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\x08'),
                    b'f' => out.push('\x0c'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let hex = std::str::from_utf8(
                            self.bytes
                                .get(self.pos..self.pos + 4)
                                .ok_or_else(|| "short unicode escape".to_string())?,
                        )
                        .map_err(|e| e.to_string())?;
                        let code = u32::from_str_radix(hex, 16).map_err(|e| e.to_string())?;
                        let ch = char::from_u32(code)
                            .ok_or_else(|| format!("invalid unicode scalar {code:#x}"))?;
                        out.push(ch);
                        self.pos += 4;
                    }
                    other => return Err(format!("unknown escape \\{}", other as char)),
                }
            } else {
                let start = self.pos - 1;
                while self.pos < self.bytes.len()
                    && self.bytes[self.pos] != b'"'
                    && self.bytes[self.pos] != b'\\'
                {
                    self.pos += 1;
                }
                let chunk = std::str::from_utf8(&self.bytes[start..self.pos])
                    .map_err(|e| e.to_string())?;
                out.push_str(chunk);
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_number(&mut self) -> Result<String, String> {
        let start = self.pos;
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b'0'..=b'9' | b'.' | b'e' | b'E' | b'+' | b'-' => self.pos += 1,
                _ => break,
            }
        }
        std::str::from_utf8(&self.bytes[start..self.pos])
            .map(|s| s.to_string())
            .map_err(|e| e.to_string())
    }
}

fn parse_json(src: &str) -> JsonValue {
    let mut parser = JsonParser::new(src);
    let val = parser.parse_value().expect("valid JSON document");
    parser.skip_ws();
    assert_eq!(parser.pos, parser.bytes.len(), "trailing bytes after JSON");
    val
}

fn json_section<'a>(root: &'a JsonValue, section: &str) -> &'a [JsonValue] {
    match root {
        JsonValue::Object(map) => match map.get(section) {
            Some(JsonValue::Array(items)) => items,
            _ => panic!("missing JSON array section '{section}'"),
        },
        _ => panic!("expected top-level JSON object"),
    }
}

fn json_str<'a>(obj: &'a JsonValue, key: &str) -> &'a str {
    match obj {
        JsonValue::Object(map) => match map.get(key) {
            Some(JsonValue::String(s)) | Some(JsonValue::Number(s)) => s.as_str(),
            _ => panic!("missing or non-scalar JSON key '{key}'"),
        },
        _ => panic!("expected JSON object"),
    }
}

fn json_parse<T: FromStr>(obj: &JsonValue, key: &str) -> T
where
    T::Err: std::fmt::Debug,
{
    json_str(obj, key).parse::<T>().unwrap()
}

#[test]
fn test_rocq_9_1_1_vectors_json() {
    let root = parse_json(include_str!("../../vectors.json"));
    let mut checks = 0usize;

    for obj in json_section(&root, "presets") {
        let p = Preset::from_name(json_str(obj, "name")).unwrap();
        let f = Format::new(p, Base::E);
        assert_eq!(f.msb, json_parse::<u64>(obj, "msb"));
        assert_eq!(f.one, json_parse::<u64>(obj, "one"));
        assert_eq!(f.neg_one, json_parse::<u64>(obj, "negOne"));
        assert_eq!(f.largest_pos, json_parse::<u64>(obj, "largestPos"));
        assert_eq!(f.pos_inf, json_parse::<u64>(obj, "posInf"));
        assert_eq!(f.nan, json_parse::<u64>(obj, "nan"));
        checks += 6;
    }
    for obj in json_section(&root, "line_ops") {
        let m: i128 = json_parse(obj, "M");
        let p: i128 = json_parse(obj, "p");
        let q: i128 = json_parse(obj, "q");
        assert_eq!(line_add(m, p, q), json_parse(obj, "add"));
        assert_eq!(line_sub(m, p, q), json_parse(obj, "sub"));
        assert_eq!(line_reflect(m, p), json_parse(obj, "reflect"));
        let sn: u64 = json_parse(obj, "scaleN");
        assert_eq!(line_scale(m, sn, p), json_parse(obj, "scale"));
        checks += 4;
    }
    for obj in json_section(&root, "klein") {
        let f = Format::new(Preset::from_name(json_str(obj, "preset")).unwrap(), Base::E);
        let w: u64 = json_parse(obj, "w");
        assert_eq!(f.klein_mirror(w, true, false), json_parse(obj, "notSign"));
        assert_eq!(f.klein_mirror(w, false, true), json_parse(obj, "notMult"));
        assert_eq!(f.klein_mirror(w, true, true), json_parse(obj, "notMsb"));
        checks += 3;
    }
    for obj in json_section(&root, "vadd") {
        let f = Format::new(Preset::from_name(json_str(obj, "preset")).unwrap(), Base::E);
        let a: u64 = json_parse(obj, "a");
        let b: u64 = json_parse(obj, "b");
        let r = f.log_offset_add(a, b);
        assert_eq!(r.word, json_parse(obj, "word"));
        assert_eq!(r.scale_factor, json_parse(obj, "scaleFactor"));
        checks += 2;
    }
    for obj in json_section(&root, "unit_ops") {
        let f = Format::new(Preset::from_name(json_str(obj, "preset")).unwrap(), Base::E);
        let op = json_str(obj, "op");
        let a: u64 = json_parse(obj, "a");
        let b: u64 = json_parse(obj, "b");
        let r = match op {
            "mul" => f.unit_mul(a, b),
            "div" => f.unit_div(a, b),
            _ => f.unit_recip(a),
        };
        assert_eq!(r.word, json_parse(obj, "word"));
        assert_eq!(r.scale_factor, json_parse(obj, "scaleFactor"));
        checks += 2;
    }
    for obj in json_section(&root, "cx") {
        let wr: u8 = json_parse(obj, "wr");
        let wt: u8 = json_parse(obj, "wt");
        let w: u64 = json_parse(obj, "w");
        assert_eq!(cx_recip(wr, wt, w), json_parse(obj, "recip"));
        assert_eq!(cx_conj(wr, wt, w), json_parse(obj, "conj"));
        assert_eq!(cx_rad(wr, wt, w), json_parse(obj, "rad"));
        assert_eq!(cx_neg(wr, wt, w), json_parse(obj, "neg"));
        assert_eq!(cx_imag(wr, wt, w), json_parse(obj, "imag"));
        assert_eq!(cx_rot90(wr, wt, w), json_parse(obj, "rot90"));
        checks += 6;
    }
    for obj in json_section(&root, "polar") {
        let wr: u8 = json_parse(obj, "wr");
        let wt: u8 = json_parse(obj, "wt");
        let w1: u64 = json_parse(obj, "w1");
        let w2: u64 = json_parse(obj, "w2");
        assert_eq!(polar_mul(wr, wt, w1, w2), json_parse(obj, "mul"));
        assert_eq!(polar_div(wr, wt, w1, w2), json_parse(obj, "div"));
        assert_eq!(polar_add(wr, wt, w1, w2), json_parse(obj, "add"));
        assert_eq!(polar_sub(wr, wt, w1, w2), json_parse(obj, "sub"));
        assert_eq!(polar_conj(wr, wt, w1), json_parse(obj, "conj1"));
        assert_eq!(polar_recip(wr, wt, w1), json_parse(obj, "recip1"));
        assert_eq!(
            polar_mul(wr, wt, w1, polar_recip(wr, wt, w1)),
            json_parse(obj, "identity")
        );
        checks += 7;
    }
    for obj in json_section(&root, "gray") {
        let x: u64 = json_parse(obj, "x");
        let g: u64 = json_parse(obj, "g");
        assert_eq!(gray_encode(x), g);
        assert_eq!(gray_decode(g), x);
        checks += 2;
    }
    for obj in json_section(&root, "qleg") {
        let p: i64 = json_parse(obj, "p");
        let n: i64 = json_parse(obj, "n");
        assert_eq!(qleg(p, n), json_parse(obj, "val"));
        checks += 1;
    }
    for obj in json_section(&root, "div_conv_qleg") {
        let p: i64 = json_parse(obj, "p");
        let n: i64 = json_parse(obj, "n");
        assert_eq!(divisor_conv_qleg(p, n), json_parse(obj, "val"));
        checks += 1;
    }
    for obj in json_section(&root, "radical") {
        let n: i64 = json_parse(obj, "n");
        assert_eq!(radical(n), json_parse(obj, "val"));
        checks += 1;
    }
    for obj in json_section(&root, "eisenstein") {
        let a: i64 = json_parse(obj, "a");
        let b: i64 = json_parse(obj, "b");
        assert_eq!(eisenstein_norm(a, b), json_parse(obj, "val"));
        checks += 1;
    }
    assert_eq!(checks, 379);
}

#[test]
fn test_json_parser_resilient_to_key_order_and_whitespace() {
    let reordered = r#"{
        "license":"contains \"presets\": [{] } , fake",
        "presets":[
            {"nan":15,"posInf":"14","largestPos":13,"negOne":"3","one":"12","msb":8,"name":"SBP4"}
        ]
    }"#;
    let root = parse_json(reordered);
    let presets = json_section(&root, "presets");
    assert_eq!(presets.len(), 1);
    let obj = &presets[0];
    assert_eq!(json_str(obj, "name"), "SBP4");
    assert_eq!(json_parse::<u64>(obj, "msb"), 8);
    assert_eq!(json_parse::<u64>(obj, "one"), 12);
    assert_eq!(json_parse::<u64>(obj, "nan"), 15);
}

#[test]
fn test_berkeley_boundaries_and_operators() {
    let ieee_cases = [
        0.0,
        -0.0,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        1.0,
        -1.0,
        2.0,
        -2.0,
        0.5,
        -0.5,
        1.0 + f64::EPSILON,
        1.0 - f64::EPSILON * 0.5,
        1.401298464324817e-45,
        -1.401298464324817e-45,
        3.4028234663852886e38,
        -3.4028234663852886e38,
        5e-324,
        -5e-324,
        f64::MIN_POSITIVE,
        -f64::MIN_POSITIVE,
        f64::MAX,
        -f64::MAX,
    ];
    for b in Base::ALL {
        for p in Preset::ALL {
            let f = Format::new(p, b);
            for &x in &ieee_cases {
                let w = f64_to_sbp(&f, x, f.base.ln_base);
                let y = sbp_to_f64(&f, w, f.base.ln_base);
                if x.is_nan() {
                    assert!(w == f.nan && y.is_nan());
                } else if x == 0.0 {
                    assert!(w == f.zero && y == 0.0);
                } else if x == f64::INFINITY {
                    assert!(w == f.pos_inf && y == f64::INFINITY);
                } else if x == f64::NEG_INFINITY {
                    assert!(w == f.neg_inf && y == f64::NEG_INFINITY);
                } else if w != f.zero {
                    assert_eq!(x > 0.0, y > 0.0);
                }
            }
        }
    }

    // SBP64 uniform step (0-ULP exact, pure integer) + 1-LSB IEEE roundtrip at idx = 100
    let f64_fmt = Format::new(Preset::Sbp64, Base::E);
    assert_eq!(
        f64_fmt.unit_div(f64_fmt.smallest_pos + 1, f64_fmt.smallest_pos).word,
        f64_fmt.one + 1
    );
    assert_eq!(
        f64_fmt.unit_div(f64_fmt.one + 1, f64_fmt.one).word,
        f64_fmt.one + 1
    );
    assert_eq!(
        f64_fmt.unit_div(f64_fmt.largest_pos, f64_fmt.largest_pos - 1).word,
        f64_fmt.one + 1
    );
    let w_base = f64_fmt.one + (100u64 << 48);
    let v0 = sbp_to_f64(&f64_fmt, w_base, 1.0);
    let v1 = sbp_to_f64(&f64_fmt, w_base + 1, 1.0);
    assert_ne!(v0, v1);
    assert_eq!(f64_to_sbp(&f64_fmt, v1, 1.0), w_base + 1);

    // SbpWord & SbpPolar operator tests
    let f8 = Format::new(Preset::Sbp8, Base::E);
    let f16 = Format::new(Preset::Sbp16, Base::E);
    let s = (f8.word(0xC3) + f8.word(0xC5)) + f8.word(0x8A);
    assert_eq!(s.bits, 0xC9);
    assert_eq!(s.fmt().base.scale_num, 2);
    assert_eq!(s.fmt().base.name, "e^2");
    assert_eq!(scale_base(Base::TWO, 8).name, "2^8");
    assert_eq!(scale_base(s.fmt().base, 3).name, "e^2^3");
    assert_eq!(scale_base(Base::E, 1).name, "e");
    assert_eq!(
        normalize_base(Base {
            name: "bad",
            scale_num: 5,
            scale_den: 0,
            ln_base: 9.0
        }),
        Base::E
    );
    assert_eq!(f8.word(f8.one), f16.word(f16.one));
    assert!(f8.word(f8.one).equals_geo(f16.word(f16.one)));
    assert!(!f8.word(f8.one).equals_offset(f16.word(f16.one)));
    assert!(f8.word(f8.msb).equals_offset(f16.word(f16.msb)));
    assert!(!f8.word(f8.msb).equals_geo(f16.word(f16.msb)));
    let f8_e2 = f8.scaled(2);
    assert!(f8_e2.word(0x90).equals_offset(f8.word(0xA0)));
    assert!(!f8_e2.word(0x90).equals_geo(f8.word(0xA0)));

    let z1 = SbpPolar::from(16, 16, 100, 500);
    let z2 = SbpPolar::from(16, 16, 200, 300);
    assert_ne!(z1 + z2, z1 * z2);
    assert_eq!((z1 + z2) - z2, z1);
    assert_eq!(z1 * z1.recip(), SbpPolar::from(16, 16, 0x8000, 0));

    // 49 mutual format conversions & new P00E/P03e APIs
    for p1 in Preset::ALL {
        let fa = Format::new(p1, Base::E);
        for p2 in Preset::ALL {
            let fb = Format::new(p2, Base::E);
            assert_eq!(convert_format(&fa, &fb, fa.one), fb.one);
            assert_eq!(convert_format(&fa, &fb, fa.neg_one), fb.neg_one);
            assert_eq!(convert_format(&fa, &fb, fa.nan), fb.nan);
        }
    }
    assert_eq!(line_remap(128, |d| d + 10, 135), 145);
    assert_eq!(het_prod(128, 0, 130, 10, 135, 20), (137, 30));
    assert_eq!(het_sum(128, |d| d + 10, 130, 135), 147);
    assert_eq!(hyperbolic_pair(128, 135), (135, 121, 128));
    assert!(polyhedron_ok(&[(&[1, 2], 11), (&[-1, 0], 0)], &[3, 4]));
    assert_ne!(elliptic_discriminant(2_000_000, 0), 0);
    assert_eq!(
        kuttaka_gcd(5_000_000_000_000_000_000, 2_500_000_000_000_000_000).0,
        2_500_000_000_000_000_000
    );
}

#[test]
fn width_tiers_match_128bit_reference() {
    let mut s: u64 = 0x9E3779B97F4A7C15;
    let mut next = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    for p in Preset::ALL {
        let f = Format::new(p, Base::default());
        let n = 1u128 << f.width;
        for _ in 0..50_000 {
            let (a, b) = (next() & f.mask, next() & f.mask);
            assert_eq!(
                wline_add(f.width, f.one, a, b),
                line_add_mod(f.one as i128, n, a as i128, b as i128)
            );
            assert_eq!(
                wline_sub(f.width, f.one, a, b),
                line_sub_mod(f.one as i128, n, a as i128, b as i128)
            );
            assert_eq!(
                wline_reflect(f.width, f.one, a),
                line_reflect_mod(f.one as i128, n, a as i128)
            );
            assert_eq!(
                wline_add(f.width, f.msb, a, b),
                line_add_mod(f.msb as i128, n, a as i128, b as i128)
            );
        }
    }
}
