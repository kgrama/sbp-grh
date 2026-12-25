/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
import sbp.Sbp;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

public class TestSbp {
    private static void check(boolean cond, String msg) {
        if (!cond) throw new AssertionError("FAIL: " + msg);
    }

    private sealed interface JsonValue permits JsonObject, JsonArray, JsonString, JsonNumber, JsonBool, JsonNull {}
    private record JsonString(String value) implements JsonValue {}
    private record JsonNumber(String raw) implements JsonValue {}
    private record JsonBool(boolean value) implements JsonValue {}
    private record JsonNull() implements JsonValue {}

    private record JsonArray(List<JsonValue> elements) implements JsonValue {
        List<JsonObject> asObjects() {
            List<JsonObject> out = new ArrayList<>(elements.size());
            for (JsonValue el : elements) {
                if (!(el instanceof JsonObject obj)) {
                    throw new AssertionError("expected JSON object element, got " + el);
                }
                out.add(obj);
            }
            return out;
        }
    }

    private record JsonObject(Map<String, JsonValue> fields) implements JsonValue {
        private JsonValue require(String key) {
            if (!fields.containsKey(key)) throw new AssertionError("missing JSON key: " + key);
            return fields.get(key);
        }
        String requireString(String key) {
            JsonValue v = require(key);
            if (v instanceof JsonString s) return s.value();
            if (v instanceof JsonNumber n) return n.raw();
            throw new AssertionError("expected string/number for key " + key + ", got " + v);
        }
        BigInteger requireBigInteger(String key) { return new BigInteger(requireString(key)); }
        long requireLong(String key)             { return Long.parseLong(requireString(key)); }
        int requireInt(String key)               { return Integer.parseInt(requireString(key)); }
        List<JsonObject> requireObjectArray(String key) {
            JsonValue v = require(key);
            if (!(v instanceof JsonArray arr)) throw new AssertionError("expected JSON array for key " + key);
            return arr.asObjects();
        }
    }

    private static final class JsonParser {
        private final String src;
        private int pos;

        private JsonParser(String src) {
            this.src = src;
        }

        static JsonObject parseObject(String text) {
            JsonParser p = new JsonParser(text);
            JsonValue root = p.parseValue();
            p.skipWhitespace();
            if (p.pos != p.src.length()) {
                throw new IllegalArgumentException("unexpected trailing JSON content at index " + p.pos);
            }
            if (!(root instanceof JsonObject obj)) {
                throw new IllegalArgumentException("expected top-level JSON object");
            }
            return obj;
        }

        private void skipWhitespace() {
            while (pos < src.length()) {
                char c = src.charAt(pos);
                if (c == ' ' || c == '\t' || c == '\n' || c == '\r') pos++;
                else break;
            }
        }

        private char peek() {
            if (pos >= src.length()) throw new IllegalArgumentException("unexpected EOF at index " + pos);
            return src.charAt(pos);
        }

        private void expect(char expected) {
            char actual = peek();
            if (actual != expected) {
                throw new IllegalArgumentException("expected '" + expected + "' at index " + pos + ", got '" + actual + "'");
            }
            pos++;
        }

        private JsonValue parseValue() {
            skipWhitespace();
            char c = peek();
            return switch (c) {
                case '{' -> parseObj();
                case '[' -> parseArr();
                case '"' -> new JsonString(parseStr());
                case 't' -> parseLiteral("true", new JsonBool(true));
                case 'f' -> parseLiteral("false", new JsonBool(false));
                case 'n' -> parseLiteral("null", new JsonNull());
                default -> {
                    if (c == '-' || (c >= '0' && c <= '9')) yield parseNum();
                    throw new IllegalArgumentException("unexpected char '" + c + "' at index " + pos);
                }
            };
        }

        private JsonValue parseLiteral(String lit, JsonValue val) {
            if (!src.startsWith(lit, pos)) {
                throw new IllegalArgumentException("expected '" + lit + "' at index " + pos);
            }
            pos += lit.length();
            return val;
        }

        private JsonObject parseObj() {
            expect('{');
            Map<String, JsonValue> map = new LinkedHashMap<>();
            skipWhitespace();
            if (peek() == '}') {
                pos++;
                return new JsonObject(map);
            }
            while (true) {
                skipWhitespace();
                if (peek() != '"') throw new IllegalArgumentException("expected string key at index " + pos);
                String key = parseStr();
                skipWhitespace();
                expect(':');
                JsonValue val = parseValue();
                map.put(key, val);
                skipWhitespace();
                char next = peek();
                if (next == '}') { pos++; return new JsonObject(map); }
                expect(',');
            }
        }

        private JsonArray parseArr() {
            expect('[');
            List<JsonValue> list = new ArrayList<>();
            skipWhitespace();
            if (peek() == ']') {
                pos++;
                return new JsonArray(list);
            }
            while (true) {
                list.add(parseValue());
                skipWhitespace();
                char next = peek();
                if (next == ']') { pos++; return new JsonArray(list); }
                expect(',');
            }
        }

        private String parseStr() {
            expect('"');
            StringBuilder sb = new StringBuilder();
            while (pos < src.length()) {
                char c = src.charAt(pos++);
                if (c == '"') return sb.toString();
                if (c < 0x20) throw new IllegalArgumentException("unescaped control char in JSON string at index " + (pos - 1));
                if (c == '\\') {
                    if (pos >= src.length()) throw new IllegalArgumentException("unterminated escape at index " + pos);
                    char esc = src.charAt(pos++);
                    switch (esc) {
                        case '"', '\\', '/' -> sb.append(esc);
                        case 'b' -> sb.append('\b');
                        case 'f' -> sb.append('\f');
                        case 'n' -> sb.append('\n');
                        case 'r' -> sb.append('\r');
                        case 't' -> sb.append('\t');
                        case 'u' -> {
                            if (pos + 4 > src.length()) throw new IllegalArgumentException("incomplete \\u escape at index " + pos);
                            sb.append((char) Integer.parseInt(src.substring(pos, pos + 4), 16));
                            pos += 4;
                        }
                        default -> throw new IllegalArgumentException("invalid escape '\\" + esc + "' at index " + (pos - 1));
                    }
                } else {
                    sb.append(c);
                }
            }
            throw new IllegalArgumentException("unterminated JSON string");
        }

        private JsonNumber parseNum() {
            int start = pos;
            if (src.charAt(pos) == '-') pos++;
            if (pos >= src.length() || !Character.isDigit(src.charAt(pos))) {
                throw new IllegalArgumentException("invalid JSON number at index " + start);
            }
            if (src.charAt(pos) == '0') pos++;
            else while (pos < src.length() && Character.isDigit(src.charAt(pos))) pos++;
            if (pos < src.length() && src.charAt(pos) == '.') {
                pos++;
                if (pos >= src.length() || !Character.isDigit(src.charAt(pos))) {
                    throw new IllegalArgumentException("invalid JSON fraction at index " + start);
                }
                while (pos < src.length() && Character.isDigit(src.charAt(pos))) pos++;
            }
            if (pos < src.length() && (src.charAt(pos) == 'e' || src.charAt(pos) == 'E')) {
                pos++;
                if (pos < src.length() && (src.charAt(pos) == '+' || src.charAt(pos) == '-')) pos++;
                if (pos >= src.length() || !Character.isDigit(src.charAt(pos))) {
                    throw new IllegalArgumentException("invalid JSON exponent at index " + start);
                }
                while (pos < src.length() && Character.isDigit(src.charAt(pos))) pos++;
            }
            return new JsonNumber(src.substring(start, pos));
        }
    }

    private static void verifyJsonParserHardening() {
        JsonObject tricky = JsonParser.parseObject(
            "{\"note\":\"bracket ] brace } quote \\\" key \\\"p\\\":9\",\"nested\":{\"arr\":[1,2]},\"u\":\"\\u0041\",\"p\":\"7\"}"
        );
        check(tricky.requireString("note").equals("bracket ] brace } quote \" key \"p\":9"), "escaped JSON string");
        check(tricky.requireString("u").equals("A"), "unicode JSON escape");
        check(tricky.requireInt("p") == 7, "key lookup ignores nested/string substrings");

        String[] badInputs = {
            "{\"a\":1} trailing",
            "{\"a\":\"unterminated}",
            "{\"a\":\"bad\\x\"}",
            "{\"a\":01, \"b\":2}",
            "[1, 2]"
        };
        for (String bad : badInputs) {
            boolean threw = false;
            try {
                JsonParser.parseObject(bad);
            } catch (IllegalArgumentException expected) {
                threw = true;
            }
            check(threw, "rejected malformed JSON: " + bad);
        }
    }

    private static int verifyVectorsJson() throws Exception {
        Path p = Files.exists(Path.of("sdk/vectors.json")) ? Path.of("sdk/vectors.json") : Path.of("../vectors.json");
        JsonObject doc = JsonParser.parseObject(Files.readString(p));
        int checks = 0;

        for (JsonObject obj : doc.requireObjectArray("presets")) {
            Sbp.Preset pr = Sbp.Preset.valueOf(obj.requireString("name"));
            Sbp.Format f = new Sbp.Format(pr, Sbp.Base.E);
            check(f.msb.equals(obj.requireBigInteger("msb")), "preset msb");
            check(f.one.equals(obj.requireBigInteger("one")), "preset one");
            check(f.negOne.equals(obj.requireBigInteger("negOne")), "preset negOne");
            check(f.largestPos.equals(obj.requireBigInteger("largestPos")), "preset largestPos");
            check(f.posInf.equals(obj.requireBigInteger("posInf")), "preset posInf");
            check(f.nan.equals(obj.requireBigInteger("nan")), "preset nan");
            checks += 6;
        }
        for (JsonObject obj : doc.requireObjectArray("line_ops")) {
            BigInteger M = obj.requireBigInteger("M");
            BigInteger a = obj.requireBigInteger("p");
            BigInteger b = obj.requireBigInteger("q");
            check(Sbp.lineAdd(M, a, b).equals(obj.requireBigInteger("add")), "lineAdd");
            check(Sbp.lineSub(M, a, b).equals(obj.requireBigInteger("sub")), "lineSub");
            check(Sbp.lineReflect(M, a).equals(obj.requireBigInteger("reflect")), "lineReflect");
            long sn = obj.requireLong("scaleN");
            check(Sbp.lineScale(M, sn, a).equals(obj.requireBigInteger("scale")), "lineScale");
            checks += 4;
        }
        for (JsonObject obj : doc.requireObjectArray("klein")) {
            Sbp.Format f = new Sbp.Format(Sbp.Preset.valueOf(obj.requireString("preset")), Sbp.Base.E);
            BigInteger w = obj.requireBigInteger("w");
            check(f.kleinMirror(w, true, false).equals(obj.requireBigInteger("notSign")), "notSign");
            check(f.kleinMirror(w, false, true).equals(obj.requireBigInteger("notMult")), "notMult");
            check(f.kleinMirror(w, true, true).equals(obj.requireBigInteger("notMsb")), "notMsb");
            checks += 3;
        }
        for (JsonObject obj : doc.requireObjectArray("vadd")) {
            Sbp.Format f = new Sbp.Format(Sbp.Preset.valueOf(obj.requireString("preset")), Sbp.Base.E);
            BigInteger a = obj.requireBigInteger("a");
            BigInteger b = obj.requireBigInteger("b");
            Sbp.OpResult r = f.logOffsetAdd(a, b);
            check(r.word().equals(obj.requireBigInteger("word")), "vadd word");
            check(r.scaleFactor().equals(obj.requireBigInteger("scaleFactor")), "vadd sf");
            checks += 2;
        }
        for (JsonObject obj : doc.requireObjectArray("unit_ops")) {
            Sbp.Format f = new Sbp.Format(Sbp.Preset.valueOf(obj.requireString("preset")), Sbp.Base.E);
            String op = obj.requireString("op");
            BigInteger a = obj.requireBigInteger("a");
            BigInteger b = obj.requireBigInteger("b");
            Sbp.OpResult r = op.equals("mul") ? f.unitMul(a, b)
                           : op.equals("div") ? f.unitDiv(a, b)
                           : f.unitRecip(a);
            check(r.word().equals(obj.requireBigInteger("word")), "unit_ops word");
            check(r.scaleFactor().equals(obj.requireBigInteger("scaleFactor")), "unit_ops sf");
            checks += 2;
        }
        for (JsonObject obj : doc.requireObjectArray("cx")) {
            int wr = obj.requireInt("wr");
            int wt = obj.requireInt("wt");
            BigInteger w = obj.requireBigInteger("w");
            check(Sbp.cxRecip(wr, wt, w).equals(obj.requireBigInteger("recip")), "cxRecip");
            check(Sbp.cxConj(wr, wt, w).equals(obj.requireBigInteger("conj")), "cxConj");
            check(Sbp.cxRad(wr, wt, w).equals(obj.requireBigInteger("rad")), "cxRad");
            check(Sbp.cxNeg(wr, wt, w).equals(obj.requireBigInteger("neg")), "cxNeg");
            check(Sbp.cxImag(wr, wt, w).equals(obj.requireBigInteger("imag")), "cxImag");
            check(Sbp.cxRot90(wr, wt, w).equals(obj.requireBigInteger("rot90")), "cxRot90");
            checks += 6;
        }
        for (JsonObject obj : doc.requireObjectArray("polar")) {
            int wr = obj.requireInt("wr");
            int wt = obj.requireInt("wt");
            BigInteger w1 = obj.requireBigInteger("w1");
            BigInteger w2 = obj.requireBigInteger("w2");
            check(Sbp.polarMul(wr, wt, w1, w2).equals(obj.requireBigInteger("mul")), "polarMul");
            check(Sbp.polarDiv(wr, wt, w1, w2).equals(obj.requireBigInteger("div")), "polarDiv");
            check(Sbp.polarAdd(wr, wt, w1, w2).equals(obj.requireBigInteger("add")), "polarAdd");
            check(Sbp.polarSub(wr, wt, w1, w2).equals(obj.requireBigInteger("sub")), "polarSub");
            check(Sbp.polarConj(wr, wt, w1).equals(obj.requireBigInteger("conj1")), "polarConj");
            check(Sbp.polarRecip(wr, wt, w1).equals(obj.requireBigInteger("recip1")), "polarRecip");
            check(Sbp.polarMul(wr, wt, w1, Sbp.polarRecip(wr, wt, w1)).equals(obj.requireBigInteger("identity")), "polar identity");
            checks += 7;
        }
        for (JsonObject obj : doc.requireObjectArray("gray")) {
            BigInteger x = obj.requireBigInteger("x");
            BigInteger g = obj.requireBigInteger("g");
            check(Sbp.grayEncode(x).equals(g) && Sbp.grayDecode(g).equals(x), "gray");
            checks += 2;
        }
        for (JsonObject obj : doc.requireObjectArray("qleg")) {
            long lp = obj.requireLong("p");
            long ln = obj.requireLong("n");
            check(Sbp.qleg(lp, ln) == obj.requireInt("val"), "qleg");
            checks++;
        }
        for (JsonObject obj : doc.requireObjectArray("div_conv_qleg")) {
            long lp = obj.requireLong("p");
            long ln = obj.requireLong("n");
            check(Sbp.divisorConvQleg(lp, ln) == obj.requireLong("val"), "div_conv_qleg");
            checks++;
        }
        for (JsonObject obj : doc.requireObjectArray("radical")) {
            long ln = obj.requireLong("n");
            check(Sbp.radical(ln) == obj.requireLong("val"), "radical");
            checks++;
        }
        for (JsonObject obj : doc.requireObjectArray("eisenstein")) {
            long la = obj.requireLong("a");
            long lb = obj.requireLong("b");
            check(Sbp.eisensteinNorm(la, lb).equals(obj.requireBigInteger("val")), "eisenstein");
            checks++;
        }
        return checks;
    }

    private static BigInteger bi(long v) { return BigInteger.valueOf(v); }

    private static void testPureSbpLines() {
        for (Sbp.Base base : new Sbp.Base[] { Sbp.Base.E, Sbp.Base.TWO, Sbp.Base.PHI, Sbp.Base.PLASTIC }) {
            Sbp.Format f8 = new Sbp.Format(Sbp.Preset.SBP8, base);
            Sbp.Format f16 = new Sbp.Format(Sbp.Preset.SBP16, base);
            Sbp.Word z8 = Sbp.wordZero(f8), o8 = Sbp.wordOne(f8);
            Sbp.Word z16 = Sbp.wordZero(f16), o16 = Sbp.wordOne(f16), no16 = Sbp.wordNegOne(f16);
            Sbp.Word c8 = Sbp.wordMake(f8, bi(0xC3));
            check(Sbp.n01NotSign(c8).bits().equals(bi(0x3C)) && Sbp.n01NotMult(c8).bits().equals(bi(0xBC)), "N01");
            check(Sbp.n01OfSignedWord(Sbp.n01SignedWord(Sbp.wordMake(f8, bi(0x80)))).bits().equals(bi(0x80)), "N01 signed");
            check(Sbp.n02IsDisk(Sbp.wordMake(f8, f8.one.subtract(bi(4)))) && Sbp.n02IsExterior(Sbp.wordMake(f8, f8.one.add(bi(4)))), "N02");
            check(Sbp.n03PhaseRot90(Sbp.wordMake(f8, bi(0x10))).bits().equals(bi(0x50)), "N03");
            BigInteger gx = Sbp.n04GrayCircleStepXor(Sbp.wordMake(f8, bi(0xFF))).bits();
            check(!gx.equals(BigInteger.ZERO) && gx.and(gx.subtract(BigInteger.ONE)).equals(BigInteger.ZERO), "N04");
            check(Sbp.n05MobiusUToR(o16).num().bits().equals(z16.bits()), "N05");
            Sbp.Word bc = Sbp.n06RebaseCompose(Sbp.wordMake(f8, f8.one.add(bi(5))), Sbp.wordMake(f8, f8.one.add(bi(3))));
            check(bc.bits().equals(f8.one.add(bi(8))), "N06");
            check(Sbp.n07CxGrayRecip(4, 4, bi(0x12)).equals(bi(0x92)), "N07");
            for (int s = 0; s < 4; s++) check(Sbp.n08SentProject(Sbp.n08SentEmbed(f8, s)) == s, "N08");
            Sbp.Word w8p = Sbp.wordMake(f8, f8.one.add(bi(8)));
            check(Sbp.n09RadialDecay(w8p, Sbp.wordFromSteps(f8, 1), Sbp.wordFromSteps(f8, 2)).bits().equals(f8.one.subtract(bi(4))), "N09 half");
            check(Sbp.n09RadialDecay(w8p, Sbp.wordFromSteps(f8, 1), Sbp.wordFromSteps(f8, 1)).bits().equals(f8.one.subtract(bi(8))), "N09 recip");
            check(Sbp.n09RadialDecay(w8p, z8, Sbp.wordFromSteps(f8, 3)).bits().equals(f8.one), "N09 zero");
            check(Sbp.n09RadialDecay(z8, Sbp.wordFromSteps(f8, 1), Sbp.wordFromSteps(f8, 1)).bits().equals(f8.nan), "N09 nan");
            check(Sbp.wordCmp(Sbp.n09aSpf(Sbp.wordFromSteps(f16, 91)), Sbp.wordFromSteps(f16, 7)) == 0, "N09a spf");
            check(Sbp.n09aIsPrime(Sbp.wordFromSteps(f16, 97)), "N09a prime");
            check(Sbp.n09bSbpRiemannSum(f8, new Sbp.Word[] { Sbp.wordMake(f8, bi(0xC3)), Sbp.wordMake(f8, bi(0xC5)) }).bits().equals(bi(0xC4)), "N09b");
            Sbp.Vec2 po = Sbp.n10PhaseOscPolar(f16, Sbp.wordFromSteps(f16, 8), Sbp.wordFromSteps(f16, 1), Sbp.wordFromSteps(f16, 2), Sbp.wordFromSteps(f16, 1), Sbp.wordFromSteps(f16, 4));
            check(po.v1().bits().equals(f16.one.subtract(bi(4))) && Sbp.wordCmp(po.v2(), Sbp.wordFromSteps(f16, -2)) == 0, "N10");
            check(Sbp.n11GaussKernel(Sbp.wordFromSteps(f16, 1), Sbp.wordFromSteps(f16, 2), z16).bits().equals(f16.one), "N11");
            check(Sbp.wordCmp(Sbp.n12Binom(Sbp.wordFromSteps(f16, 10), Sbp.wordFromSteps(f16, 3)), Sbp.wordFromSteps(f16, 120)) == 0, "N12");
            check(Sbp.wordCmp(Sbp.n13Sdiv(Sbp.wordFromSteps(f16, -5), Sbp.wordFromSteps(f16, 3)), Sbp.wordFromSteps(f16, -2)) == 0, "N13 sdiv");
            check(Sbp.wordCmp(Sbp.n13Srem(Sbp.wordFromSteps(f16, -5), Sbp.wordFromSteps(f16, 3)), Sbp.wordFromSteps(f16, 1)) == 0, "N13 srem");
            check(Sbp.n13Mat2Det(Sbp.n13KuttakaMat(Sbp.wordMake(f16, f16.one.add(bi(3))))).bits().equals(no16.bits()), "N13 det");
            check(Sbp.wordCmp(Sbp.n13fCoprimeLift(Sbp.wordFromSteps(f16, 2), Sbp.wordFromSteps(f16, 3), Sbp.wordFromSteps(f16, 12)), Sbp.wordFromSteps(f16, 5)) == 0, "N13f");
            check(Sbp.wordCmp(Sbp.n14DivisorSum(Sbp.wordFromSteps(f16, 12)), Sbp.wordFromSteps(f16, 28)) == 0, "N14");
            check(Sbp.wordCmp(Sbp.n15ChebyshevLcm(Sbp.wordFromSteps(f16, 6)), Sbp.wordFromSteps(f16, 60)) == 0, "N15");
            check(Sbp.wordCmp(Sbp.n16RadProduct(Sbp.wordFromSteps(f16, 4), Sbp.wordFromSteps(f16, 9), Sbp.wordFromSteps(f16, 6)), Sbp.wordFromSteps(f16, 6)) == 0, "N16");
            check(Sbp.wordCmp(Sbp.n19HenselInvStep(Sbp.wordFromSteps(f16, 3), Sbp.wordFromSteps(f16, 2), Sbp.wordFromSteps(f16, 25)), Sbp.wordFromSteps(f16, 17)) == 0, "N19 inv");
            check(Sbp.wordCmp(Sbp.n19HenselSqrtStep(Sbp.wordFromSteps(f16, 2), Sbp.wordFromSteps(f16, 3), Sbp.wordFromSteps(f16, 6), Sbp.wordFromSteps(f16, 49)), Sbp.wordFromSteps(f16, 10)) == 0, "N19 sqrt");
            check(Sbp.wordIsZero(Sbp.n20aNormSum(Sbp.wordFromSteps(f16, 7), Sbp.wordFromSteps(f16, 2), 3)), "N20a");
            check(Sbp.wordCmp(Sbp.n21UhpCuspSteps(Sbp.wordFromSteps(f16, 7), Sbp.wordFromSteps(f16, 3)), Sbp.wordFromSteps(f16, 2)) == 0, "N21");
            Sbp.EisInt ew = new Sbp.EisInt(z16, o16);
            check(Sbp.n21aEisIsUnit(ew) && Sbp.n21aEisMul(ew, ew).a().bits().equals(no16.bits()), "N21a");
            check(Sbp.n22WalshChar(Sbp.wordMake(f8, bi(3)), Sbp.wordMake(f8, bi(5))).bits().equals(f8.negOne), "N22");
            check(Sbp.n23IdeleNorm(Sbp.wordMake(f8, f8.one.add(bi(7))), new Sbp.Word[] { Sbp.wordMake(f8, f8.one.add(bi(2))), Sbp.wordMake(f8, f8.one.add(bi(5))) }).bits().equals(o8.bits()), "N23");
            check(Sbp.n24IdeleEven(Sbp.wordMake(f8, f8.one.add(bi(7)))).bits().equals(z8.bits()), "N24");
            check(Sbp.n26Chi5Polar(8, Sbp.wordFromSteps(f16, 2)).theta().equals(bi(64)), "N26");
            check(Sbp.n28SinhOffset(o8).bits().equals(z8.bits()), "N28");
            Sbp.EcPointMod ep3 = Sbp.n30EcAddMod(Sbp.wordFromSteps(f16, 17), Sbp.wordFromSteps(f16, 2),
                new Sbp.EcPointMod(false, Sbp.wordFromSteps(f16, 5), Sbp.wordFromSteps(f16, 1)),
                new Sbp.EcPointMod(false, Sbp.wordFromSteps(f16, 6), Sbp.wordFromSteps(f16, 3)));
            check(!ep3.inf() && Sbp.wordCmp(ep3.x(), Sbp.wordFromSteps(f16, 10)) == 0 && Sbp.wordCmp(ep3.y(), Sbp.wordFromSteps(f16, 6)) == 0, "N30 EC");
            check(Sbp.n30AgmGeo(Sbp.wordMake(f16, f16.one.add(bi(4))), Sbp.wordMake(f16, f16.one.add(bi(12)))).bits().equals(f16.one.add(bi(8))), "N30 AGM");
            check(Sbp.n31Mat2RankMod(Sbp.wordFromSteps(f16, 5), new Sbp.Mat2(Sbp.wordFromSteps(f16, 1), Sbp.wordFromSteps(f16, 2), z16, Sbp.wordFromSteps(f16, 5))) == 1, "N31");
            check(Sbp.n32DualReadingStep(Sbp.wordMake(f8, bi(0x85)), Sbp.wordMake(f8, bi(0x8A))).bits().equals(bi(0x8A)), "N32 dual");
            check(Sbp.n32GeoReadingStep(Sbp.wordMake(f8, f8.one.add(bi(3))), Sbp.wordMake(f8, f8.one.add(bi(8)))).bits().equals(f8.one.add(bi(8))), "N32 geo");
            Sbp.Metric2 gm = new Sbp.Metric2(Sbp.wordMake(f16, f16.one.add(bi(2))), Sbp.wordMake(f16, f16.one.add(bi(1))), Sbp.wordMake(f16, f16.one.add(bi(3))));
            check(Sbp.n33M2PosDef(gm) && Sbp.n33M2Pullback(new Sbp.Mat2(z16, o16, o16, z16), gm).g11().bits().equals(gm.g22().bits()), "N33");
        }
    }

    public static void main(String[] args) throws Exception {
        testPureSbpLines();
        verifyJsonParserHardening();
        Sbp.Preset[] presets = Sbp.Preset.values();

        // 1. Berkeley TestFloat-style boundaries across all 13 bases & 7 presets
        double[] ieeeCases = {
            0.0, -0.0, Double.POSITIVE_INFINITY, Double.NEGATIVE_INFINITY, Double.NaN,
            1.0, -1.0, 2.0, -2.0, 0.5, -0.5,
            1.0 + Math.ulp(1.0), 1.0 - Math.ulp(1.0) * 0.5,
            (double) Float.MIN_VALUE, -(double) Float.MIN_VALUE,
            (double) Float.MAX_VALUE, -(double) Float.MAX_VALUE,
            Double.MIN_VALUE, -Double.MIN_VALUE,
            Double.MIN_NORMAL, -Double.MIN_NORMAL,
            Double.MAX_VALUE, -Double.MAX_VALUE
        };
        int berkeleyChecks = 0;
        final double F64_EPS = 2.220446049250313e-16;
        for (Sbp.Base base : Sbp.Base.ALL) {
            for (Sbp.Preset pr : presets) {
                Sbp.Format f = new Sbp.Format(pr, base);
                double halfStep = Math.expm1(0.5 * Math.abs(f.base.lnBase()) / f.rdx.doubleValue());
                for (double x : ieeeCases) {
                    BigInteger w = Sbp.doubleToSbp(f, x, f.base.lnBase());
                    double y = Sbp.sbpToDouble(f, w, f.base.lnBase());
                    if (Double.isNaN(x)) check(w.equals(f.nan) && Double.isNaN(y), "NaN");
                    else if (x == 0.0) check(w.equals(f.zero) && y == 0.0, "zero");
                    else if (x == Double.POSITIVE_INFINITY) check(w.equals(f.posInf) && y == Double.POSITIVE_INFINITY, "+Inf");
                    else if (x == Double.NEGATIVE_INFINITY) check(w.equals(f.negInf) && y == Double.NEGATIVE_INFINITY, "-Inf");
                    else if (!w.equals(f.zero) && !f.isSentinel(w)) {
                        check((x > 0.0) == (w.compareTo(f.msb) >= 0), "sign");
                        if (Double.isFinite(y) && y != 0.0) {
                            if (Math.abs(x) >= Double.MIN_NORMAL) {
                                check(Math.abs(y / x - 1.0) <= halfStep * (1.0 + 1e-12) + 2.0 * F64_EPS,
                                      f.preset.name() + "/" + base.name() + " half-ULP x=" + x + " y=" + y);
                            } else {
                                check(Math.abs(y - x) <= Math.abs(x) * halfStep * (1.0 + 1e-12) + 2.0 * Double.MIN_VALUE,
                                      f.preset.name() + "/" + base.name() + " subnormal x=" + x + " y=" + y);
                            }
                        } else if (Double.isInfinite(y)) {
                            BigInteger wp = x > 0.0 ? w : f.sbpNeg(w);
                            BigInteger win = wp.compareTo(f.one) > 0 ? wp.subtract(BigInteger.ONE) : wp.add(BigInteger.ONE);
                            double yin = Math.abs(Sbp.sbpToDouble(f, win, f.base.lnBase()));
                            check(Double.isFinite(yin) && Math.abs(yin / Math.abs(x) - 1.0) <= 2.0 * halfStep * (1.0 + 1e-12) + 4.0 * F64_EPS,
                                  f.preset.name() + "/" + base.name() + " DBL_MAX step-in");
                        }
                    }
                    berkeleyChecks++;
                }
            }
        }

        // Dense 32-to-64-bit half-ULP sweep (SBP64 BigInteger code-space + IEEE boundary + 0-ULP two-domain)
        Sbp.Format f32 = new Sbp.Format(Sbp.Preset.SBP32, Sbp.Base.E);
        Sbp.Format f48 = new Sbp.Format(Sbp.Preset.SBP48, Sbp.Base.E);
        Sbp.Format f64 = new Sbp.Format(Sbp.Preset.SBP64, Sbp.Base.E);
        double[] mants = { 1.0, 1.0000001192092896, 1.23456789012345, Math.sqrt(2.0), 1.718281828459045, 1.999999999999999 };
        double hs64 = Math.expm1(0.5 / f64.rdx.doubleValue());
        double hs48 = Math.expm1(0.5 / f48.rdx.doubleValue());
        double hs32 = Math.expm1(0.5 / f32.rdx.doubleValue());
        for (int e = -300; e <= 300; e += 12) {
            double sc = Math.pow(10.0, e);
            for (double m : mants) {
                double x = m * sc;
                BigInteger w64 = Sbp.doubleToSbp(f64, x, 1.0);
                check(f64.classify(w64) == Sbp.WordClass.FINITE_POS &&
                      Math.abs(Sbp.sbpToDouble(f64, w64, 1.0) / x - 1.0) <= hs64 * (1.0 + 1e-12) + 2.0 * F64_EPS,
                      "SBP64 sweep");
                BigInteger w48 = Sbp.convertFormat(f64, f48, w64);
                BigInteger back48 = Sbp.convertFormat(f48, f64, w48);
                check(back48.subtract(w64).abs().shiftLeft(1).compareTo(BigInteger.ONE.shiftLeft(48 - f48.linBits)) <= 0 &&
                      Math.abs(Sbp.sbpToDouble(f48, w48, 1.0) / x - 1.0) <= hs48 * (1.0 + 1e-12) + 2.0 * F64_EPS,
                      "SBP48 sweep");
                berkeleyChecks += 2;
                if (e >= -42 && e <= 36) {
                    BigInteger w32 = Sbp.convertFormat(f64, f32, w64);
                    BigInteger back32 = Sbp.convertFormat(f32, f64, w32);
                    check(back32.subtract(w64).abs().shiftLeft(1).compareTo(BigInteger.ONE.shiftLeft(48 - f32.linBits)) <= 0 &&
                          Math.abs(Sbp.sbpToDouble(f32, w32, 1.0) / x - 1.0) <= hs32 * (1.0 + 1e-12) + 2.0 * F64_EPS,
                          "SBP32 sweep");
                    berkeleyChecks++;
                }
            }
        }
        for (Sbp.Format f : new Sbp.Format[] { f32, f48, f64 }) {
            check(f.unitDiv(f.smallestPos.add(BigInteger.ONE), f.smallestPos).word().equals(f.one.add(BigInteger.ONE)), "uniform step min");
            check(f.unitDiv(f.one.add(BigInteger.ONE), f.one).word().equals(f.one.add(BigInteger.ONE)), "uniform step one");
            check(f.unitDiv(f.largestPos, f.largestPos.subtract(BigInteger.ONE)).word().equals(f.one.add(BigInteger.ONE)), "uniform step max");
            BigInteger a = f.one.add(BigInteger.valueOf(1234567));
            BigInteger b = f.one.subtract(BigInteger.valueOf(765432));
            Sbp.OpResult mul = f.unitMul(a, b);
            BigInteger oa = f.msb.add(BigInteger.valueOf(1234567));
            BigInteger ob = f.msb.add(BigInteger.valueOf(765432));
            Sbp.OpResult sum = f.logOffsetAdd(oa, ob);
            check(!mul.rebased() && f.unitDiv(mul.word(), b).word().equals(a), "mul/div 0-ULP");
            check(!sum.rebased() && f.logOffsetSub(sum.word(), ob).word().equals(oa), "add/sub 0-ULP");
            berkeleyChecks += 5;
        }

        // 2. SBP64 62-bit 1-LSB roundtrip at idx = 100
        BigInteger wBase = f64.one.add(BigInteger.valueOf(100).shiftLeft(48));
        double v0 = Sbp.sbpToDouble(f64, wBase, 1.0);
        double v1 = Sbp.sbpToDouble(f64, wBase.add(BigInteger.ONE), 1.0);
        check(v0 != v1, "SBP64 1-LSB distinct");
        check(Sbp.doubleToSbp(f64, v1, 1.0).equals(wBase.add(BigInteger.ONE)), "SBP64 1-LSB roundtrip");

        // 3. Auto-rebasing Word & Polar checks + 49 mutual conversions
        Sbp.Format f8 = new Sbp.Format(Sbp.Preset.SBP8, Sbp.Base.E);
        Sbp.Format f16 = new Sbp.Format(Sbp.Preset.SBP16, Sbp.Base.E);
        Sbp.Word s = f8.word(BigInteger.valueOf(0xC3)).add(f8.word(BigInteger.valueOf(0xC5))).add(f8.word(BigInteger.valueOf(0x8A)));
        check(s.bits().equals(BigInteger.valueOf(0xC9)) && s.fmt().base.scaleNum().equals(BigInteger.TWO), "Word chained rebase");
        Sbp.Word wOne8 = f8.word(f8.one), wOne16 = f16.word(f16.one);
        check(wOne8.equals(wOne16) && wOne8.equalsGeo(wOne16) && !wOne8.equalsOffset(wOne16) &&
              wOne8.hashCode() == wOne16.hashCode(), "Word cross-format equals/hashCode parity");
        Sbp.Word wMsb8 = f8.word(f8.msb), wMsb16 = f16.word(f16.msb);
        check(wMsb8.equalsOffset(wMsb16) && !wMsb8.equalsGeo(wMsb16), "Word cross-format equalsOffset MSB parity");
        Sbp.Format f8e2 = f8.scaled(BigInteger.TWO);
        check(f8e2.base.name().equals("e^2") && Sbp.Base.TWO.scaled(BigInteger.valueOf(8)).name().equals("2^8"), "Base.scaled naming");
        check(f8e2.word(BigInteger.valueOf(0x90)).equalsOffset(f8.word(BigInteger.valueOf(0xA0))) &&
              !f8e2.word(BigInteger.valueOf(0x90)).equalsGeo(f8.word(BigInteger.valueOf(0xA0))), "Word cross-base equalsOffset parity");
        Sbp.Base badZeroDen = new Sbp.Base("bad", 5L, 0L, 9.0);
        Sbp.Base badNullDen = new Sbp.Base("bad", BigInteger.TEN, null, 9.0);
        check(badZeroDen.equals(Sbp.Base.E) && badNullDen.equals(Sbp.Base.E), "Base zero/null denominator falls back to Base.E");
        check(wOne8.mul(wOne16).equals(wOne16) && wOne8.div(wOne16).equals(wOne16), "Word mul/div alignment");
        check(f8.unitMulSat(f8.largestPos, f8.largestPos).equals(f8.posInf), "unitMulSat overflow");
        check(f8.unitDivSat(f8.smallestPos, f8.largestPos).equals(f8.zero), "unitDivSat underflow");
        check(f8.logOffsetAddSat(f8.largestPos, f8.largestPos).equals(f8.posInf), "logOffsetAddSat overflow");

        Sbp.Polar z1 = Sbp.Polar.from(16, 16, BigInteger.valueOf(100), BigInteger.valueOf(500));
        Sbp.Polar z2 = Sbp.Polar.from(16, 16, BigInteger.valueOf(200), BigInteger.valueOf(300));
        check(z1.unpack().rho().equals(BigInteger.valueOf(100)) && z1.unpack().theta().equals(BigInteger.valueOf(500)), "Polar unpack");
        check(!z1.add(z2).equals(z1.mul(z2)), "Polar add != mul");
        check(z1.add(z2).sub(z2).equals(z1), "Polar add/sub cancel");
        check(z1.mul(z1.recip()).equals(Sbp.Polar.from(16, 16, BigInteger.valueOf(0x8000), BigInteger.ZERO)), "Polar z * recip(z) == 1");

        for (Sbp.Preset p1 : presets) {
            Sbp.Format fa = new Sbp.Format(p1, Sbp.Base.E);
            for (Sbp.Preset p2 : presets) {
                Sbp.Format fb = new Sbp.Format(p2, Sbp.Base.E);
                check(Sbp.convertFormat(fa, fb, fa.one).equals(fb.one), "convert 1.0");
                check(Sbp.convertFormat(fa, fb, fa.negOne).equals(fb.negOne), "convert -1.0");
                check(Sbp.convertFormat(fa, fb, fa.nan).equals(fb.nan), "convert NaN");
                berkeleyChecks += 3;
            }
        }

        // 4. Cross-language parity APIs & typed records
        check(f8.isSentinel(f8.zero) && !f8.isSentinel(f8.one), "isSentinel");
        check(f8.signByPosition(f8.one) && !f8.signByPosition(f8.negOne), "signByPosition");
        Sbp.HetPair hp = Sbp.hetProd(BigInteger.valueOf(10), BigInteger.valueOf(20),
                                     BigInteger.valueOf(13), BigInteger.valueOf(25),
                                     BigInteger.valueOf(14), BigInteger.valueOf(27));
        check(hp.first().equals(BigInteger.valueOf(17)) && hp.second().equals(BigInteger.valueOf(32)), "hetProd");
        BigInteger rc = Sbp.rebaseCylPack(8, 8, 8, BigInteger.valueOf(0xAB), BigInteger.valueOf(0xCD), BigInteger.valueOf(0xEF));
        Sbp.RebaseCyl rcu = Sbp.rebaseCylUnpack(8, 8, 8, rc);
        check(rcu.rho().intValue() == 0xAB && rcu.theta().intValue() == 0xCD && rcu.beta().intValue() == 0xEF, "rebaseCyl");
        check(Sbp.sentinel2Neg(1) == 2 && Sbp.sentinel2Neg(0) == 0 && Sbp.sentinel2Neg(3) == 3, "sentinel2Neg");
        Sbp.DecayOscState dos = Sbp.decayOscStep(BigInteger.valueOf(128), BigInteger.valueOf(256), BigInteger.valueOf(256),
                                                 BigInteger.valueOf(140), BigInteger.valueOf(30),
                                                 BigInteger.valueOf(130), BigInteger.valueOf(10));
        check(dos.rho().equals(BigInteger.valueOf(138)) && dos.theta().equals(BigInteger.valueOf(40)), "decayOscStep");
        check(Sbp.modInverse(3, 11).equals(BigInteger.valueOf(4)), "modInverse");
        Sbp.HyperbolicPairResult hyp = Sbp.hyperbolicPair(BigInteger.valueOf(128), BigInteger.valueOf(135));
        check(hyp.pos().equals(BigInteger.valueOf(135)) && hyp.mirror().equals(BigInteger.valueOf(121))
              && hyp.sum().equals(BigInteger.valueOf(128)), "hyperbolicPair");
        Sbp.FrobChar frob = Sbp.shtukaFrobChar(7, 2, 3, 1, 5);
        check(frob.trace() == 0L && frob.det() == 0L, "shtukaFrobChar");
        Sbp.DualReadingStep drs = Sbp.dualReadingStep(BigInteger.valueOf(128), BigInteger.valueOf(120), BigInteger.valueOf(135));
        check(drs.next().equals(BigInteger.valueOf(135)) && drs.residual().equals(BigInteger.valueOf(143)), "dualReadingStep");
        Sbp.Tensor2x2Invariants t2 = Sbp.tensor2x2Invariants(5, 2, 3);
        check(t2.trace().equals(BigInteger.valueOf(8)) && t2.det().equals(BigInteger.valueOf(11))
              && t2.traceFreeDiagDiff().equals(BigInteger.valueOf(2)) && t2.offDiag().equals(BigInteger.valueOf(2)), "tensor2x2Invariants");
        check(Sbp.polyhedronOk(new long[][]{{1, 2}, {-1, 0}}, new long[]{11, 0}, new long[]{3, 4}), "polyhedronOk");
        check(!Sbp.ellipticDiscriminant(2_000_000L, 0L).equals(BigInteger.ZERO), "ellipticDiscriminant big");
        Sbp.KuttakaResult kg = Sbp.kuttakaGcd(5_000_000_000_000_000_000L, 2_500_000_000_000_000_000L);
        check(kg.gcd().equals(BigInteger.valueOf(2_500_000_000_000_000_000L)), "kuttaka big");

        int vecChecks = verifyVectorsJson();
        System.out.println("Java SDK: all unit tests + " + vecChecks + " Rocq 9.1.1 vectors + " + berkeleyChecks + " Berkeley boundary checks PASSED");
    }
}
