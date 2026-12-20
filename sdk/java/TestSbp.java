/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
import sbp.Sbp;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

public class TestSbp {
    private static void check(boolean cond, String msg) {
        if (!cond) throw new AssertionError("FAIL: " + msg);
    }

    private static String jsonField(String obj, String key) {
        String pat = "\"" + key + "\"";
        int idx = obj.indexOf(pat);
        if (idx < 0) throw new AssertionError("missing key " + key);
        int colon = obj.indexOf(':', idx + pat.length());
        int i = colon + 1;
        while (i < obj.length() && Character.isWhitespace(obj.charAt(i))) i++;
        if (obj.charAt(i) == '"') {
            int end = obj.indexOf('"', i + 1);
            return obj.substring(i + 1, end);
        }
        int end = i;
        while (end < obj.length() && ",} \n\r\t".indexOf(obj.charAt(end)) < 0) end++;
        return obj.substring(i, end);
    }

    private static List<String> jsonObjects(String doc, String section) {
        String pat = "\"" + section + "\"";
        int s = doc.indexOf(pat);
        if (s < 0) throw new AssertionError("missing section " + section);
        int arrStart = doc.indexOf('[', s);
        int arrEnd = doc.indexOf(']', arrStart);
        List<String> out = new ArrayList<>();
        int cur = arrStart;
        while (true) {
            int o = doc.indexOf('{', cur);
            if (o < 0 || o >= arrEnd) break;
            int e = doc.indexOf('}', o);
            out.add(doc.substring(o, e + 1));
            cur = e + 1;
        }
        return out;
    }

    private static int verifyVectorsJson() throws Exception {
        Path p = Files.exists(Path.of("sdk/vectors.json")) ? Path.of("sdk/vectors.json") : Path.of("../vectors.json");
        String doc = Files.readString(p);
        int checks = 0;

        for (String obj : jsonObjects(doc, "presets")) {
            Sbp.Preset pr = Sbp.Preset.valueOf(jsonField(obj, "name"));
            Sbp.Format f = new Sbp.Format(pr, Sbp.Base.E);
            check(f.msb.equals(new BigInteger(jsonField(obj, "msb"))), "preset msb");
            check(f.one.equals(new BigInteger(jsonField(obj, "one"))), "preset one");
            check(f.negOne.equals(new BigInteger(jsonField(obj, "negOne"))), "preset negOne");
            check(f.largestPos.equals(new BigInteger(jsonField(obj, "largestPos"))), "preset largestPos");
            check(f.posInf.equals(new BigInteger(jsonField(obj, "posInf"))), "preset posInf");
            check(f.nan.equals(new BigInteger(jsonField(obj, "nan"))), "preset nan");
            checks += 6;
        }
        for (String obj : jsonObjects(doc, "line_ops")) {
            BigInteger M = new BigInteger(jsonField(obj, "M"));
            BigInteger a = new BigInteger(jsonField(obj, "p"));
            BigInteger b = new BigInteger(jsonField(obj, "q"));
            check(Sbp.lineAdd(M, a, b).equals(new BigInteger(jsonField(obj, "add"))), "lineAdd");
            check(Sbp.lineSub(M, a, b).equals(new BigInteger(jsonField(obj, "sub"))), "lineSub");
            check(Sbp.lineReflect(M, a).equals(new BigInteger(jsonField(obj, "reflect"))), "lineReflect");
            long sn = Long.parseLong(jsonField(obj, "scaleN"));
            check(Sbp.lineScale(M, sn, a).equals(new BigInteger(jsonField(obj, "scale"))), "lineScale");
            checks += 4;
        }
        for (String obj : jsonObjects(doc, "klein")) {
            Sbp.Format f = new Sbp.Format(Sbp.Preset.valueOf(jsonField(obj, "preset")), Sbp.Base.E);
            BigInteger w = new BigInteger(jsonField(obj, "w"));
            check(f.kleinMirror(w, true, false).equals(new BigInteger(jsonField(obj, "notSign"))), "notSign");
            check(f.kleinMirror(w, false, true).equals(new BigInteger(jsonField(obj, "notMult"))), "notMult");
            check(f.kleinMirror(w, true, true).equals(new BigInteger(jsonField(obj, "notMsb"))), "notMsb");
            checks += 3;
        }
        Sbp.Format f8 = new Sbp.Format(Sbp.Preset.SBP8, Sbp.Base.E);
        for (String obj : jsonObjects(doc, "vadd_sbp8")) {
            BigInteger a = new BigInteger(jsonField(obj, "a"));
            BigInteger b = new BigInteger(jsonField(obj, "b"));
            Sbp.OpResult r = f8.logOffsetAdd(a, b);
            check(r.word().equals(new BigInteger(jsonField(obj, "word"))), "vadd word");
            check(r.scaleFactor().equals(new BigInteger(jsonField(obj, "scaleFactor"))), "vadd sf");
            checks += 2;
        }
        for (String obj : jsonObjects(doc, "unit_ops_sbp8")) {
            String op = jsonField(obj, "op");
            BigInteger a = new BigInteger(jsonField(obj, "a"));
            BigInteger b = new BigInteger(jsonField(obj, "b"));
            Sbp.OpResult r = op.equals("mul") ? f8.unitMul(a, b) : f8.unitRecip(a);
            check(r.word().equals(new BigInteger(jsonField(obj, "word"))), "unit_ops word");
            check(r.scaleFactor().equals(new BigInteger(jsonField(obj, "scaleFactor"))), "unit_ops sf");
            checks += 2;
        }
        for (String obj : jsonObjects(doc, "cx32")) {
            BigInteger w = new BigInteger(jsonField(obj, "w"));
            check(Sbp.cxRecip(16, 16, w).equals(new BigInteger(jsonField(obj, "recip"))), "cxRecip");
            check(Sbp.cxConj(16, 16, w).equals(new BigInteger(jsonField(obj, "conj"))), "cxConj");
            check(Sbp.cxRad(16, 16, w).equals(new BigInteger(jsonField(obj, "rad"))), "cxRad");
            check(Sbp.cxNeg(16, 16, w).equals(new BigInteger(jsonField(obj, "neg"))), "cxNeg");
            check(Sbp.cxImag(16, 16, w).equals(new BigInteger(jsonField(obj, "imag"))), "cxImag");
            check(Sbp.cxRot90(16, 16, w).equals(new BigInteger(jsonField(obj, "rot90"))), "cxRot90");
            checks += 6;
        }
        for (String obj : jsonObjects(doc, "polar32")) {
            BigInteger w1 = new BigInteger(jsonField(obj, "w1"));
            BigInteger w2 = new BigInteger(jsonField(obj, "w2"));
            check(Sbp.polarMul(16, 16, w1, w2).equals(new BigInteger(jsonField(obj, "mul"))), "polarMul");
            check(Sbp.polarDiv(16, 16, w1, w2).equals(new BigInteger(jsonField(obj, "div"))), "polarDiv");
            check(Sbp.polarAdd(16, 16, w1, w2).equals(new BigInteger(jsonField(obj, "add"))), "polarAdd");
            check(Sbp.polarSub(16, 16, w1, w2).equals(new BigInteger(jsonField(obj, "sub"))), "polarSub");
            check(Sbp.polarConj(16, 16, w1).equals(new BigInteger(jsonField(obj, "conj1"))), "polarConj");
            check(Sbp.polarRecip(16, 16, w1).equals(new BigInteger(jsonField(obj, "recip1"))), "polarRecip");
            check(Sbp.polarMul(16, 16, w1, Sbp.polarRecip(16, 16, w1)).equals(new BigInteger(jsonField(obj, "identity"))), "polar identity");
            checks += 7;
        }
        for (String obj : jsonObjects(doc, "chainSum")) {
            check(Sbp.p96ChainSum(new BigInteger(jsonField(obj, "g"))).equals(new BigInteger(jsonField(obj, "val"))), "p96ChainSum");
            checks++;
        }
        for (String obj : jsonObjects(doc, "difSq")) {
            check(Sbp.p96DifSq(new BigInteger(jsonField(obj, "g")), 25).equals(new BigInteger(jsonField(obj, "val"))), "p96DifSq");
            checks++;
        }
        String p96Sec = doc.substring(doc.indexOf("\"p96\""));
        Sbp.Format f32 = new Sbp.Format(Sbp.Preset.SBP32, Sbp.Base.E);
        BigInteger one32 = new BigInteger(jsonField(p96Sec, "one32"));
        BigInteger two32 = new BigInteger(jsonField(p96Sec, "two32"));
        check(f32.rebaseDominantAdd(one32, one32).word().equals(new BigInteger(jsonField(p96Sec, "onePlusOne"))), "onePlusOne");
        check(f32.rebaseDominantSub(two32, one32).word().equals(new BigInteger(jsonField(p96Sec, "twoMinusOne"))), "twoMinusOne");
        BigInteger sample = BigInteger.valueOf(0xC1234567L);
        check(f32.rebaseDominantSub(sample, sample).word().equals(BigInteger.ZERO), "P94 cancel sub");
        check(f32.rebaseDominantAdd(sample, f32.sbpNeg(sample)).word().equals(BigInteger.ZERO), "P94 cancel add");
        checks += 4;

        for (String obj : jsonObjects(doc, "gray")) {
            BigInteger x = new BigInteger(jsonField(obj, "x"));
            BigInteger g = new BigInteger(jsonField(obj, "g"));
            check(Sbp.grayEncode(x).equals(g) && Sbp.grayDecode(g).equals(x), "gray");
            checks += 2;
        }
        for (String obj : jsonObjects(doc, "qleg")) {
            long lp = Long.parseLong(jsonField(obj, "p"));
            long ln = Long.parseLong(jsonField(obj, "n"));
            check(Sbp.qleg(lp, ln) == Integer.parseInt(jsonField(obj, "val")), "qleg");
            checks++;
        }
        for (String obj : jsonObjects(doc, "div_conv_qleg")) {
            long lp = Long.parseLong(jsonField(obj, "p"));
            long ln = Long.parseLong(jsonField(obj, "n"));
            check(Sbp.divisorConvQleg(lp, ln) == Long.parseLong(jsonField(obj, "val")), "div_conv_qleg");
            checks++;
        }
        for (String obj : jsonObjects(doc, "radical")) {
            long ln = Long.parseLong(jsonField(obj, "n"));
            check(Sbp.radical(ln) == Long.parseLong(jsonField(obj, "val")), "radical");
            checks++;
        }
        for (String obj : jsonObjects(doc, "eisenstein")) {
            long la = Long.parseLong(jsonField(obj, "a"));
            long lb = Long.parseLong(jsonField(obj, "b"));
            check(Sbp.eisensteinNorm(la, lb).equals(new BigInteger(jsonField(obj, "val"))), "eisenstein");
            checks++;
        }
        return checks;
    }

    public static void main(String[] args) throws Exception {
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
        for (Sbp.Base base : Sbp.Base.ALL) {
            for (Sbp.Preset pr : presets) {
                Sbp.Format f = new Sbp.Format(pr, base);
                for (double x : ieeeCases) {
                    BigInteger w = Sbp.doubleToSbp(f, x, f.base.lnBase());
                    double y = Sbp.sbpToDouble(f, w, f.base.lnBase());
                    if (Double.isNaN(x)) check(w.equals(f.nan) && Double.isNaN(y), "NaN");
                    else if (x == 0.0) check(w.equals(f.zero) && y == 0.0, "zero");
                    else if (x == Double.POSITIVE_INFINITY) check(w.equals(f.posInf) && y == Double.POSITIVE_INFINITY, "+Inf");
                    else if (x == Double.NEGATIVE_INFINITY) check(w.equals(f.negInf) && y == Double.NEGATIVE_INFINITY, "-Inf");
                    else if (!w.equals(f.zero)) check((x > 0.0) == (y > 0.0), "sign");
                    berkeleyChecks++;
                }
            }
        }

        // 2. SBP64 62-bit 1-LSB roundtrip at idx = 100
        Sbp.Format f64 = new Sbp.Format(Sbp.Preset.SBP64, Sbp.Base.E);
        BigInteger wBase = f64.one.add(BigInteger.valueOf(100).shiftLeft(48));
        double v0 = Sbp.sbpToDouble(f64, wBase, 1.0);
        double v1 = Sbp.sbpToDouble(f64, wBase.add(BigInteger.ONE), 1.0);
        check(v0 != v1, "SBP64 1-LSB distinct");
        check(Sbp.doubleToSbp(f64, v1, 1.0).equals(wBase.add(BigInteger.ONE)), "SBP64 1-LSB roundtrip");

        // 3. Auto-rebasing Word & Polar checks + 49 mutual conversions
        Sbp.Format f8 = new Sbp.Format(Sbp.Preset.SBP8, Sbp.Base.E);
        Sbp.Word s = f8.word(BigInteger.valueOf(0xC3)).add(f8.word(BigInteger.valueOf(0xC5))).add(f8.word(BigInteger.valueOf(0x8A)));
        check(s.bits().equals(BigInteger.valueOf(0xC9)) && s.fmt().base.scaleNum().equals(BigInteger.TWO), "Word chained rebase");

        Sbp.Polar z1 = Sbp.Polar.from(16, 16, BigInteger.valueOf(100), BigInteger.valueOf(500));
        Sbp.Polar z2 = Sbp.Polar.from(16, 16, BigInteger.valueOf(200), BigInteger.valueOf(300));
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

        // 4. Newly added cross-language parity APIs
        check(f8.isSentinel(f8.zero) && !f8.isSentinel(f8.one), "isSentinel");
        check(f8.signByPosition(f8.one) && !f8.signByPosition(f8.negOne), "signByPosition");
        BigInteger rc = Sbp.rebaseCylPack(8, 8, 8, BigInteger.valueOf(0xAB), BigInteger.valueOf(0xCD), BigInteger.valueOf(0xEF));
        BigInteger[] rcu = Sbp.rebaseCylUnpack(8, 8, 8, rc);
        check(rcu[0].intValue() == 0xAB && rcu[1].intValue() == 0xCD && rcu[2].intValue() == 0xEF, "rebaseCyl");
        check(Sbp.sentinel2Neg(1) == 2 && Sbp.sentinel2Neg(0) == 0 && Sbp.sentinel2Neg(3) == 3, "sentinel2Neg");
        check(Sbp.modInverse(3, 11).equals(BigInteger.valueOf(4)), "modInverse");
        check(Sbp.hyperbolicPair(BigInteger.valueOf(128), BigInteger.valueOf(135))[2].equals(BigInteger.valueOf(128)), "hyperbolicPair");
        check(Sbp.polyhedronOk(new long[][]{{1, 2}, {-1, 0}}, new long[]{11, 0}, new long[]{3, 4}), "polyhedronOk");
        check(!Sbp.ellipticDiscriminant(2_000_000L, 0L).equals(BigInteger.ZERO), "ellipticDiscriminant big");
        check(Sbp.kuttakaGcd(5_000_000_000_000_000_000L, 2_500_000_000_000_000_000L)[0].equals(BigInteger.valueOf(2_500_000_000_000_000_000L)), "kuttaka big");

        int vecChecks = verifyVectorsJson();
        System.out.println("Java SDK: all unit tests + " + vecChecks + " Rocq 9.1.1 vectors + " + berkeleyChecks + " Berkeley boundary checks PASSED");
    }
}
