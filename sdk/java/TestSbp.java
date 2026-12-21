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
        for (String obj : jsonObjects(doc, "vadd")) {
            Sbp.Format f = new Sbp.Format(Sbp.Preset.valueOf(jsonField(obj, "preset")), Sbp.Base.E);
            BigInteger a = new BigInteger(jsonField(obj, "a"));
            BigInteger b = new BigInteger(jsonField(obj, "b"));
            Sbp.OpResult r = f.logOffsetAdd(a, b);
            check(r.word().equals(new BigInteger(jsonField(obj, "word"))), "vadd word");
            check(r.scaleFactor().equals(new BigInteger(jsonField(obj, "scaleFactor"))), "vadd sf");
            checks += 2;
        }
        for (String obj : jsonObjects(doc, "unit_ops")) {
            Sbp.Format f = new Sbp.Format(Sbp.Preset.valueOf(jsonField(obj, "preset")), Sbp.Base.E);
            String op = jsonField(obj, "op");
            BigInteger a = new BigInteger(jsonField(obj, "a"));
            BigInteger b = new BigInteger(jsonField(obj, "b"));
            Sbp.OpResult r = op.equals("mul") ? f.unitMul(a, b)
                           : op.equals("div") ? f.unitDiv(a, b)
                           : f.unitRecip(a);
            check(r.word().equals(new BigInteger(jsonField(obj, "word"))), "unit_ops word");
            check(r.scaleFactor().equals(new BigInteger(jsonField(obj, "scaleFactor"))), "unit_ops sf");
            checks += 2;
        }
        for (String obj : jsonObjects(doc, "cx")) {
            int wr = Integer.parseInt(jsonField(obj, "wr"));
            int wt = Integer.parseInt(jsonField(obj, "wt"));
            BigInteger w = new BigInteger(jsonField(obj, "w"));
            check(Sbp.cxRecip(wr, wt, w).equals(new BigInteger(jsonField(obj, "recip"))), "cxRecip");
            check(Sbp.cxConj(wr, wt, w).equals(new BigInteger(jsonField(obj, "conj"))), "cxConj");
            check(Sbp.cxRad(wr, wt, w).equals(new BigInteger(jsonField(obj, "rad"))), "cxRad");
            check(Sbp.cxNeg(wr, wt, w).equals(new BigInteger(jsonField(obj, "neg"))), "cxNeg");
            check(Sbp.cxImag(wr, wt, w).equals(new BigInteger(jsonField(obj, "imag"))), "cxImag");
            check(Sbp.cxRot90(wr, wt, w).equals(new BigInteger(jsonField(obj, "rot90"))), "cxRot90");
            checks += 6;
        }
        for (String obj : jsonObjects(doc, "polar")) {
            int wr = Integer.parseInt(jsonField(obj, "wr"));
            int wt = Integer.parseInt(jsonField(obj, "wt"));
            BigInteger w1 = new BigInteger(jsonField(obj, "w1"));
            BigInteger w2 = new BigInteger(jsonField(obj, "w2"));
            check(Sbp.polarMul(wr, wt, w1, w2).equals(new BigInteger(jsonField(obj, "mul"))), "polarMul");
            check(Sbp.polarDiv(wr, wt, w1, w2).equals(new BigInteger(jsonField(obj, "div"))), "polarDiv");
            check(Sbp.polarAdd(wr, wt, w1, w2).equals(new BigInteger(jsonField(obj, "add"))), "polarAdd");
            check(Sbp.polarSub(wr, wt, w1, w2).equals(new BigInteger(jsonField(obj, "sub"))), "polarSub");
            check(Sbp.polarConj(wr, wt, w1).equals(new BigInteger(jsonField(obj, "conj1"))), "polarConj");
            check(Sbp.polarRecip(wr, wt, w1).equals(new BigInteger(jsonField(obj, "recip1"))), "polarRecip");
            check(Sbp.polarMul(wr, wt, w1, Sbp.polarRecip(wr, wt, w1)).equals(new BigInteger(jsonField(obj, "identity"))), "polar identity");
            checks += 7;
        }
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
        check(wOne8.equals(wOne16) && wOne8.hashCode() == wOne16.hashCode(), "Word cross-format equals/hashCode parity");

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
