package sbp;

import java.math.BigInteger;

/**
 * Pure-SBP-Word N01-N33 1D Lines (P00F-only, zero offset decoding, zero IEEE floats).
 * Every operation takes and returns Sbp.Word values and computes strictly via P00F
 * primitives (add/sub/mul/div/neg/recip/classify/wlineAdd/wlineSub/kleinMirror).
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
final class SbpLines {
    private SbpLines() {}

    private static BigInteger maskW(int w) {
        return w <= 0 ? BigInteger.ZERO : BigInteger.ONE.shiftLeft(w).subtract(BigInteger.ONE);
    }

    // Core P00F SBP-word combinators
    static Sbp.Word wordMake(Sbp.Format fmt, BigInteger bits) { return new Sbp.Word(fmt, bits.and(fmt.mask)); }
    static Sbp.Word wordZero(Sbp.Format fmt)   { return wordMake(fmt, fmt.zero); }
    static Sbp.Word wordOne(Sbp.Format fmt)    { return wordMake(fmt, fmt.one); }
    static Sbp.Word wordNegOne(Sbp.Format fmt) { return wordMake(fmt, fmt.negOne); }
    static Sbp.Word wordStep(Sbp.Format fmt)   { return wordMake(fmt, fmt.msb.add(BigInteger.ONE)); }
    static Sbp.Word wordNan(Sbp.Format fmt)    { return wordMake(fmt, fmt.nan); }

    static boolean wordIsZero(Sbp.Word a)   { return a.fmt().classify(a.bits()) == Sbp.WordClass.ZERO; }
    static boolean wordIsPos(Sbp.Word a)    { return a.fmt().classify(a.bits()) == Sbp.WordClass.FINITE_POS; }
    static boolean wordIsNeg(Sbp.Word a)    { return a.fmt().classify(a.bits()) == Sbp.WordClass.FINITE_NEG; }
    static boolean wordIsFinite(Sbp.Word a) {
        Sbp.WordClass c = a.fmt().classify(a.bits());
        return c == Sbp.WordClass.ZERO || c == Sbp.WordClass.FINITE_NEG || c == Sbp.WordClass.FINITE_POS;
    }

    private static BigInteger wlToStep(Sbp.Word a) {
        Sbp.Format f = a.fmt();
        BigInteger v = a.bits().and(f.mask);
        return switch (f.classify(a.bits())) {
            case FINITE_POS -> SbpCore.wlineSub(f.width, BigInteger.ZERO, v, f.msb);
            case FINITE_NEG -> SbpCore.wlineSub(f.width, BigInteger.ZERO, f.msb.subtract(BigInteger.ONE), v).negate();
            default -> BigInteger.ZERO;
        };
    }

    private static Sbp.Word wlFromStep(Sbp.Format fmt, BigInteger k) {
        if (k.signum() == 0) return wordZero(fmt);
        if (k.signum() > 0) return wordMake(fmt, SbpCore.wlineAdd(fmt.width, BigInteger.ZERO, fmt.msb, k));
        return wordMake(fmt, SbpCore.wlineSub(fmt.width, BigInteger.ZERO, fmt.msb.subtract(BigInteger.ONE), k.negate()));
    }

    private static BigInteger wlFloorDiv(BigInteger num, BigInteger den) {
        if (den.signum() < 0) { num = num.negate(); den = den.negate(); }
        if (num.signum() >= 0) return num.divide(den);
        return num.negate().add(den).subtract(BigInteger.ONE).divide(den).negate();
    }

    private static BigInteger wlSdiv(BigInteger a, BigInteger b) {
        if (b.signum() == 0) return BigInteger.ZERO;
        BigInteger a2 = a.shiftLeft(1), b2 = b.shiftLeft(1);
        if (b.signum() > 0) return wlFloorDiv(a2.add(b), b2);
        return wlFloorDiv(a2.subtract(b), b2.negate()).negate();
    }

    private static BigInteger wlModEuc(BigInteger a, BigInteger m) {
        BigInteger r = a.remainder(m);
        return r.signum() < 0 ? r.add(m) : r;
    }

    private static int wlClsRank(Sbp.WordClass c) {
        return switch (c) {
            case NEG_INF -> -2;
            case FINITE_NEG -> -1;
            case FINITE_POS -> 1;
            case POS_INF -> 2;
            default -> 0;
        };
    }

    static int wordCmp(Sbp.Word a, Sbp.Word b) {
        Sbp.WordClass ca = a.fmt().classify(a.bits()), cb = b.fmt().classify(b.bits());
        if (ca == Sbp.WordClass.NAN || cb == Sbp.WordClass.NAN) return 0;
        if (a.fmt().width == b.fmt().width && a.fmt().idxBits == b.fmt().idxBits
                && a.fmt().base.scaleNum().multiply(b.fmt().base.scaleDen()).equals(b.fmt().base.scaleNum().multiply(a.fmt().base.scaleDen()))) {
            if (ca != cb) return Integer.compare(wlClsRank(ca), wlClsRank(cb));
            return a.bits().and(a.fmt().mask).compareTo(b.bits().and(b.fmt().mask));
        }
        Sbp.Word d = a.sub(b);
        return switch (d.fmt().classify(d.bits())) {
            case FINITE_POS, POS_INF -> 1;
            case FINITE_NEG, NEG_INF -> -1;
            default -> 0;
        };
    }

    static Sbp.Word wordAbs(Sbp.Word a) {
        Sbp.WordClass c = a.fmt().classify(a.bits());
        return (c == Sbp.WordClass.FINITE_NEG || c == Sbp.WordClass.NEG_INF) ? a.neg() : a;
    }

    static Sbp.Word wordScaleNat(Sbp.Word a, long n) {
        if (n == 0 || wordIsZero(a)) return wordZero(a.fmt());
        if (n == 1) return a;
        return wlFromStep(a.fmt(), wlToStep(a).multiply(BigInteger.valueOf(n)));
    }

    static Sbp.Word wordFromSteps(Sbp.Format fmt, long k) { return wlFromStep(fmt, BigInteger.valueOf(k)); }

    static Sbp.WDiv wordDivmod(Sbp.Word a, Sbp.Word b) {
        if (!wordIsFinite(a) || !wordIsPos(b)) {
            Sbp.Word z = wordZero(a.fmt());
            return new Sbp.WDiv(z, z);
        }
        BigInteger x = wlToStep(a), y = wlToStep(b);
        if (y.signum() <= 0) {
            Sbp.Word z = wordZero(a.fmt());
            return new Sbp.WDiv(z, z);
        }
        BigInteger q = wlFloorDiv(x, y);
        return new Sbp.WDiv(wlFromStep(a.fmt(), q), wlFromStep(a.fmt(), x.subtract(q.multiply(y))));
    }

    static Sbp.Word wordModEuc(Sbp.Word a, Sbp.Word m) {
        if (!wordIsFinite(a) || !wordIsPos(m)) return wordZero(a.fmt());
        BigInteger mv = wlToStep(m);
        if (mv.signum() <= 0) return wordZero(a.fmt());
        return wlFromStep(a.fmt(), wlModEuc(wlToStep(a), mv));
    }

    static Sbp.Word wordRingMul(Sbp.Word a, Sbp.Word b) {
        if (!wordIsFinite(a) || !wordIsFinite(b)) return wordNan(a.fmt());
        return wlFromStep(a.fmt(), wlToStep(a).multiply(wlToStep(b)));
    }

    static Sbp.Word wordRingMulMod(Sbp.Word a, Sbp.Word b, Sbp.Word m) {
        if (!wordIsPos(m)) return wordZero(m.fmt());
        BigInteger mv = wlToStep(m);
        if (mv.signum() <= 0) return wordZero(m.fmt());
        return wlFromStep(m.fmt(), wlModEuc(wlToStep(a), mv).multiply(wlModEuc(wlToStep(b), mv)).remainder(mv));
    }

    static Sbp.Word wordRingPow(Sbp.Word base, long exp) {
        return wlFromStep(base.fmt(), wlToStep(base).pow((int) exp));
    }

    static Sbp.Word wordRingPowMod(Sbp.Word base, Sbp.Word expW, Sbp.Word m) {
        if (!wordIsPos(m)) return wordZero(m.fmt());
        BigInteger mv = wlToStep(m);
        if (mv.signum() <= 0) return wordZero(m.fmt());
        return wlFromStep(m.fmt(), wlModEuc(wlToStep(base), mv).modPow(wlToStep(expW).abs(), mv));
    }

    static Sbp.Word wordSdiv(Sbp.Word a, Sbp.Word b) {
        if (wordIsZero(b) || !wordIsFinite(a) || !wordIsFinite(b)) return wordZero(a.fmt());
        return wlFromStep(a.fmt(), wlSdiv(wlToStep(a), wlToStep(b)));
    }

    static Sbp.Word wordSrem(Sbp.Word a, Sbp.Word b) {
        if (wordIsZero(b) || !wordIsFinite(a) || !wordIsFinite(b)) return wordZero(a.fmt());
        BigInteger x = wlToStep(a), y = wlToStep(b);
        return wlFromStep(a.fmt(), x.subtract(wlSdiv(x, y).multiply(y)));
    }

    static Sbp.Word wordGcd(Sbp.Word a, Sbp.Word b) {
        return wlFromStep(a.fmt(), wlToStep(a).abs().gcd(wlToStep(b).abs()));
    }

    static Sbp.Word wordModInverse(Sbp.Word a, Sbp.Word m) {
        if (!wordIsPos(m)) return null;
        BigInteger r0 = wlToStep(a), r1 = wlToStep(m);
        if (r1.signum() <= 0) return null;
        BigInteger mv = r1, s0 = BigInteger.ONE, s1 = BigInteger.ZERO;
        while (r1.signum() != 0) {
            BigInteger q = wlSdiv(r0, r1);
            BigInteger r2 = r0.subtract(q.multiply(r1));
            BigInteger s2 = s0.subtract(q.multiply(s1));
            r0 = r1; r1 = r2; s0 = s1; s1 = s2;
        }
        if (r0.signum() < 0) { r0 = r0.negate(); s0 = s0.negate(); }
        if (!r0.equals(BigInteger.ONE)) return null;
        return wlFromStep(m.fmt(), wlModEuc(s0, mv));
    }

    private static Sbp.Word wlRadical(Sbp.Word n) {
        long x = wlToStep(n).longValue();
        if (x <= 1) return wordStep(n.fmt());
        long rad = 1;
        for (long d = 2; d <= x / d; d++) {
            if (x % d == 0) {
                rad *= d;
                while (x % d == 0) x /= d;
            }
        }
        if (x > 1) rad *= x;
        return wlFromStep(n.fmt(), BigInteger.valueOf(rad));
    }

    private static Sbp.Word wlVonMangoldtBase(Sbp.Word n) {
        long x = wlToStep(n).longValue();
        if (x <= 1) return wordStep(n.fmt());
        for (long d = 2; d <= x / d; d++) {
            if (x % d == 0) {
                while (x % d == 0) x /= d;
                return wlFromStep(n.fmt(), BigInteger.valueOf(x == 1 ? d : 1));
            }
        }
        return wlFromStep(n.fmt(), BigInteger.valueOf(x));
    }

    // N01-N08
    static Sbp.Word n01NotSign(Sbp.Word c) { return wordMake(c.fmt(), SbpLayer1.kleinMirror(c.fmt(), c.bits(), true, false)); }
    static Sbp.Word n01NotMult(Sbp.Word c) { return wordMake(c.fmt(), SbpLayer1.kleinMirror(c.fmt(), c.bits(), false, true)); }
    static Sbp.Word n01NotMsb(Sbp.Word c)  { return wordMake(c.fmt(), SbpLayer1.kleinMirror(c.fmt(), c.bits(), true, true)); }
    static Sbp.Word n01Disp2(Sbp.Word c)   { return c.add(c); }
    static int n01Chamber2(Sbp.Word c) {
        if (c.fmt().width < 2) return 0;
        return c.bits().and(c.fmt().mask).shiftRight(c.fmt().width - 2).and(BigInteger.valueOf(3)).intValue();
    }
    static Sbp.Word n01QuarterShift(Sbp.Word c) {
        if (c.fmt().width < 2) return wordZero(c.fmt());
        return wordMake(c.fmt(), SbpCore.wlineAdd(c.fmt().width, BigInteger.ZERO, c.bits(), BigInteger.ONE.shiftLeft(c.fmt().width - 2)));
    }
    static Sbp.Word n01SignedWord(Sbp.Word c) {
        BigInteger v = c.bits().and(c.fmt().mask), h = c.fmt().msb;
        if (v.compareTo(h) < 0) return wordMake(c.fmt(), v);
        BigInteger magOff = SbpCore.wlineSub(c.fmt().width, BigInteger.ZERO, v, h);
        return wordMake(c.fmt(), h.add(magOff)).add(wordStep(c.fmt()));
    }
    static Sbp.Word n01OfSignedWord(Sbp.Word k) {
        if (wordIsNeg(k)) return wordMake(k.fmt(), k.bits());
        Sbp.Word adj = k.sub(wordStep(k.fmt()));
        return wordMake(k.fmt(), adj.bits().or(k.fmt().msb));
    }

    static boolean n02IsDisk(Sbp.Word r)     { return wordIsPos(r) && wordCmp(r, wordOne(r.fmt())) < 0; }
    static boolean n02IsExterior(Sbp.Word r) { return wordIsPos(r) && wordCmp(r, wordOne(r.fmt())) >= 0; }
    static Sbp.Word n02RadRecip(Sbp.Word r)  { return r.recip(); }
    static Sbp.Word n02ScalarToRho(Sbp.Word w) {
        if (w.fmt().width < 2) return wordZero(w.fmt());
        return wordMake(w.fmt(), SbpCore.wlineSub(w.fmt().width, BigInteger.ZERO, w.bits(), BigInteger.ONE.shiftLeft(w.fmt().width - 2)));
    }

    static Sbp.Word n03PhaseRot90(Sbp.Word t) { return n01QuarterShift(t); }
    static Sbp.Word n03PhaseConj(Sbp.Word t)  { return n01NotSign(t); }
    static Sbp.Word n03PhaseNeg(Sbp.Word t)   { return n01NotMsb(t); }
    static Sbp.Word n03PhaseImag(Sbp.Word t)  { return n01NotMult(t); }
    static Sbp.Word n03PhaseDisp2(Sbp.Word t) {
        BigInteger d2 = SbpCore.wlineAdd(t.fmt().width, BigInteger.ZERO, t.bits(), t.bits());
        return wordMake(t.fmt(), SbpCore.wlineAdd(t.fmt().width, BigInteger.ZERO, d2, BigInteger.ONE));
    }

    static Sbp.Word n04GrayNotSign(Sbp.Word g) {
        if (g.fmt().width < 1) return wordZero(g.fmt());
        return wordMake(g.fmt(), g.bits().xor(BigInteger.ONE.shiftLeft(g.fmt().width - 1)));
    }
    static Sbp.Word n04GrayNotMult(Sbp.Word g) {
        if (g.fmt().width < 2) return wordZero(g.fmt());
        return wordMake(g.fmt(), g.bits().xor(BigInteger.ONE.shiftLeft(g.fmt().width - 2)));
    }
    static Sbp.Word n04GrayNotMsb(Sbp.Word g) {
        if (g.fmt().width < 2) return wordZero(g.fmt());
        return wordMake(g.fmt(), g.bits().xor(BigInteger.ONE.shiftLeft(g.fmt().width - 1).or(BigInteger.ONE.shiftLeft(g.fmt().width - 2))));
    }
    static Sbp.Word n04GrayCircleStepXor(Sbp.Word t) {
        BigInteger v = t.bits().and(t.fmt().mask);
        return wordMake(t.fmt(), SbpLayer1.grayEncode(v).xor(SbpLayer1.grayEncode(SbpCore.wlineAdd(t.fmt().width, BigInteger.ZERO, v, BigInteger.ONE))));
    }

    static Sbp.Word n05Crebase(Sbp.Word m, Sbp.Word x, Sbp.Word num, Sbp.Word den) {
        return wordIsZero(den) ? m : m.add(x.sub(m).mul(num).div(den));
    }
    static Sbp.Word n05Lerp(Sbp.Word a, Sbp.Word b, Sbp.Word num, Sbp.Word den) { return n05Crebase(a, b, num, den); }
    static Sbp.Rat n05MobiusUToR(Sbp.Word u) {
        Sbp.Word one = wordOne(u.fmt());
        return new Sbp.Rat(u.sub(one), u.add(one));
    }

    static Sbp.Word n06NotRebase(Sbp.Word b)              { return b.recip(); }
    static boolean n06IsFine(Sbp.Word b)                  { return n02IsDisk(b); }
    static boolean n06IsCoarse(Sbp.Word b)                { return n02IsExterior(b); }
    static Sbp.Word n06RebaseCompose(Sbp.Word b1, Sbp.Word b2) { return b1.mul(b2); }
    static Sbp.Word n06RebaseRatio(Sbp.Word b1, Sbp.Word b2)   { return b1.div(b2); }

    private static boolean wlRadIsDisk(int w, BigInteger r) {
        if (w < 3) return false;
        BigInteger v = r.and(maskW(w));
        return v.compareTo(BigInteger.TWO) >= 0 && v.compareTo(BigInteger.ONE.shiftLeft(w - 1)) < 0;
    }
    private static boolean wlRadIsExt(int w, BigInteger r) {
        if (w < 3) return false;
        BigInteger m = maskW(w), v = r.and(m);
        return v.compareTo(BigInteger.ONE.shiftLeft(w - 1)) >= 0 && v.compareTo(m.subtract(BigInteger.TWO)) <= 0;
    }
    static BigInteger n07CxSpiralStep(int wr, int wt, BigInteger w) {
        return SbpCore.wlineAdd(wr + wt, BigInteger.ZERO, w, BigInteger.ONE);
    }
    static BigInteger n07CxGrayRecip(int wr, int wt, BigInteger g) {
        int w = wr + wt;
        return w < 1 ? BigInteger.ZERO : g.and(maskW(w)).xor(BigInteger.ONE.shiftLeft(w - 1));
    }
    static boolean n07CxIsDisk(int wr, int wt, BigInteger w) { return wlRadIsDisk(wr, w.and(maskW(wr + wt)).shiftRight(wt)); }
    static boolean n07CxIsExterior(int wr, int wt, BigInteger w) { return wlRadIsExt(wr, w.and(maskW(wr + wt)).shiftRight(wt)); }
    static boolean n07CxIsSentinel(int wr, int wt, BigInteger w) { return !n07CxIsDisk(wr, wt, w) && !n07CxIsExterior(wr, wt, w); }

    static int n08SentNeg(int s) { return SbpLayer1.sentinel2Neg(s & 3); }
    static int n08SentAdd(int a, int b) {
        int x = a & 3, y = b & 3;
        if (x == 3 || y == 3) return 3;
        if (x == 0) return y;
        if (y == 0) return x;
        return x == y ? x : 3;
    }
    static int n08SentMul(int a, int b) {
        int x = a & 3, y = b & 3;
        if (x == 3 || y == 3) return 3;
        if (x == 0 && y == 0) return 0;
        if (x == 0 || y == 0) return 3;
        return x == y ? 2 : 1;
    }
    static int n08SentRecip(int s) {
        return switch (s & 3) { case 0 -> 2; case 1, 2 -> 0; default -> 3; };
    }
    static Sbp.Word n08SentEmbed(Sbp.Format fmt, int s) {
        return switch (s & 3) {
            case 0 -> wordZero(fmt);
            case 1 -> wordMake(fmt, fmt.negInf);
            case 2 -> wordMake(fmt, fmt.posInf);
            default -> wordNan(fmt);
        };
    }
    static int n08SentProject(Sbp.Word w) {
        BigInteger c = w.bits().and(w.fmt().mask);
        if (c.equals(w.fmt().zero)) return 0;
        if (c.equals(w.fmt().negInf)) return 1;
        if (c.equals(w.fmt().posInf)) return 2;
        if (c.equals(w.fmt().nan)) return 3;
        return -1;
    }

    // N09-N16
    static Sbp.Word n09RadialDecay(Sbp.Word logWord, Sbp.Word sn, Sbp.Word sd) {
        if (wordIsZero(sd) || !wordIsPos(logWord)) return wordNan(logWord.fmt());
        if (wordCmp(sn, sd) == 0) return logWord.recip();
        if (wordIsZero(sn)) return wordOne(logWord.fmt());
        if (wordCmp(sn, sd.neg()) == 0) return logWord;
        Sbp.Word inv = logWord.recip();
        Sbp.Word one = wordOne(inv.fmt());
        return one.add(wordSdiv(wordRingMul(inv.sub(one), sn), sd));
    }

    static Sbp.Word n09aSpf(Sbp.Word n) {
        Sbp.Word step = wordStep(n.fmt());
        if (!wordIsPos(n)) return wordZero(n.fmt());
        if (wordCmp(n, step) == 0) return step;
        Sbp.Word d = step.add(step);
        for (int i = 0; i < 512 && wordCmp(wordRingMul(d, d), n) <= 0; i++) {
            if (wordIsZero(wordModEuc(n, d))) return d;
            d = d.add(step);
        }
        return n;
    }
    static boolean n09aIsPrime(Sbp.Word n) {
        Sbp.Word step = wordStep(n.fmt());
        return wordCmp(n, step.add(step)) >= 0 && wordCmp(n09aSpf(n), n) == 0;
    }
    static boolean n09aSieveCoprime(Sbp.Word[] primes, Sbp.Word n) {
        for (Sbp.Word p : primes) if (wordIsPos(p) && wordIsZero(wordModEuc(n, p))) return false;
        return true;
    }
    static Sbp.Word n09bSbpRiemannSum(Sbp.Format fmt, Sbp.Word[] words) {
        Sbp.Word acc = wordZero(fmt);
        for (Sbp.Word w : words) acc = acc.add(w);
        return acc;
    }

    static Sbp.Vec2 n10PhaseOscPolar(Sbp.Format fmt, Sbp.Word rhoDisp, Sbp.Word sn, Sbp.Word sd, Sbp.Word tn, Sbp.Word td) {
        Sbp.Word dr = wordIsZero(sd) ? wordZero(fmt) : wordSdiv(wordRingMul(rhoDisp, sn), sd);
        Sbp.Word dt = wordIsZero(td) ? wordZero(fmt) : wordSdiv(wordRingMul(rhoDisp, tn), td);
        return new Sbp.Vec2(wordOne(fmt).sub(dr), dt.neg());
    }

    static Sbp.Word n11GaussKernel(Sbp.Word tNum, Sbp.Word tDen, Sbp.Word d) {
        if (wordIsZero(tDen)) return wordNan(tNum.fmt());
        Sbp.Word d2 = wordRingMul(d, d);
        Sbp.Word stepD = wordRingMul(d2, wordFromSteps(tNum.fmt(), tNum.fmt().rdx.longValue()));
        return wordOne(tNum.fmt()).sub(wordSdiv(wordRingMul(tNum, stepD), tDen));
    }
    static Sbp.Rat n11GaussTimeMirror(Sbp.Word tNum, Sbp.Word tDen) { return new Sbp.Rat(tDen, tNum); }

    static Sbp.Word n12QlegNegOne(Sbp.Word p) {
        Sbp.Word step = wordStep(p.fmt()), two = step.add(step);
        if (wordCmp(p, two) <= 0 || wordIsZero(wordModEuc(p, two))) return wordZero(p.fmt());
        Sbp.Word halfPm1 = wordDivmod(p.sub(step), two).q();
        return wordIsZero(wordModEuc(halfPm1, two)) ? wordOne(p.fmt()) : wordNegOne(p.fmt());
    }
    static Sbp.Word n12Binom(Sbp.Word n, Sbp.Word k) {
        Sbp.Word step = wordStep(n.fmt());
        if (wordIsNeg(k) || wordCmp(k, n) > 0) return wordZero(n.fmt());
        Sbp.Word nk = n.sub(k);
        if (wordCmp(k, nk) > 0) k = nk;
        Sbp.Word res = step, i = wordZero(n.fmt());
        for (int iter = 0; iter < 512 && wordCmp(i, k) < 0; iter++) {
            res = wordRingMul(res, n.sub(i));
            i = i.add(step);
            res = wordDivmod(res, i).q();
        }
        return res;
    }

    static Sbp.Word n13Sdiv(Sbp.Word a, Sbp.Word b) { return wordSdiv(a, b); }
    static Sbp.Word n13Srem(Sbp.Word a, Sbp.Word b) { return wordSrem(a, b); }
    static Sbp.Mat2 n13Mat2Mul(Sbp.Mat2 a, Sbp.Mat2 b) {
        return new Sbp.Mat2(
            a.m11().mul(b.m11()).add(a.m12().mul(b.m21())),
            a.m11().mul(b.m12()).add(a.m12().mul(b.m22())),
            a.m21().mul(b.m11()).add(a.m22().mul(b.m21())),
            a.m21().mul(b.m12()).add(a.m22().mul(b.m22()))
        );
    }
    static Sbp.Word n13Mat2Det(Sbp.Mat2 a)   { return a.m11().mul(a.m22()).sub(a.m12().mul(a.m21())); }
    static Sbp.Word n13Mat2Trace(Sbp.Mat2 a) { return a.m11().add(a.m22()); }
    static Sbp.Mat2 n13KuttakaMat(Sbp.Word q) {
        return new Sbp.Mat2(wordZero(q.fmt()), wordOne(q.fmt()), wordOne(q.fmt()), q.neg());
    }
    static Sbp.Word n13Mat2EulerPoly(Sbp.Mat2 a, Sbp.Word z) {
        return wordOne(z.fmt()).sub(n13Mat2Trace(a).mul(z)).add(n13Mat2Det(a).mul(z.mul(z)));
    }
    static Sbp.Rat n13bGcfEval(Sbp.Word[] a, Sbp.Word[] b, int k) {
        Sbp.Word p0 = b[0], q0 = wordOne(b[0].fmt());
        if (k == 0) return new Sbp.Rat(p0, q0);
        Sbp.Word p1 = b[1].mul(p0).add(a[1]), q1 = b[1];
        for (int j = 2; j <= k; j++) {
            Sbp.Word pn = b[j].mul(p1).add(a[j].mul(p0));
            Sbp.Word qn = b[j].mul(q1).add(a[j].mul(q0));
            p0 = p1; q0 = q1; p1 = pn; q1 = qn;
        }
        return new Sbp.Rat(p1, q1);
    }
    static Sbp.Rat n13cRamExpPade(Sbp.Word u, Sbp.Word v, int k) {
        Sbp.Word p0 = wordOne(u.fmt()), q0 = wordZero(u.fmt());
        Sbp.Word p1 = wordScaleNat(v, 2), q1 = wordOne(u.fmt());
        Sbp.Word aj = u.mul(u);
        for (int j = 1; j <= k; j++) {
            Sbp.Word bj = wordScaleNat(v, 4L * j + 2L);
            Sbp.Word pn = bj.mul(p1).add(aj.mul(p0));
            Sbp.Word qn = bj.mul(q1).add(aj.mul(q0));
            p0 = p1; q0 = q1; p1 = pn; q1 = qn;
        }
        Sbp.Word uq = u.mul(q1);
        return new Sbp.Rat(p1.add(uq), p1.sub(uq));
    }
    static Sbp.Triple n13dCubicKuttakaStep(Sbp.Word a, Sbp.Word b, Sbp.Word c) {
        if (wordIsZero(c)) return new Sbp.Triple(a, b, wordZero(c.fmt()));
        Sbp.Word q2 = wordIsZero(b) ? wordZero(b.fmt()) : wordSdiv(a, b);
        Sbp.Word r2 = a.sub(wordRingMul(q2, b));
        return new Sbp.Triple(b, c, wordSrem(r2, c));
    }
    static Sbp.Word n13dPadovan(Sbp.Format fmt, int k) {
        Sbp.Word step = wordStep(fmt);
        if (k <= 2) return step;
        Sbp.Word p0 = step, p1 = step, p2 = step;
        for (int i = 3; i <= k; i++) { Sbp.Word pn = p0.add(p1); p0 = p1; p1 = p2; p2 = pn; }
        return p2;
    }
    static void n13eDtupleStep(Sbp.Word[] t) {
        int d = t.length;
        if (d < 2 || wordIsZero(t[d - 1])) return;
        Sbp.Word rem = t[0];
        for (int i = 1; i + 1 < d; i++) {
            if (!wordIsZero(t[i])) rem = rem.sub(wordRingMul(wordSdiv(rem, t[i]), t[i]));
        }
        Sbp.Word rNew = wordSrem(rem, t[d - 1]);
        System.arraycopy(t, 1, t, 0, d - 1);
        t[d - 1] = rNew;
    }
    static Sbp.Word n13fCoprimePart(Sbp.Word f, Sbp.Word m) {
        if (!wordIsPos(m) || !wordIsPos(f)) return wordZero(m.fmt());
        Sbp.Word step = wordStep(m.fmt()), r = m;
        for (int i = 0; i < 64; i++) {
            Sbp.Word g = wordGcd(r, f);
            if (wordCmp(g, step) <= 0) break;
            r = wordDivmod(r, g).q();
        }
        return r;
    }
    static Sbp.Word n13fCoprimeLift(Sbp.Word n, Sbp.Word f, Sbp.Word m) {
        if (!wordIsPos(f) || !wordIsPos(m)) return wordZero(f.fmt());
        Sbp.Word step = wordStep(f.fmt());
        Sbp.Word mCop = n13fCoprimePart(f, m);
        Sbp.Word n0 = wordModEuc(n, f);
        if (wordCmp(mCop, step) <= 0) return n0;
        Sbp.Word inv = wordModInverse(f, mCop);
        if (inv == null) return n0;
        Sbp.Word k = wordModEuc(wordRingMul(step.sub(n0), inv), mCop);
        return n0.add(wordRingMul(f, k));
    }

    static Sbp.Word n14DivisorCount(Sbp.Word n) {
        if (!wordIsPos(n)) return wordZero(n.fmt());
        Sbp.Word step = wordStep(n.fmt()), two = step.add(step), cnt = wordZero(n.fmt()), d = step;
        for (int i = 0; i < 512 && wordCmp(wordRingMul(d, d), n) <= 0; i++) {
            Sbp.WDiv dm = wordDivmod(n, d);
            if (wordIsZero(dm.r())) cnt = cnt.add(wordCmp(dm.q(), d) == 0 ? step : two);
            d = d.add(step);
        }
        return cnt;
    }
    static Sbp.Word n14DivisorSum(Sbp.Word n) {
        if (!wordIsPos(n)) return wordZero(n.fmt());
        Sbp.Word step = wordStep(n.fmt()), sum = wordZero(n.fmt()), d = step;
        for (int i = 0; i < 512 && wordCmp(wordRingMul(d, d), n) <= 0; i++) {
            Sbp.WDiv dm = wordDivmod(n, d);
            if (wordIsZero(dm.r())) {
                sum = sum.add(d);
                if (wordCmp(dm.q(), d) != 0) sum = sum.add(dm.q());
            }
            d = d.add(step);
        }
        return sum;
    }

    static Sbp.Word n15ChebyshevLcm(Sbp.Word x) {
        Sbp.Word step = wordStep(x.fmt()), res = step, i = step.add(step);
        for (int iter = 0; iter < 512 && wordCmp(i, x) <= 0; iter++) {
            Sbp.Word g = wordGcd(res, i);
            res = wordRingMul(wordDivmod(res, g).q(), i);
            i = i.add(step);
        }
        return res;
    }
    static Sbp.Word n15ChebyshevThetaPrimorial(Sbp.Word x) {
        Sbp.Word step = wordStep(x.fmt()), res = step, i = step.add(step);
        for (int iter = 0; iter < 512 && wordCmp(i, x) <= 0; iter++) {
            if (n09aIsPrime(i)) res = wordRingMul(res, i);
            i = i.add(step);
        }
        return res;
    }
    static Sbp.Word n15VonMangoldtSbp(Sbp.Word baseLogWord, Sbp.Word n) {
        return wordCmp(wlVonMangoldtBase(n), wordStep(n.fmt())) > 0 ? baseLogWord : wordOne(baseLogWord.fmt());
    }

    static boolean n16IsSquarefree(Sbp.Word n) { return wordIsPos(n) && wordCmp(wlRadical(n), n) == 0; }
    static Sbp.Word n16RadProduct(Sbp.Word a, Sbp.Word b, Sbp.Word c) {
        Sbp.Word step = wordStep(a.fmt());
        if (!wordIsPos(a) || !wordIsPos(b) || !wordIsPos(c)) return step;
        Sbp.Word r1 = wlRadical(a);
        Sbp.Word r12 = wordRingMul(r1, wlRadical(n13fCoprimePart(r1, b)));
        return wordRingMul(r12, wlRadical(n13fCoprimePart(r12, c)));
    }

    // N17-N33
    static Sbp.Metric2 n17aMat2Gram(Sbp.Mat2 a) {
        return new Sbp.Metric2(
            a.m11().mul(a.m11()).add(a.m21().mul(a.m21())),
            a.m11().mul(a.m12()).add(a.m21().mul(a.m22())),
            a.m12().mul(a.m12()).add(a.m22().mul(a.m22()))
        );
    }
    static Sbp.Mat2 n17aLatAdj(Sbp.Mat2 a) { return new Sbp.Mat2(a.m22(), a.m12().neg(), a.m21().neg(), a.m11()); }
    static Sbp.Mat2 n17aHeckeNeighbour(Sbp.Word p, Sbp.Word idx) {
        if (wordIsZero(idx)) return new Sbp.Mat2(p, wordZero(p.fmt()), wordZero(p.fmt()), wordOne(p.fmt()));
        return new Sbp.Mat2(wordOne(p.fmt()), idx.sub(wordStep(idx.fmt())), wordZero(p.fmt()), p);
    }

    static Sbp.Word n18GeomSum(int nSteps, Sbp.Word x, Sbp.Word y) {
        Sbp.Word sum = wordZero(x.fmt()), ypow = wordOne(x.fmt());
        for (int i = 0; i < nSteps; i++) { sum = sum.mul(x).add(ypow); ypow = ypow.mul(y); }
        return sum;
    }
    static Sbp.Word n18QuadEvalHom(Sbp.Word a, Sbp.Word b, Sbp.Word c, Sbp.Word p, Sbp.Word q) {
        return a.mul(p.mul(p)).add(b.mul(p.mul(q))).add(c.mul(q.mul(q)));
    }

    static Sbp.Word n19FrobPow(Sbp.Word p, Sbp.Word a, Sbp.Word m) { return wordRingPowMod(a, p, m); }
    static Sbp.Word n19HenselInvStep(Sbp.Word a, Sbp.Word u, Sbp.Word mSq) {
        Sbp.Word step = wordStep(a.fmt());
        return wordModEuc(wordRingMul(u, step.add(step).sub(wordRingMul(a, u))), mSq);
    }
    static Sbp.Word n19HenselSqrtStep(Sbp.Word d, Sbp.Word x, Sbp.Word u, Sbp.Word mSq) {
        return wordModEuc(x.sub(wordRingMul(wordRingMul(x, x).sub(d), u)), mSq);
    }

    static Sbp.Mat2 n20AffineMat(Sbp.Word a, Sbp.Word b) { return new Sbp.Mat2(a, b, wordZero(a.fmt()), wordOne(a.fmt())); }
    static Sbp.Word n20Coboundary(Sbp.Word m, Sbp.Word chiG, Sbp.Word u) { return wordModEuc(wordRingMul(chiG.sub(wordStep(m.fmt())), u), m); }
    static Sbp.Word n20aCup11(Sbp.Word m, Sbp.Word chi2G, Sbp.Word c1G, Sbp.Word c2H) { return wordModEuc(wordRingMul(wordRingMul(c1G, chi2G), c2H), m); }
    static Sbp.Word n20aNormSum(Sbp.Word m, Sbp.Word chiG, int nSteps) {
        if (!wordIsPos(m)) return wordZero(m.fmt());
        Sbp.Word step = wordStep(m.fmt()), acc = wordZero(m.fmt());
        Sbp.Word pw = wordModEuc(step, m), ch = wordModEuc(chiG, m);
        for (int i = 0; i < nSteps; i++) { acc = wordModEuc(acc.add(pw), m); pw = wordRingMulMod(pw, ch, m); }
        return acc;
    }

    static Sbp.Word n21SigmaPow(long k, Sbp.Word n) {
        if (!wordIsPos(n)) return wordZero(n.fmt());
        Sbp.Word step = wordStep(n.fmt()), sum = wordZero(n.fmt()), d = step;
        for (int i = 0; i < 512 && wordCmp(wordRingMul(d, d), n) <= 0; i++) {
            Sbp.WDiv dm = wordDivmod(n, d);
            if (wordIsZero(dm.r())) {
                sum = sum.add(wordRingPow(d, k));
                if (wordCmp(dm.q(), d) != 0) sum = sum.add(wordRingPow(dm.q(), k));
            }
            d = d.add(step);
        }
        return sum;
    }
    static Sbp.Word n21UhpCuspSteps(Sbp.Word p, Sbp.Word q) {
        Sbp.Word step = wordStep(p.fmt()), steps = wordZero(p.fmt());
        for (int i = 0; i < 128 && !wordIsZero(q); i++) {
            Sbp.Word r = wordSrem(p, q);
            p = q; q = r; steps = steps.add(step);
        }
        return steps;
    }
    static Sbp.EisInt n21aEisMul(Sbp.EisInt x, Sbp.EisInt y) {
        return new Sbp.EisInt(x.a().mul(y.a()).sub(x.b().mul(y.b())), x.a().mul(y.b()).add(x.b().mul(y.a())).sub(x.b().mul(y.b())));
    }
    static Sbp.EisInt n21aEisConj(Sbp.EisInt x) { return new Sbp.EisInt(x.a().sub(x.b()), x.b().neg()); }
    static boolean n21aEisIsUnit(Sbp.EisInt x) {
        return wordCmp(x.a().mul(x.a()).sub(x.a().mul(x.b())).add(x.b().mul(x.b())), wordOne(x.a().fmt())) == 0;
    }
    static Sbp.Vec2 n21aEisParityFwd(Sbp.EisParity p) {
        Sbp.Word v2 = p.j().add(p.j());
        if (p.odd()) v2 = v2.add(wordStep(p.i().fmt()));
        return new Sbp.Vec2(p.i().add(p.j()), v2);
    }
    static Sbp.EisParity n21aEisParityInv(Sbp.Word x, Sbp.Word y) {
        Sbp.Word step = wordStep(x.fmt());
        Sbp.WDiv dm = wordDivmod(y, step.add(step));
        return new Sbp.EisParity(x.sub(dm.q()), dm.q(), !wordIsZero(dm.r()));
    }

    static Sbp.Word n22WalshChar(Sbp.Word k, Sbp.Word x) {
        return (k.bits().and(x.bits()).and(k.fmt().mask).bitCount() & 1) == 1 ? wordNegOne(k.fmt()) : wordOne(k.fmt());
    }
    static Sbp.Word n22HadamardSequency(Sbp.Word k, Sbp.Word x) {
        return n22WalshChar(wordMake(k.fmt(), SbpLayer1.grayEncode(k.bits().and(k.fmt().mask))), x);
    }

    static Sbp.Word n23IdeleNorm(Sbp.Word arch, Sbp.Word[] finWords) {
        Sbp.Word prod = wordOne(arch.fmt());
        for (Sbp.Word fw : finWords) prod = prod.mul(fw);
        return arch.div(prod);
    }
    static Sbp.Word n23IdeleInv(Sbp.Word a) { return a.recip(); }

    static Sbp.Vec2 n24SpecMirror(Sbp.Word m, Sbp.Word t, Sbp.Word sigma) { return new Sbp.Vec2(t, m.add(m).sub(sigma)); }
    static Sbp.Word n24SpecQuadSum(Sbp.Format fmt, Sbp.Word[] cs) {
        Sbp.Word acc = wordZero(fmt);
        for (Sbp.Word c : cs) acc = acc.add(c.mul(c));
        return acc;
    }
    static Sbp.Word n24IdeleEven(Sbp.Word w) { return w.add(w.neg()); }

    static Sbp.Word n25RayNorm2(Sbp.Word lr, Sbp.Word li) { return lr.mul(lr).add(li.mul(li)); }
    static Sbp.Word n25AbelSumParts(Sbp.Format fmt, Sbp.Word[] a, Sbp.Word[] w) {
        int n = Math.min(a.length, w.length);
        if (n == 0) return wordZero(fmt);
        Sbp.Word bigA = wordZero(fmt), acc = wordZero(fmt);
        for (int k = 0; k + 1 < n; k++) {
            bigA = bigA.add(a[k]);
            acc = acc.add(bigA.mul(w[k].sub(w[k + 1])));
        }
        bigA = bigA.add(a[n - 1]);
        return acc.add(bigA.mul(w[n - 1]));
    }

    static Sbp.Chi5Polar n26Chi5Polar(int wt, Sbp.Word n) {
        Sbp.Word step = wordStep(n.fmt()), w1 = step, w2 = w1.add(step), w3 = w2.add(step), w5 = w3.add(w2);
        Sbp.Word r = wordModEuc(n, w5);
        if (wordIsZero(r)) return new Sbp.Chi5Polar(true, BigInteger.ZERO);
        if (wt < 2) return new Sbp.Chi5Polar(false, BigInteger.ZERO);
        BigInteger q = BigInteger.ONE.shiftLeft(wt - 2);
        BigInteger th = wordCmp(r, w1) == 0 ? BigInteger.ZERO
            : wordCmp(r, w2) == 0 ? q
            : wordCmp(r, w3) == 0 ? q.multiply(BigInteger.valueOf(3))
            : q.shiftLeft(1);
        return new Sbp.Chi5Polar(false, th);
    }
    static Sbp.Chi5ReIm n26Chi5ReIm(Sbp.Word n) {
        Sbp.Word step = wordStep(n.fmt()), w1 = step, w2 = w1.add(step), w3 = w2.add(step), w5 = w3.add(w2);
        Sbp.Word r = wordModEuc(n, w5);
        Sbp.Word z = wordZero(n.fmt()), o = wordOne(n.fmt()), no = wordNegOne(n.fmt());
        if (wordCmp(r, w1) == 0) return new Sbp.Chi5ReIm(o, z);
        if (wordCmp(r, w2) == 0) return new Sbp.Chi5ReIm(z, o);
        if (wordCmp(r, w3) == 0) return new Sbp.Chi5ReIm(z, no);
        if (wordIsZero(r)) return new Sbp.Chi5ReIm(z, z);
        return new Sbp.Chi5ReIm(no, z);
    }
    static Sbp.Vec2 n26Chi5PartialSum(Sbp.Word n) {
        Sbp.Word step = wordStep(n.fmt()), sr = wordZero(n.fmt()), si = wordZero(n.fmt()), k = step;
        for (int i = 0; i < 512 && wordCmp(k, n) <= 0; i++) {
            Sbp.Chi5ReIm c = n26Chi5ReIm(k);
            sr = sr.add(c.re()); si = si.add(c.im());
            k = k.add(step);
        }
        return new Sbp.Vec2(sr, si);
    }

    static Sbp.Word n27DiscDiff(Sbp.Word[] xs, int i) { return xs[i + 1].sub(xs[i]); }
    static Sbp.Rat n27CayleyU(Sbp.Word a, Sbp.Word b) { return new Sbp.Rat(b.sub(a), b.add(a)); }

    static Sbp.Word n28PellNorm(Sbp.Word d, Sbp.Word p, Sbp.Word q) { return p.mul(p).sub(d.mul(q.mul(q))); }
    static Sbp.Vec2 n28PellMul(Sbp.Word d, Sbp.Word p1, Sbp.Word q1, Sbp.Word p2, Sbp.Word q2) {
        return new Sbp.Vec2(p1.mul(p2).add(d.mul(q1.mul(q2))), p1.mul(q2).add(q1.mul(p2)));
    }
    static Sbp.Word n28SinhOffset(Sbp.Word w) { return w.sub(w.recip()); }
    static Sbp.Rat n28LambertTanhCf(Sbp.Word u, Sbp.Word v, int k) {
        Sbp.Word p0 = wordOne(u.fmt()), q0 = wordZero(u.fmt()), p1 = v, q1 = wordOne(u.fmt());
        Sbp.Word aj = u.mul(u);
        for (int j = 1; j <= k; j++) {
            Sbp.Word bj = wordScaleNat(v, 2L * j + 1L);
            Sbp.Word pn = bj.mul(p1).add(aj.mul(p0));
            Sbp.Word qn = bj.mul(q1).add(aj.mul(q0));
            p0 = p1; q0 = q1; p1 = pn; q1 = qn;
        }
        return new Sbp.Rat(u.mul(q1), p1);
    }
    private static Sbp.Word[] ramAtanhPq(Sbp.Word a, Sbp.Word b, int k) {
        Sbp.Word p0 = wordOne(a.fmt()), q0 = wordZero(a.fmt()), p1 = b, q1 = wordOne(a.fmt());
        Sbp.Word a2 = a.mul(a);
        for (int j = 1; j <= k; j++) {
            Sbp.Word bj = wordScaleNat(b, 2L * j + 1L);
            Sbp.Word aj = wordScaleNat(a2, (long) j * j).neg();
            Sbp.Word pn = bj.mul(p1).add(aj.mul(p0));
            Sbp.Word qn = bj.mul(q1).add(aj.mul(q0));
            p0 = p1; q0 = q1; p1 = pn; q1 = qn;
        }
        return new Sbp.Word[] { p1, q1 };
    }
    static Sbp.Rat n28bRamAtanhCf(Sbp.Word a, Sbp.Word b, int k) {
        Sbp.Word[] pq = ramAtanhPq(a, b, k);
        return new Sbp.Rat(b.mul(pq[1]), pq[0]);
    }
    static Sbp.Rat n28bRamLnRatio(Sbp.Word aVal, Sbp.Word bVal, int k) {
        Sbp.Word a = bVal.sub(aVal), b = bVal.add(aVal);
        Sbp.Word[] pq = ramAtanhPq(a, b, k);
        return new Sbp.Rat(wordScaleNat(a, 2).mul(pq[1]), pq[0]);
    }

    static Sbp.Triple n29PythagTriple(Sbp.Word m, Sbp.Word n) {
        Sbp.Word mm = m.mul(m), nn = n.mul(n);
        return new Sbp.Triple(mm.sub(nn), wordScaleNat(m.mul(n), 2), mm.add(nn));
    }
    static Sbp.Word n29CurveGenus(Sbp.Word d) {
        Sbp.Word step = wordStep(d.fmt()), two = step.add(step);
        if (wordCmp(d, step) < 0) return wordZero(d.fmt());
        return wordDivmod(wordRingMul(d.sub(step), d.sub(two)), two).q();
    }
    static Sbp.Triple n29StereoCircle(Sbp.Word p, Sbp.Word q) {
        Sbp.Word pp = p.mul(p), qq = q.mul(q);
        return new Sbp.Triple(qq.sub(pp), wordScaleNat(p.mul(q), 2), qq.add(pp));
    }
    static Sbp.Triple n29StereoHyp(Sbp.Word p, Sbp.Word q) {
        Sbp.Word pp = p.mul(p), qq = q.mul(q);
        return new Sbp.Triple(qq.add(pp), wordScaleNat(p.mul(q), 2), qq.sub(pp));
    }

    static Sbp.Rat n30EcJInv(Sbp.Word a, Sbp.Word b) {
        Sbp.Word a34 = wordScaleNat(a.mul(a).mul(a), 4);
        return new Sbp.Rat(wordScaleNat(a34, 1728), a34.add(wordScaleNat(b.mul(b), 27)));
    }
    static boolean n30EcOnCurve(Sbp.Word a, Sbp.Word b, Sbp.Word x, Sbp.Word y) {
        return wordCmp(y.mul(y), x.mul(x).mul(x).add(a.mul(x)).add(b)) == 0;
    }
    static Sbp.EcPointMod n30EcAddMod(Sbp.Word p, Sbp.Word a, Sbp.EcPointMod p1, Sbp.EcPointMod p2) {
        Sbp.Word z = wordZero(p.fmt());
        Sbp.EcPointMod inf = new Sbp.EcPointMod(true, z, z);
        if (p1.inf()) return p2;
        if (p2.inf()) return p1;
        if (wordCmp(p, wordStep(p.fmt())) <= 0) return inf;
        Sbp.Word x1 = wordModEuc(p1.x(), p), y1 = wordModEuc(p1.y(), p);
        Sbp.Word x2 = wordModEuc(p2.x(), p), y2 = wordModEuc(p2.y(), p);
        Sbp.Word num, den;
        if (wordCmp(x1, x2) == 0) {
            if (wordIsZero(wordModEuc(y1.add(y2), p))) return inf;
            num = wordModEuc(wordScaleNat(wordRingMul(x1, x1), 3).add(a), p);
            den = wordModEuc(y1.add(y1), p);
        } else {
            num = wordModEuc(y2.sub(y1), p);
            den = wordModEuc(x2.sub(x1), p);
        }
        Sbp.Word inv = wordModInverse(den, p);
        if (inv == null) return inf;
        Sbp.Word lam = wordRingMulMod(num, inv, p);
        Sbp.Word x3 = wordModEuc(wordRingMul(lam, lam).sub(x1).sub(x2), p);
        Sbp.Word y3 = wordModEuc(wordRingMul(lam, x1.sub(x3)).sub(y1), p);
        return new Sbp.EcPointMod(false, x3, y3);
    }
    static Sbp.Word n30AgmGeo(Sbp.Word a, Sbp.Word b) {
        if (!wordIsPos(a) || !wordIsPos(b)) return wordNan(a.fmt());
        BigInteger one = a.fmt().one;
        BigInteger prodPos = SbpCore.lineAdd(one, a.bits().and(a.fmt().mask), b.bits().and(b.fmt().mask));
        return wordMake(a.fmt(), SbpCore.lineIntegrate(one, SbpCore.floorDiv(SbpCore.lineSub(BigInteger.ZERO, prodPos, one), BigInteger.TWO)));
    }
    static Sbp.Vec2 n30aFamilyACurve(Sbp.Word u0, Sbp.Word v0) {
        Sbp.Word uu = u0.mul(u0);
        return new Sbp.Vec2(wordScaleNat(uu, 3).neg(), v0.mul(v0).add(wordScaleNat(uu.mul(u0), 2)));
    }

    static Sbp.Word n31Mat2FrobNormSq(Sbp.Mat2 a) {
        return a.m11().mul(a.m11()).add(a.m12().mul(a.m12())).add(a.m21().mul(a.m21())).add(a.m22().mul(a.m22()));
    }
    static int n31Mat2RankMod(Sbp.Word p, Sbp.Mat2 a) {
        if (wordCmp(p, wordStep(p.fmt())) <= 0) return 0;
        if (wordIsZero(wordModEuc(a.m11(), p)) && wordIsZero(wordModEuc(a.m12(), p)) &&
            wordIsZero(wordModEuc(a.m21(), p)) && wordIsZero(wordModEuc(a.m22(), p))) return 0;
        Sbp.Word det = wordRingMul(a.m11(), a.m22()).sub(wordRingMul(a.m12(), a.m21()));
        return wordIsZero(wordModEuc(det, p)) ? 1 : 2;
    }
    static Sbp.Word n31Mat2FpImageSize(Sbp.Word p, Sbp.Mat2 a) {
        return switch (n31Mat2RankMod(p, a)) {
            case 0 -> wordStep(p.fmt());
            case 1 -> p;
            default -> wordRingMul(p, p);
        };
    }

    static Sbp.Word n32DualReadingStep(Sbp.Word state, Sbp.Word target) { return state.add(target.sub(state)); }
    static Sbp.Word n32GeoReadingStep(Sbp.Word state, Sbp.Word target)  { return state.mul(target.div(state)); }
    static Sbp.Word n32LinSolverStep(Sbp.Word muNum, Sbp.Word muDen, Sbp.Word m0, Sbp.Word b, Sbp.Word x) {
        if (wordIsZero(muDen)) return x;
        Sbp.Word num = muDen.sub(muNum).mul(b.sub(x).mul(muDen).sub(muNum.mul(x.sub(m0))));
        return x.add(num.div(muDen.mul(muDen)));
    }
    static Sbp.Rat n32Mat2Mobius(Sbp.Mat2 m, Sbp.Word xn, Sbp.Word xd) {
        return new Sbp.Rat(m.m11().mul(xn).add(m.m12().mul(xd)), m.m21().mul(xn).add(m.m22().mul(xd)));
    }
    static Sbp.DffStep n32DffSwitchStep(Sbp.Word s, Sbp.Word sth, Sbp.Word m0, Sbp.Word b,
                                        Sbp.Word bb, Sbp.Word c, Sbp.Word xn, Sbp.Word xd) {
        if (wordCmp(s, sth) < 0) {
            return new Sbp.DffStep(xn.add(wordScaleNat(b, 2).add(m0).mul(xd)), wordScaleNat(xd, 4), false);
        }
        return new Sbp.DffStep(bb.mul(c).mul(xd), xn.add(c.mul(xd)), true);
    }

    static boolean n33M2PosDef(Sbp.Metric2 g) {
        return wordIsPos(g.g11()) && wordIsPos(g.g11().mul(g.g22()).sub(g.g12().mul(g.g12())));
    }
    static Sbp.Word n33M2Eval(Sbp.Metric2 g, Sbp.Vec2 v, Sbp.Vec2 w) {
        return g.g11().mul(v.v1()).mul(w.v1())
            .add(g.g12().mul(v.v1().mul(w.v2()).add(v.v2().mul(w.v1()))))
            .add(g.g22().mul(v.v2()).mul(w.v2()));
    }
    static Sbp.Vec2 n33M2Flat(Sbp.Metric2 g, Sbp.Vec2 v) {
        return new Sbp.Vec2(g.g11().mul(v.v1()).add(g.g12().mul(v.v2())), g.g12().mul(v.v1()).add(g.g22().mul(v.v2())));
    }
    static Sbp.Vec2 n33M2AdjSharp(Sbp.Metric2 g, Sbp.Vec2 a) {
        return new Sbp.Vec2(g.g22().mul(a.v1()).sub(g.g12().mul(a.v2())), g.g12().mul(a.v1()).neg().add(g.g11().mul(a.v2())));
    }
    static Sbp.Word n33M2ContractNum(Sbp.Metric2 g, Sbp.Metric2 t) {
        return g.g22().mul(t.g11()).sub(wordScaleNat(g.g12().mul(t.g12()), 2)).add(g.g11().mul(t.g22()));
    }
    static Sbp.Metric2 n33M2Pullback(Sbp.Mat2 j, Sbp.Metric2 g) {
        Sbp.Word g11 = g.g11().mul(j.m11().mul(j.m11())).add(wordScaleNat(g.g12().mul(j.m11().mul(j.m21())), 2)).add(g.g22().mul(j.m21().mul(j.m21())));
        Sbp.Word cross = j.m11().mul(j.m22()).add(j.m12().mul(j.m21()));
        Sbp.Word g12 = g.g11().mul(j.m11().mul(j.m12())).add(g.g12().mul(cross)).add(g.g22().mul(j.m21().mul(j.m22())));
        Sbp.Word g22 = g.g11().mul(j.m12().mul(j.m12())).add(wordScaleNat(g.g12().mul(j.m12().mul(j.m22())), 2)).add(g.g22().mul(j.m22().mul(j.m22())));
        return new Sbp.Metric2(g11, g12, g22);
    }
    static Sbp.Word n33Einstein4dTrace(Sbp.Word r, Sbp.Word lambda) { return wordScaleNat(lambda, 4).sub(r); }
}
