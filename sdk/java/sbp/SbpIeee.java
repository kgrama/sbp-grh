package sbp;

import java.math.BigInteger;

/**
 * Format conversion and IEEE 754 float/double bridge.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
final class SbpIeee {
    private static final double SBP_LN2_HI = 0.6931471803691238;
    private static final double SBP_LN2_LO = 1.9082149292705877e-10;
    private static final double SBP_LN2_FULL = Math.log(2.0);
    private static final double DEKKER_SPLIT = 134217729.0; // 2^27 + 1
    private static final double SBP_EXP_OVERFLOW = 710.0;
    private static final double SBP_EXP_UNDERFLOW = -746.0;
    private static final double SUBNORMAL_SCALE = 18014398509481984.0; // 2^54
    private static final double DEKKER_SHIFT32 = 4294967296.0; // 2^32

    private SbpIeee() {}

    private static BigInteger mapSentinel(Sbp.WordClass cls, Sbp.Format to) {
        return switch (cls) {
            case ZERO -> to.zero;
            case NEG_INF -> to.negInf;
            case POS_INF -> to.posInf;
            case NAN -> to.nan;
            default -> null;
        };
    }

    static BigInteger convertFormat(Sbp.Format from, Sbp.Format to, BigInteger w) {
        Sbp.WordClass cls = from.classify(w);
        BigInteger sent = mapSentinel(cls, to);
        if (sent != null) return sent;
        boolean neg = (cls == Sbp.WordClass.FINITE_NEG);
        BigInteger posW = neg ? from.sbpNeg(w) : w.and(from.mask);
        BigInteger d = posW.subtract(from.one);
        BigInteger num = d.multiply(to.rdx).multiply(from.base.scaleNum()).multiply(to.base.scaleDen());
        BigInteger den = from.rdx.multiply(from.base.scaleDen()).multiply(to.base.scaleNum());
        BigInteger target = to.one.add(SbpCore.roundHalfAway(num, den));
        return SbpCore.clampPosRail(to, target, neg, to.base.scaleNum().signum() < 0);
    }

    static BigInteger convertOffsetFormat(Sbp.Format from, Sbp.Format to, BigInteger w) {
        Sbp.WordClass cls = from.classify(w);
        BigInteger sent = mapSentinel(cls, to);
        if (sent != null) return sent;
        boolean neg = (cls == Sbp.WordClass.FINITE_NEG);
        BigInteger c = w.and(from.mask);
        BigInteger d = neg ? from.msb.subtract(BigInteger.ONE).subtract(c) : c.subtract(from.msb);
        if ((from.base.scaleNum().signum() < 0) != (to.base.scaleNum().signum() < 0)) neg = !neg;
        BigInteger num = d.multiply(to.rdx).multiply(from.base.scaleNum().abs()).multiply(to.base.scaleDen());
        BigInteger den = from.rdx.multiply(from.base.scaleDen()).multiply(to.base.scaleNum().abs());
        BigInteger dTo = SbpCore.roundHalfAway(num, den);
        BigInteger maxD = to.largestPos.subtract(to.msb);
        if (dTo.compareTo(maxD) > 0) return neg ? to.negInf : to.posInf;
        return neg ? to.msb.subtract(BigInteger.ONE).subtract(dTo) : to.msb.add(dTo);
    }

    static double sbpLog10(Sbp.Format fmt, BigInteger w, double lnBase) {
        Sbp.WordClass cls = fmt.classify(w);
        if (cls == Sbp.WordClass.ZERO) return Double.NEGATIVE_INFINITY;
        if (cls == Sbp.WordClass.NAN) return Double.NaN;
        if (cls == Sbp.WordClass.POS_INF || cls == Sbp.WordClass.NEG_INF) return Double.POSITIVE_INFINITY;
        boolean neg = (cls == Sbp.WordClass.FINITE_NEG);
        BigInteger posW = neg ? fmt.sbpNeg(w) : w.and(fmt.mask);
        BigInteger d = posW.subtract(fmt.one);
        BigInteger[] qr = d.divideAndRemainder(fmt.rdx);
        double baseExp = qr[0].doubleValue() + qr[1].doubleValue() / fmt.rdx.doubleValue();
        return (lnBase * baseExp) / Math.log(10.0);
    }

    static double sbpLinearOffset(Sbp.Format fmt, BigInteger w, double lnBase) {
        Sbp.WordClass cls = fmt.classify(w);
        if (cls == Sbp.WordClass.ZERO) return 0.0;
        if (cls == Sbp.WordClass.NEG_INF) return Double.NEGATIVE_INFINITY;
        if (cls == Sbp.WordClass.POS_INF) return Double.POSITIVE_INFINITY;
        if (cls == Sbp.WordClass.NAN) return Double.NaN;
        BigInteger c = w.and(fmt.mask);
        boolean neg = c.compareTo(fmt.msb) < 0;
        BigInteger d = neg ? fmt.msb.subtract(BigInteger.ONE).subtract(c) : c.subtract(fmt.msb);
        BigInteger[] qr = d.divideAndRemainder(fmt.rdx);
        double mag = lnBase * (qr[0].doubleValue() + qr[1].doubleValue() / fmt.rdx.doubleValue());
        return neg ? -mag : mag;
    }

    private static double twoProdLo(double a, double b, double p) {
        double ca = DEKKER_SPLIT * a;
        double ah = ca - (ca - a);
        double al = a - ah;
        double cb = DEKKER_SPLIT * b;
        double bh = cb - (cb - b);
        double bl = b - bh;
        return ((ah * bh - p) + ah * bl + al * bh) + al * bl;
    }

    static double sbpToDouble(Sbp.Format fmt, BigInteger w, double lnBase) {
        Sbp.WordClass cls = fmt.classify(w);
        if (cls == Sbp.WordClass.ZERO) return 0.0;
        if (cls == Sbp.WordClass.NEG_INF) return Double.NEGATIVE_INFINITY;
        if (cls == Sbp.WordClass.POS_INF) return Double.POSITIVE_INFINITY;
        if (cls == Sbp.WordClass.NAN) return Double.NaN;
        boolean neg = (cls == Sbp.WordClass.FINITE_NEG);
        BigInteger posW = neg ? fmt.sbpNeg(w) : w.and(fmt.mask);
        BigInteger d = posW.subtract(fmt.one);
        BigInteger[] qr = d.divideAndRemainder(fmt.rdx);
        double qD = qr[0].doubleValue();
        double fracD = qr[1].doubleValue() / fmt.rdx.doubleValue();
        double approx = lnBase * (qD + fracD);
        if (approx > SBP_EXP_OVERFLOW) return neg ? Double.NEGATIVE_INFINITY : Double.POSITIVE_INFINITY;
        if (approx < SBP_EXP_UNDERFLOW) return 0.0;
        double val;
        if (Math.abs(lnBase - SBP_LN2_FULL) < 1e-16) {
            val = Math.scalb(Math.exp(fracD * SBP_LN2_FULL), qr[0].intValueExact());
        } else {
            double pHi = qD * lnBase;
            double pLo = twoProdLo(qD, lnBase, pHi);
            double b = lnBase * fracD;
            double total = pHi + (pLo + b);
            double kF = Math.floor(total / SBP_LN2_FULL + 0.5);
            double rem = ((pHi - kF * SBP_LN2_HI) + (pLo - kF * SBP_LN2_LO)) + b;
            val = Math.scalb(Math.exp(rem), (int) kF);
        }
        return neg ? -val : val;
    }

    private static double roundHalfAwayF64(double v) {
        return v < 0.0 ? -Math.floor(-v + 0.5) : Math.floor(v + 0.5);
    }

    static BigInteger doubleToSbp(Sbp.Format fmt, double x, double lnBase) {
        if (Double.isNaN(x)) return fmt.nan;
        if (x == 0.0) return fmt.zero;
        if (Double.isInfinite(x)) return x < 0.0 ? fmt.negInf : fmt.posInf;
        boolean neg = x < 0.0;

        double v = Math.abs(x);
        int expAdj = 0;
        if (v < Double.MIN_NORMAL) {
            v *= SUBNORMAL_SCALE;
            expAdj = -54;
        }
        long bits = Double.doubleToRawLongBits(v);
        int e = (int) ((bits >>> 52) & 0x7FFL) - 1023 + expAdj;
        double m = Double.longBitsToDouble((bits & 0x000FFFFFFFFFFFFFL) | 0x3FF0000000000000L);
        double rdxD = fmt.rdx.doubleValue();

        BigInteger d;
        if (lnBase == 1.0 && fmt.linBits >= 32) {
            BigInteger hiShift = BigInteger.valueOf(Math.round((double) e * SBP_LN2_HI * DEKKER_SHIFT32)).shiftLeft(fmt.linBits - 32);
            double loPart = ((double) e * SBP_LN2_LO + Math.log(m)) * rdxD;
            d = hiShift.add(BigInteger.valueOf((long) roundHalfAwayF64(loPart)));
        } else if (Math.abs(lnBase - SBP_LN2_FULL) < 1e-16) {
            double loPart = (Math.log(m) / SBP_LN2_FULL) * rdxD;
            d = BigInteger.valueOf(e).multiply(fmt.rdx).add(BigInteger.valueOf((long) roundHalfAwayF64(loPart)));
        } else {
            double lnHi = (double) e * SBP_LN2_HI;
            double lnLo = (double) e * SBP_LN2_LO + Math.log(m);
            double qRaw = (lnHi + lnLo) / lnBase;
            double qF = qRaw < 0.0 ? Math.ceil(qRaw) : Math.floor(qRaw);
            if (!Double.isFinite(qF) || Math.abs(qF) > 1e18) {
                return neg ? fmt.negInf : fmt.posInf;
            }
            double pHi = qF * lnBase;
            double pLo = twoProdLo(qF, lnBase, pHi);
            double rem = ((lnHi - pHi) + lnLo) - pLo;
            double rawR = (rem / lnBase) * rdxD;
            if (!Double.isFinite(rawR)) {
                return neg ? fmt.negInf : fmt.posInf;
            }
            d = BigInteger.valueOf((long) qF).multiply(fmt.rdx).add(BigInteger.valueOf((long) roundHalfAwayF64(rawR)));
        }

        return SbpCore.clampPosRail(fmt, fmt.one.add(d), neg, lnBase < 0.0);
    }

    static float sbpToFloat(Sbp.Format fmt, BigInteger w, double lnBase) {
        return (float) sbpToDouble(fmt, w, lnBase);
    }

    static BigInteger floatToSbp(Sbp.Format fmt, float x, double lnBase) {
        return doubleToSbp(fmt, (double) x, lnBase);
    }
}
