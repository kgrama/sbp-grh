package sbp;

import java.math.BigInteger;
import java.util.function.BinaryOperator;
import java.util.function.UnaryOperator;

/**
 * Layer 0: Core unit-offset primitives, overflow recovery, and saturating/auto-rebasing arithmetic.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
final class SbpCore {
    private static final BigInteger TWO_64 = BigInteger.ONE.shiftLeft(64);

    private SbpCore() {}

    @FunctionalInterface
    private interface RailFinisher {
        Sbp.OpResult finish(Sbp.Format fmt, BigInteger disp, boolean resNeg);
    }

    @FunctionalInterface
    private interface OffsetOverflowHandler {
        Sbp.OpResult onOverflow(Sbp.Format fmt, BigInteger raw);
    }

    /** Exact Rocq Z.div floor division (toward -infinity). */
    static BigInteger floorDiv(BigInteger num, BigInteger den) {
        if (den.signum() == 0) throw new ArithmeticException("division by zero");
        if (den.signum() < 0) { num = num.negate(); den = den.negate(); }
        BigInteger[] qr = num.divideAndRemainder(den);
        if (qr[1].signum() < 0) return qr[0].subtract(BigInteger.ONE);
        return qr[0];
    }

    /** Symmetric round-half-away-from-zero rational rounding (preserves op(1/x) == 1/op(x)). */
    static BigInteger roundHalfAway(BigInteger num, BigInteger den) {
        if (den.signum() == 0) throw new ArithmeticException("division by zero");
        if (den.signum() < 0) { num = num.negate(); den = den.negate(); }
        boolean neg = num.signum() < 0;
        BigInteger an = num.abs();
        BigInteger[] qr = an.divideAndRemainder(den);
        BigInteger q = qr[0];
        if (qr[1].shiftLeft(1).compareTo(den) >= 0) q = q.add(BigInteger.ONE);
        return neg ? q.negate() : q;
    }

    static BigInteger ceilDivBig(BigInteger num, BigInteger den) {
        return num.signum() == 0 ? BigInteger.ZERO : num.add(den).subtract(BigInteger.ONE).divide(den);
    }

    static BigInteger maskBits(int bits) {
        return BigInteger.ONE.shiftLeft(bits).subtract(BigInteger.ONE);
    }

    static boolean sameFormatScale(Sbp.Format f1, Sbp.Format f2) {
        return f1.width == f2.width && f1.idxBits == f2.idxBits &&
            f1.base.scaleNum().multiply(f2.base.scaleDen()).equals(f2.base.scaleNum().multiply(f1.base.scaleDen()));
    }

    static Sbp.Format chooseWiderFormat(Sbp.Format f1, Sbp.Format f2) {
        if (f1.width != f2.width) return f1.width > f2.width ? f1 : f2;
        BigInteger s1 = f1.base.scaleNum().abs().multiply(f2.base.scaleDen()).multiply(f1.quarter);
        BigInteger s2 = f2.base.scaleNum().abs().multiply(f1.base.scaleDen()).multiply(f2.quarter);
        return s1.compareTo(s2) >= 0 ? f1 : f2;
    }

    static BigInteger lineAdd(BigInteger M, BigInteger p, BigInteger q) { return p.add(q).subtract(M); }
    static BigInteger lineSub(BigInteger M, BigInteger p, BigInteger q) { return p.subtract(q).add(M); }
    static BigInteger lineReflect(BigInteger M, BigInteger p)           { return M.shiftLeft(1).subtract(p); }

    static BigInteger lineScale(BigInteger M, long n, BigInteger p) {
        BigInteger N = BigInteger.valueOf(n);
        return N.multiply(p).subtract(N.subtract(BigInteger.ONE).multiply(M));
    }

    static BigInteger lineRemap(BigInteger M, UnaryOperator<BigInteger> f, BigInteger p) {
        return M.add(f.apply(p.subtract(M)));
    }

    static BigInteger lineIntegrate(BigInteger p, BigInteger k) { return p.add(k); }

    static BigInteger lineSum(long[] ds) {
        BigInteger acc = BigInteger.ZERO;
        for (long d : ds) acc = acc.add(BigInteger.valueOf(d));
        return acc;
    }

    static Sbp.HetPair hetProd(BigInteger Ma, BigInteger Mb, BigInteger a1, BigInteger b1, BigInteger a2, BigInteger b2) {
        return new Sbp.HetPair(lineAdd(Ma, a1, a2), lineAdd(Mb, b1, b2));
    }

    static BigInteger hetSum(BigInteger M, UnaryOperator<BigInteger> remap, BigInteger a, BigInteger b) {
        return lineAdd(M, a, lineRemap(M, remap, b));
    }

    static BigInteger modEuc(BigInteger a, BigInteger N) { return a.mod(N); }
    static BigInteger lineAddMod(BigInteger M, BigInteger N, BigInteger p, BigInteger q) { return modEuc(lineAdd(M, p, q), N); }
    static BigInteger lineSubMod(BigInteger M, BigInteger N, BigInteger p, BigInteger q) { return modEuc(lineSub(M, p, q), N); }
    static BigInteger lineReflectMod(BigInteger M, BigInteger N, BigInteger p)           { return modEuc(lineReflect(M, p), N); }

    static int  lineAddInt(int M, int mask, int p, int q)      { return (p + q - M) & mask; }
    static int  lineSubInt(int M, int mask, int p, int q)      { return (p - q + M) & mask; }
    static int  lineReflectInt(int M, int mask, int p)         { return (2 * M - p) & mask; }
    static long lineAddLong(long M, long mask, long p, long q) { return (p + q - M) & mask; }
    static long lineSubLong(long M, long mask, long p, long q) { return (p - q + M) & mask; }
    static long lineReflectLong(long M, long mask, long p)     { return (2L * M - p) & mask; }

    static BigInteger wlineAdd(int bits, BigInteger M, BigInteger a, BigInteger b) {
        if (bits < 32) return BigInteger.valueOf(Integer.toUnsignedLong(lineAddInt(M.intValue(), (1 << bits) - 1, a.intValue(), b.intValue())));
        if (bits < 64) return BigInteger.valueOf(lineAddLong(M.longValue(), (1L << bits) - 1L, a.longValue(), b.longValue()));
        return lineAddMod(M, TWO_64, a, b);
    }

    static BigInteger wlineSub(int bits, BigInteger M, BigInteger a, BigInteger b) {
        if (bits < 32) return BigInteger.valueOf(Integer.toUnsignedLong(lineSubInt(M.intValue(), (1 << bits) - 1, a.intValue(), b.intValue())));
        if (bits < 64) return BigInteger.valueOf(lineSubLong(M.longValue(), (1L << bits) - 1L, a.longValue(), b.longValue()));
        return lineSubMod(M, TWO_64, a, b);
    }

    static BigInteger wlineReflect(int bits, BigInteger M, BigInteger a) {
        if (bits < 32) return BigInteger.valueOf(Integer.toUnsignedLong(lineReflectInt(M.intValue(), (1 << bits) - 1, a.intValue())));
        if (bits < 64) return BigInteger.valueOf(lineReflectLong(M.longValue(), (1L << bits) - 1L, a.longValue()));
        return lineReflectMod(M, TWO_64, a);
    }

    static void lineAddIntN(int M, int mask, int[] a, int[] b, int[] out)       { for (int i = 0; i < out.length; i++) out[i] = (a[i] + b[i] - M) & mask; }
    static void lineSubIntN(int M, int mask, int[] a, int[] b, int[] out)       { for (int i = 0; i < out.length; i++) out[i] = (a[i] - b[i] + M) & mask; }
    static void lineAddLongN(long M, long mask, long[] a, long[] b, long[] out) { for (int i = 0; i < out.length; i++) out[i] = (a[i] + b[i] - M) & mask; }
    static void lineSubLongN(long M, long mask, long[] a, long[] b, long[] out) { for (int i = 0; i < out.length; i++) out[i] = (a[i] - b[i] + M) & mask; }

    static BigInteger clampPosRail(Sbp.Format fmt, BigInteger target, boolean resNeg, boolean inv) {
        BigInteger posOut;
        if (target.compareTo(fmt.smallestPos) < 0) posOut = inv ? fmt.posInf : fmt.zero;
        else if (target.compareTo(fmt.largestPos) > 0) posOut = inv ? fmt.zero : fmt.posInf;
        else posOut = target;
        return resNeg ? fmt.sbpNeg(posOut) : posOut;
    }

    private static BigInteger clampPosRail(Sbp.Format fmt, BigInteger target, boolean resNeg) {
        return clampPosRail(fmt, target, resNeg, fmt.base.scaleNum().signum() < 0);
    }

    private static Sbp.OpResult recoverPosDisp(Sbp.Format fmt, BigInteger d, boolean resNeg) {
        BigInteger rawPos = fmt.one.add(d);
        if (rawPos.compareTo(fmt.smallestPos) >= 0 && rawPos.compareTo(fmt.largestPos) <= 0) {
            return Sbp.OpResult.of(fmt, resNeg ? fmt.sbpNeg(rawPos) : rawPos, BigInteger.ONE);
        }
        BigInteger maxD = d.signum() > 0 ? fmt.largestPos.subtract(fmt.one) : fmt.one.subtract(fmt.smallestPos);
        BigInteger k = ceilDivBig(d.abs(), maxD);
        BigInteger dReb = roundHalfAway(d, k);
        Sbp.Format outFmt = fmt.scaled(k);
        BigInteger posW = outFmt.one.add(dReb);
        return Sbp.OpResult.of(outFmt, resNeg ? outFmt.sbpNeg(posW) : posW, k);
    }

    private static Sbp.OpResult saturatePosDisp(Sbp.Format fmt, BigInteger disp, boolean resNeg) {
        return Sbp.OpResult.of(fmt, clampPosRail(fmt, fmt.one.add(disp), resNeg), BigInteger.ONE);
    }

    private static boolean isInf(Sbp.Format fmt, BigInteger w) {
        return w.equals(fmt.posInf) || w.equals(fmt.negInf);
    }

    private static boolean resultIsNeg(Sbp.Format fmt, BigInteger a, BigInteger b) {
        return (a.compareTo(fmt.msb) < 0) != (b.compareTo(fmt.msb) < 0);
    }

    private static Sbp.OpResult finiteUnitStep(Sbp.Format fmt, BigInteger a, BigInteger b,
                                               BinaryOperator<BigInteger> dispOp, RailFinisher finisher) {
        boolean negA = a.compareTo(fmt.msb) < 0;
        boolean negB = b.compareTo(fmt.msb) < 0;
        BigInteger posA = negA ? fmt.sbpNeg(a) : a;
        BigInteger posB = negB ? fmt.sbpNeg(b) : b;
        BigInteger disp = dispOp.apply(posA.subtract(fmt.one), posB.subtract(fmt.one));
        return finisher.finish(fmt, disp, negA != negB);
    }

    private static Sbp.OpResult unitMulWith(Sbp.Format fmt, BigInteger a, BigInteger b, RailFinisher finisher) {
        BigInteger A = a.and(fmt.mask), B = b.and(fmt.mask);
        if (A.equals(fmt.nan) || B.equals(fmt.nan)) return Sbp.OpResult.of(fmt, fmt.nan, BigInteger.ONE);
        boolean aInf = isInf(fmt, A), bInf = isInf(fmt, B);
        boolean aZ = A.equals(fmt.zero), bZ = B.equals(fmt.zero);
        if ((aZ && bInf) || (aInf && bZ)) return Sbp.OpResult.of(fmt, fmt.nan, BigInteger.ONE);
        if (aZ || bZ) return Sbp.OpResult.of(fmt, fmt.zero, BigInteger.ONE);
        if (aInf || bInf) {
            return Sbp.OpResult.of(fmt, resultIsNeg(fmt, A, B) ? fmt.negInf : fmt.posInf, BigInteger.ONE);
        }
        return finiteUnitStep(fmt, A, B, BigInteger::add, finisher);
    }

    private static Sbp.OpResult unitDivWith(Sbp.Format fmt, BigInteger a, BigInteger b, RailFinisher finisher) {
        BigInteger A = a.and(fmt.mask), B = b.and(fmt.mask);
        if (A.equals(fmt.nan) || B.equals(fmt.nan)) return Sbp.OpResult.of(fmt, fmt.nan, BigInteger.ONE);
        boolean aInf = isInf(fmt, A), bInf = isInf(fmt, B);
        boolean aZ = A.equals(fmt.zero), bZ = B.equals(fmt.zero);
        if ((aZ && bZ) || (aInf && bInf)) return Sbp.OpResult.of(fmt, fmt.nan, BigInteger.ONE);
        if (bZ) return Sbp.OpResult.of(fmt, A.compareTo(fmt.msb) < 0 ? fmt.negInf : fmt.posInf, BigInteger.ONE);
        if (aZ || bInf) return Sbp.OpResult.of(fmt, fmt.zero, BigInteger.ONE);
        if (aInf) {
            return Sbp.OpResult.of(fmt, resultIsNeg(fmt, A, B) ? fmt.negInf : fmt.posInf, BigInteger.ONE);
        }
        return finiteUnitStep(fmt, A, B, BigInteger::subtract, finisher);
    }

    static Sbp.OpResult unitMul(Sbp.Format fmt, BigInteger a, BigInteger b)   { return unitMulWith(fmt, a, b, SbpCore::recoverPosDisp); }
    static BigInteger unitMulSat(Sbp.Format fmt, BigInteger a, BigInteger b) { return unitMulWith(fmt, a, b, SbpCore::saturatePosDisp).word(); }
    static Sbp.OpResult unitDiv(Sbp.Format fmt, BigInteger a, BigInteger b)   { return unitDivWith(fmt, a, b, SbpCore::recoverPosDisp); }
    static BigInteger unitDivSat(Sbp.Format fmt, BigInteger a, BigInteger b) { return unitDivWith(fmt, a, b, SbpCore::saturatePosDisp).word(); }
    static Sbp.OpResult unitRecip(Sbp.Format fmt, BigInteger a)              { return unitDiv(fmt, fmt.one, a); }
    static BigInteger unitRecipSat(Sbp.Format fmt, BigInteger a)             { return unitDivSat(fmt, fmt.one, a); }

    private static Sbp.OpResult rebaseOffsetOverflow(Sbp.Format fmt, BigInteger raw) {
        BigInteger mpPos = fmt.msb, mpNeg = fmt.msb.subtract(BigInteger.ONE);
        boolean resNeg = raw.compareTo(fmt.largestNeg) < 0;
        BigInteger dRes = resNeg ? mpNeg.subtract(raw) : raw.subtract(mpPos);
        BigInteger maxD = fmt.largestPos.subtract(mpPos);
        BigInteger k = ceilDivBig(dRes, maxD);
        BigInteger dReb = roundHalfAway(dRes, k);
        Sbp.Format outFmt = fmt.scaled(k);
        return Sbp.OpResult.of(outFmt, resNeg ? mpNeg.subtract(dReb) : mpPos.add(dReb), k);
    }

    private static Sbp.OpResult saturateOffsetOverflow(Sbp.Format fmt, BigInteger raw) {
        boolean resNeg = raw.compareTo(fmt.largestNeg) < 0;
        return Sbp.OpResult.of(fmt, resNeg ? fmt.negInf : fmt.posInf, BigInteger.ONE);
    }

    // Exact Coq P00F.vadd: vadd(A, B, cin) = A + B - msb + (sameSign ^ carry)
    private static Sbp.OpResult logOffsetAddWith(Sbp.Format fmt, BigInteger a, BigInteger b, OffsetOverflowHandler onOverflow) {
        BigInteger A = a.and(fmt.mask), B = b.and(fmt.mask);
        if (A.equals(fmt.nan) || B.equals(fmt.nan)) return Sbp.OpResult.of(fmt, fmt.nan, BigInteger.ONE);
        boolean aInf = isInf(fmt, A), bInf = isInf(fmt, B);
        if (aInf && bInf) return Sbp.OpResult.of(fmt, A.equals(B) ? A : fmt.nan, BigInteger.ONE);
        if (aInf) return Sbp.OpResult.of(fmt, A, BigInteger.ONE);
        if (bInf) return Sbp.OpResult.of(fmt, B, BigInteger.ONE);
        if (A.equals(fmt.zero)) return Sbp.OpResult.of(fmt, B, BigInteger.ONE);
        if (B.equals(fmt.zero)) return Sbp.OpResult.of(fmt, A, BigInteger.ONE);

        BigInteger sum = A.add(B);
        if (sum.equals(fmt.mask)) return Sbp.OpResult.of(fmt, fmt.zero, BigInteger.ONE);
        BigInteger mpPos = fmt.msb;
        boolean sameSign = A.xor(B).and(mpPos).signum() == 0;
        boolean carry = sum.compareTo(fmt.mask) > 0;
        BigInteger raw = sum.subtract(mpPos).add((sameSign ^ carry) ? BigInteger.ONE : BigInteger.ZERO);

        if (raw.compareTo(fmt.largestNeg) >= 0 && raw.compareTo(fmt.largestPos) <= 0) {
            return Sbp.OpResult.of(fmt, raw, BigInteger.ONE);
        }
        return onOverflow.onOverflow(fmt, raw);
    }

    static Sbp.OpResult logOffsetAdd(Sbp.Format fmt, BigInteger a, BigInteger b)   { return logOffsetAddWith(fmt, a, b, SbpCore::rebaseOffsetOverflow); }
    static BigInteger logOffsetAddSat(Sbp.Format fmt, BigInteger a, BigInteger b) { return logOffsetAddWith(fmt, a, b, SbpCore::saturateOffsetOverflow).word(); }
    static BigInteger logOffsetNeg(Sbp.Format fmt, BigInteger a)                  { return fmt.sbpNeg(a); }
    static Sbp.OpResult logOffsetSub(Sbp.Format fmt, BigInteger a, BigInteger b)   { return logOffsetAdd(fmt, a, fmt.sbpNeg(b)); }
    static BigInteger logOffsetSubSat(Sbp.Format fmt, BigInteger a, BigInteger b) { return logOffsetAddSat(fmt, a, fmt.sbpNeg(b)); }

    static BigInteger rebaseWord(BigInteger M, BigInteger p, Sbp.Base fromBase, Sbp.Base toBase) {
        BigInteger num = fromBase.scaleNum().multiply(toBase.scaleDen());
        BigInteger den = fromBase.scaleDen().multiply(toBase.scaleNum());
        return lineRemap(M, d -> floorDiv(d.multiply(num), den), p);
    }

    static Sbp.OpResult overflowRecoverOp(Sbp.Format fmt, BigInteger M, BigInteger raw, BigInteger lo, BigInteger hi) {
        if (raw.compareTo(lo) >= 0 && raw.compareTo(hi) <= 0) {
            return Sbp.OpResult.of(fmt, raw, BigInteger.ONE);
        }
        BigInteger d = raw.subtract(M);
        BigInteger maxD = d.signum() > 0 ? hi.subtract(M) : M.subtract(lo);
        BigInteger k = ceilDivBig(d.abs(), maxD);
        BigInteger w = M.add(roundHalfAway(d, k));
        return Sbp.OpResult.of(fmt.scaled(k), w, k);
    }

    static Sbp.OpResult overflowRecoverAdd(Sbp.Format fmt, BigInteger M, BigInteger a, BigInteger b) {
        BigInteger lo = M.compareTo(fmt.msb) >= 0 ? fmt.smallestPos : fmt.largestNeg;
        return overflowRecoverOp(fmt, M, lineAdd(M, a, b), lo, fmt.largestPos);
    }

    static Sbp.OpResult overflowRecoverSub(Sbp.Format fmt, BigInteger M, BigInteger a, BigInteger b) {
        BigInteger lo = M.compareTo(fmt.msb) >= 0 ? fmt.smallestPos : fmt.largestNeg;
        return overflowRecoverOp(fmt, M, lineSub(M, a, b), lo, fmt.largestPos);
    }
}
