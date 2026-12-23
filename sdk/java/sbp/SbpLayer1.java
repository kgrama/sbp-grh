package sbp;

import java.math.BigInteger;

/**
 * Layer 1: Polar, Gray, Klein mirror, Complex & 3-lane Rebase Cylinders (N01-N08, P00G, P00J, P00M, P01).
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
final class SbpLayer1 {
    private SbpLayer1() {}

    static BigInteger grayEncode(BigInteger x) { return x.xor(x.shiftRight(1)); }

    static BigInteger grayDecode(BigInteger g) {
        BigInteger x = g;
        for (BigInteger v = g.shiftRight(1); v.signum() > 0; v = v.shiftRight(1)) x = x.xor(v);
        return x;
    }

    static BigInteger grayLineAdd(BigInteger M, BigInteger ga, BigInteger gb) {
        return grayEncode(SbpCore.lineAdd(M, grayDecode(ga), grayDecode(gb)));
    }

    static BigInteger grayLineSub(BigInteger M, BigInteger ga, BigInteger gb) {
        return grayEncode(SbpCore.lineSub(M, grayDecode(ga), grayDecode(gb)));
    }

    static BigInteger kleinMirror(Sbp.Format fmt, BigInteger w, boolean flipSign, boolean flipUnit) {
        BigInteger c = w.and(fmt.mask);
        if (flipSign) c = c.xor(fmt.mask);
        if (flipUnit) c = c.xor(fmt.msb.subtract(BigInteger.ONE));
        return c;
    }

    static BigInteger polarPack(int wr, int wt, BigInteger rho, BigInteger theta) {
        return rho.and(SbpCore.maskBits(wr)).shiftLeft(wt).or(theta.and(SbpCore.maskBits(wt)));
    }

    static Sbp.PolarCoords polarUnpack(int wr, int wt, BigInteger w) {
        return new Sbp.PolarCoords(w.shiftRight(wt).and(SbpCore.maskBits(wr)), w.and(SbpCore.maskBits(wt)));
    }

    static BigInteger polarMul(int wr, int wt, BigInteger w1, BigInteger w2) {
        Sbp.PolarCoords a = polarUnpack(wr, wt, w1), b = polarUnpack(wr, wt, w2);
        return polarPack(wr, wt,
            SbpCore.wlineAdd(wr, BigInteger.ONE.shiftLeft(wr - 1), a.rho(), b.rho()),
            SbpCore.wlineAdd(wt, BigInteger.ZERO, a.theta(), b.theta()));
    }

    static BigInteger polarDiv(int wr, int wt, BigInteger w1, BigInteger w2) {
        Sbp.PolarCoords a = polarUnpack(wr, wt, w1), b = polarUnpack(wr, wt, w2);
        return polarPack(wr, wt,
            SbpCore.wlineSub(wr, BigInteger.ONE.shiftLeft(wr - 1), a.rho(), b.rho()),
            SbpCore.wlineSub(wt, BigInteger.ZERO, a.theta(), b.theta()));
    }

    static BigInteger polarAdd(int wr, int wt, BigInteger w1, BigInteger w2) {
        Sbp.PolarCoords a = polarUnpack(wr, wt, w1), b = polarUnpack(wr, wt, w2);
        return polarPack(wr, wt,
            SbpCore.wlineAdd(wr, BigInteger.ZERO, a.rho(), b.rho()),
            SbpCore.wlineAdd(wt, BigInteger.ZERO, a.theta(), b.theta()));
    }

    static BigInteger polarSub(int wr, int wt, BigInteger w1, BigInteger w2) {
        Sbp.PolarCoords a = polarUnpack(wr, wt, w1), b = polarUnpack(wr, wt, w2);
        return polarPack(wr, wt,
            SbpCore.wlineSub(wr, BigInteger.ZERO, a.rho(), b.rho()),
            SbpCore.wlineSub(wt, BigInteger.ZERO, a.theta(), b.theta()));
    }

    static BigInteger polarConj(int wr, int wt, BigInteger w) {
        Sbp.PolarCoords a = polarUnpack(wr, wt, w);
        return polarPack(wr, wt, a.rho(), SbpCore.wlineReflect(wt, BigInteger.ZERO, a.theta()));
    }

    static BigInteger polarRecip(int wr, int wt, BigInteger w) {
        Sbp.PolarCoords a = polarUnpack(wr, wt, w);
        BigInteger mr = BigInteger.ONE.shiftLeft(wr - 1);
        return polarPack(wr, wt, SbpCore.wlineReflect(wr, mr, a.rho()), SbpCore.wlineReflect(wt, BigInteger.ZERO, a.theta()));
    }

    static BigInteger polarNeg(int wr, int wt, BigInteger w) {
        Sbp.PolarCoords a = polarUnpack(wr, wt, w);
        return polarPack(wr, wt, a.rho(), a.theta().xor(BigInteger.ONE.shiftLeft(wt - 1)));
    }

    static BigInteger polarRot90(int wr, int wt, BigInteger w) {
        Sbp.PolarCoords a = polarUnpack(wr, wt, w);
        return polarPack(wr, wt, a.rho(), SbpCore.wlineAdd(wt, BigInteger.ZERO, a.theta(), BigInteger.ONE.shiftLeft(wt - 2)));
    }

    // N07 / P00J 0-carry single-word bitwise complex symmetry group (Z2)^3
    static BigInteger cxRecip(int wr, int wt, BigInteger w) { BigInteger m = SbpCore.maskBits(wr + wt); return w.and(m).xor(m); }
    static BigInteger cxConj(int wr, int wt, BigInteger w)  { return w.and(SbpCore.maskBits(wr + wt)).xor(SbpCore.maskBits(wt)); }
    static BigInteger cxRad(int wr, int wt, BigInteger w)   { return w.and(SbpCore.maskBits(wr + wt)).xor(SbpCore.maskBits(wr).shiftLeft(wt)); }
    static BigInteger cxNeg(int wr, int wt, BigInteger w)   { return w.and(SbpCore.maskBits(wr + wt)).xor(BigInteger.ONE.shiftLeft(wt - 1)); }
    static BigInteger cxImag(int wr, int wt, BigInteger w)  { return w.and(SbpCore.maskBits(wr + wt)).xor(SbpCore.maskBits(wt - 1)); }
    static BigInteger cxRot90(int wr, int wt, BigInteger w) { return polarRot90(wr, wt, w); }

    static BigInteger rebaseCylPack(int wr, int wt, int wb, BigInteger rho, BigInteger theta, BigInteger beta) {
        return rho.and(SbpCore.maskBits(wr)).shiftLeft(wt)
            .or(theta.and(SbpCore.maskBits(wt))).shiftLeft(wb)
            .or(beta.and(SbpCore.maskBits(wb)));
    }

    static Sbp.RebaseCyl rebaseCylUnpack(int wr, int wt, int wb, BigInteger q) {
        return new Sbp.RebaseCyl(
            q.shiftRight(wt + wb).and(SbpCore.maskBits(wr)),
            q.shiftRight(wb).and(SbpCore.maskBits(wt)),
            q.and(SbpCore.maskBits(wb))
        );
    }

    static int sentinel2Neg(int s) {
        int v = s & 3;
        return (v == 0 || v == 3) ? v : (3 - v);
    }
}
