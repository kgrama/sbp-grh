package sbp;

import java.math.BigInteger;
import java.util.function.UnaryOperator;

/**
 * SBP 4-to-64-bit Number System SDK (Java 21+)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Base-agnostic & format-agnostic pure unit-offset arithmetic across all 33 N-series axes (N01-N33)
 * and cylinder layers (P00-P03e, P06, P85, P88, P94, P96), derived from the Rocq/Coq 9.1.1 engine.
 *
 * Zero external dependencies. Uses BigInteger for exact 4..64-bit unsigned words and overflow-free ops.
 */
public final class Sbp {
    private Sbp() {}

    public enum Preset {
        SBP4("SBP4", 4, 2, 2),
        SBP6("SBP6", 6, 2, 4),
        SBP8("SBP8", 8, 3, 5),
        SBP16("SBP16", 16, 5, 11),
        SBP32("SBP32", 32, 9, 23),
        SBP48("SBP48", 48, 12, 36),
        SBP64("SBP64", 64, 16, 48);

        public final String name;
        public final int width, idxBits, linBits;
        Preset(String name, int width, int idxBits, int linBits) {
            this.name = name; this.width = width; this.idxBits = idxBits; this.linBits = linBits;
        }
    }

    public enum WordClass { ZERO, NEG_INF, FINITE_NEG, FINITE_POS, POS_INF, NAN }

    public record Base(String name, BigInteger scaleNum, BigInteger scaleDen, double lnBase) {
        public Base {
            if (scaleDen == null || scaleDen.signum() == 0) {
                scaleNum = BigInteger.ONE;
                scaleDen = BigInteger.ONE;
                lnBase = 1.0;
                name = (name == null) ? "e" : name;
            } else {
                if (scaleDen.signum() < 0) {
                    scaleNum = scaleNum.negate();
                    scaleDen = scaleDen.negate();
                }
                BigInteger g = scaleNum.abs().gcd(scaleDen);
                if (g.compareTo(BigInteger.ONE) > 0) {
                    scaleNum = scaleNum.divide(g);
                    scaleDen = scaleDen.divide(g);
                }
                if (name == null) name = "generic";
            }
        }

        public Base(String name, long num, long den, double lnBase) {
            this(name, BigInteger.valueOf(num), BigInteger.valueOf(den), lnBase);
        }

        public Base scaled(BigInteger k) {
            if (k.compareTo(BigInteger.ONE) <= 0) return this;
            return new Base(name + "^" + k, scaleNum.multiply(k), scaleDen, lnBase * k.doubleValue());
        }

        public static final Base E          = new Base("e",          1L,                  1L,                  1.0);
        public static final Base TWO        = new Base("2",          693147180559945L,    1000000000000000L,   Math.log(2.0));
        public static final Base TEN        = new Base("10",         2302585092994046L,   1000000000000000L,   Math.log(10.0));
        public static final Base PI         = new Base("pi",         1144729885849400L,   1000000000000000L,   Math.log(Math.PI));
        public static final Base PHI        = new Base("phi",        481211825059603L,    1000000000000000L,   Math.log((1.0 + Math.sqrt(5.0)) / 2.0));
        public static final Base SQRT2      = new Base("sqrt2",      346573590279973L,    1000000000000000L,   Math.log(2.0) * 0.5);
        public static final Base SILVER     = new Base("silver",     881373587019543L,    1000000000000000L,   Math.log(1.0 + Math.sqrt(2.0)));
        public static final Base PLASTIC    = new Base("plastic",    281199574322962L,    1000000000000000L,   Math.log(1.32471795724474602596));
        public static final Base TRIBONACCI = new Base("tribonacci", 609377863435976L,    1000000000000000L,   Math.log(1.83928675521416113255));
        public static final Base LIGHT_MS   = new Base("light_ms",   1261084567063196L,   100000000000000L,    Math.log(299792.458));
        public static final Base AVOGADRO   = new Base("avogadro",   5475479100511505L,   100000000000000L,    Math.log(6.02214076e23));
        public static final Base INV_ALPHA  = new Base("inv_alpha",  4920243658572688L,   1000000000000000L,   Math.log(137.035999177));
        public static final Base ALPHA      = new Base("alpha",     -4920243658572688L,   1000000000000000L,  -Math.log(137.035999177));
        public static final Base GENERIC    = E;

        public static final Base[] ALL = {
            E, TWO, TEN, PI, PHI, SQRT2, SILVER, PLASTIC, TRIBONACCI, LIGHT_MS, AVOGADRO, INV_ALPHA, ALPHA
        };
    }

    /** Exact Rocq Z.div floor division (toward -infinity). */
    public static BigInteger floorDiv(BigInteger num, BigInteger den) {
        if (den.signum() == 0) throw new ArithmeticException("division by zero");
        if (den.signum() < 0) { num = num.negate(); den = den.negate(); }
        BigInteger[] qr = num.divideAndRemainder(den);
        if (qr[1].signum() < 0) return qr[0].subtract(BigInteger.ONE);
        return qr[0];
    }

    /** Symmetric round-half-away-from-zero rational rounding (preserves op(1/x) == 1/op(x)). */
    public static BigInteger roundHalfAway(BigInteger num, BigInteger den) {
        if (den.signum() == 0) throw new ArithmeticException("division by zero");
        if (den.signum() < 0) { num = num.negate(); den = den.negate(); }
        boolean neg = num.signum() < 0;
        BigInteger an = num.abs();
        BigInteger[] qr = an.divideAndRemainder(den);
        BigInteger q = qr[0];
        if (qr[1].shiftLeft(1).compareTo(den) >= 0) q = q.add(BigInteger.ONE);
        return neg ? q.negate() : q;
    }

    public record OpResult(Format fmt, Base base, BigInteger word, BigInteger scaleFactor, boolean rebased) {
        public static OpResult of(Format fmt, BigInteger word, BigInteger sf) {
            return new OpResult(fmt, fmt.base, word.and(fmt.mask), sf, sf.compareTo(BigInteger.ONE) > 0);
        }
    }

    public static final class Format {
        public final Preset preset;
        public final int width, idxBits, linBits;
        public final BigInteger rdx, half, quarter, full, mask, msb;
        public final BigInteger zero, negInf, largestNeg, smallestNeg, smallestPos, largestPos, posInf, nan, one, negOne;
        public final Base base;

        public Format(Preset preset, Base base) {
            this.preset = preset;
            this.width = preset.width;
            this.idxBits = preset.idxBits;
            this.linBits = preset.linBits;
            this.rdx = BigInteger.ONE.shiftLeft(linBits);
            this.half = BigInteger.ONE.shiftLeft(idxBits - 1);
            this.quarter = BigInteger.ONE.shiftLeft(idxBits - 2);
            this.full = BigInteger.ONE.shiftLeft(width);
            this.mask = full.subtract(BigInteger.ONE);
            this.msb = BigInteger.ONE.shiftLeft(width - 1);
            this.zero = BigInteger.ZERO;
            this.negInf = BigInteger.ONE;
            this.largestNeg = BigInteger.TWO;
            this.smallestNeg = msb.subtract(BigInteger.ONE);
            this.smallestPos = msb;
            this.largestPos = full.subtract(BigInteger.valueOf(3));
            this.posInf = full.subtract(BigInteger.TWO);
            this.nan = mask;
            this.one = half.add(quarter).multiply(rdx);
            this.negOne = mask.subtract(one);
            this.base = (base == null) ? Base.GENERIC : base;
        }

        public Format scaled(BigInteger k) {
            if (k.compareTo(BigInteger.ONE) <= 0) return this;
            return new Format(preset, base.scaled(k));
        }

        public BigInteger packWord(BigInteger idx, BigInteger lin) {
            return idx.shiftLeft(linBits).or(lin.and(rdx.subtract(BigInteger.ONE))).and(mask);
        }

        public BigInteger wordIdx(BigInteger w) { return w.and(mask).shiftRight(linBits); }
        public BigInteger wordLin(BigInteger w) { return w.and(rdx.subtract(BigInteger.ONE)); }

        public WordClass classify(BigInteger w) {
            BigInteger c = w.and(mask);
            if (c.equals(zero)) return WordClass.ZERO;
            if (c.equals(negInf)) return WordClass.NEG_INF;
            if (c.equals(posInf)) return WordClass.POS_INF;
            if (c.equals(nan)) return WordClass.NAN;
            return c.compareTo(msb) >= 0 ? WordClass.FINITE_POS : WordClass.FINITE_NEG;
        }

        public boolean isSentinel(BigInteger w) {
            WordClass k = classify(w);
            return k == WordClass.ZERO || k == WordClass.NEG_INF || k == WordClass.POS_INF || k == WordClass.NAN;
        }

        public boolean signByPosition(BigInteger w) {
            return w.and(mask).compareTo(msb) >= 0;
        }

        public BigInteger sbpNeg(BigInteger w) {
            BigInteger c = w.and(mask);
            if (c.equals(zero) || c.equals(nan)) return c;
            return mask.subtract(c);
        }

        public OpResult unitMul(BigInteger a, BigInteger b)     { return Sbp.unitMul(this, a, b); }
        public OpResult unitDiv(BigInteger a, BigInteger b)     { return Sbp.unitDiv(this, a, b); }
        public OpResult unitRecip(BigInteger a)                 { return Sbp.unitRecip(this, a); }
        public BigInteger unitMulSat(BigInteger a, BigInteger b){ return Sbp.unitMulSat(this, a, b); }
        public BigInteger unitDivSat(BigInteger a, BigInteger b){ return Sbp.unitDivSat(this, a, b); }
        public BigInteger unitRecipSat(BigInteger a)            { return Sbp.unitRecipSat(this, a); }

        public OpResult logOffsetAdd(BigInteger a, BigInteger b)     { return Sbp.logOffsetAdd(this, a, b); }
        public OpResult logOffsetSub(BigInteger a, BigInteger b)     { return Sbp.logOffsetSub(this, a, b); }
        public BigInteger logOffsetAddSat(BigInteger a, BigInteger b){ return Sbp.logOffsetAddSat(this, a, b); }
        public BigInteger logOffsetSubSat(BigInteger a, BigInteger b){ return Sbp.logOffsetSubSat(this, a, b); }
        public BigInteger logOffsetNeg(BigInteger a)                 { return sbpNeg(a); }

        public OpResult rebaseDominantAdd(BigInteger a, BigInteger b){ return Sbp.rebaseDominantAdd(this, a, b); }
        public OpResult rebaseDominantSub(BigInteger a, BigInteger b){ return Sbp.rebaseDominantSub(this, a, b); }

        public BigInteger kleinMirror(BigInteger w, boolean flipSign, boolean flipUnit) {
            return Sbp.kleinMirror(this, w, flipSign, flipUnit);
        }

        public Word word(BigInteger bits) { return new Word(this, bits.and(mask)); }
    }

    private static boolean sameFormatScale(Format f1, Format f2) {
        return f1.width == f2.width && f1.idxBits == f2.idxBits &&
            f1.base.scaleNum().multiply(f2.base.scaleDen()).equals(f2.base.scaleNum().multiply(f1.base.scaleDen()));
    }

    private static Format chooseWiderFormat(Format f1, Format f2) {
        if (f1.width != f2.width) return f1.width > f2.width ? f1 : f2;
        BigInteger s1 = f1.base.scaleNum().abs().multiply(f2.base.scaleDen()).multiply(f1.quarter);
        BigInteger s2 = f2.base.scaleNum().abs().multiply(f1.base.scaleDen()).multiply(f2.quarter);
        return s1.compareTo(s2) >= 0 ? f1 : f2;
    }

    /** Fluent SBP Word value type carrying its active (fmt, bits) across auto-rebases. */
    public record Word(Format fmt, BigInteger bits) {
        public Word {
            bits = bits.and(fmt.mask);
        }
        public Word add(Word rhs) {
            Format cf = sameFormatScale(fmt, rhs.fmt) ? fmt : chooseWiderFormat(fmt, rhs.fmt);
            BigInteger a = sameFormatScale(fmt, cf) ? bits : convertOffsetFormat(fmt, cf, bits);
            BigInteger b = sameFormatScale(rhs.fmt, cf) ? rhs.bits : convertOffsetFormat(rhs.fmt, cf, rhs.bits);
            OpResult r = Sbp.logOffsetAdd(cf, a, b);
            return new Word(r.fmt(), r.word());
        }
        public Word sub(Word rhs) {
            Format cf = sameFormatScale(fmt, rhs.fmt) ? fmt : chooseWiderFormat(fmt, rhs.fmt);
            BigInteger a = sameFormatScale(fmt, cf) ? bits : convertOffsetFormat(fmt, cf, bits);
            BigInteger b = sameFormatScale(rhs.fmt, cf) ? rhs.bits : convertOffsetFormat(rhs.fmt, cf, rhs.bits);
            OpResult r = Sbp.logOffsetSub(cf, a, b);
            return new Word(r.fmt(), r.word());
        }
        public Word mul(Word rhs) {
            Format cf = sameFormatScale(fmt, rhs.fmt) ? fmt : chooseWiderFormat(fmt, rhs.fmt);
            BigInteger a = sameFormatScale(fmt, cf) ? bits : convertFormat(fmt, cf, bits);
            BigInteger b = sameFormatScale(rhs.fmt, cf) ? rhs.bits : convertFormat(rhs.fmt, cf, rhs.bits);
            OpResult r = Sbp.unitMul(cf, a, b);
            return new Word(r.fmt(), r.word());
        }
        public Word div(Word rhs) {
            Format cf = sameFormatScale(fmt, rhs.fmt) ? fmt : chooseWiderFormat(fmt, rhs.fmt);
            BigInteger a = sameFormatScale(fmt, cf) ? bits : convertFormat(fmt, cf, bits);
            BigInteger b = sameFormatScale(rhs.fmt, cf) ? rhs.bits : convertFormat(rhs.fmt, cf, rhs.bits);
            OpResult r = Sbp.unitDiv(cf, a, b);
            return new Word(r.fmt(), r.word());
        }
        public Word domAdd(Word rhs) {
            Format cf = sameFormatScale(fmt, rhs.fmt) ? fmt : chooseWiderFormat(fmt, rhs.fmt);
            BigInteger a = sameFormatScale(fmt, cf) ? bits : convertFormat(fmt, cf, bits);
            BigInteger b = sameFormatScale(rhs.fmt, cf) ? rhs.bits : convertFormat(rhs.fmt, cf, rhs.bits);
            OpResult r = Sbp.rebaseDominantAdd(cf, a, b);
            return new Word(r.fmt(), r.word());
        }
        public Word domSub(Word rhs) {
            Format cf = sameFormatScale(fmt, rhs.fmt) ? fmt : chooseWiderFormat(fmt, rhs.fmt);
            BigInteger a = sameFormatScale(fmt, cf) ? bits : convertFormat(fmt, cf, bits);
            BigInteger b = sameFormatScale(rhs.fmt, cf) ? rhs.bits : convertFormat(rhs.fmt, cf, rhs.bits);
            OpResult r = Sbp.rebaseDominantSub(cf, a, b);
            return new Word(r.fmt(), r.word());
        }
        public Word neg()   { return new Word(fmt, fmt.sbpNeg(bits)); }
        public Word recip() { OpResult r = Sbp.unitRecip(fmt, bits); return new Word(r.fmt(), r.word()); }
        public Word gray()  { return new Word(fmt, grayEncode(bits)); }
    }

    // =========================================================================
    // 2. CORE UNIT-OFFSET PRIMITIVES (P00E & P00F)
    // =========================================================================
    public static BigInteger lineAdd(BigInteger M, BigInteger p, BigInteger q) { return p.add(q).subtract(M); }
    public static BigInteger lineSub(BigInteger M, BigInteger p, BigInteger q) { return p.subtract(q).add(M); }
    public static BigInteger lineReflect(BigInteger M, BigInteger p)           { return M.shiftLeft(1).subtract(p); }
    public static BigInteger lineScale(BigInteger M, long n, BigInteger p) {
        BigInteger N = BigInteger.valueOf(n);
        return N.multiply(p).subtract(N.subtract(BigInteger.ONE).multiply(M));
    }
    public static BigInteger lineRemap(BigInteger M, UnaryOperator<BigInteger> f, BigInteger p) {
        return M.add(f.apply(p.subtract(M)));
    }
    public static BigInteger lineIntegrate(BigInteger p, BigInteger k) { return p.add(k); }
    public static BigInteger lineSum(long[] ds) {
        BigInteger acc = BigInteger.ZERO;
        for (long d : ds) acc = acc.add(BigInteger.valueOf(d));
        return acc;
    }
    public static BigInteger[] hetProd(BigInteger Ma, BigInteger Mb, BigInteger a1, BigInteger b1, BigInteger a2, BigInteger b2) {
        return new BigInteger[] { lineAdd(Ma, a1, a2), lineAdd(Mb, b1, b2) };
    }
    public static BigInteger hetSum(BigInteger M, UnaryOperator<BigInteger> remap, BigInteger a, BigInteger b) {
        return lineAdd(M, a, lineRemap(M, remap, b));
    }
    public static BigInteger modEuc(BigInteger a, BigInteger N) { return a.mod(N); }
    public static BigInteger lineAddMod(BigInteger M, BigInteger N, BigInteger p, BigInteger q) { return modEuc(lineAdd(M, p, q), N); }
    public static BigInteger lineSubMod(BigInteger M, BigInteger N, BigInteger p, BigInteger q) { return modEuc(lineSub(M, p, q), N); }
    public static BigInteger lineReflectMod(BigInteger M, BigInteger N, BigInteger p)           { return modEuc(lineReflect(M, p), N); }

    public static int  lineAddInt(int M, int mask, int p, int q)      { return (p + q - M) & mask; }
    public static int  lineSubInt(int M, int mask, int p, int q)      { return (p - q + M) & mask; }
    public static int  lineReflectInt(int M, int mask, int p)         { return (2 * M - p) & mask; }
    public static long lineAddLong(long M, long mask, long p, long q) { return (p + q - M) & mask; }
    public static long lineSubLong(long M, long mask, long p, long q) { return (p - q + M) & mask; }
    public static long lineReflectLong(long M, long mask, long p)     { return (2L * M - p) & mask; }

    private static final BigInteger TWO_64 = BigInteger.ONE.shiftLeft(64);
    public static BigInteger wlineAdd(int bits, BigInteger M, BigInteger a, BigInteger b) {
        if (bits < 32) return BigInteger.valueOf(Integer.toUnsignedLong(lineAddInt(M.intValue(), (1 << bits) - 1, a.intValue(), b.intValue())));
        if (bits < 64) return BigInteger.valueOf(lineAddLong(M.longValue(), (1L << bits) - 1L, a.longValue(), b.longValue()));
        return lineAddMod(M, TWO_64, a, b);
    }
    public static BigInteger wlineSub(int bits, BigInteger M, BigInteger a, BigInteger b) {
        if (bits < 32) return BigInteger.valueOf(Integer.toUnsignedLong(lineSubInt(M.intValue(), (1 << bits) - 1, a.intValue(), b.intValue())));
        if (bits < 64) return BigInteger.valueOf(lineSubLong(M.longValue(), (1L << bits) - 1L, a.longValue(), b.longValue()));
        return lineSubMod(M, TWO_64, a, b);
    }
    public static BigInteger wlineReflect(int bits, BigInteger M, BigInteger a) {
        if (bits < 32) return BigInteger.valueOf(Integer.toUnsignedLong(lineReflectInt(M.intValue(), (1 << bits) - 1, a.intValue())));
        if (bits < 64) return BigInteger.valueOf(lineReflectLong(M.longValue(), (1L << bits) - 1L, a.longValue()));
        return lineReflectMod(M, TWO_64, a);
    }

    public static void lineAddIntN(int M, int mask, int[] a, int[] b, int[] out)       { for (int i = 0; i < out.length; i++) out[i] = (a[i] + b[i] - M) & mask; }
    public static void lineSubIntN(int M, int mask, int[] a, int[] b, int[] out)       { for (int i = 0; i < out.length; i++) out[i] = (a[i] - b[i] + M) & mask; }
    public static void lineAddLongN(long M, long mask, long[] a, long[] b, long[] out) { for (int i = 0; i < out.length; i++) out[i] = (a[i] + b[i] - M) & mask; }
    public static void lineSubLongN(long M, long mask, long[] a, long[] b, long[] out) { for (int i = 0; i < out.length; i++) out[i] = (a[i] - b[i] + M) & mask; }

    private static BigInteger clampPosRail(Format fmt, BigInteger target, boolean resNeg) {
        boolean inv = fmt.base.scaleNum().signum() < 0;
        BigInteger posOut;
        if (target.compareTo(fmt.smallestPos) < 0) posOut = inv ? fmt.posInf : fmt.zero;
        else if (target.compareTo(fmt.largestPos) > 0) posOut = inv ? fmt.zero : fmt.posInf;
        else posOut = target;
        return resNeg ? fmt.sbpNeg(posOut) : posOut;
    }

    private static OpResult recoverPosDisp(Format fmt, BigInteger d, boolean resNeg) {
        BigInteger rawPos = fmt.one.add(d);
        if (rawPos.compareTo(fmt.smallestPos) >= 0 && rawPos.compareTo(fmt.largestPos) <= 0) {
            return OpResult.of(fmt, resNeg ? fmt.sbpNeg(rawPos) : rawPos, BigInteger.ONE);
        }
        BigInteger maxD = d.signum() > 0 ? fmt.largestPos.subtract(fmt.one) : fmt.one.subtract(fmt.smallestPos);
        BigInteger ad = d.abs();
        BigInteger k = ad.add(maxD).subtract(BigInteger.ONE).divide(maxD);
        BigInteger dReb = roundHalfAway(d, k);
        Format outFmt = fmt.scaled(k);
        BigInteger posW = outFmt.one.add(dReb);
        return OpResult.of(outFmt, resNeg ? outFmt.sbpNeg(posW) : posW, k);
    }

    public static OpResult unitMul(Format fmt, BigInteger a, BigInteger b) {
        BigInteger A = a.and(fmt.mask), B = b.and(fmt.mask);
        if (A.equals(fmt.nan) || B.equals(fmt.nan)) return OpResult.of(fmt, fmt.nan, BigInteger.ONE);
        boolean aInf = A.equals(fmt.posInf) || A.equals(fmt.negInf);
        boolean bInf = B.equals(fmt.posInf) || B.equals(fmt.negInf);
        boolean aZ = A.equals(fmt.zero), bZ = B.equals(fmt.zero);
        if ((aZ && bInf) || (aInf && bZ)) return OpResult.of(fmt, fmt.nan, BigInteger.ONE);
        if (aZ || bZ) return OpResult.of(fmt, fmt.zero, BigInteger.ONE);
        boolean negA = A.compareTo(fmt.msb) < 0, negB = B.compareTo(fmt.msb) < 0;
        boolean resNeg = negA != negB;
        if (aInf || bInf) return OpResult.of(fmt, resNeg ? fmt.negInf : fmt.posInf, BigInteger.ONE);
        BigInteger posA = negA ? fmt.sbpNeg(A) : A;
        BigInteger posB = negB ? fmt.sbpNeg(B) : B;
        return recoverPosDisp(fmt, posA.subtract(fmt.one).add(posB.subtract(fmt.one)), resNeg);
    }

    public static BigInteger unitMulSat(Format fmt, BigInteger a, BigInteger b) {
        BigInteger A = a.and(fmt.mask), B = b.and(fmt.mask);
        if (A.equals(fmt.nan) || B.equals(fmt.nan)) return fmt.nan;
        boolean aInf = A.equals(fmt.posInf) || A.equals(fmt.negInf);
        boolean bInf = B.equals(fmt.posInf) || B.equals(fmt.negInf);
        boolean aZ = A.equals(fmt.zero), bZ = B.equals(fmt.zero);
        if ((aZ && bInf) || (aInf && bZ)) return fmt.nan;
        if (aZ || bZ) return fmt.zero;
        boolean negA = A.compareTo(fmt.msb) < 0, negB = B.compareTo(fmt.msb) < 0;
        boolean resNeg = negA != negB;
        if (aInf || bInf) return resNeg ? fmt.negInf : fmt.posInf;
        BigInteger posA = negA ? fmt.sbpNeg(A) : A;
        BigInteger posB = negB ? fmt.sbpNeg(B) : B;
        return clampPosRail(fmt, fmt.one.add(posA.subtract(fmt.one)).add(posB.subtract(fmt.one)), resNeg);
    }

    public static OpResult unitDiv(Format fmt, BigInteger a, BigInteger b) {
        BigInteger A = a.and(fmt.mask), B = b.and(fmt.mask);
        if (A.equals(fmt.nan) || B.equals(fmt.nan)) return OpResult.of(fmt, fmt.nan, BigInteger.ONE);
        boolean aInf = A.equals(fmt.posInf) || A.equals(fmt.negInf);
        boolean bInf = B.equals(fmt.posInf) || B.equals(fmt.negInf);
        boolean aZ = A.equals(fmt.zero), bZ = B.equals(fmt.zero);
        if ((aZ && bZ) || (aInf && bInf)) return OpResult.of(fmt, fmt.nan, BigInteger.ONE);
        if (bZ) return OpResult.of(fmt, A.compareTo(fmt.msb) < 0 ? fmt.negInf : fmt.posInf, BigInteger.ONE);
        if (aZ || bInf) return OpResult.of(fmt, fmt.zero, BigInteger.ONE);
        boolean negA = A.compareTo(fmt.msb) < 0, negB = B.compareTo(fmt.msb) < 0;
        boolean resNeg = negA != negB;
        if (aInf) return OpResult.of(fmt, resNeg ? fmt.negInf : fmt.posInf, BigInteger.ONE);
        BigInteger posA = negA ? fmt.sbpNeg(A) : A;
        BigInteger posB = negB ? fmt.sbpNeg(B) : B;
        return recoverPosDisp(fmt, posA.subtract(fmt.one).subtract(posB.subtract(fmt.one)), resNeg);
    }

    public static BigInteger unitDivSat(Format fmt, BigInteger a, BigInteger b) {
        BigInteger A = a.and(fmt.mask), B = b.and(fmt.mask);
        if (A.equals(fmt.nan) || B.equals(fmt.nan)) return fmt.nan;
        boolean aInf = A.equals(fmt.posInf) || A.equals(fmt.negInf);
        boolean bInf = B.equals(fmt.posInf) || B.equals(fmt.negInf);
        boolean aZ = A.equals(fmt.zero), bZ = B.equals(fmt.zero);
        if ((aZ && bZ) || (aInf && bInf)) return fmt.nan;
        if (bZ) return A.compareTo(fmt.msb) < 0 ? fmt.negInf : fmt.posInf;
        if (aZ || bInf) return fmt.zero;
        boolean negA = A.compareTo(fmt.msb) < 0, negB = B.compareTo(fmt.msb) < 0;
        boolean resNeg = negA != negB;
        if (aInf) return resNeg ? fmt.negInf : fmt.posInf;
        BigInteger posA = negA ? fmt.sbpNeg(A) : A;
        BigInteger posB = negB ? fmt.sbpNeg(B) : B;
        return clampPosRail(fmt, fmt.one.add(posA.subtract(fmt.one)).subtract(posB.subtract(fmt.one)), resNeg);
    }

    public static OpResult unitRecip(Format fmt, BigInteger a)      { return unitDiv(fmt, fmt.one, a); }
    public static BigInteger unitRecipSat(Format fmt, BigInteger a) { return unitDivSat(fmt, fmt.one, a); }

    public static OpResult logOffsetAdd(Format fmt, BigInteger a, BigInteger b) {
        BigInteger A = a.and(fmt.mask), B = b.and(fmt.mask);
        if (A.equals(fmt.nan) || B.equals(fmt.nan)) return OpResult.of(fmt, fmt.nan, BigInteger.ONE);
        boolean aInf = A.equals(fmt.posInf) || A.equals(fmt.negInf);
        boolean bInf = B.equals(fmt.posInf) || B.equals(fmt.negInf);
        if (aInf && bInf) return OpResult.of(fmt, A.equals(B) ? A : fmt.nan, BigInteger.ONE);
        if (aInf) return OpResult.of(fmt, A, BigInteger.ONE);
        if (bInf) return OpResult.of(fmt, B, BigInteger.ONE);
        if (A.equals(fmt.zero)) return OpResult.of(fmt, B, BigInteger.ONE);
        if (B.equals(fmt.zero)) return OpResult.of(fmt, A, BigInteger.ONE);
        if (B.equals(fmt.sbpNeg(A))) return OpResult.of(fmt, fmt.zero, BigInteger.ONE);

        BigInteger mpPos = fmt.msb, mpNeg = fmt.msb.subtract(BigInteger.ONE);
        boolean negA = A.compareTo(mpPos) < 0, negB = B.compareTo(mpPos) < 0;
        BigInteger da = negA ? mpNeg.subtract(A) : A.subtract(mpPos);
        BigInteger db = negB ? mpNeg.subtract(B) : B.subtract(mpPos);

        boolean resNeg;
        BigInteger dRes;
        if (negA == negB) { resNeg = negA; dRes = da.add(db); }
        else if (da.compareTo(db) > 0) { resNeg = negA; dRes = da.subtract(db); }
        else { resNeg = negB; dRes = db.subtract(da); }

        BigInteger maxD = fmt.largestPos.subtract(mpPos);
        if (dRes.compareTo(maxD) <= 0) {
            return OpResult.of(fmt, resNeg ? mpNeg.subtract(dRes) : mpPos.add(dRes), BigInteger.ONE);
        }
        BigInteger k = dRes.add(maxD).subtract(BigInteger.ONE).divide(maxD);
        BigInteger dReb = roundHalfAway(dRes, k);
        Format outFmt = fmt.scaled(k);
        return OpResult.of(outFmt, resNeg ? mpNeg.subtract(dReb) : mpPos.add(dReb), k);
    }

    public static BigInteger logOffsetAddSat(Format fmt, BigInteger a, BigInteger b) {
        BigInteger A = a.and(fmt.mask), B = b.and(fmt.mask);
        if (A.equals(fmt.nan) || B.equals(fmt.nan)) return fmt.nan;
        boolean aInf = A.equals(fmt.posInf) || A.equals(fmt.negInf);
        boolean bInf = B.equals(fmt.posInf) || B.equals(fmt.negInf);
        if (aInf && bInf) return A.equals(B) ? A : fmt.nan;
        if (aInf) return A;
        if (bInf) return B;
        if (A.equals(fmt.zero)) return B;
        if (B.equals(fmt.zero)) return A;
        if (B.equals(fmt.sbpNeg(A))) return fmt.zero;

        BigInteger mpPos = fmt.msb, mpNeg = fmt.msb.subtract(BigInteger.ONE);
        boolean negA = A.compareTo(mpPos) < 0, negB = B.compareTo(mpPos) < 0;
        BigInteger da = negA ? mpNeg.subtract(A) : A.subtract(mpPos);
        BigInteger db = negB ? mpNeg.subtract(B) : B.subtract(mpPos);
        boolean resNeg;
        BigInteger dRes;
        if (negA == negB) { resNeg = negA; dRes = da.add(db); }
        else if (da.compareTo(db) > 0) { resNeg = negA; dRes = da.subtract(db); }
        else { resNeg = negB; dRes = db.subtract(da); }
        BigInteger maxD = fmt.largestPos.subtract(mpPos);
        if (dRes.compareTo(maxD) > 0) return resNeg ? fmt.negInf : fmt.posInf;
        return resNeg ? mpNeg.subtract(dRes) : mpPos.add(dRes);
    }

    public static BigInteger logOffsetNeg(Format fmt, BigInteger a)               { return fmt.sbpNeg(a); }
    public static OpResult logOffsetSub(Format fmt, BigInteger a, BigInteger b)   { return logOffsetAdd(fmt, a, fmt.sbpNeg(b)); }
    public static BigInteger logOffsetSubSat(Format fmt, BigInteger a, BigInteger b) { return logOffsetAddSat(fmt, a, fmt.sbpNeg(b)); }

    // =========================================================================
    // 2b. P94 / P96 EXACT 128-BIT STAGE CHAIN (ZERO EXP / ZERO LN)
    // =========================================================================
    private static final BigInteger P96_CH_R = BigInteger.ONE.shiftLeft(23);
    private static final BigInteger P96_SQ_T = BigInteger.ONE.shiftLeft(24);
    private static final BigInteger P96_ONE  = BigInteger.ONE.shiftLeft(128);
    private static final BigInteger S128_E2PLASTIC = new BigInteger("1210109822321847332400087945025527742871");
    private static final BigInteger S128_PLASTIC2E = new BigInteger("95687256727777809162392972405458128063");
    private static final BigInteger T128_E2PHI     = new BigInteger("707136336225300988755653054716659079299");
    private static final BigInteger T128_PHI2E     = new BigInteger("163747898821626430907091605614239006851");
    private static final BigInteger T128_E2TRIB    = new BigInteger("558409465355764747921482113426460414100");
    private static final BigInteger T128_TRIB2E    = new BigInteger("207360541719228603279436973195153764473");
    private static final BigInteger S128_E2SILVER  = new BigInteger("386081874851320289952485425940182247799");
    private static final BigInteger S128_SILVER2E  = new BigInteger("299915890332607825831930845963786226259");
    private static final BigInteger S128_E2PI      = new BigInteger("297259965977428637321089449180589011701");
    private static final BigInteger T128_PI        = new BigInteger("389531395041969593093088289785991088536");

    private record P96Stage(BigInteger to, BigInteger back, long k0, long end, long[] pts) {}

    private static final P96Stage[] P96_SUM = {
        new P96Stage(S128_E2PLASTIC, S128_PLASTIC2E, 0,  11794364L,  new long[]{20677627, 16777216, 13453232, 10673300, 8388608, 6540075}),
        new P96Stage(T128_E2PHI,     T128_PHI2E,     2,  28256881L,  new long[]{5639459, 3694511, 2374075, 1504989, 945363, 590291}),
        new P96Stage(T128_E2TRIB,    T128_TRIB2E,    5,  51118320L,  new long[]{638909, 351041, 191967, 104702, 57024, 31033}),
        new P96Stage(S128_E2SILVER,  S128_SILVER2E,  6,  81328472L,  new long[]{47949, 19891, 8244, 3416, 1415, 586}),
        new P96Stage(P96_ONE,        P96_ONE,        9,  117440512L, new long[]{1035, 381, 140, 52, 19, 7}),
        new P96Stage(S128_E2PI,      T128_PI,        12, 138415082L, new long[]{8, 3, 1, 0, 0, 0})
    };

    private static final P96Stage[] P96_DIF = {
        new P96Stage(S128_E2PLASTIC, S128_PLASTIC2E, 0,  11794364L,  new long[]{-513432385, -41943040, -25165824, -16777216, -11712592, -8388608}),
        new P96Stage(T128_E2PHI,     T128_PHI2E,     2,  28256881L,  new long[]{-8388608, -4694097, -2749149, -1647304, -999585, -610982}),
        new P96Stage(T128_E2TRIB,    T128_TRIB2E,    5,  51118320L,  new long[]{-670011, -360227, -194681, -105504, -57261, -31103}),
        new P96Stage(S128_E2SILVER,  S128_SILVER2E,  6,  81328472L,  new long[]{-48192, -19932, -8251, -3417, -1415, -586}),
        new P96Stage(P96_ONE,        P96_ONE,        9,  117440512L, new long[]{-1035, -381, -140, -52, -19, -7}),
        new P96Stage(S128_E2PI,      T128_PI,        12, 144229622L, new long[]{-8, -3, -1, 0, 0, 0})
    };

    private static BigInteger p96Piece(P96Stage st, BigInteger g) {
        BigInteger k0 = BigInteger.valueOf(st.k0());
        BigInteger lo = k0.multiply(P96_CH_R);
        BigInteger hi = k0.add(BigInteger.valueOf(5)).multiply(P96_CH_R).subtract(BigInteger.ONE);
        BigInteger gc = g.multiply(st.to()).shiftRight(128);
        if (gc.compareTo(hi) > 0) gc = hi;
        if (gc.compareTo(lo) < 0) gc = lo;
        int idx = gc.shiftRight(23).subtract(k0).intValue();
        BigInteger frac = gc.and(P96_CH_R.subtract(BigInteger.ONE));
        BigInteger p0 = BigInteger.valueOf(st.pts()[idx]);
        BigInteger p1 = BigInteger.valueOf(st.pts()[idx + 1]);
        BigInteger interp = p0.add(floorDiv(p1.subtract(p0).multiply(frac), P96_CH_R));
        return interp.multiply(st.back()).shiftRight(128);
    }

    public static BigInteger p96ChainSum(BigInteger g) {
        for (P96Stage st : P96_SUM) {
            if (g.compareTo(BigInteger.valueOf(st.end())) < 0) return p96Piece(st, g);
        }
        return BigInteger.ZERO;
    }

    public static BigInteger p96ChainDif(BigInteger g) {
        for (P96Stage st : P96_DIF) {
            if (g.compareTo(BigInteger.valueOf(st.end())) < 0) return p96Piece(st, g);
        }
        return BigInteger.ZERO;
    }

    public static BigInteger p96DifSq(BigInteger g, int fuel) {
        BigInteger cur = g, acc = BigInteger.ZERO;
        for (int f = fuel; f > 0; f--) {
            if (cur.signum() > 0 && cur.compareTo(P96_SQ_T) < 0) {
                acc = acc.subtract(p96ChainSum(cur));
                cur = cur.shiftLeft(1);
            } else {
                return p96ChainDif(cur).add(acc);
            }
        }
        return p96ChainDif(cur).add(acc);
    }

    public static BigInteger p96CorrChain(boolean sameSign, BigInteger g) {
        return sameSign ? p96ChainSum(g) : p96DifSq(g, 25);
    }

    private static Object rebaseDominantEngine(Format fmt, BigInteger a, BigInteger b, boolean isSub, boolean autoRecover) {
        BigInteger A = a.and(fmt.mask), B = b.and(fmt.mask);
        if (isSub && A.equals(B)) return autoRecover ? OpResult.of(fmt, fmt.zero, BigInteger.ONE) : fmt.zero;
        if (!isSub && B.equals(fmt.sbpNeg(A))) return autoRecover ? OpResult.of(fmt, fmt.zero, BigInteger.ONE) : fmt.zero;
        if (A.equals(fmt.nan) || B.equals(fmt.nan)) return autoRecover ? OpResult.of(fmt, fmt.nan, BigInteger.ONE) : fmt.nan;

        boolean aInf = A.equals(fmt.posInf) || A.equals(fmt.negInf);
        boolean bInf = B.equals(fmt.posInf) || B.equals(fmt.negInf);
        boolean aPos = A.compareTo(fmt.msb) >= 0;
        boolean effBPos = isSub ? !(B.compareTo(fmt.msb) >= 0) : (B.compareTo(fmt.msb) >= 0);
        if (aInf || bInf) {
            BigInteger w;
            if (aInf && bInf) w = (aPos == effBPos) ? A : fmt.nan;
            else if (aInf) w = A;
            else w = isSub ? fmt.sbpNeg(B) : B;
            return autoRecover ? OpResult.of(fmt, w, BigInteger.ONE) : w;
        }
        if (A.equals(fmt.zero) && B.equals(fmt.zero)) return autoRecover ? OpResult.of(fmt, fmt.zero, BigInteger.ONE) : fmt.zero;
        if (A.equals(fmt.zero)) {
            BigInteger w = isSub ? fmt.sbpNeg(B) : B;
            return autoRecover ? OpResult.of(fmt, w, BigInteger.ONE) : w;
        }
        if (B.equals(fmt.zero)) return autoRecover ? OpResult.of(fmt, A, BigInteger.ONE) : A;

        boolean sameSign = (aPos == effBPos);
        BigInteger foldA = aPos ? A : fmt.sbpNeg(A);
        BigInteger foldB = (B.compareTo(fmt.msb) >= 0) ? B : fmt.sbpNeg(B);
        BigInteger da = foldA.subtract(fmt.one);
        BigInteger db = foldB.subtract(fmt.one);
        boolean inv = fmt.base.scaleNum().signum() < 0;
        boolean aIsDom = inv ? (da.compareTo(db) <= 0) : (db.compareTo(da) <= 0);
        BigInteger dom = aIsDom ? da : db;
        BigInteger sub = aIsDom ? db : da;
        boolean domPos = aIsDom ? aPos : effBPos;
        BigInteger gap = dom.subtract(sub).abs();
        if (!sameSign && gap.signum() == 0) return autoRecover ? OpResult.of(fmt, fmt.zero, BigInteger.ONE) : fmt.zero;

        BigInteger absNum = fmt.base.scaleNum().abs();
        BigInteger den = fmt.base.scaleDen();
        BigInteger corrCodes;
        if (fmt.width == 32 && fmt.linBits == 23 && absNum.equals(BigInteger.ONE) && den.equals(BigInteger.ONE) && !inv) {
            corrCodes = p96CorrChain(sameSign, gap);
        } else {
            long extraDoublings = 0;
            BigInteger gNum = gap.multiply(absNum).multiply(P96_CH_R);
            BigInteger gDen = den.multiply(fmt.rdx);
            if (!sameSign && gap.signum() > 0) {
                while (gNum.compareTo(gDen) < 0) {
                    gNum = gNum.shiftLeft(1);
                    extraDoublings++;
                }
            }
            BigInteger g23 = floorDiv(gNum, gDen);
            BigInteger c23 = p96CorrChain(sameSign, g23);
            if (extraDoublings > 0) c23 = c23.subtract(BigInteger.valueOf(extraDoublings).multiply(p96ChainSum(BigInteger.ZERO)));
            BigInteger magCorr = floorDiv(c23.multiply(den).multiply(fmt.rdx), absNum.multiply(P96_CH_R));
            corrCodes = inv ? magCorr.negate() : magCorr;
        }
        BigInteger dOut = dom.add(corrCodes);
        if (autoRecover) return recoverPosDisp(fmt, dOut, !domPos);
        return clampPosRail(fmt, fmt.one.add(dOut), !domPos);
    }

    public static OpResult rebaseDominantAdd(Format fmt, BigInteger a, BigInteger b)       { return (OpResult) rebaseDominantEngine(fmt, a, b, false, true); }
    public static OpResult rebaseDominantSub(Format fmt, BigInteger a, BigInteger b)       { return (OpResult) rebaseDominantEngine(fmt, a, b, true, true); }
    public static BigInteger rebaseDominantAddSat(Format fmt, BigInteger a, BigInteger b)  { return (BigInteger) rebaseDominantEngine(fmt, a, b, false, false); }
    public static BigInteger rebaseDominantSubSat(Format fmt, BigInteger a, BigInteger b)  { return (BigInteger) rebaseDominantEngine(fmt, a, b, true, false); }

    public static BigInteger rebaseWord(BigInteger M, BigInteger p, Base fromBase, Base toBase) {
        BigInteger num = fromBase.scaleNum().multiply(toBase.scaleDen());
        BigInteger den = fromBase.scaleDen().multiply(toBase.scaleNum());
        return lineRemap(M, d -> floorDiv(d.multiply(num), den), p);
    }

    public static OpResult overflowRecoverOp(Format fmt, BigInteger M, BigInteger raw, BigInteger lo, BigInteger hi) {
        if (raw.compareTo(lo) >= 0 && raw.compareTo(hi) <= 0) {
            return OpResult.of(fmt, raw, BigInteger.ONE);
        }
        BigInteger d = raw.subtract(M);
        BigInteger maxD = d.signum() > 0 ? hi.subtract(M) : M.subtract(lo);
        BigInteger ad = d.abs();
        BigInteger k = ad.add(maxD).subtract(BigInteger.ONE).divide(maxD);
        BigInteger w = M.add(roundHalfAway(d, k));
        return OpResult.of(fmt.scaled(k), w, k);
    }

    public static OpResult overflowRecoverAdd(Format fmt, BigInteger M, BigInteger a, BigInteger b) {
        BigInteger lo = M.compareTo(fmt.msb) >= 0 ? fmt.smallestPos : fmt.largestNeg;
        return overflowRecoverOp(fmt, M, lineAdd(M, a, b), lo, fmt.largestPos);
    }

    public static OpResult overflowRecoverSub(Format fmt, BigInteger M, BigInteger a, BigInteger b) {
        BigInteger lo = M.compareTo(fmt.msb) >= 0 ? fmt.smallestPos : fmt.largestNeg;
        return overflowRecoverOp(fmt, M, lineSub(M, a, b), lo, fmt.largestPos);
    }

    // =========================================================================
    // 3. LAYER 1: POLAR, GRAY, REBASE & COMPLEX CYLINDERS (N01-N08)
    // =========================================================================
    public static BigInteger grayEncode(BigInteger x) { return x.xor(x.shiftRight(1)); }
    public static BigInteger grayDecode(BigInteger g) {
        BigInteger x = g;
        for (BigInteger v = g.shiftRight(1); v.signum() > 0; v = v.shiftRight(1)) x = x.xor(v);
        return x;
    }
    public static BigInteger grayLineAdd(BigInteger M, BigInteger ga, BigInteger gb) {
        return grayEncode(lineAdd(M, grayDecode(ga), grayDecode(gb)));
    }
    public static BigInteger grayLineSub(BigInteger M, BigInteger ga, BigInteger gb) {
        return grayEncode(lineSub(M, grayDecode(ga), grayDecode(gb)));
    }

    public static BigInteger kleinMirror(Format fmt, BigInteger w, boolean flipSign, boolean flipUnit) {
        BigInteger c = w.and(fmt.mask);
        if (flipSign) c = c.xor(fmt.mask);
        if (flipUnit) c = c.xor(fmt.msb.subtract(BigInteger.ONE));
        return c;
    }

    private static BigInteger maskBits(int bits) {
        return BigInteger.ONE.shiftLeft(bits).subtract(BigInteger.ONE);
    }

    public static BigInteger polarPack(int wr, int wt, BigInteger rho, BigInteger theta) {
        return rho.and(maskBits(wr)).shiftLeft(wt).or(theta.and(maskBits(wt)));
    }
    public static BigInteger[] polarUnpack(int wr, int wt, BigInteger w) {
        return new BigInteger[] { w.shiftRight(wt).and(maskBits(wr)), w.and(maskBits(wt)) };
    }
    public static BigInteger polarMul(int wr, int wt, BigInteger w1, BigInteger w2) {
        BigInteger[] a = polarUnpack(wr, wt, w1), b = polarUnpack(wr, wt, w2);
        return polarPack(wr, wt, wlineAdd(wr, BigInteger.ONE.shiftLeft(wr - 1), a[0], b[0]), wlineAdd(wt, BigInteger.ZERO, a[1], b[1]));
    }
    public static BigInteger polarDiv(int wr, int wt, BigInteger w1, BigInteger w2) {
        BigInteger[] a = polarUnpack(wr, wt, w1), b = polarUnpack(wr, wt, w2);
        return polarPack(wr, wt, wlineSub(wr, BigInteger.ONE.shiftLeft(wr - 1), a[0], b[0]), wlineSub(wt, BigInteger.ZERO, a[1], b[1]));
    }
    public static BigInteger polarAdd(int wr, int wt, BigInteger w1, BigInteger w2) {
        BigInteger[] a = polarUnpack(wr, wt, w1), b = polarUnpack(wr, wt, w2);
        return polarPack(wr, wt, wlineAdd(wr, BigInteger.ZERO, a[0], b[0]), wlineAdd(wt, BigInteger.ZERO, a[1], b[1]));
    }
    public static BigInteger polarSub(int wr, int wt, BigInteger w1, BigInteger w2) {
        BigInteger[] a = polarUnpack(wr, wt, w1), b = polarUnpack(wr, wt, w2);
        return polarPack(wr, wt, wlineSub(wr, BigInteger.ZERO, a[0], b[0]), wlineSub(wt, BigInteger.ZERO, a[1], b[1]));
    }
    public static BigInteger polarConj(int wr, int wt, BigInteger w) {
        BigInteger[] a = polarUnpack(wr, wt, w);
        return polarPack(wr, wt, a[0], wlineReflect(wt, BigInteger.ZERO, a[1]));
    }
    public static BigInteger polarRecip(int wr, int wt, BigInteger w) {
        BigInteger[] a = polarUnpack(wr, wt, w);
        BigInteger mr = BigInteger.ONE.shiftLeft(wr - 1);
        return polarPack(wr, wt, wlineReflect(wr, mr, a[0]), wlineReflect(wt, BigInteger.ZERO, a[1]));
    }
    public static BigInteger polarNeg(int wr, int wt, BigInteger w) {
        BigInteger[] a = polarUnpack(wr, wt, w);
        return polarPack(wr, wt, a[0], a[1].xor(BigInteger.ONE.shiftLeft(wt - 1)));
    }
    public static BigInteger polarRot90(int wr, int wt, BigInteger w) {
        BigInteger[] a = polarUnpack(wr, wt, w);
        return polarPack(wr, wt, a[0], wlineAdd(wt, BigInteger.ZERO, a[1], BigInteger.ONE.shiftLeft(wt - 2)));
    }

    // N07 / P00J 0-carry single-word bitwise complex symmetry group (Z2)^3
    public static BigInteger cxRecip(int wr, int wt, BigInteger w) { BigInteger m = maskBits(wr + wt); return w.and(m).xor(m); }
    public static BigInteger cxConj(int wr, int wt, BigInteger w)  { return w.and(maskBits(wr + wt)).xor(maskBits(wt)); }
    public static BigInteger cxRad(int wr, int wt, BigInteger w)   { return w.and(maskBits(wr + wt)).xor(maskBits(wr).shiftLeft(wt)); }
    public static BigInteger cxNeg(int wr, int wt, BigInteger w)   { return w.and(maskBits(wr + wt)).xor(BigInteger.ONE.shiftLeft(wt - 1)); }
    public static BigInteger cxImag(int wr, int wt, BigInteger w)  { return w.and(maskBits(wr + wt)).xor(maskBits(wt - 1)); }
    public static BigInteger cxRot90(int wr, int wt, BigInteger w) { return polarRot90(wr, wt, w); }

    public record Polar(int wr, int wt, BigInteger bits) {
        public Polar {
            bits = bits.and(maskBits(wr + wt));
        }
        public static Polar from(int wr, int wt, BigInteger rho, BigInteger theta) {
            return new Polar(wr, wt, polarPack(wr, wt, rho, theta));
        }
        public BigInteger[] unpack() { return polarUnpack(wr, wt, bits); }
        public Polar mul(Polar rhs)  { return new Polar(wr, wt, polarMul(wr, wt, bits, rhs.bits)); }
        public Polar div(Polar rhs)  { return new Polar(wr, wt, polarDiv(wr, wt, bits, rhs.bits)); }
        public Polar add(Polar rhs)  { return new Polar(wr, wt, polarAdd(wr, wt, bits, rhs.bits)); }
        public Polar sub(Polar rhs)  { return new Polar(wr, wt, polarSub(wr, wt, bits, rhs.bits)); }
        public Polar neg()           { return new Polar(wr, wt, polarNeg(wr, wt, bits)); }
        public Polar rot90()         { return new Polar(wr, wt, polarRot90(wr, wt, bits)); }
        public Polar conj()          { return new Polar(wr, wt, polarConj(wr, wt, bits)); }
        public Polar recip()         { return new Polar(wr, wt, polarRecip(wr, wt, bits)); }
    }

    public static BigInteger convertFormat(Format from, Format to, BigInteger w) {
        WordClass cls = from.classify(w);
        if (cls == WordClass.ZERO) return to.zero;
        if (cls == WordClass.NEG_INF) return to.negInf;
        if (cls == WordClass.POS_INF) return to.posInf;
        if (cls == WordClass.NAN) return to.nan;
        boolean neg = (cls == WordClass.FINITE_NEG);
        BigInteger posW = neg ? from.sbpNeg(w) : w.and(from.mask);
        BigInteger d = posW.subtract(from.one);
        BigInteger num = d.multiply(to.rdx).multiply(from.base.scaleNum()).multiply(to.base.scaleDen());
        BigInteger den = from.rdx.multiply(from.base.scaleDen()).multiply(to.base.scaleNum());
        BigInteger target = to.one.add(roundHalfAway(num, den));
        return clampPosRail(to, target, neg);
    }

    public static BigInteger convertOffsetFormat(Format from, Format to, BigInteger w) {
        WordClass cls = from.classify(w);
        if (cls == WordClass.ZERO) return to.zero;
        if (cls == WordClass.NEG_INF) return to.negInf;
        if (cls == WordClass.POS_INF) return to.posInf;
        if (cls == WordClass.NAN) return to.nan;
        boolean neg = (cls == WordClass.FINITE_NEG);
        BigInteger c = w.and(from.mask);
        BigInteger d = neg ? from.msb.subtract(BigInteger.ONE).subtract(c) : c.subtract(from.msb);
        if ((from.base.scaleNum().signum() < 0) != (to.base.scaleNum().signum() < 0)) neg = !neg;
        BigInteger num = d.multiply(to.rdx).multiply(from.base.scaleNum().abs()).multiply(to.base.scaleDen());
        BigInteger den = from.rdx.multiply(from.base.scaleDen()).multiply(to.base.scaleNum().abs());
        BigInteger dTo = roundHalfAway(num, den);
        BigInteger maxD = to.largestPos.subtract(to.msb);
        if (dTo.compareTo(maxD) > 0) return neg ? to.negInf : to.posInf;
        return neg ? to.msb.subtract(BigInteger.ONE).subtract(dTo) : to.msb.add(dTo);
    }

    public static double sbpLog10(Format fmt, BigInteger w, double lnBase) {
        WordClass cls = fmt.classify(w);
        if (cls == WordClass.ZERO) return Double.NEGATIVE_INFINITY;
        if (cls == WordClass.NAN) return Double.NaN;
        if (cls == WordClass.POS_INF || cls == WordClass.NEG_INF) return Double.POSITIVE_INFINITY;
        boolean neg = (cls == WordClass.FINITE_NEG);
        BigInteger posW = neg ? fmt.sbpNeg(w) : w.and(fmt.mask);
        BigInteger d = posW.subtract(fmt.one);
        BigInteger[] qr = d.divideAndRemainder(fmt.rdx);
        double baseExp = qr[0].doubleValue() + qr[1].doubleValue() / fmt.rdx.doubleValue();
        return (lnBase * baseExp) / Math.log(10.0);
    }

    public static double sbpLinearOffset(Format fmt, BigInteger w, double lnBase) {
        WordClass cls = fmt.classify(w);
        if (cls == WordClass.ZERO) return 0.0;
        if (cls == WordClass.NEG_INF) return Double.NEGATIVE_INFINITY;
        if (cls == WordClass.POS_INF) return Double.POSITIVE_INFINITY;
        if (cls == WordClass.NAN) return Double.NaN;
        BigInteger c = w.and(fmt.mask);
        boolean neg = c.compareTo(fmt.msb) < 0;
        BigInteger d = neg ? fmt.msb.subtract(BigInteger.ONE).subtract(c) : c.subtract(fmt.msb);
        BigInteger[] qr = d.divideAndRemainder(fmt.rdx);
        double mag = lnBase * (qr[0].doubleValue() + qr[1].doubleValue() / fmt.rdx.doubleValue());
        return neg ? -mag : mag;
    }

    public static double sbpToDouble(Format fmt, BigInteger w, double lnBase) {
        WordClass cls = fmt.classify(w);
        if (cls == WordClass.ZERO) return 0.0;
        if (cls == WordClass.NEG_INF) return Double.NEGATIVE_INFINITY;
        if (cls == WordClass.POS_INF) return Double.POSITIVE_INFINITY;
        if (cls == WordClass.NAN) return Double.NaN;
        boolean neg = (cls == WordClass.FINITE_NEG);
        BigInteger posW = neg ? fmt.sbpNeg(w) : w.and(fmt.mask);
        BigInteger d = posW.subtract(fmt.one);
        BigInteger[] qr = d.divideAndRemainder(fmt.rdx);
        double halfA = 0.5 * lnBase * qr[0].doubleValue();
        double b = lnBase * (qr[1].doubleValue() / fmt.rdx.doubleValue());
        double eh = Math.exp(halfA);
        double val = (eh * Math.exp(b)) * eh;
        return neg ? -val : val;
    }

    private static double roundHalfAwayF64(double v) {
        return v < 0.0 ? -Math.floor(-v + 0.5) : Math.floor(v + 0.5);
    }

    public static BigInteger doubleToSbp(Format fmt, double x, double lnBase) {
        if (Double.isNaN(x)) return fmt.nan;
        if (x == 0.0) return fmt.zero;
        if (Double.isInfinite(x)) return x < 0.0 ? fmt.negInf : fmt.posInf;
        boolean neg = x < 0.0;
        final double LN2_HI = 0.6931471803691238;
        final double LN2_LO = 1.9082149292705877e-10;
        final double LN2_FULL = Math.log(2.0);

        double v = Math.abs(x);
        int expAdj = 0;
        if (v < Double.MIN_NORMAL) {
            v *= 18014398509481984.0; // 2^54
            expAdj = -54;
        }
        long bits = Double.doubleToRawLongBits(v);
        int e = (int) ((bits >>> 52) & 0x7FFL) - 1023 + expAdj;
        double m = Double.longBitsToDouble((bits & 0x000FFFFFFFFFFFFFL) | 0x3FF0000000000000L);
        double rdxD = fmt.rdx.doubleValue();

        BigInteger d;
        if (lnBase == 1.0 && fmt.linBits >= 32) {
            BigInteger hiShift = BigInteger.valueOf(Math.round((double) e * LN2_HI * 4294967296.0)).shiftLeft(fmt.linBits - 32);
            double loPart = ((double) e * LN2_LO + Math.log(m)) * rdxD;
            d = hiShift.add(BigInteger.valueOf((long) roundHalfAwayF64(loPart)));
        } else if (Math.abs(lnBase - LN2_FULL) < 1e-16) {
            double loPart = (Math.log(m) / LN2_FULL) * rdxD;
            d = BigInteger.valueOf(e).multiply(fmt.rdx).add(BigInteger.valueOf((long) roundHalfAwayF64(loPart)));
        } else {
            double lnHi = (double) e * LN2_HI;
            double lnLo = (double) e * LN2_LO + Math.log(m);
            double qRaw = (lnHi + lnLo) / lnBase;
            double qF = qRaw < 0.0 ? Math.ceil(qRaw) : Math.floor(qRaw);
            double rem = (lnHi - qF * lnBase) + lnLo;
            double rawR = (rem / lnBase) * rdxD;
            if (!Double.isFinite(rawR) || !Double.isFinite(qF) || Math.abs(qF) > 1e18) {
                return neg ? fmt.negInf : fmt.posInf;
            }
            d = BigInteger.valueOf((long) qF).multiply(fmt.rdx).add(BigInteger.valueOf((long) roundHalfAwayF64(rawR)));
        }

        BigInteger target = fmt.one.add(d);
        boolean inv = lnBase < 0.0;
        BigInteger out;
        if (target.compareTo(fmt.smallestPos) < 0) out = inv ? fmt.posInf : fmt.zero;
        else if (target.compareTo(fmt.largestPos) > 0) out = inv ? fmt.zero : fmt.posInf;
        else out = target;
        return neg ? fmt.sbpNeg(out) : out;
    }

    public static float sbpToFloat(Format fmt, BigInteger w, double lnBase) {
        return (float) sbpToDouble(fmt, w, lnBase);
    }

    public static BigInteger floatToSbp(Format fmt, float x, double lnBase) {
        return doubleToSbp(fmt, (double) x, lnBase);
    }

    public static BigInteger rebaseCylPack(int wr, int wt, int wb, BigInteger rho, BigInteger theta, BigInteger beta) {
        return rho.and(maskBits(wr)).shiftLeft(wt).or(theta.and(maskBits(wt))).shiftLeft(wb).or(beta.and(maskBits(wb)));
    }

    public static BigInteger[] rebaseCylUnpack(int wr, int wt, int wb, BigInteger q) {
        return new BigInteger[] {
            q.shiftRight(wt + wb).and(maskBits(wr)),
            q.shiftRight(wb).and(maskBits(wt)),
            q.and(maskBits(wb))
        };
    }

    public static int sentinel2Neg(int s) {
        int v = s & 3;
        return (v == 0 || v == 3) ? v : (3 - v);
    }

    // =========================================================================
    // 4. LAYER 2: ANALYTIC, ARITHMETIC & KUTTAKA MASTER CYLINDER (N09-N26)
    // =========================================================================
    public static BigInteger[] decayOscStep(BigInteger mRho, BigInteger nRho, BigInteger nTheta,
                                            BigInteger rho, BigInteger theta, BigInteger dRho, BigInteger dTheta) {
        return new BigInteger[] {
            lineSubMod(mRho, nRho, rho, dRho),
            lineAddMod(BigInteger.ZERO, nTheta, theta, dTheta)
        };
    }

    public static BigInteger gaussRadialDefect(BigInteger M, BigInteger x) {
        BigInteger d = x.subtract(M);
        return d.multiply(d);
    }

    public static long zpowMod(long a, long k, long p) {
        return BigInteger.valueOf(a).modPow(BigInteger.valueOf(k), BigInteger.valueOf(p)).longValue();
    }
    public static int qleg(long p, long n) {
        long r = Math.floorMod(n, p);
        if (r == 0) return 0;
        return zpowMod(r, (p - 1) / 2, p) == 1 ? 1 : -1;
    }
    public static BigInteger[] kuttakaGcd(BigInteger a, BigInteger b) {
        BigInteger r0 = a, r1 = b, s0 = BigInteger.ONE, s1 = BigInteger.ZERO, t0 = BigInteger.ZERO, t1 = BigInteger.ONE;
        while (r1.signum() != 0) {
            BigInteger num = r0.shiftLeft(1).add(r0.signum() >= 0 ? r1 : r1.negate());
            BigInteger q = num.divide(r1.shiftLeft(1));
            BigInteger r2 = r0.subtract(q.multiply(r1));
            BigInteger s2 = s0.subtract(q.multiply(s1));
            BigInteger t2 = t0.subtract(q.multiply(t1));
            r0 = r1; r1 = r2; s0 = s1; s1 = s2; t0 = t1; t1 = t2;
        }
        if (r0.signum() < 0) { r0 = r0.negate(); s0 = s0.negate(); t0 = t0.negate(); }
        return new BigInteger[] { r0, s0, t0 };
    }
    public static BigInteger[] kuttakaGcd(long a, long b) {
        return kuttakaGcd(BigInteger.valueOf(a), BigInteger.valueOf(b));
    }
    public static long divisorConvQleg(long p, long n) {
        long sum = 0;
        for (long d = 1; d <= n / d; d++) {
            if (n % d == 0) {
                sum += qleg(p, d);
                long q = n / d;
                if (q != d) sum += qleg(p, q);
            }
        }
        return sum;
    }
    public static long vonMangoldtBase(long n) {
        if (n <= 1) return 1;
        for (long d = 2; d <= n / d; d++) {
            if (n % d == 0) {
                while (n % d == 0) n /= d;
                return n == 1 ? d : 1;
            }
        }
        return n;
    }
    public static long radical(long n) {
        if (n <= 1) return 1;
        long rad = 1;
        for (long d = 2; d <= n / d; d++) {
            if (n % d == 0) {
                rad *= d;
                while (n % d == 0) n /= d;
            }
        }
        if (n > 1) rad *= n;
        return rad;
    }
    public static BigInteger latticeCovolume2(long a, long b, long c, long d) {
        return BigInteger.valueOf(a).multiply(BigInteger.valueOf(d))
            .subtract(BigInteger.valueOf(b).multiply(BigInteger.valueOf(c))).abs();
    }
    public static BigInteger modInverse(long a, long m) {
        BigInteger M = BigInteger.valueOf(m);
        BigInteger[] kg = kuttakaGcd(a, m);
        if (!kg[0].equals(BigInteger.ONE)) return null;
        return modEuc(kg[1], M);
    }
    public static BigInteger affineCocycle(BigInteger M, BigInteger shift, BigInteger p) {
        return lineAdd(M, p, shift);
    }
    public static BigInteger eisensteinNorm(long a, long b) {
        BigInteger A = BigInteger.valueOf(a), B = BigInteger.valueOf(b);
        return A.multiply(A).subtract(A.multiply(B)).add(B.multiply(B));
    }
    public static void fwhtInplace(long[] a) {
        int n = a.length;
        for (int len = 1; len < n; len <<= 1) {
            for (int i = 0; i < n; i += len << 1) {
                for (int j = 0; j < len; j++) {
                    long u = a[i + j], v = a[i + j + len];
                    a[i + j] = u + v;
                    a[i + j + len] = u - v;
                }
            }
        }
    }
    public static BigInteger ideleNormOffset(BigInteger M, long[] localVals) {
        BigInteger acc = M;
        for (long v : localVals) acc = lineAdd(M, acc, BigInteger.valueOf(v));
        return acc;
    }

    // =========================================================================
    // 5. LAYER 3: GEOMETRY, SOLVERS, TENSOR & POLYHEDRON CYLINDERS (N27-N33, P03e)
    // =========================================================================
    public static BigInteger rebaseIntegral(BigInteger p0, long[] drives) { return lineIntegrate(p0, lineSum(drives)); }
    public static BigInteger[] hyperbolicPair(BigInteger M, BigInteger p) {
        BigInteger ref = lineReflect(M, p);
        return new BigInteger[] { p, ref, lineAdd(M, p, ref) };
    }
    public static BigInteger ellipticDiscriminant(long a, long b) {
        BigInteger A = BigInteger.valueOf(a), B = BigInteger.valueOf(b);
        BigInteger term = BigInteger.valueOf(4).multiply(A).multiply(A).multiply(A)
            .add(BigInteger.valueOf(27).multiply(B).multiply(B));
        return BigInteger.valueOf(-16).multiply(term);
    }
    public static long[] shtukaFrobChar(long p, long a, long b, long c, long d) {
        BigInteger P = BigInteger.valueOf(p);
        BigInteger tr = modEuc(BigInteger.valueOf(a).add(BigInteger.valueOf(d)), P);
        BigInteger dt = modEuc(BigInteger.valueOf(a).multiply(BigInteger.valueOf(d))
            .subtract(BigInteger.valueOf(b).multiply(BigInteger.valueOf(c))), P);
        return new long[] { tr.longValue(), dt.longValue() };
    }
    public static BigInteger[] dualReadingStep(BigInteger M, BigInteger state, BigInteger target) {
        BigInteger res = lineSub(M, target, state);
        return new BigInteger[] { lineAdd(M, state, res), res };
    }
    public static BigInteger[] tensor2x2Invariants(long g11, long g12, long g22) {
        BigInteger a = BigInteger.valueOf(g11), b = BigInteger.valueOf(g12), c = BigInteger.valueOf(g22);
        return new BigInteger[] { a.add(c), a.multiply(c).subtract(b.multiply(b)), a.subtract(c), b };
    }
    public static BigInteger halfspaceDefect(long[] coeffs, long[] x, long rhs) {
        BigInteger dot = BigInteger.ZERO;
        for (int i = 0; i < coeffs.length; i++) {
            dot = dot.add(BigInteger.valueOf(coeffs[i]).multiply(BigInteger.valueOf(x[i])));
        }
        BigInteger diff = dot.subtract(BigInteger.valueOf(rhs));
        return diff.signum() > 0 ? diff : BigInteger.ZERO;
    }
    public static boolean polyhedronOk(long[][] coeffsList, long[] rhsList, long[] x) {
        for (int i = 0; i < coeffsList.length; i++) {
            if (halfspaceDefect(coeffsList[i], x, rhsList[i]).signum() != 0) return false;
        }
        return true;
    }
}
