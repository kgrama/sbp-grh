package sbp;

import java.math.BigInteger;

/**
 * SBP 4-to-64-bit Number System SDK (Java 21+)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Base-agnostic & format-agnostic pure unit-offset arithmetic across all 33 N-series axes (N01-N33)
 * and cylinder layers (P00-P03e), derived from the Rocq/Coq 9.1.1 formal proof engine.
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

    public record Base(String name, long scaleNum, long scaleDen, double lnBase) {
        public static final Base E       = new Base("e",     1,       1,       1.0);
        public static final Base TWO     = new Base("2",     693147,  1000000, Math.log(2.0));
        public static final Base TEN     = new Base("10",    2302585, 1000000, Math.log(10.0));
        public static final Base PI      = new Base("pi",    1144730, 1000000, Math.log(Math.PI));
        public static final Base PHI       = new Base("phi",       481212,   1000000, Math.log((1.0 + Math.sqrt(5.0)) / 2.0));
        public static final Base SQRT2     = new Base("sqrt2",     346574,   1000000, Math.log(2.0) * 0.5);
        public static final Base AVOGADRO  = new Base("avogadro",  54754791, 1000000, Math.log(6.02214076e23));
        public static final Base INV_ALPHA = new Base("inv_alpha", 4920244,  1000000, Math.log(137.035999177));
        public static final Base ALPHA     = new Base("alpha",    -4920244,  1000000, -Math.log(137.035999177));
        public static final Base GENERIC   = E;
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
            this.base = (base == null || base.scaleDen() == 0) ? Base.GENERIC : base;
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

        public BigInteger sbpNeg(BigInteger w) {
            BigInteger c = w.and(mask);
            if (c.equals(zero) || c.equals(nan)) return c;
            return mask.subtract(c);
        }

        public BigInteger unitMul(BigInteger a, BigInteger b) { return wlineAdd(width, one, a, b); }
        public BigInteger unitDiv(BigInteger a, BigInteger b) { return wlineSub(width, one, a, b); }
        public BigInteger unitRecip(BigInteger a)             { return wlineReflect(width, one, a); }

        public BigInteger logOffsetAdd(BigInteger a, BigInteger b) { return wlineAdd(width, msb, a, b); }
        public BigInteger logOffsetSub(BigInteger a, BigInteger b) { return wlineSub(width, msb, a, b); }
        public BigInteger logOffsetNeg(BigInteger a)               { return wlineReflect(width, msb, a); }

        public Word word(BigInteger bits) { return new Word(this, bits.and(mask)); }
    }

    /** Fluent SBP Word value type (Java does not support custom operator overloading). */
    public record Word(Format fmt, BigInteger bits) {
        public Word add(Word rhs) { return new Word(fmt, fmt.logOffsetAdd(bits, rhs.bits)); }
        public Word sub(Word rhs) { return new Word(fmt, fmt.logOffsetSub(bits, rhs.bits)); }
        public Word mul(Word rhs) { return new Word(fmt, fmt.unitMul(bits, rhs.bits)); }
        public Word div(Word rhs) { return new Word(fmt, fmt.unitDiv(bits, rhs.bits)); }
        public Word neg()         { return new Word(fmt, fmt.sbpNeg(bits)); }
        public Word recip()       { return new Word(fmt, fmt.unitRecip(bits)); }
        public Word gray()        { return new Word(fmt, grayEncode(bits)); }
    }

    // 2. Core Unit-Offset Primitives (P00E & P00F)
    public static BigInteger lineAdd(BigInteger M, BigInteger p, BigInteger q) { return p.add(q).subtract(M); }
    public static BigInteger lineSub(BigInteger M, BigInteger p, BigInteger q) { return p.subtract(q).add(M); }
    public static BigInteger lineReflect(BigInteger M, BigInteger p)           { return M.shiftLeft(1).subtract(p); }
    public static BigInteger lineScale(BigInteger M, long n, BigInteger p) {
        BigInteger N = BigInteger.valueOf(n);
        return N.multiply(p).subtract(N.subtract(BigInteger.ONE).multiply(M));
    }
    public static BigInteger lineIntegrate(BigInteger p, BigInteger k) { return p.add(k); }
    public static BigInteger lineSum(long[] ds) {
        BigInteger acc = BigInteger.ZERO;
        for (long d : ds) acc = acc.add(BigInteger.valueOf(d));
        return acc;
    }
    public static BigInteger modEuc(BigInteger a, BigInteger N) { return a.mod(N); }
    public static BigInteger lineAddMod(BigInteger M, BigInteger N, BigInteger p, BigInteger q) { return modEuc(lineAdd(M, p, q), N); }
    public static BigInteger lineSubMod(BigInteger M, BigInteger N, BigInteger p, BigInteger q) { return modEuc(lineSub(M, p, q), N); }
    public static BigInteger lineReflectMod(BigInteger M, BigInteger N, BigInteger p)           { return modEuc(lineReflect(M, p), N); }

    // Width-tiered kernels (mirror reads reduced mod 2^bits by a mask).
    //   bits < 32    : 32-bit int arithmetic (unsigned by wrap)
    //   bits 32..63  : 64-bit long arithmetic (unsigned by wrap) — SBP32, SBP48
    //   bits == 64   : BigInteger intermediates (lineAddMod / lineSubMod / lineReflectMod)
    // Results are identical to the BigInteger line*Mod path.
    public static int  lineAddInt(int M, int mask, int p, int q)      { return (p + q - M) & mask; }
    public static int  lineSubInt(int M, int mask, int p, int q)      { return (p - q + M) & mask; }
    public static int  lineReflectInt(int M, int mask, int p)         { return (2 * M - p) & mask; }
    public static long lineAddLong(long M, long mask, long p, long q) { return (p + q - M) & mask; }
    public static long lineSubLong(long M, long mask, long p, long q) { return (p - q + M) & mask; }
    public static long lineReflectLong(long M, long mask, long p)     { return (2L * M - p) & mask; }

    private static final BigInteger TWO_64 = BigInteger.ONE.shiftLeft(64);
    public static BigInteger wlineAdd(int bits, BigInteger M, BigInteger a, BigInteger b) {
        if (bits < 32) return BigInteger.valueOf(lineAddInt(M.intValue(), (1 << bits) - 1, a.intValue(), b.intValue()));
        if (bits < 64) return BigInteger.valueOf(lineAddLong(M.longValue(), (1L << bits) - 1L, a.longValue(), b.longValue()));
        return lineAddMod(M, TWO_64, a, b);
    }
    public static BigInteger wlineSub(int bits, BigInteger M, BigInteger a, BigInteger b) {
        if (bits < 32) return BigInteger.valueOf(lineSubInt(M.intValue(), (1 << bits) - 1, a.intValue(), b.intValue()));
        if (bits < 64) return BigInteger.valueOf(lineSubLong(M.longValue(), (1L << bits) - 1L, a.longValue(), b.longValue()));
        return lineSubMod(M, TWO_64, a, b);
    }
    public static BigInteger wlineReflect(int bits, BigInteger M, BigInteger a) {
        if (bits < 32) return BigInteger.valueOf(lineReflectInt(M.intValue(), (1 << bits) - 1, a.intValue()));
        if (bits < 64) return BigInteger.valueOf(lineReflectLong(M.longValue(), (1L << bits) - 1L, a.longValue()));
        return lineReflectMod(M, TWO_64, a);
    }

    // Array forms: int[] words for widths below 32, long[] words for widths 32 and 48.
    public static void lineAddIntN(int M, int mask, int[] a, int[] b, int[] out)       { for (int i = 0; i < out.length; i++) out[i] = (a[i] + b[i] - M) & mask; }
    public static void lineSubIntN(int M, int mask, int[] a, int[] b, int[] out)       { for (int i = 0; i < out.length; i++) out[i] = (a[i] - b[i] + M) & mask; }
    public static void lineAddLongN(long M, long mask, long[] a, long[] b, long[] out) { for (int i = 0; i < out.length; i++) out[i] = (a[i] + b[i] - M) & mask; }
    public static void lineSubLongN(long M, long mask, long[] a, long[] b, long[] out) { for (int i = 0; i < out.length; i++) out[i] = (a[i] - b[i] + M) & mask; }

    public record RecoverResult(BigInteger word, Base base, long scaleFactor, boolean rebased) {}

    private static RecoverResult overflowRecoverOp(Format fmt, BigInteger M, BigInteger raw) {
        BigInteger lo = M.equals(fmt.one) ? fmt.smallestPos : fmt.largestNeg;
        BigInteger hi = fmt.largestPos;
        if (raw.compareTo(lo) >= 0 && raw.compareTo(hi) <= 0) {
            return new RecoverResult(raw, fmt.base, 1L, false);
        }
        BigInteger d = raw.subtract(M);
        long k = 2L;
        while (true) {
            BigInteger w = M.add(d.divide(BigInteger.valueOf(k)));
            if (w.compareTo(lo) >= 0 && w.compareTo(hi) <= 0) {
                Base nb = new Base(fmt.base.name() + "^" + k, fmt.base.scaleNum() * k, fmt.base.scaleDen(), fmt.base.lnBase() * k);
                return new RecoverResult(w, nb, k, true);
            }
            k <<= 1;
        }
    }

    public static RecoverResult overflowRecoverAdd(Format fmt, BigInteger M, BigInteger a, BigInteger b) {
        return overflowRecoverOp(fmt, M, lineAdd(M, a, b));
    }

    public static RecoverResult overflowRecoverSub(Format fmt, BigInteger M, BigInteger a, BigInteger b) {
        return overflowRecoverOp(fmt, M, lineSub(M, a, b));
    }

    // 3. Layer 1: Polar, Gray, Rebase & Complex Cylinders (N01-N08)
    public static BigInteger grayEncode(BigInteger x) { return x.xor(x.shiftRight(1)); }
    public static BigInteger grayDecode(BigInteger g) {
        BigInteger x = g;
        for (BigInteger v = g.shiftRight(1); v.signum() > 0; v = v.shiftRight(1)) x = x.xor(v);
        return x;
    }
    public static BigInteger grayLineAdd(BigInteger M, BigInteger ga, BigInteger gb) {
        return grayEncode(lineAdd(M, grayDecode(ga), grayDecode(gb)));
    }
    public static BigInteger polarPack(int wr, int wt, BigInteger rho, BigInteger theta) {
        BigInteger mr = BigInteger.ONE.shiftLeft(wr).subtract(BigInteger.ONE);
        BigInteger mt = BigInteger.ONE.shiftLeft(wt).subtract(BigInteger.ONE);
        return rho.and(mr).shiftLeft(wt).or(theta.and(mt));
    }
    public static BigInteger[] polarUnpack(int wr, int wt, BigInteger w) {
        BigInteger mr = BigInteger.ONE.shiftLeft(wr).subtract(BigInteger.ONE);
        BigInteger mt = BigInteger.ONE.shiftLeft(wt).subtract(BigInteger.ONE);
        return new BigInteger[] { w.shiftRight(wt).and(mr), w.and(mt) };
    }
    public static BigInteger polarMul(int wr, int wt, BigInteger w1, BigInteger w2) {
        BigInteger[] a = polarUnpack(wr, wt, w1), b = polarUnpack(wr, wt, w2);
        BigInteger r = wlineAdd(wr, BigInteger.ONE.shiftLeft(wr - 1), a[0], b[0]);
        BigInteger t = wlineAdd(wt, BigInteger.ZERO, a[1], b[1]);
        return polarPack(wr, wt, r, t);
    }
    public static BigInteger polarDiv(int wr, int wt, BigInteger w1, BigInteger w2) {
        BigInteger[] a = polarUnpack(wr, wt, w1), b = polarUnpack(wr, wt, w2);
        BigInteger r = wlineSub(wr, BigInteger.ONE.shiftLeft(wr - 1), a[0], b[0]);
        BigInteger t = wlineSub(wt, BigInteger.ZERO, a[1], b[1]);
        return polarPack(wr, wt, r, t);
    }
    public static BigInteger polarConj(int wr, int wt, BigInteger w) {
        BigInteger[] a = polarUnpack(wr, wt, w);
        return polarPack(wr, wt, a[0], wlineReflect(wt, BigInteger.ZERO, a[1]));
    }
    public static BigInteger polarRecip(int wr, int wt, BigInteger w) {
        BigInteger[] a = polarUnpack(wr, wt, w);
        BigInteger mr = BigInteger.ONE.shiftLeft(wr).subtract(BigInteger.ONE);
        return polarPack(wr, wt, mr.subtract(a[0]), wlineReflect(wt, BigInteger.ZERO, a[1]));
    }
    public static BigInteger polarNeg(int wr, int wt, BigInteger w) {
        BigInteger[] a = polarUnpack(wr, wt, w);
        BigInteger halfTurn = BigInteger.ONE.shiftLeft(wt - 1);
        return polarPack(wr, wt, a[0], wlineAdd(wt, BigInteger.ZERO, a[1], halfTurn));
    }

    public record Polar(int wr, int wt, BigInteger bits) {
        public static Polar from(int wr, int wt, BigInteger rho, BigInteger theta) {
            return new Polar(wr, wt, polarPack(wr, wt, rho, theta));
        }
        public Polar mul(Polar rhs) { return new Polar(wr, wt, polarMul(wr, wt, bits, rhs.bits)); }
        public Polar div(Polar rhs) { return new Polar(wr, wt, polarDiv(wr, wt, bits, rhs.bits)); }
        public Polar add(Polar rhs) { return mul(rhs); }
        public Polar sub(Polar rhs) { return div(rhs); }
        public Polar neg()          { return new Polar(wr, wt, polarNeg(wr, wt, bits)); }
        public Polar conj()         { return new Polar(wr, wt, polarConj(wr, wt, bits)); }
        public Polar recip()        { return new Polar(wr, wt, polarRecip(wr, wt, bits)); }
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
        BigInteger num = d.multiply(to.rdx)
            .multiply(BigInteger.valueOf(from.base.scaleNum()))
            .multiply(BigInteger.valueOf(to.base.scaleDen()));
        BigInteger den = from.rdx
            .multiply(BigInteger.valueOf(from.base.scaleDen()))
            .multiply(BigInteger.valueOf(to.base.scaleNum()));
        BigInteger target = to.one.add(num.divide(den));
        BigInteger out;
        if (target.compareTo(to.smallestPos) < 0) out = to.zero;
        else if (target.compareTo(to.largestPos) > 0) out = to.posInf;
        else out = target;
        return neg ? to.sbpNeg(out) : out;
    }

    public static double sbpToDouble(Format fmt, BigInteger w, double lnBase) {
        WordClass cls = fmt.classify(w);
        if (cls == WordClass.ZERO) return 0.0;
        if (cls == WordClass.NEG_INF) return Double.NEGATIVE_INFINITY;
        if (cls == WordClass.POS_INF) return Double.POSITIVE_INFINITY;
        if (cls == WordClass.NAN) return Double.NaN;
        boolean neg = (cls == WordClass.FINITE_NEG);
        BigInteger posW = neg ? fmt.sbpNeg(w) : w.and(fmt.mask);
        double d = posW.subtract(fmt.one).doubleValue();
        double val = Math.exp(lnBase * (d / fmt.rdx.doubleValue()));
        return neg ? -val : val;
    }

    public static BigInteger doubleToSbp(Format fmt, double x, double lnBase) {
        if (Double.isNaN(x)) return fmt.nan;
        if (x == 0.0) return fmt.zero;
        if (Double.isInfinite(x)) return x < 0.0 ? fmt.negInf : fmt.posInf;
        boolean neg = x < 0.0;
        double df = Math.rint((Math.log(Math.abs(x)) / lnBase) * fmt.rdx.doubleValue());
        if (!Double.isFinite(df)) return neg ? fmt.negInf : fmt.posInf;
        BigInteger target = fmt.one.add(BigInteger.valueOf((long) df));
        BigInteger out;
        if (target.compareTo(fmt.smallestPos) < 0) out = fmt.zero;
        else if (target.compareTo(fmt.largestPos) > 0) out = fmt.posInf;
        else out = target;
        return neg ? fmt.sbpNeg(out) : out;
    }

    // 4. Layer 2: Analytic, Arithmetic & Kuttaka Master Cylinder (N09-N26)
    public static long zpowMod(long a, long k, long p) {
        return BigInteger.valueOf(a).modPow(BigInteger.valueOf(k), BigInteger.valueOf(p)).longValue();
    }
    public static int qleg(long p, long n) {
        long r = Math.floorMod(n, p);
        if (r == 0) return 0;
        return zpowMod(r, (p - 1) / 2, p) == 1 ? 1 : -1;
    }
    public static long[] kuttakaGcd(long a, long b) {
        long r0 = a, r1 = b, s0 = 1, s1 = 0, t0 = 0, t1 = 1;
        while (r1 != 0) {
            long q = (2 * r0 + (r0 >= 0 ? r1 : -r1)) / (2 * r1);
            long r2 = r0 - q * r1, s2 = s0 - q * s1, t2 = t0 - q * t1;
            r0 = r1; r1 = r2; s0 = s1; s1 = s2; t0 = t1; t1 = t2;
        }
        if (r0 < 0) { r0 = -r0; s0 = -s0; t0 = -t0; }
        return new long[] { r0, s0, t0 };
    }
    public static long divisorConvQleg(long p, long n) {
        long sum = 0;
        for (long d = 1; d * d <= n; d++) {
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
        for (long d = 2; d * d <= n; d++) {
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
        for (long d = 2; d * d <= n; d++) {
            if (n % d == 0) {
                rad *= d;
                while (n % d == 0) n /= d;
            }
        }
        if (n > 1) rad *= n;
        return rad;
    }
    public static long latticeCovolume2(long a, long b, long c, long d) { return Math.abs(a * d - b * c); }
    public static long eisensteinNorm(long a, long b) { return a * a - a * b + b * b; }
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

    // 5. Layer 3: Geometry, Solvers, Tensor & Polyhedron Cylinders (N27-N33, P03e)
    public static BigInteger rebaseIntegral(BigInteger p0, long[] drives) { return lineIntegrate(p0, lineSum(drives)); }
    public static long ellipticDiscriminant(long a, long b) { return -16L * (4L * a * a * a + 27L * b * b); }
    public static long[] shtukaFrobChar(long p, long a, long b, long c, long d) {
        return new long[] { Math.floorMod(a + d, p), Math.floorMod(a * d - b * c, p) };
    }
    public static long[] tensor2x2Invariants(long g11, long g12, long g22) {
        return new long[] { g11 + g22, g11 * g22 - g12 * g12, g11 - g22, g12 };
    }
    public static long halfspaceDefect(long[] coeffs, long[] x, long rhs) {
        long dot = 0;
        for (int i = 0; i < coeffs.length; i++) dot += coeffs[i] * x[i];
        return Math.max(0L, dot - rhs);
    }
}
