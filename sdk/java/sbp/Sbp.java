package sbp;

import java.math.BigInteger;
import java.util.function.UnaryOperator;

/**
 * SBP 4-to-64-bit Number System SDK (Java 21+)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Base-agnostic & format-agnostic pure unit-offset arithmetic across all 33 N-series axes (N01-N33)
 * and cylinder layers (P00-P03e, P06, P85, P88), derived from the Rocq/Coq 9.1.1 engine.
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

    /**
     * Logarithmic base specification with reduced rational scale {@code scaleNum/scaleDen}.
     * On {@code scaleDen == null} or {@code 0}, canonically falls back to {@link #E} ({@code "e"}, 1/1, {@code lnBase = 1.0}).
     */
    public record Base(String name, BigInteger scaleNum, BigInteger scaleDen, double lnBase) {
        public Base {
            if (scaleDen == null || scaleDen.signum() == 0) {
                scaleNum = BigInteger.ONE;
                scaleDen = BigInteger.ONE;
                lnBase = 1.0;
                name = "e";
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

    public record OpResult(Format fmt, Base base, BigInteger word, BigInteger scaleFactor, boolean rebased) {
        public static OpResult of(Format fmt, BigInteger word, BigInteger sf) {
            return new OpResult(fmt, fmt.base, word.and(fmt.mask), sf, sf.compareTo(BigInteger.ONE) > 0);
        }
    }

    public record HetPair(BigInteger first, BigInteger second) {}
    public record PolarCoords(BigInteger rho, BigInteger theta) {}
    public record RebaseCyl(BigInteger rho, BigInteger theta, BigInteger beta) {}
    public record DecayOscState(BigInteger rho, BigInteger theta) {}
    public record KuttakaResult(BigInteger gcd, BigInteger x, BigInteger y) {}
    public record HyperbolicPairResult(BigInteger pos, BigInteger mirror, BigInteger sum) {}
    public record FrobChar(long trace, long det) {}
    public record DualReadingStep(BigInteger next, BigInteger residual) {}
    public record Tensor2x2Invariants(BigInteger trace, BigInteger det, BigInteger traceFreeDiagDiff, BigInteger offDiag) {}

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

        public OpResult unitMul(BigInteger a, BigInteger b)      { return Sbp.unitMul(this, a, b); }
        public OpResult unitDiv(BigInteger a, BigInteger b)      { return Sbp.unitDiv(this, a, b); }
        public OpResult unitRecip(BigInteger a)                  { return Sbp.unitRecip(this, a); }
        public BigInteger unitMulSat(BigInteger a, BigInteger b) { return Sbp.unitMulSat(this, a, b); }
        public BigInteger unitDivSat(BigInteger a, BigInteger b) { return Sbp.unitDivSat(this, a, b); }
        public BigInteger unitRecipSat(BigInteger a)             { return Sbp.unitRecipSat(this, a); }

        public OpResult logOffsetAdd(BigInteger a, BigInteger b)      { return Sbp.logOffsetAdd(this, a, b); }
        public OpResult logOffsetSub(BigInteger a, BigInteger b)      { return Sbp.logOffsetSub(this, a, b); }
        public BigInteger logOffsetAddSat(BigInteger a, BigInteger b) { return Sbp.logOffsetAddSat(this, a, b); }
        public BigInteger logOffsetSubSat(BigInteger a, BigInteger b) { return Sbp.logOffsetSubSat(this, a, b); }
        public BigInteger logOffsetNeg(BigInteger a)                  { return sbpNeg(a); }

        public BigInteger kleinMirror(BigInteger w, boolean flipSign, boolean flipUnit) {
            return Sbp.kleinMirror(this, w, flipSign, flipUnit);
        }

        public Word word(BigInteger bits) { return new Word(this, bits.and(mask)); }
    }

    /** Fluent SBP Word value type carrying its active (fmt, bits) across auto-rebases. */
    public record Word(Format fmt, BigInteger bits) {
        private static final Format CANONICAL_HASH_FMT = new Format(Preset.SBP64, Base.E);

        @FunctionalInterface
        private interface FormatConverter {
            BigInteger convert(Format from, Format to, BigInteger w);
        }

        @FunctionalInterface
        private interface AlignedOp {
            OpResult apply(Format cf, BigInteger a, BigInteger b);
        }

        public Word {
            bits = bits.and(fmt.mask);
        }

        private Word applyAligned(Word rhs, FormatConverter conv, AlignedOp op) {
            Format cf = SbpCore.sameFormatScale(fmt, rhs.fmt) ? fmt : SbpCore.chooseWiderFormat(fmt, rhs.fmt);
            BigInteger a = SbpCore.sameFormatScale(fmt, cf) ? bits : conv.convert(fmt, cf, bits);
            BigInteger b = SbpCore.sameFormatScale(rhs.fmt, cf) ? rhs.bits : conv.convert(rhs.fmt, cf, rhs.bits);
            OpResult r = op.apply(cf, a, b);
            return new Word(r.fmt(), r.word());
        }

        public Word add(Word rhs) { return applyAligned(rhs, Sbp::convertOffsetFormat, Sbp::logOffsetAdd); }
        public Word sub(Word rhs) { return applyAligned(rhs, Sbp::convertOffsetFormat, Sbp::logOffsetSub); }
        public Word mul(Word rhs) { return applyAligned(rhs, Sbp::convertFormat, Sbp::unitMul); }
        public Word div(Word rhs) { return applyAligned(rhs, Sbp::convertFormat, Sbp::unitDiv); }
        public Word neg()         { return new Word(fmt, fmt.sbpNeg(bits)); }
        public Word recip()       { OpResult r = Sbp.unitRecip(fmt, bits); return new Word(r.fmt(), r.word()); }
        public Word gray()        { return new Word(fmt, grayEncode(bits)); }

        private boolean equalsWith(Word other, FormatConverter conv) {
            if (other == null) return false;
            if (SbpCore.sameFormatScale(fmt, other.fmt)) return bits.equals(other.bits);
            Format cf = SbpCore.chooseWiderFormat(fmt, other.fmt);
            BigInteger a = SbpCore.sameFormatScale(fmt, cf) ? bits : conv.convert(fmt, cf, bits);
            BigInteger b = SbpCore.sameFormatScale(other.fmt, cf) ? other.bits : conv.convert(other.fmt, cf, other.bits);
            return a.equals(b);
        }

        /** Geometric-domain equality (aligns via {@link Sbp#convertFormat} around 1.0). */
        public boolean equalsGeo(Word other) {
            return equalsWith(other, Sbp::convertFormat);
        }

        /** Virtual sign-mirror offset equality (aligns via {@link Sbp#convertOffsetFormat} around MSB). */
        public boolean equalsOffset(Word other) {
            return equalsWith(other, Sbp::convertOffsetFormat);
        }

        /** Geometric-domain equality (alias for {@link #equalsGeo(Word)}). */
        @Override
        public boolean equals(Object o) {
            if (this == o) return true;
            if (!(o instanceof Word other)) return false;
            return equalsGeo(other);
        }

        @Override
        public int hashCode() {
            return convertFormat(fmt, CANONICAL_HASH_FMT, bits).hashCode();
        }
    }

    public record Polar(int wr, int wt, BigInteger bits) {
        public Polar {
            bits = bits.and(SbpCore.maskBits(wr + wt));
        }
        public static Polar from(int wr, int wt, BigInteger rho, BigInteger theta) {
            return new Polar(wr, wt, polarPack(wr, wt, rho, theta));
        }
        public PolarCoords unpack() { return polarUnpack(wr, wt, bits); }
        public Polar mul(Polar rhs) { return new Polar(wr, wt, polarMul(wr, wt, bits, rhs.bits)); }
        public Polar div(Polar rhs) { return new Polar(wr, wt, polarDiv(wr, wt, bits, rhs.bits)); }
        public Polar add(Polar rhs) { return new Polar(wr, wt, polarAdd(wr, wt, bits, rhs.bits)); }
        public Polar sub(Polar rhs) { return new Polar(wr, wt, polarSub(wr, wt, bits, rhs.bits)); }
        public Polar neg()          { return new Polar(wr, wt, polarNeg(wr, wt, bits)); }
        public Polar rot90()        { return new Polar(wr, wt, polarRot90(wr, wt, bits)); }
        public Polar conj()         { return new Polar(wr, wt, polarConj(wr, wt, bits)); }
        public Polar recip()        { return new Polar(wr, wt, polarRecip(wr, wt, bits)); }
    }

    // =========================================================================
    // LAYER 0: CORE UNIT-OFFSET PRIMITIVES (P00E & P00F)
    // =========================================================================
    public static BigInteger floorDiv(BigInteger num, BigInteger den)      { return SbpCore.floorDiv(num, den); }
    public static BigInteger roundHalfAway(BigInteger num, BigInteger den) { return SbpCore.roundHalfAway(num, den); }

    public static BigInteger lineAdd(BigInteger M, BigInteger p, BigInteger q)               { return SbpCore.lineAdd(M, p, q); }
    public static BigInteger lineSub(BigInteger M, BigInteger p, BigInteger q)               { return SbpCore.lineSub(M, p, q); }
    public static BigInteger lineReflect(BigInteger M, BigInteger p)                         { return SbpCore.lineReflect(M, p); }
    public static BigInteger lineScale(BigInteger M, long n, BigInteger p)                   { return SbpCore.lineScale(M, n, p); }
    public static BigInteger lineRemap(BigInteger M, UnaryOperator<BigInteger> f, BigInteger p) { return SbpCore.lineRemap(M, f, p); }
    public static BigInteger lineIntegrate(BigInteger p, BigInteger k)                       { return SbpCore.lineIntegrate(p, k); }
    public static BigInteger lineSum(long[] ds)                                              { return SbpCore.lineSum(ds); }
    public static HetPair hetProd(BigInteger Ma, BigInteger Mb, BigInteger a1, BigInteger b1, BigInteger a2, BigInteger b2) {
        return SbpCore.hetProd(Ma, Mb, a1, b1, a2, b2);
    }
    public static BigInteger hetSum(BigInteger M, UnaryOperator<BigInteger> remap, BigInteger a, BigInteger b) {
        return SbpCore.hetSum(M, remap, a, b);
    }
    public static BigInteger modEuc(BigInteger a, BigInteger N)                              { return SbpCore.modEuc(a, N); }
    public static BigInteger lineAddMod(BigInteger M, BigInteger N, BigInteger p, BigInteger q) { return SbpCore.lineAddMod(M, N, p, q); }
    public static BigInteger lineSubMod(BigInteger M, BigInteger N, BigInteger p, BigInteger q) { return SbpCore.lineSubMod(M, N, p, q); }
    public static BigInteger lineReflectMod(BigInteger M, BigInteger N, BigInteger p)        { return SbpCore.lineReflectMod(M, N, p); }

    public static int  lineAddInt(int M, int mask, int p, int q)      { return SbpCore.lineAddInt(M, mask, p, q); }
    public static int  lineSubInt(int M, int mask, int p, int q)      { return SbpCore.lineSubInt(M, mask, p, q); }
    public static int  lineReflectInt(int M, int mask, int p)         { return SbpCore.lineReflectInt(M, mask, p); }
    public static long lineAddLong(long M, long mask, long p, long q) { return SbpCore.lineAddLong(M, mask, p, q); }
    public static long lineSubLong(long M, long mask, long p, long q) { return SbpCore.lineSubLong(M, mask, p, q); }
    public static long lineReflectLong(long M, long mask, long p)     { return SbpCore.lineReflectLong(M, mask, p); }

    public static BigInteger wlineAdd(int bits, BigInteger M, BigInteger a, BigInteger b) { return SbpCore.wlineAdd(bits, M, a, b); }
    public static BigInteger wlineSub(int bits, BigInteger M, BigInteger a, BigInteger b) { return SbpCore.wlineSub(bits, M, a, b); }
    public static BigInteger wlineReflect(int bits, BigInteger M, BigInteger a)           { return SbpCore.wlineReflect(bits, M, a); }

    public static void lineAddIntN(int M, int mask, int[] a, int[] b, int[] out)       { SbpCore.lineAddIntN(M, mask, a, b, out); }
    public static void lineSubIntN(int M, int mask, int[] a, int[] b, int[] out)       { SbpCore.lineSubIntN(M, mask, a, b, out); }
    public static void lineAddLongN(long M, long mask, long[] a, long[] b, long[] out) { SbpCore.lineAddLongN(M, mask, a, b, out); }
    public static void lineSubLongN(long M, long mask, long[] a, long[] b, long[] out) { SbpCore.lineSubLongN(M, mask, a, b, out); }

    public static OpResult unitMul(Format fmt, BigInteger a, BigInteger b)      { return SbpCore.unitMul(fmt, a, b); }
    public static BigInteger unitMulSat(Format fmt, BigInteger a, BigInteger b) { return SbpCore.unitMulSat(fmt, a, b); }
    public static OpResult unitDiv(Format fmt, BigInteger a, BigInteger b)      { return SbpCore.unitDiv(fmt, a, b); }
    public static BigInteger unitDivSat(Format fmt, BigInteger a, BigInteger b) { return SbpCore.unitDivSat(fmt, a, b); }
    public static OpResult unitRecip(Format fmt, BigInteger a)                  { return SbpCore.unitRecip(fmt, a); }
    public static BigInteger unitRecipSat(Format fmt, BigInteger a)             { return SbpCore.unitRecipSat(fmt, a); }

    public static OpResult logOffsetAdd(Format fmt, BigInteger a, BigInteger b)      { return SbpCore.logOffsetAdd(fmt, a, b); }
    public static BigInteger logOffsetAddSat(Format fmt, BigInteger a, BigInteger b) { return SbpCore.logOffsetAddSat(fmt, a, b); }
    public static BigInteger logOffsetNeg(Format fmt, BigInteger a)                  { return SbpCore.logOffsetNeg(fmt, a); }
    public static OpResult logOffsetSub(Format fmt, BigInteger a, BigInteger b)      { return SbpCore.logOffsetSub(fmt, a, b); }
    public static BigInteger logOffsetSubSat(Format fmt, BigInteger a, BigInteger b) { return SbpCore.logOffsetSubSat(fmt, a, b); }

    public static BigInteger rebaseWord(BigInteger M, BigInteger p, Base fromBase, Base toBase) {
        return SbpCore.rebaseWord(M, p, fromBase, toBase);
    }
    public static OpResult overflowRecoverOp(Format fmt, BigInteger M, BigInteger raw, BigInteger lo, BigInteger hi) {
        return SbpCore.overflowRecoverOp(fmt, M, raw, lo, hi);
    }
    public static OpResult overflowRecoverAdd(Format fmt, BigInteger M, BigInteger a, BigInteger b) {
        return SbpCore.overflowRecoverAdd(fmt, M, a, b);
    }
    public static OpResult overflowRecoverSub(Format fmt, BigInteger M, BigInteger a, BigInteger b) {
        return SbpCore.overflowRecoverSub(fmt, M, a, b);
    }

    // =========================================================================
    // LAYER 1: POLAR, GRAY, REBASE, COMPLEX CYLINDERS & IEEE BRIDGE (N01-N08)
    // =========================================================================
    public static BigInteger grayEncode(BigInteger x)                              { return SbpLayer1.grayEncode(x); }
    public static BigInteger grayDecode(BigInteger g)                              { return SbpLayer1.grayDecode(g); }
    public static BigInteger grayLineAdd(BigInteger M, BigInteger ga, BigInteger gb) { return SbpLayer1.grayLineAdd(M, ga, gb); }
    public static BigInteger grayLineSub(BigInteger M, BigInteger ga, BigInteger gb) { return SbpLayer1.grayLineSub(M, ga, gb); }

    public static BigInteger kleinMirror(Format fmt, BigInteger w, boolean flipSign, boolean flipUnit) {
        return SbpLayer1.kleinMirror(fmt, w, flipSign, flipUnit);
    }

    public static BigInteger polarPack(int wr, int wt, BigInteger rho, BigInteger theta) { return SbpLayer1.polarPack(wr, wt, rho, theta); }
    public static PolarCoords polarUnpack(int wr, int wt, BigInteger w)                  { return SbpLayer1.polarUnpack(wr, wt, w); }
    public static BigInteger polarMul(int wr, int wt, BigInteger w1, BigInteger w2)      { return SbpLayer1.polarMul(wr, wt, w1, w2); }
    public static BigInteger polarDiv(int wr, int wt, BigInteger w1, BigInteger w2)      { return SbpLayer1.polarDiv(wr, wt, w1, w2); }
    public static BigInteger polarAdd(int wr, int wt, BigInteger w1, BigInteger w2)      { return SbpLayer1.polarAdd(wr, wt, w1, w2); }
    public static BigInteger polarSub(int wr, int wt, BigInteger w1, BigInteger w2)      { return SbpLayer1.polarSub(wr, wt, w1, w2); }
    public static BigInteger polarConj(int wr, int wt, BigInteger w)                     { return SbpLayer1.polarConj(wr, wt, w); }
    public static BigInteger polarRecip(int wr, int wt, BigInteger w)                    { return SbpLayer1.polarRecip(wr, wt, w); }
    public static BigInteger polarNeg(int wr, int wt, BigInteger w)                      { return SbpLayer1.polarNeg(wr, wt, w); }
    public static BigInteger polarRot90(int wr, int wt, BigInteger w)                    { return SbpLayer1.polarRot90(wr, wt, w); }

    public static BigInteger cxRecip(int wr, int wt, BigInteger w) { return SbpLayer1.cxRecip(wr, wt, w); }
    public static BigInteger cxConj(int wr, int wt, BigInteger w)  { return SbpLayer1.cxConj(wr, wt, w); }
    public static BigInteger cxRad(int wr, int wt, BigInteger w)   { return SbpLayer1.cxRad(wr, wt, w); }
    public static BigInteger cxNeg(int wr, int wt, BigInteger w)   { return SbpLayer1.cxNeg(wr, wt, w); }
    public static BigInteger cxImag(int wr, int wt, BigInteger w)  { return SbpLayer1.cxImag(wr, wt, w); }
    public static BigInteger cxRot90(int wr, int wt, BigInteger w) { return SbpLayer1.cxRot90(wr, wt, w); }

    public static BigInteger convertFormat(Format from, Format to, BigInteger w)       { return SbpIeee.convertFormat(from, to, w); }
    public static BigInteger convertOffsetFormat(Format from, Format to, BigInteger w) { return SbpIeee.convertOffsetFormat(from, to, w); }
    public static double sbpLog10(Format fmt, BigInteger w, double lnBase)             { return SbpIeee.sbpLog10(fmt, w, lnBase); }
    public static double sbpLinearOffset(Format fmt, BigInteger w, double lnBase)      { return SbpIeee.sbpLinearOffset(fmt, w, lnBase); }
    public static double sbpToDouble(Format fmt, BigInteger w, double lnBase)          { return SbpIeee.sbpToDouble(fmt, w, lnBase); }
    public static BigInteger doubleToSbp(Format fmt, double x, double lnBase)          { return SbpIeee.doubleToSbp(fmt, x, lnBase); }
    public static float sbpToFloat(Format fmt, BigInteger w, double lnBase)            { return SbpIeee.sbpToFloat(fmt, w, lnBase); }
    public static BigInteger floatToSbp(Format fmt, float x, double lnBase)            { return SbpIeee.floatToSbp(fmt, x, lnBase); }

    public static BigInteger rebaseCylPack(int wr, int wt, int wb, BigInteger rho, BigInteger theta, BigInteger beta) {
        return SbpLayer1.rebaseCylPack(wr, wt, wb, rho, theta, beta);
    }
    public static RebaseCyl rebaseCylUnpack(int wr, int wt, int wb, BigInteger q) {
        return SbpLayer1.rebaseCylUnpack(wr, wt, wb, q);
    }
    public static int sentinel2Neg(int s) { return SbpLayer1.sentinel2Neg(s); }

    // =========================================================================
    // LAYER 2: ANALYTIC, ARITHMETIC & KUTTAKA MASTER CYLINDER (N09-N26)
    // =========================================================================
    public static DecayOscState decayOscStep(BigInteger mRho, BigInteger nRho, BigInteger nTheta,
                                             BigInteger rho, BigInteger theta, BigInteger dRho, BigInteger dTheta) {
        return SbpLayer2.decayOscStep(mRho, nRho, nTheta, rho, theta, dRho, dTheta);
    }
    public static BigInteger gaussRadialDefect(BigInteger M, BigInteger x) { return SbpLayer2.gaussRadialDefect(M, x); }
    public static long zpowMod(long a, long k, long p)                     { return SbpLayer2.zpowMod(a, k, p); }
    public static int qleg(long p, long n)                                 { return SbpLayer2.qleg(p, n); }
    public static KuttakaResult kuttakaGcd(BigInteger a, BigInteger b)     { return SbpLayer2.kuttakaGcd(a, b); }
    public static KuttakaResult kuttakaGcd(long a, long b)                 { return SbpLayer2.kuttakaGcd(a, b); }
    public static long divisorConvQleg(long p, long n)                     { return SbpLayer2.divisorConvQleg(p, n); }
    public static long vonMangoldtBase(long n)                             { return SbpLayer2.vonMangoldtBase(n); }
    public static long radical(long n)                                     { return SbpLayer2.radical(n); }
    public static BigInteger latticeCovolume2(long a, long b, long c, long d) { return SbpLayer2.latticeCovolume2(a, b, c, d); }
    public static BigInteger modInverse(long a, long m)                    { return SbpLayer2.modInverse(a, m); }
    public static BigInteger affineCocycle(BigInteger M, BigInteger shift, BigInteger p) { return SbpLayer2.affineCocycle(M, shift, p); }
    public static BigInteger eisensteinNorm(long a, long b)                { return SbpLayer2.eisensteinNorm(a, b); }
    public static void fwhtInplace(long[] a)                               { SbpLayer2.fwhtInplace(a); }
    public static BigInteger ideleNormOffset(BigInteger M, long[] localVals) { return SbpLayer2.ideleNormOffset(M, localVals); }

    // =========================================================================
    // LAYER 3: GEOMETRY, SOLVERS, TENSOR & POLYHEDRON CYLINDERS (N27-N33, P03e)
    // =========================================================================
    public static BigInteger rebaseIntegral(BigInteger p0, long[] drives)   { return SbpLayer3.rebaseIntegral(p0, drives); }
    public static HyperbolicPairResult hyperbolicPair(BigInteger M, BigInteger p) { return SbpLayer3.hyperbolicPair(M, p); }
    public static BigInteger ellipticDiscriminant(long a, long b)           { return SbpLayer3.ellipticDiscriminant(a, b); }
    public static FrobChar shtukaFrobChar(long p, long a, long b, long c, long d) { return SbpLayer3.shtukaFrobChar(p, a, b, c, d); }
    public static DualReadingStep dualReadingStep(BigInteger M, BigInteger state, BigInteger target) {
        return SbpLayer3.dualReadingStep(M, state, target);
    }
    public static Tensor2x2Invariants tensor2x2Invariants(long g11, long g12, long g22) {
        return SbpLayer3.tensor2x2Invariants(g11, g12, g22);
    }
    public static BigInteger halfspaceDefect(long[] coeffs, long[] x, long rhs) {
        return SbpLayer3.halfspaceDefect(coeffs, x, rhs);
    }
    public static boolean polyhedronOk(long[][] coeffsList, long[] rhsList, long[] x) {
        return SbpLayer3.polyhedronOk(coeffsList, rhsList, x);
    }
}
