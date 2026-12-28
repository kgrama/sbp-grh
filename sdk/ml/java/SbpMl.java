// SbpMl.java — Pure 32-bit int SBP-ML SDK (zero long/float/double, zero LUTs)
// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
public final class SbpMl {
    public static final int P8_44_R_MID = 8, P8_44_R_MAX = 15, P8_44_R_HALF = 8, P8_44_T_MASK = 0x0F;
    public static final int P8_71_R_MID = 64, P8_71_R_MAX = 127, P8_71_R_HALF = 64;
    public static final int P16_88_R_MID = 128, P16_88_R_MAX = 255, P16_88_R_HALF = 128, P16_88_T_MASK = 0xFF;
    public static final int SBP16_MSB = 0x8000, SBP16_ONE = 0xC000, SBP16_Q = 0x1000, SBP16_MASK = 0xFFFF;

    public static final class AdamWState {
        public int w, m, v, betaW, betaM, betaV;
        public AdamWState(int w, int m, int v) { this.w = w; this.m = m; this.v = v; }
    }

    public static int p8_44Pack(int r, int t) { return (((r & 0x0F) << 4) | (t & 0x0F)) & 0xFF; }
    public static int p8_44Rho(int w) { return (w >>> 4) & 0x0F; }
    public static int p8_44Theta(int w) { return w & 0x0F; }
    public static int p8_71Pack(int s, int r) { return r == 0 ? 0 : ((((s & 1) << 7) | (r & 0x7F)) & 0xFF); }
    public static int p8_71Sign(int w) { return (w >>> 7) & 1; }
    public static int p8_71Rho(int w) { return w & 0x7F; }
    public static int p16_88Pack(int r, int t) { return (((r & 0xFF) << 8) | (t & 0xFF)) & 0xFFFF; }
    public static int p16_88Rho(int w) { return (w >>> 8) & 0xFF; }
    public static int p16_88Theta(int w) { return w & 0xFF; }

    private static int rebase(int raw, int minW, int maxW, int stride, int[] beta, int bi) {
        int b = 0;
        while (raw > maxW) { raw -= stride; b++; }
        while (raw < minW) { raw += stride; b--; }
        if (beta != null) beta[bi] += b;
        return raw;
    }

    public static int p8_44Mul(int a, int b, int[] beta) {
        int r = rebase(p8_44Rho(a) + p8_44Rho(b) - P8_44_R_MID, 0, P8_44_R_MAX, P8_44_R_HALF, beta, 0);
        return p8_44Pack(r, (p8_44Theta(a) + p8_44Theta(b)) & P8_44_T_MASK);
    }
    public static int p8_44Div(int a, int b, int[] beta) {
        int r = rebase(p8_44Rho(a) - p8_44Rho(b) + P8_44_R_MID, 0, P8_44_R_MAX, P8_44_R_HALF, beta, 0);
        return p8_44Pack(r, (p8_44Theta(a) - p8_44Theta(b)) & P8_44_T_MASK);
    }
    public static int p16_88Rot90(int a) { return p16_88Pack(p16_88Rho(a), (p16_88Theta(a) + 64) & P16_88_T_MASK); }

    public static int p8_71Neg(int a) { return a == 0 ? 0 : (a ^ 0x80) & 0xFF; }
    public static int p8_71Mul(int a, int b, int[] beta, int bi) {
        if (a == 0 || b == 0) return 0;
        int r = rebase(p8_71Rho(a) + p8_71Rho(b) - P8_71_R_MID, 1, P8_71_R_MAX, P8_71_R_HALF, beta, bi);
        return p8_71Pack(p8_71Sign(a) ^ p8_71Sign(b), r);
    }
    public static int p8_71Div(int a, int b, int[] beta, int bi) {
        if (a == 0 || b == 0) return 0;
        int r = rebase(p8_71Rho(a) - p8_71Rho(b) + P8_71_R_MID, 1, P8_71_R_MAX, P8_71_R_HALF, beta, bi);
        return p8_71Pack(p8_71Sign(a) ^ p8_71Sign(b), r);
    }
    public static int p8_71Add(int a, int b, int[] beta, int bi) {
        if (a == 0) return b;
        if (b == 0) return a;
        int da = p8_71Rho(a) - P8_71_R_MID;
        int db = p8_71Rho(b) - P8_71_R_MID;
        if (p8_71Sign(a) != 0) da = -da;
        if (p8_71Sign(b) != 0) db = -db;
        int sum = da + db;
        int s = sum < 0 ? 1 : 0;
        int mag = sum < 0 ? -sum : sum;
        int r = rebase(P8_71_R_MID + mag, 1, P8_71_R_MAX, P8_71_R_HALF, beta, bi);
        return p8_71Pack(s, r);
    }
    public static int p8_71Sub(int a, int b, int[] beta, int bi) { return p8_71Add(a, p8_71Neg(b), beta, bi); }
    public static int p8_71Sqrt(int a) {
        if (a == 0) return 0;
        int r = P8_71_R_MID + ((p8_71Rho(a) - P8_71_R_MID) >> 1);
        return p8_71Pack(0, r == 0 ? 1 : r);
    }

    public static int sbp16Mul(int a, int b, int[] beta, int bi) {
        return rebase(a + b - SBP16_ONE, SBP16_MSB, SBP16_MASK, SBP16_Q, beta, bi) & SBP16_MASK;
    }
    public static int sbp16Div(int a, int b, int[] beta, int bi) {
        return rebase(a - b + SBP16_ONE, SBP16_MSB, SBP16_MASK, SBP16_Q, beta, bi) & SBP16_MASK;
    }
    public static int sbp16Add(int a, int b, int[] beta, int bi) {
        int da = a >= SBP16_MSB ? (a - SBP16_MSB) : -(SBP16_MSB - 1 - a);
        int db = b >= SBP16_MSB ? (b - SBP16_MSB) : -(SBP16_MSB - 1 - b);
        int sum = da + db;
        int raw = sum >= 0 ? SBP16_MSB + sum : (SBP16_MSB - 1) + sum;
        return rebase(raw, 0, SBP16_MASK, SBP16_MSB, beta, bi) & SBP16_MASK;
    }
    public static int sbp16Sub(int a, int b, int[] beta, int bi) {
        int nb = ((2 * SBP16_MSB - 1) - b) & SBP16_MASK;
        return sbp16Add(a, nb, beta, bi);
    }
    public static int sbp16Sqrt(int a) { return (SBP16_ONE + ((a - SBP16_ONE) >> 1)) & SBP16_MASK; }

    public static void adamwStepP8_71(AdamWState st, int g, int b1, int omb1, int b2, int omb2, int lr, int wd, int eps) {
        int[] bs = { st.betaW, st.betaM, st.betaV };
        int g2 = p8_71Mul(g, g, bs, 2);
        st.m = p8_71Add(p8_71Mul(b1, st.m, bs, 1), p8_71Mul(omb1, g, bs, 1), bs, 1);
        st.v = p8_71Add(p8_71Mul(b2, st.v, bs, 2), p8_71Mul(omb2, g2, bs, 2), bs, 2);
        int den = p8_71Add(p8_71Sqrt(st.v), eps, bs, 2);
        int step = p8_71Div(st.m, den, bs, 0);
        st.w = p8_71Sub(p8_71Mul(wd, st.w, bs, 0), p8_71Mul(lr, step, bs, 0), bs, 0);
        st.betaW = bs[0]; st.betaM = bs[1]; st.betaV = bs[2];
    }

    public static void adamwStepSbp16(AdamWState st, int g, int b1, int omb1, int b2, int omb2, int lr, int wd, int eps) {
        int[] bs = { st.betaW, st.betaM, st.betaV };
        int g2 = sbp16Mul(g, g, bs, 2);
        st.m = sbp16Add(sbp16Mul(b1, st.m, bs, 1), sbp16Mul(omb1, g, bs, 1), bs, 1);
        st.v = sbp16Add(sbp16Mul(b2, st.v, bs, 2), sbp16Mul(omb2, g2, bs, 2), bs, 2);
        int den = sbp16Add(sbp16Sqrt(st.v), eps, bs, 2);
        int step = sbp16Div(st.m, den, bs, 0);
        st.w = sbp16Sub(sbp16Mul(wd, st.w, bs, 0), sbp16Mul(lr, step, bs, 0), bs, 0);
        st.betaW = bs[0]; st.betaM = bs[1]; st.betaV = bs[2];
    }

    public static void main(String[] args) {
        int[] b = { 0 };
        int a = p8_44Pack(10, 3), c = p8_44Pack(9, 5);
        if (p8_44Div(p8_44Mul(a, c, b), c, b) != a || b[0] != 0) throw new AssertionError("p8_44 round-trip");
        if (p16_88Rho(p16_88Rot90(p16_88Pack(160, 37))) != 160) throw new AssertionError("p16_88 rot90");
        int sq = SBP16_ONE + 200;
        int rt = sbp16Sqrt(sq);
        if (sbp16Mul(rt, rt, b, 0) != sq) throw new AssertionError("sbp16 sqrt^2");

        AdamWState st71 = new AdamWState(p8_71Pack(0, 64), p8_71Pack(0, 64), p8_71Pack(0, 56));
        AdamWState sts16 = new AdamWState(SBP16_ONE, SBP16_MSB, SBP16_MSB + 10);
        for (int t = 0; t < 500; t++) {
            adamwStepP8_71(st71, p8_71Pack(0, 60), p8_71Pack(0, 63), p8_71Pack(0, 56),
                           p8_71Pack(0, 64), p8_71Pack(0, 50), p8_71Pack(0, 56), p8_71Pack(0, 63), p8_71Pack(0, 40));
            adamwStepSbp16(sts16, SBP16_ONE - 64, SBP16_ONE - 16, SBP16_ONE - 256,
                           SBP16_ONE - 4, SBP16_ONE - 512, SBP16_ONE - 256, SBP16_ONE - 8, SBP16_ONE - 1024);
        }
        if (st71.w != 0xCE || st71.betaW != 49 || st71.betaM != 85 || st71.betaV != 172) throw new AssertionError("p8_71 adamw");
        if (sts16.w != 0x2E02 || sts16.betaW != -1919 || sts16.betaM != 243 || sts16.betaV != 461) throw new AssertionError("sbp16 adamw");
        System.out.println("PASS: Java 21 SbpMl (exact parity with C)");
    }
}
