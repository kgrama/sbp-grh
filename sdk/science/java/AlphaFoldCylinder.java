// AlphaFoldCylinder.java — Packed SBP16 & Polar16(8:8) AlphaFold Cylinder (Java 21)
public final class AlphaFoldCylinder {
    public static final int SBP16_MSB = 0x8000, SBP16_ONE = 0xC000, SBP16_Q = 0x1000, SBP16_MASK = 0xFFFF;
    public static final int P16_R_MID = 128, P16_R_MAX = 255, P16_R_HALF = 128, P16_T_MOD = 256;

    public record Res(int word, int beta) {}
    public record WordCyl(int dist, int beta, int phi, int psi, int omega, int[] hist) {}

    private static Res rebase(int raw, int minW, int maxW, int stride) {
        int b = 0;
        while (raw > maxW) { raw -= stride; b++; }
        while (raw < minW) { raw += stride; b--; }
        return new Res(raw & 0xFFFF, b);
    }
    public static Res sbp16Mul(int a, int b) { return rebase(a + b - SBP16_ONE, SBP16_MSB, SBP16_MASK, SBP16_Q); }
    public static int sbp16Neg(int a) { return ((2 * SBP16_MSB - 1) - a) & SBP16_MASK; }
    public static Res sbp16Add(int a, int b) {
        int da = a >= SBP16_MSB ? (a - SBP16_MSB) : -(SBP16_MSB - 1 - a);
        int db = b >= SBP16_MSB ? (b - SBP16_MSB) : -(SBP16_MSB - 1 - b);
        int s = da + db;
        return rebase(s >= 0 ? SBP16_MSB + s : (SBP16_MSB - 1) + s, 0, SBP16_MASK, SBP16_MSB);
    }
    public static Res sbp16Sub(int a, int b) { return sbp16Add(a, sbp16Neg(b)); }
    public static int[] histShift(int m, int[] h) {
        int[] o = new int[h.length];
        for (int i = 0; i < h.length; i++) o[i] = sbp16Sub(h[i], m).word();
        return o;
    }
    public static int histSum(int[] h) {
        int acc = SBP16_MSB;
        for (int i = h.length - 1; i >= 0; i--) acc = sbp16Add(h[i], acc).word();
        return acc;
    }
    public static int p16Pack(int r, int t) { return ((Math.floorMod(r, 256) << 8) | Math.floorMod(t, 256)) & 0xFFFF; }
    public static int p16Rho(int w) { return (w >>> 8) & 0xFF; }
    public static int p16Theta(int w) { return w & 0xFF; }
    public static Res p16Mul(int a, int b) {
        Res rr = rebase(p16Rho(a) + p16Rho(b) - P16_R_MID, 0, P16_R_MAX, P16_R_HALF);
        return new Res(p16Pack(rr.word(), Math.floorMod(p16Theta(a) + p16Theta(b), P16_T_MOD)), rr.beta());
    }
    public static WordCyl intercept(int d, int b, int phi, int psi, int om, int[] h) { return new WordCyl(d, b, phi, psi, om, h); }
    public static WordCyl rotate(int dp, int dq, int dw, WordCyl c) {
        return new WordCyl(c.dist(), c.beta(),
                p16Mul(c.phi(), p16Pack(P16_R_MID, dp)).word(),
                p16Mul(c.psi(), p16Pack(P16_R_MID, dq)).word(),
                p16Mul(c.omega(), p16Pack(P16_R_MID, dw)).word(), c.hist());
    }
    public static WordCyl rebaseCyl(int sc, int m, WordCyl c) {
        Res dr = sbp16Mul(c.dist(), sc);
        return new WordCyl(dr.word(), c.beta() + dr.beta(), c.phi(), c.psi(), c.omega(), histShift(m, c.hist()));
    }

    public static void main(String[] args) {
        var c = intercept(0xC100, 0, p16Pack(140, 40), p16Pack(130, -60), p16Pack(128, 128), new int[] { 0x8010, 0x8020, 0x8018, 0x8008 });
        var r = rotate(10, -5, 0, c);
        var b = rebaseCyl(0xC080, 0x8004, r);
        if (b.dist() != 0xC180 || b.beta() != 0 || b.phi() != 0x8C32 || b.psi() != 0x82BF || b.omega() != 0x8080 || histSum(b.hist()) != 0x8040)
            throw new AssertionError("parity mismatch");
        System.out.printf("PASS: Java 21 SBP16+Polar16 (dist=0x%04X beta=%d phi=0x%04X psi=0x%04X om=0x%04X hsum=0x%04X)%n",
                b.dist(), b.beta(), b.phi(), b.psi(), b.omega(), histSum(b.hist()));
    }
}
