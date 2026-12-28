// TwoReadings.java — Core P00F_TwoReadings & P00J_PolarMirrorCylinder API (Java 21).
// Zero float, zero double, zero hardcoded bit widths.
// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
package sbp;

public final class TwoReadings {
    public static int emod(int a, int n) { if (n <= 0) return 0; int r = a % n; return r < 0 ? r + n : r; }
    public static int msb(int i, int l) { return 1 << (i + l - 1); }
    public static int one(int i, int l) { return msb(i, l) + (1 << (i + l - 2)); }
    public static int mirrorGap(int i, int l) { return one(i, l) - msb(i, l); }

    public static int sadd(int i, int l, int a, int b) { return a + b - msb(i, l); }
    public static int ssub(int i, int l, int a, int b) { return a - b + msb(i, l); }
    public static int linNeg(int i, int l, int a) { return 2 * msb(i, l) - a; }
    public static int madd(int i, int l, int a, int b) { return a + b - one(i, l); }
    public static int msub(int i, int l, int a, int b) { return a - b + one(i, l); }
    public static int geoRec(int i, int l, int a) { return 2 * one(i, l) - a; }
    public static int vadd(int i, int l, int a, int bEff, int cin) { return a + bEff - msb(i, l) + cin; }
    public static int geoHalveK(int i, int l, int a, int k) { int o = one(i, l); return o + ((a - o) >> k); }
    public static int geoSquareK(int i, int l, int a, int k) { int o = one(i, l); return o + ((a - o) << k); }
    public static int saddHS(int i, int l, int a, int b, int k) {
        return geoSquareK(i, l, madd(i, l, geoHalveK(i, l, a, k), geoHalveK(i, l, b, k)), k);
    }

    public record Pt(int rho, int theta) {}
    public static int ft(int wt) { return 1 << wt; }
    public static int qt(int wt) { return 1 << (wt - 2); }
    public static int fr(int wr) { return 1 << wr; }
    public static Pt polarTurn(int wt, int dth, Pt p) { return new Pt(p.rho(), emod(p.theta() + dth, ft(wt))); }
    public static Pt polarRot90(int wt, Pt p) { return polarTurn(wt, qt(wt), p); }
    public static Pt polarConj(int wt, Pt p) { return new Pt(p.rho(), (ft(wt) - 1) - p.theta()); }
    public static Pt polarNeg(int wt, Pt p) { return new Pt(p.rho(), p.theta() ^ (1 << (wt - 1))); }
    public static Pt polarRad(int wr, Pt p) { return new Pt((fr(wr) - 1) - p.rho(), p.theta()); }
}
