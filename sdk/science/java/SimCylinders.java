// SimCylinders.java — All 10 Two-Reading SBP & Polar Mirror Cylinders (Java 21).
// Matches Coq/Rocq-extracted hardware_specs/sim_cylinders.ml verbatim.
// Zero float, zero double, zero hardcoded bit widths.
// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
public final class SimCylinders {
    public static int emod(int a, int n) { if (n <= 0) return 0; int r = a % n; return r < 0 ? r + n : r; }
    public static int msb(int i, int l) { return 1 << (i + l - 1); }
    public static int one(int i, int l) { return msb(i, l) + (1 << (i + l - 2)); }
    public static int ft(int wt) { return 1 << wt; }
    public static int qt(int wt) { return 1 << (wt - 2); }
    public static int fr(int wr) { return 1 << wr; }

    public static int linAdd(int i, int l, int a, int b) { return a + b - msb(i, l); }
    public static int linSub(int i, int l, int a, int b) { return a - b + msb(i, l); }
    public static int linNeg(int i, int l, int a) { return 2 * msb(i, l) - a; }
    public static int geoMul(int i, int l, int a, int b) { return a + b - one(i, l); }
    public static int geoDiv(int i, int l, int a, int b) { return a - b + one(i, l); }
    public static int geoRec(int i, int l, int a) { return 2 * one(i, l) - a; }
    public static int vadd(int i, int l, int a, int bEff, int cin) { return a + bEff - msb(i, l) + cin; }
    public static int mirrorGap(int i, int l) { return one(i, l) - msb(i, l); }

    public record Pt(int rho, int theta) {}
    public static Pt polarTurn(int wt, int dtheta, Pt p) { return new Pt(p.rho(), emod(p.theta() + dtheta, ft(wt))); }
    public static Pt polarRot90(int wt, Pt p) { return polarTurn(wt, qt(wt), p); }
    public static Pt polarConj(int wt, Pt p) { return new Pt(p.rho(), (ft(wt) - 1) - p.theta()); }
    public static Pt polarNeg(int wt, Pt p) { return new Pt(p.rho(), p.theta() ^ (1 << (wt - 1))); }
    public static Pt polarRad(int wr, Pt p) { return new Pt((fr(wr) - 1) - p.rho(), p.theta()); }

    public record ProtostarCyl(int rho, int temp, Pt b, Pt v, int beta) {}
    public record FusionCyl(int r, int z, Pt b, Pt iota, int beta) {}
    public record KineticsCyl(int a, int b, int c, int beta) {}
    public record GrayScottCyl(int u, int v, int beta) {}
    public record QuantumCyl(Pt psi, int pot) {}
    public record MdCyl(int x, int y, int z, Pt vxy, int vz, int pe, int beta) {}
    public record EqCyl(int ph, int ka, int v, int beta) {}
    public record Af2Cyl(int dist, int beta, Pt phi, Pt psi, Pt omega) {}
    public record FluidCyl(Pt vel, int p, int d, int beta) {}
    public record KerrCyl(int r, int z, Pt orb, Pt spin, int beta) {}

    public static ProtostarCyl pmStep(int i, int l, int wt, int dr, int dt, int db, int dv, ProtostarCyl c) {
        return new ProtostarCyl(linAdd(i, l, c.rho(), dr), linAdd(i, l, c.temp(), dt), polarTurn(wt, db, c.b()), polarTurn(wt, dv, c.v()), c.beta());
    }
    public static FusionCyl flStep(int i, int l, int wt, int dr, int dz, int dth, FusionCyl c) {
        return new FusionCyl(linAdd(i, l, c.r(), dr), linAdd(i, l, c.z(), dz), polarTurn(wt, dth, c.b()), polarTurn(wt, dth, c.iota()), c.beta());
    }
    public static KineticsCyl knStep(int i, int l, int r1, int r2, int r3, KineticsCyl c) {
        return new KineticsCyl(linAdd(i, l, c.a(), linSub(i, l, r3, r1)), linAdd(i, l, c.b(), linSub(i, l, linSub(i, l, r1, r2), r3)), linAdd(i, l, c.c(), r2), c.beta());
    }
    public static GrayScottCyl gsStep(int i, int l, int du, int dv, GrayScottCyl c) {
        return new GrayScottCyl(linAdd(i, l, c.u(), du), linAdd(i, l, c.v(), dv), c.beta());
    }
    public static int gsReactUvv(int i, int l, GrayScottCyl c) {
        return geoMul(i, l, c.u(), geoMul(i, l, c.v(), c.v()));
    }
    public static QuantumCyl qmPhaseStep(int wt, int dphase, QuantumCyl c) {
        return new QuantumCyl(polarTurn(wt, dphase, c.psi()), c.pot());
    }
    public static MdCyl mdStep(int i, int l, int wt, int dx, int dy, int dz, int dth, int dvz, int dpe, MdCyl c) {
        return new MdCyl(linAdd(i, l, c.x(), dx), linAdd(i, l, c.y(), dy), linAdd(i, l, c.z(), dz), polarTurn(wt, dth, c.vxy()), linAdd(i, l, c.vz(), dvz), linAdd(i, l, c.pe(), dpe), c.beta());
    }
    public static EqCyl eqMmStep(int i, int l, int vmax, int s, int km, EqCyl c) {
        int den = linAdd(i, l, km, s);
        int num = geoMul(i, l, vmax, s);
        return new EqCyl(c.ph(), c.ka(), geoDiv(i, l, num, den), c.beta());
    }
    public static Af2Cyl af2Rotate(int wt, int dphi, int dpsi, int dom, Af2Cyl c) {
        return new Af2Cyl(c.dist(), c.beta(), polarTurn(wt, dphi, c.phi()), polarTurn(wt, dpsi, c.psi()), polarTurn(wt, dom, c.omega()));
    }
    public static FluidCyl ffStep(int i, int l, int wt, int swirl, int dp, int dd, FluidCyl c) {
        return new FluidCyl(polarTurn(wt, swirl, c.vel()), linAdd(i, l, c.p(), dp), linAdd(i, l, c.d(), dd), c.beta());
    }
    public static KerrCyl kbStep(int i, int l, int wt, int dr, int dz, int dth, int fd, KerrCyl c) {
        return new KerrCyl(linAdd(i, l, c.r(), dr), linAdd(i, l, c.z(), dz), polarTurn(wt, dth + fd, c.orb()), c.spin(), c.beta());
    }
}
