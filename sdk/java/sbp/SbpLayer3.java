package sbp;

import java.math.BigInteger;

/**
 * Layer 3: Geometry, Solvers, Tensor & Polyhedron Cylinders (N27-N33, P03e).
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
final class SbpLayer3 {
    private SbpLayer3() {}

    static BigInteger rebaseIntegral(BigInteger p0, long[] drives) {
        return SbpCore.lineIntegrate(p0, SbpCore.lineSum(drives));
    }

    static Sbp.HyperbolicPairResult hyperbolicPair(BigInteger M, BigInteger p) {
        BigInteger ref = SbpCore.lineReflect(M, p);
        return new Sbp.HyperbolicPairResult(p, ref, SbpCore.lineAdd(M, p, ref));
    }

    static BigInteger ellipticDiscriminant(long a, long b) {
        BigInteger A = BigInteger.valueOf(a), B = BigInteger.valueOf(b);
        BigInteger term = BigInteger.valueOf(4).multiply(A).multiply(A).multiply(A)
            .add(BigInteger.valueOf(27).multiply(B).multiply(B));
        return BigInteger.valueOf(-16).multiply(term);
    }

    static Sbp.FrobChar shtukaFrobChar(long p, long a, long b, long c, long d) {
        BigInteger P = BigInteger.valueOf(p);
        BigInteger tr = SbpCore.modEuc(BigInteger.valueOf(a).add(BigInteger.valueOf(d)), P);
        BigInteger dt = SbpCore.modEuc(BigInteger.valueOf(a).multiply(BigInteger.valueOf(d))
            .subtract(BigInteger.valueOf(b).multiply(BigInteger.valueOf(c))), P);
        return new Sbp.FrobChar(tr.longValue(), dt.longValue());
    }

    static Sbp.DualReadingStep dualReadingStep(BigInteger M, BigInteger state, BigInteger target) {
        BigInteger res = SbpCore.lineSub(M, target, state);
        return new Sbp.DualReadingStep(SbpCore.lineAdd(M, state, res), res);
    }

    static Sbp.Tensor2x2Invariants tensor2x2Invariants(long g11, long g12, long g22) {
        BigInteger a = BigInteger.valueOf(g11), b = BigInteger.valueOf(g12), c = BigInteger.valueOf(g22);
        return new Sbp.Tensor2x2Invariants(a.add(c), a.multiply(c).subtract(b.multiply(b)), a.subtract(c), b);
    }

    static BigInteger halfspaceDefect(long[] coeffs, long[] x, long rhs) {
        BigInteger dot = BigInteger.ZERO;
        for (int i = 0; i < coeffs.length; i++) {
            dot = dot.add(BigInteger.valueOf(coeffs[i]).multiply(BigInteger.valueOf(x[i])));
        }
        BigInteger diff = dot.subtract(BigInteger.valueOf(rhs));
        return diff.signum() > 0 ? diff : BigInteger.ZERO;
    }

    static boolean polyhedronOk(long[][] coeffsList, long[] rhsList, long[] x) {
        for (int i = 0; i < coeffsList.length; i++) {
            if (halfspaceDefect(coeffsList[i], x, rhsList[i]).signum() != 0) return false;
        }
        return true;
    }
}
