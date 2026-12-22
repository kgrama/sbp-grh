package sbp;

import java.math.BigInteger;

/**
 * Layer 2: Analytic, Arithmetic & Kuttaka Master Cylinder (N09-N26).
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
final class SbpLayer2 {
    private SbpLayer2() {}

    static Sbp.DecayOscState decayOscStep(BigInteger mRho, BigInteger nRho, BigInteger nTheta,
                                          BigInteger rho, BigInteger theta, BigInteger dRho, BigInteger dTheta) {
        return new Sbp.DecayOscState(
            SbpCore.lineSubMod(mRho, nRho, rho, dRho),
            SbpCore.lineAddMod(BigInteger.ZERO, nTheta, theta, dTheta)
        );
    }

    static BigInteger gaussRadialDefect(BigInteger M, BigInteger x) {
        BigInteger d = x.subtract(M);
        return d.multiply(d);
    }

    static long zpowMod(long a, long k, long p) {
        return BigInteger.valueOf(a).modPow(BigInteger.valueOf(k), BigInteger.valueOf(p)).longValue();
    }

    static int qleg(long p, long n) {
        long r = Math.floorMod(n, p);
        if (r == 0) return 0;
        return zpowMod(r, (p - 1) / 2, p) == 1 ? 1 : -1;
    }

    static Sbp.KuttakaResult kuttakaGcd(BigInteger a, BigInteger b) {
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
        return new Sbp.KuttakaResult(r0, s0, t0);
    }

    static Sbp.KuttakaResult kuttakaGcd(long a, long b) {
        return kuttakaGcd(BigInteger.valueOf(a), BigInteger.valueOf(b));
    }

    static long divisorConvQleg(long p, long n) {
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

    static long vonMangoldtBase(long n) {
        if (n <= 1) return 1;
        for (long d = 2; d <= n / d; d++) {
            if (n % d == 0) {
                while (n % d == 0) n /= d;
                return n == 1 ? d : 1;
            }
        }
        return n;
    }

    static long radical(long n) {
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

    static BigInteger latticeCovolume2(long a, long b, long c, long d) {
        return BigInteger.valueOf(a).multiply(BigInteger.valueOf(d))
            .subtract(BigInteger.valueOf(b).multiply(BigInteger.valueOf(c))).abs();
    }

    static BigInteger modInverse(long a, long m) {
        BigInteger M = BigInteger.valueOf(m);
        Sbp.KuttakaResult kg = kuttakaGcd(a, m);
        if (!kg.gcd().equals(BigInteger.ONE)) return null;
        return SbpCore.modEuc(kg.x(), M);
    }

    static BigInteger affineCocycle(BigInteger M, BigInteger shift, BigInteger p) {
        return SbpCore.lineAdd(M, p, shift);
    }

    static BigInteger eisensteinNorm(long a, long b) {
        BigInteger A = BigInteger.valueOf(a), B = BigInteger.valueOf(b);
        return A.multiply(A).subtract(A.multiply(B)).add(B.multiply(B));
    }

    static void fwhtInplace(long[] a) {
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

    static BigInteger ideleNormOffset(BigInteger M, long[] localVals) {
        BigInteger acc = M;
        for (long v : localVals) acc = SbpCore.lineAdd(M, acc, BigInteger.valueOf(v));
        return acc;
    }
}
