/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
import sbp.Sbp;
import java.math.BigInteger;
import java.util.Arrays;

public class TestSbp {
    private static void check(boolean cond, String msg) {
        if (!cond) throw new AssertionError("FAIL: " + msg);
    }

    public static void main(String[] args) {
        String[] expOneHex = { "C", "30", "C0", "C000", "C0000000", "C00000000000", "C000000000000000" };
        Sbp.Preset[] presets = Sbp.Preset.values();
        for (int i = 0; i < presets.length; i++) {
            Sbp.Format f = new Sbp.Format(presets[i], Sbp.Base.GENERIC);
            check(f.one.equals(new BigInteger(expOneHex[i], 16)), presets[i].name + " one anchor");
            check(f.sbpNeg(f.zero).equals(f.zero), "neg(0)=0");
            check(f.sbpNeg(f.nan).equals(f.nan), "neg(NaN)=NaN");
            check(f.sbpNeg(f.one).equals(f.negOne), "neg(1)=-1");
            check(f.sbpNeg(f.negOne).equals(f.one), "neg(-1)=1");

            BigInteger a = f.packWord(f.half.add(f.quarter), BigInteger.ONE);
            BigInteger b = f.packWord(f.half.add(f.quarter), BigInteger.TWO);
            BigInteger prod = f.unitMul(a, b);
            check(f.unitDiv(prod, b).equals(a), "unitMul/Div cancel");
            check(f.unitRecip(f.unitRecip(a)).equals(a), "unitRecip involutive");

            BigInteger sum = f.logOffsetAdd(a, b);
            check(f.logOffsetSub(sum, b).equals(a), "logOffsetAdd/Sub cancel");
            check(f.logOffsetNeg(f.logOffsetNeg(a)).equals(a), "logOffsetNeg involutive");
        }

        check(Sbp.lineAdd(BigInteger.valueOf(192), BigInteger.valueOf(195), BigInteger.valueOf(200)).equals(BigInteger.valueOf(203)), "lineAdd");
        check(Sbp.lineSub(BigInteger.valueOf(192), BigInteger.valueOf(203), BigInteger.valueOf(200)).equals(BigInteger.valueOf(195)), "lineSub");
        check(Sbp.lineReflect(BigInteger.valueOf(192), BigInteger.valueOf(200)).equals(BigInteger.valueOf(184)), "lineReflect");
        BigInteger gx = new BigInteger("123456789ABCDEF0", 16);
        check(Sbp.grayDecode(Sbp.grayEncode(gx)).equals(gx), "gray bijection");

        BigInteger p1 = Sbp.polarPack(8, 8, BigInteger.valueOf(130), BigInteger.valueOf(40));
        BigInteger p2 = Sbp.polarPack(8, 8, BigInteger.valueOf(132), BigInteger.valueOf(25));
        BigInteger pm = Sbp.polarMul(8, 8, p1, p2);
        check(Sbp.polarDiv(8, 8, pm, p2).equals(p1), "polar mul/div");

        check(Sbp.qleg(7, 2) == 1 && Sbp.qleg(7, 3) == -1 && Sbp.qleg(7, 14) == 0, "qleg");
        long[] kg = Sbp.kuttakaGcd(252, 105);
        check(kg[0] == 21 && 252 * kg[1] + 105 * kg[2] == 21, "kuttaka");
        check(Sbp.divisorConvQleg(7, 9) == 1, "divisorConvQleg");
        check(Sbp.vonMangoldtBase(27) == 3 && Sbp.vonMangoldtBase(12) == 1, "vonMangoldt");
        check(Sbp.radical(72) == 6, "radical");
        check(Sbp.latticeCovolume2(3, 1, 2, 5) == 13, "covolume");
        check(Sbp.eisensteinNorm(3, 2) == 7, "eisenstein");
        long[] w = { 1, 2, 3, 4 };
        Sbp.fwhtInplace(w);
        check(Arrays.equals(w, new long[] { 10, -2, -4, 0 }), "fwht");
        check(Sbp.rebaseIntegral(BigInteger.valueOf(100), new long[] { 1, 2, 3, 4 }).equals(BigInteger.valueOf(110)), "rebaseIntegral");
        check(Sbp.ellipticDiscriminant(-1, 0) == 64, "ellipticDiscriminant");
        check(Arrays.equals(Sbp.shtukaFrobChar(7, 2, 3, 1, 5), new long[] { 0, 0 }), "shtuka");
        check(Arrays.equals(Sbp.tensor2x2Invariants(5, 2, 3), new long[] { 8, 11, 2, 2 }), "tensor2x2");
        check(Sbp.halfspaceDefect(new long[] { 1, 2 }, new long[] { 3, 4 }, 10) == 1, "halfspace");

        System.out.println("Java SDK: all unit tests PASSED");
    }
}
