import assert from "node:assert/strict";
import * as ml from "./sbp_ml.js";

const b = { beta: 0 };
const a = ml.p8_44Pack(10, 3), c = ml.p8_44Pack(9, 5);
assert.equal(ml.p8_44Div(ml.p8_44Mul(a, c, b), c, b), a);
assert.equal(b.beta, 0);
assert.equal(ml.p16_88Rho(ml.p16_88Rot90(ml.p16_88Pack(160, 37))), 160);
const sq = ml.SBP16_ONE + 200;
const rt = ml.sbp16Sqrt(sq);
assert.equal(ml.sbp16Mul(rt, rt, b, "beta"), sq);

const st71 = { w: ml.p8_71Pack(0, 64), m: ml.p8_71Pack(0, 64), v: ml.p8_71Pack(0, 56), betaW: 0, betaM: 0, betaV: 0 };
const sts16 = { w: ml.SBP16_ONE, m: ml.SBP16_MSB, v: ml.SBP16_MSB + 10, betaW: 0, betaM: 0, betaV: 0 };
for (let t = 0; t < 500; t++) {
  ml.adamwStepP8_71(st71, ml.p8_71Pack(0, 60), ml.p8_71Pack(0, 63), ml.p8_71Pack(0, 56),
                    ml.p8_71Pack(0, 64), ml.p8_71Pack(0, 50), ml.p8_71Pack(0, 56), ml.p8_71Pack(0, 63), ml.p8_71Pack(0, 40));
  ml.adamwStepSbp16(sts16, ml.SBP16_ONE - 64, ml.SBP16_ONE - 16, ml.SBP16_ONE - 256,
                    ml.SBP16_ONE - 4, ml.SBP16_ONE - 512, ml.SBP16_ONE - 256, ml.SBP16_ONE - 8, ml.SBP16_ONE - 1024);
}
assert.deepEqual([st71.w, st71.betaW, st71.betaM, st71.betaV], [0xCE, 49, 85, 172]);
assert.deepEqual([sts16.w, sts16.betaW, sts16.betaM, sts16.betaV], [0x2E02, -1919, 243, 461]);
console.log("PASS: JS ES module sbp_ml (exact parity with C)");
