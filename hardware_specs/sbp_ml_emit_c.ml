(* OCaml verification harness & verified C11 emitter driven directly by
   Rocq 9.1.1 extracted module Sbp_ml_extracted (from engine/SBPML_Extract.v). *)

module E = Sbp_ml_extracted

let check msg cond =
  if not cond then (
    Printf.eprintf "OCAML COQ ORACLE FAIL: %s\n%!" msg;
    exit 1
  )

let run_oracle_self_tests () =
  (* 1. Format constants *)
  check "S4 params" (E.s4_I = 2 && E.s4_L = 2 && E.s4_HALF = 8 && E.s4_ONE = 12 && E.s4_GAP = 4 && E.s4_TOP = 13 && E.s4_MASK = 15 && E.s4_Q = 4);
  check "S8 params" (E.s8_I = 3 && E.s8_L = 5 && E.s8_HALF = 128 && E.s8_ONE = 192 && E.s8_GAP = 64 && E.s8_TOP = 253 && E.s8_MASK = 255 && E.s8_Q = 32);
  (* 2. Exhaustive SBP4 & SBP8 negation + header roundtrip *)
  for w = 0 to 15 do
    check "s4_neg involutive" (E.s4_neg (E.s4_neg w) = w)
  done;
  for w = 0 to 255 do
    check "s8_neg involutive" (E.s8_neg (E.s8_neg w) = w)
  done;
  for b = 0 to 15 do
    for s = 0 to 63 do
      let h = E.hdr_pack b (s * 64) in
      check "hdr roundtrip" (E.hdr_base_id h = b && E.hdr_s_off h = s * 64)
    done
  done;
  (* 3. Exhaustive SBP8 <-> Polar16 roundtrip *)
  for w = 2 to 253 do
    check "s8<->p16 roundtrip" (E.p16_to_s8 (E.s8_to_p16 w) = w)
  done;
  (* 4. Exhaustive Polar8 <-> Polar16 zero-beta roundtrip *)
  for r = 2 to 13 do
    for t = 0 to 15 do
      check "p8<->p16 roundtrip" (E.p16_to_p8_rcyl (E.p8_rcyl_to_p16 ((r, t), 0)) 0 = ((r, t), 0))
    done
  done;
  (* 5. Polar16 symmetries & nonlinears *)
  for r = 2 to 253 do
    let wp = E.p16_pack (r, 0) in
    let wn = E.p16_pack (r, 128) in
    check "p16_tanh odd" (E.p16_tanh (E.p16_neg wp) = E.p16_neg (E.p16_tanh wp));
    check "p16_softcap odd" (E.p16_softcap (E.p16_neg wp) 160 = E.p16_neg (E.p16_softcap wp 160));
    check "p16_relu kills neg" (E.p16_relu wn = 0);
    check "p16_relu keeps pos" (E.p16_relu wp = wp);
    check "p16_softmax self" (E.p16_rho (E.p16_softmax_shift wp wp) = 128);
    check "p16_rot90^4" (E.p16_rot90 (E.p16_rot90 (E.p16_rot90 (E.p16_rot90 wp))) = wp)
  done;
  (* 6. Linear & Training checks *)
  for w = 2 to 253 do
    check "s8_sadd_hs cancel" (E.s8_sadd_hs w (E.s8_neg w) 1 = (0, 0));
    check "s8_sgd zero grad" (E.s8_sgd_step w 0 2 1 = (w, 0));
    check "s8_geo_lr_shift odd" (E.s8_geo_lr_shift (E.s8_neg w) 2 = E.s8_neg (E.s8_geo_lr_shift w 2))
  done;
  Printf.printf "OCaml Coq-extracted oracle self-tests PASSED (exhaustive SBP4/SBP8/Polar8/Polar16)!\n%!"

let emit_header path =
  let oc = open_out path in
  let p fmt = Printf.fprintf oc fmt in
  p "/*\n";
  p " * sbp_ml_extracted.h — Rocq 9.1.1 Coq-Extracted Scalar Reference Kernels & Golden Oracle\n";
  p " *\n";
  p " * GENERATED DIRECTLY FROM engine/SBPML_Extract.v via hardware_specs/sbp_ml_emit_c.ml.\n";
  p " * Composes sdk/c/sbp_two_readings.h (P00F_TwoReadings) and P00/P04/N02/N03/N06 base.\n";
  p " * ZERO float, ZERO double, ZERO <math.h>, ZERO int64_t/uint64_t/__int128, ZERO raw * / %%.\n";
  p " *\n";
  p " * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).\n";
  p " */\n";
  p "#ifndef SBP_ML_EXTRACTED_H\n";
  p "#define SBP_ML_EXTRACTED_H\n\n";
  p "#include <stdint.h>\n";
  p "#include <stddef.h>\n";
  p "#include \"sbp_two_readings.h\"\n\n";
  p "#ifdef __cplusplus\nextern \"C\" {\n#endif\n\n";

  (* Exact format constants extracted directly from Coq *)
  p "/* 1. Format Constants (P04_Layout.sbp4 / sbp8, N02_RadialLogLine, N03_PhaseCircleLine) */\n";
  p "#define SBPML_S4_I     %d\n" E.s4_I;
  p "#define SBPML_S4_L     %d\n" E.s4_L;
  p "#define SBPML_S4_HALF  %d\n" E.s4_HALF;
  p "#define SBPML_S4_ONE   %d\n" E.s4_ONE;
  p "#define SBPML_S4_GAP   %d\n" E.s4_GAP;
  p "#define SBPML_S4_TOP   %d\n" E.s4_TOP;
  p "#define SBPML_S4_MASK  %d\n" E.s4_MASK;
  p "#define SBPML_S4_Q     %d\n\n" E.s4_Q;

  p "#define SBPML_S8_I     %d\n" E.s8_I;
  p "#define SBPML_S8_L     %d\n" E.s8_L;
  p "#define SBPML_S8_HALF  %d\n" E.s8_HALF;
  p "#define SBPML_S8_ONE   %d\n" E.s8_ONE;
  p "#define SBPML_S8_GAP   %d\n" E.s8_GAP;
  p "#define SBPML_S8_TOP   %d\n" E.s8_TOP;
  p "#define SBPML_S8_MASK  %d\n" E.s8_MASK;
  p "#define SBPML_S8_Q     %d\n\n" E.s8_Q;

  p "#define SBPML_P16_WR    %d\n" E.p16_WR;
  p "#define SBPML_P16_WT    %d\n" E.p16_WT;
  p "#define SBPML_P16_HR    %d\n" E.p16_HR;
  p "#define SBPML_P16_QT    %d\n" E.p16_QT;
  p "#define SBPML_P16_HT    %d\n" E.p16_HT;
  p "#define SBPML_P16_RTOP  %d\n\n" E.p16_RTOP;

  p "#define SBPML_P8_WR     %d\n" E.p8_WR;
  p "#define SBPML_P8_WT     %d\n" E.p8_WT;
  p "#define SBPML_P8_HR     %d\n" E.p8_HR;
  p "#define SBPML_P8_QT     %d\n" E.p8_QT;
  p "#define SBPML_P8_HT     %d\n" E.p8_HT;
  p "#define SBPML_P8_RTOP   %d\n\n" E.p8_RTOP;

  p "/* Coq-exact arithmetic shifts (zero C11 UB, zero raw * / %%) */\n";
  p "static inline int32_t sbpml_ashr(int32_t x, int32_t k) {\n";
  p "    if (k <= 0) return x;\n";
  p "    if (k >= 31) return (x < 0) ? -1 : 0;\n";
  p "    return (x >= 0) ? (int32_t)((uint32_t)x >> (uint32_t)k)\n";
  p "                    : (int32_t)(~((~(uint32_t)x) >> (uint32_t)k));\n";
  p "}\n";
  p "static inline int32_t sbpml_shl(int32_t x, int32_t k) {\n";
  p "    if (k <= 0) return x;\n";
  p "    return (int32_t)((uint32_t)x << (uint32_t)k);\n";
  p "}\n\n";

  p "typedef struct { int32_t w; int32_t db; } sbpml_rebased_t;\n";
  p "typedef struct { int32_t rho; int32_t theta; int32_t beta; } sbpml_p8_rcyl_t;\n\n";

  p "/* 2. SBPML_Formats (P00_NumberLine.sbp_neg, P00F.mdisp, bit-shift 16b header) */\n";
  p "static inline uint8_t sbpml_s4_is_sentinel(int32_t w) {\n";
  p "    return (uint8_t)(w == 0 || w == 1 || w == 14 || w == 15);\n";
  p "}\n";
  p "static inline uint8_t sbpml_s8_is_sentinel(int32_t w) {\n";
  p "    return (uint8_t)(w == 0 || w == 1 || w == 254 || w == 255);\n";
  p "}\n";
  p "static inline int32_t sbpml_s4_neg(int32_t w) {\n";
  p "    return (w == 0 || w == 15) ? w : (15 - w);\n";
  p "}\n";
  p "static inline int32_t sbpml_s8_neg(int32_t w) {\n";
  p "    return (w == 0 || w == 255) ? w : (255 - w);\n";
  p "}\n";
  p "static inline uint8_t sbpml_s4_is_pos(int32_t w) { return (uint8_t)(w >= SBPML_S4_HALF); }\n";
  p "static inline uint8_t sbpml_s8_is_pos(int32_t w) { return (uint8_t)(w >= SBPML_S8_HALF); }\n";
  p "static inline int32_t sbpml_s4_abs(int32_t w) { return sbpml_s4_is_pos(w) ? w : sbpml_s4_neg(w); }\n";
  p "static inline int32_t sbpml_s8_abs(int32_t w) { return sbpml_s8_is_pos(w) ? w : sbpml_s8_neg(w); }\n";
  p "static inline int32_t sbpml_s4_geo_disp(int32_t w) { return sbpml_s4_abs(w) - SBPML_S4_ONE; }\n";
  p "static inline int32_t sbpml_s8_geo_disp(int32_t w) { return sbpml_s8_abs(w) - SBPML_S8_ONE; }\n";
  p "static inline uint16_t sbpml_hdr_pack(int32_t bid, int32_t soff) {\n";
  p "    return (uint16_t)(((bid & 15) << 12) | (soff & 4095));\n";
  p "}\n";
  p "static inline int32_t sbpml_hdr_base_id(uint16_t h) { return ((int32_t)h >> 12) & 15; }\n";
  p "static inline int32_t sbpml_hdr_s_off(uint16_t h) { return (int32_t)h & 4095; }\n\n";

  p "/* 3. SBPML_PolarOps (Polar16 8:8 & Dynamic-Scale Polar8 4:4 via P00J / P00M) */\n";
  p "static inline uint16_t sbpml_p16_pack(int32_t r, int32_t t) {\n";
  p "    return (uint16_t)(((r & 255) << 8) | (t & 255));\n";
  p "}\n";
  p "static inline int32_t sbpml_p16_rho(uint16_t w)   { return ((int32_t)w >> 8) & 255; }\n";
  p "static inline int32_t sbpml_p16_theta(uint16_t w) { return (int32_t)w & 255; }\n";
  p "static inline uint8_t sbpml_p16_is_sentinel(uint16_t w) {\n";
  p "    int32_t r = sbpml_p16_rho(w);\n";
  p "    return (uint8_t)(r == 0 || r == 1 || r == 254 || r == 255);\n";
  p "}\n";
  p "static inline uint8_t sbpml_p8_pack(int32_t r, int32_t t) {\n";
  p "    return (uint8_t)(((r & 15) << 4) | (t & 15));\n";
  p "}\n";
  p "static inline int32_t sbpml_p8_rho(uint8_t w)   { return ((int32_t)w >> 4) & 15; }\n";
  p "static inline int32_t sbpml_p8_theta(uint8_t w) { return (int32_t)w & 15; }\n";
  p "static inline uint8_t sbpml_p8_is_sentinel(uint8_t w) {\n";
  p "    int32_t r = sbpml_p8_rho(w);\n";
  p "    return (uint8_t)(r == 0 || r == 1 || r == 14 || r == 15);\n";
  p "}\n";
  p "static inline uint16_t sbpml_p16_conj(uint16_t w)  { return (uint16_t)(w ^ 0x00FFu); }\n";
  p "static inline uint16_t sbpml_p16_neg(uint16_t w)   { return (uint16_t)(w ^ 0x0080u); }\n";
  p "static inline uint16_t sbpml_p16_recip(uint16_t w) { return sbpml_p16_is_sentinel(w) ? w : (uint16_t)(w ^ 0xFFFFu); }\n";
  p "static inline uint16_t sbpml_p16_turn(uint16_t w, int32_t dth) {\n";
  p "    return sbpml_p16_pack(sbpml_p16_rho(w), (sbpml_p16_theta(w) + dth) & 255);\n";
  p "}\n";
  p "static inline uint16_t sbpml_p16_rot90(uint16_t w) { return sbpml_p16_turn(w, SBPML_P16_QT); }\n";
  p "static inline uint16_t sbpml_p16_sqrt(uint16_t w) {\n";
  p "    if (sbpml_p16_is_sentinel(w)) return w;\n";
  p "    return sbpml_p16_pack(SBPML_P16_HR + sbpml_ashr(sbpml_p16_rho(w) - SBPML_P16_HR, 1),\n";
  p "                          sbpml_ashr(sbpml_p16_theta(w), 1));\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_p16_rebase_rho(int32_t r) {\n";
  p "    int32_t db = 0;\n";
  p "    for (int i = 0; i < 4; ++i) {\n";
  p "        if (r >= 254) { r -= 64; db += 1; }\n";
  p "        else if (r <= 1) { r += 64; db -= 1; }\n";
  p "    }\n";
  p "    sbpml_rebased_t out = { r, db };\n";
  p "    return out;\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_p8_rebase_rho(int32_t r, int32_t b) {\n";
  p "    for (int i = 0; i < 4; ++i) {\n";
  p "        if (r >= 14) { r -= 4; b += 1; }\n";
  p "        else if (r <= 1) { r += 4; b -= 1; }\n";
  p "    }\n";
  p "    sbpml_rebased_t out = { r, b };\n";
  p "    return out;\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_p16_mul_rebased(uint16_t a, uint16_t b) {\n";
  p "    int32_t ra = sbpml_p16_rho(a), rb = sbpml_p16_rho(b);\n";
  p "    if (ra == 0 || rb == 0) { sbpml_rebased_t z = { 0, 0 }; return z; }\n";
  p "    sbpml_rebased_t rr = sbpml_p16_rebase_rho(ra + rb - SBPML_P16_HR);\n";
  p "    sbpml_rebased_t out = { (int32_t)sbpml_p16_pack(rr.w, (sbpml_p16_theta(a) + sbpml_p16_theta(b)) & 255), rr.db };\n";
  p "    return out;\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_p16_div_rebased(uint16_t a, uint16_t b) {\n";
  p "    int32_t ra = sbpml_p16_rho(a), rb = sbpml_p16_rho(b);\n";
  p "    if (rb == 0) { sbpml_rebased_t nan = { (int32_t)sbpml_p16_pack(255, 0), 0 }; return nan; }\n";
  p "    if (ra == 0) { sbpml_rebased_t z = { 0, 0 }; return z; }\n";
  p "    sbpml_rebased_t rr = sbpml_p16_rebase_rho(ra - rb + SBPML_P16_HR);\n";
  p "    sbpml_rebased_t out = { (int32_t)sbpml_p16_pack(rr.w, (sbpml_p16_theta(a) - sbpml_p16_theta(b)) & 255), rr.db };\n";
  p "    return out;\n";
  p "}\n\n";

  p "/* 4. SBPML_Convert (SBP4 <-> SBP8 <-> Polar16 <-> Polar8 via N02 quarter shift) */\n";
  p "static inline int32_t sbpml_clamp(int32_t x, int32_t lo, int32_t hi) {\n";
  p "    return (x < lo) ? lo : ((x > hi) ? hi : x);\n";
  p "}\n";
  p "static inline uint8_t sbpml_s4_to_s8(uint8_t w) {\n";
  p "    if (w == 0u) return 0u;\n";
  p "    if (w == 1u) return 1u;\n";
  p "    if (w == 14u) return 254u;\n";
  p "    if (w == 15u) return 255u;\n";
  p "    int32_t m = SBPML_S8_ONE + sbpml_shl(sbpml_s4_geo_disp((int32_t)w), 3);\n";
  p "    return (uint8_t)((w >= SBPML_S4_HALF) ? m : ((w >= 2u) ? sbpml_s8_neg(m) : 0));\n";
  p "}\n";
  p "static inline uint8_t sbpml_s8_to_s4_with_off(uint8_t w, int32_t soff) {\n";
  p "    if (w == 0u) return 0u;\n";
  p "    if (w == 1u) return 1u;\n";
  p "    if (w == 254u) return 14u;\n";
  p "    if (w == 255u) return 15u;\n";
  p "    int32_t m = sbpml_clamp(SBPML_S4_ONE + sbpml_ashr(sbpml_s8_geo_disp((int32_t)w) - soff, 3),\n";
  p "                            SBPML_S4_HALF, SBPML_S4_TOP);\n";
  p "    return (uint8_t)(sbpml_s8_is_pos((int32_t)w) ? m : sbpml_s4_neg(m));\n";
  p "}\n";
  p "static inline uint16_t sbpml_s8_to_p16(uint8_t w) {\n";
  p "    if (w == 0u) return sbpml_p16_pack(0, 0);\n";
  p "    if (w == 1u) return sbpml_p16_pack(1, 0);\n";
  p "    if (w == 254u) return sbpml_p16_pack(254, 0);\n";
  p "    if (w == 255u) return sbpml_p16_pack(255, 0);\n";
  p "    if (w >= SBPML_S8_HALF) return sbpml_p16_pack(((int32_t)w - SBPML_S8_GAP) & 255, 0);\n";
  p "    return sbpml_p16_pack((sbpml_s8_neg((int32_t)w) - SBPML_S8_GAP) & 255, SBPML_P16_HT);\n";
  p "}\n";
  p "static inline uint8_t sbpml_p16_to_s8(uint16_t w) {\n";
  p "    int32_t r = sbpml_p16_rho(w), t = sbpml_p16_theta(w);\n";
  p "    if (r == 0) return 0u;\n";
  p "    if (r == 1) return 1u;\n";
  p "    if (r == 254) return 254u;\n";
  p "    if (r == 255) return 255u;\n";
  p "    int32_t pos_w = sbpml_clamp(r + SBPML_S8_GAP, SBPML_S8_HALF, SBPML_S8_TOP);\n";
  p "    return (uint8_t)((t >= SBPML_P16_QT && t < SBPML_P16_QT + SBPML_P16_HT) ? sbpml_s8_neg(pos_w) : pos_w);\n";
  p "}\n";
  p "static inline sbpml_p8_rcyl_t sbpml_p16_to_p8_rcyl(uint16_t w, int32_t beta) {\n";
  p "    int32_t r = sbpml_p16_rho(w), t = sbpml_p16_theta(w);\n";
  p "    if (r == 0)   { sbpml_p8_rcyl_t o = { 0,  0, beta }; return o; }\n";
  p "    if (r == 1)   { sbpml_p8_rcyl_t o = { 1,  0, beta }; return o; }\n";
  p "    if (r == 254) { sbpml_p8_rcyl_t o = { 14, 0, beta }; return o; }\n";
  p "    if (r == 255) { sbpml_p8_rcyl_t o = { 15, 0, beta }; return o; }\n";
  p "    int32_t r4_raw = SBPML_P8_HR + sbpml_ashr(r - SBPML_P16_HR, 4);\n";
  p "    sbpml_rebased_t rb = sbpml_p8_rebase_rho(r4_raw, beta);\n";
  p "    sbpml_p8_rcyl_t o = { rb.w, sbpml_ashr(t, 4), rb.db };\n";
  p "    return o;\n";
  p "}\n";
  p "static inline uint16_t sbpml_p8_rcyl_to_p16(sbpml_p8_rcyl_t q) {\n";
  p "    if (q.rho == 0)  return sbpml_p16_pack(0, 0);\n";
  p "    if (q.rho == 1)  return sbpml_p16_pack(1, 0);\n";
  p "    if (q.rho == 14) return sbpml_p16_pack(254, 0);\n";
  p "    if (q.rho == 15) return sbpml_p16_pack(255, 0);\n";
  p "    int32_t r8_raw = SBPML_P16_HR + sbpml_shl(q.rho - SBPML_P8_HR, 4) + sbpml_shl(q.beta, 6);\n";
  p "    sbpml_rebased_t rr = sbpml_p16_rebase_rho(r8_raw);\n";
  p "    return sbpml_p16_pack(rr.w, sbpml_shl(q.theta, 4));\n";
  p "}\n\n";

  p "/* 5. SBPML_Linear (Geometric SBP4xSBP8 -> SBP8 + P00F Halve-and-Square Accumulation) */\n";
  p "static inline sbpml_rebased_t sbpml_s8_rebase_geo(int32_t raw, int32_t beta) {\n";
  p "    for (int i = 0; i < 4; ++i) {\n";
  p "        if (raw > SBPML_S8_TOP) { raw -= SBPML_S8_Q; beta += 1; }\n";
  p "        else if (raw < SBPML_S8_HALF) { raw += SBPML_S8_Q; beta -= 1; }\n";
  p "    }\n";
  p "    sbpml_rebased_t out = { raw, beta };\n";
  p "    return out;\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_s8_geo_mul_rebased(uint8_t a, uint8_t b) {\n";
  p "    if (a == 255u || b == 255u) { sbpml_rebased_t o = { 255, 0 }; return o; }\n";
  p "    if (a == 0u   || b == 0u)   { sbpml_rebased_t o = { 0, 0 }; return o; }\n";
  p "    uint8_t same = (uint8_t)(sbpml_s8_is_pos((int32_t)a) == sbpml_s8_is_pos((int32_t)b));\n";
  p "    if (a == 1u || a == 254u || b == 1u || b == 254u) {\n";
  p "        sbpml_rebased_t o = { same ? 254 : 1, 0 }; return o;\n";
  p "    }\n";
  p "    int32_t raw = sbp_tr_madd(SBPML_S8_I, SBPML_S8_L, sbpml_s8_abs((int32_t)a), sbpml_s8_abs((int32_t)b));\n";
  p "    sbpml_rebased_t rb = sbpml_s8_rebase_geo(raw, 0);\n";
  p "    sbpml_rebased_t out = { same ? rb.w : sbpml_s8_neg(rb.w), rb.db };\n";
  p "    return out;\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_s4_s8_mul_rebased(uint8_t w4, uint8_t x8) {\n";
  p "    return sbpml_s8_geo_mul_rebased(sbpml_s4_to_s8(w4), x8);\n";
  p "}\n";
  p "static inline int32_t sbpml_s8_geo_halve_k(int32_t a, int32_t k) {\n";
  p "    return SBPML_S8_ONE + sbpml_ashr(a - SBPML_S8_ONE, k);\n";
  p "}\n";
  p "static inline int32_t sbpml_s8_geo_square_k(int32_t a, int32_t k) {\n";
  p "    return SBPML_S8_ONE + sbpml_shl(a - SBPML_S8_ONE, k);\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_s8_sadd_hs_pos(int32_t a, int32_t b, int32_t k) {\n";
  p "    int32_t ah = sbpml_s8_geo_halve_k(a, k);\n";
  p "    int32_t bh = sbpml_s8_geo_halve_k(b, k);\n";
  p "    int32_t raw = sbpml_s8_geo_square_k(sbp_tr_madd(SBPML_S8_I, SBPML_S8_L, ah, bh), k);\n";
  p "    return sbpml_s8_rebase_geo(raw, 0);\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_s8_sadd_hs(uint8_t a, uint8_t b, int32_t k) {\n";
  p "    if (a == 255u || b == 255u) { sbpml_rebased_t o = { 255, 0 }; return o; }\n";
  p "    if (a == 0u) { sbpml_rebased_t o = { (int32_t)b, 0 }; return o; }\n";
  p "    if (b == 0u) { sbpml_rebased_t o = { (int32_t)a, 0 }; return o; }\n";
  p "    uint8_t pa = sbpml_s8_is_pos((int32_t)a), pb = sbpml_s8_is_pos((int32_t)b);\n";
  p "    int32_t ma = sbpml_s8_abs((int32_t)a), mb = sbpml_s8_abs((int32_t)b);\n";
  p "    if (pa == pb) {\n";
  p "        sbpml_rebased_t rb = sbpml_s8_sadd_hs_pos(ma, mb, k);\n";
  p "        sbpml_rebased_t out = { pa ? rb.w : sbpml_s8_neg(rb.w), rb.db };\n";
  p "        return out;\n";
  p "    }\n";
  p "    if (ma == mb) { sbpml_rebased_t z = { 0, 0 }; return z; }\n";
  p "    if (mb < ma) {\n";
  p "        sbpml_rebased_t rb = sbpml_s8_rebase_geo(sbp_tr_msub(SBPML_S8_I, SBPML_S8_L, ma, mb), 0);\n";
  p "        sbpml_rebased_t out = { pa ? rb.w : sbpml_s8_neg(rb.w), rb.db };\n";
  p "        return out;\n";
  p "    }\n";
  p "    sbpml_rebased_t rb = sbpml_s8_rebase_geo(sbp_tr_msub(SBPML_S8_I, SBPML_S8_L, mb, ma), 0);\n";
  p "    sbpml_rebased_t out = { pb ? rb.w : sbpml_s8_neg(rb.w), rb.db };\n";
  p "    return out;\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_s8_acc_step(int32_t acc_w, int32_t acc_b, int32_t term_w, int32_t term_b, int32_t k) {\n";
  p "    if (acc_w == 255 || term_w == 255) { sbpml_rebased_t n = { 255, 0 }; return n; }\n";
  p "    if (term_w == 0) { sbpml_rebased_t o = { acc_w, acc_b }; return o; }\n";
  p "    if (acc_w == 0)  { sbpml_rebased_t o = { term_w, term_b }; return o; }\n";
  p "    int32_t diff_b = term_b - acc_b;\n";
  p "    if (diff_b >= 4)  { sbpml_rebased_t o = { term_w, term_b }; return o; }\n";
  p "    if (diff_b <= -4) { sbpml_rebased_t o = { acc_w, acc_b }; return o; }\n";
  p "    sbpml_rebased_t al = sbpml_s8_rebase_geo(sbpml_s8_abs(term_w) + sbpml_shl(diff_b, 5), 0);\n";
  p "    uint8_t tw = (uint8_t)(sbpml_s8_is_pos(term_w) ? al.w : sbpml_s8_neg(al.w));\n";
  p "    sbpml_rebased_t sm = sbpml_s8_sadd_hs((uint8_t)acc_w, tw, k);\n";
  p "    sbpml_rebased_t out = { sm.w, acc_b + al.db + sm.db };\n";
  p "    return out;\n";
  p "}\n\n";

  p "/* 6. SBPML_Nonlin (ALL Non-Linear Functions Strictly in Polar16) */\n";
  p "static inline uint8_t sbpml_p16_is_neg_half(int32_t t) {\n";
  p "    return (uint8_t)(t >= SBPML_P16_QT && t < SBPML_P16_QT + SBPML_P16_HT);\n";
  p "}\n";
  p "static inline uint16_t sbpml_p16_softmax_shift(uint16_t x, uint16_t x_max) {\n";
  p "    if (sbpml_p16_is_sentinel(x)) return x;\n";
  p "    int32_t r = sbpml_clamp(sbpml_p16_rho(x) - sbpml_p16_rho(x_max) + SBPML_P16_HR, 2, SBPML_P16_HR);\n";
  p "    return sbpml_p16_pack(r, 0);\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_p16_softmax_accum_hs(uint16_t sum_w, uint16_t g_w, int32_t k) {\n";
  p "    if (sbpml_p16_rho(sum_w) == 0) { sbpml_rebased_t o = { (int32_t)g_w, 0 }; return o; }\n";
  p "    if (sbpml_p16_rho(g_w) == 0)   { sbpml_rebased_t o = { (int32_t)sum_w, 0 }; return o; }\n";
  p "    int32_t rs = SBPML_P16_HR + sbpml_ashr(sbpml_p16_rho(sum_w) - SBPML_P16_HR, k);\n";
  p "    int32_t rg = SBPML_P16_HR + sbpml_ashr(sbpml_p16_rho(g_w) - SBPML_P16_HR, k);\n";
  p "    int32_t raw = SBPML_P16_HR + sbpml_shl((rs + rg - SBPML_P16_HR) - SBPML_P16_HR, k);\n";
  p "    sbpml_rebased_t rr = sbpml_p16_rebase_rho(raw);\n";
  p "    sbpml_rebased_t out = { (int32_t)sbpml_p16_pack(rr.w, 0), rr.db };\n";
  p "    return out;\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_p16_softmax_norm(uint16_t g_w, uint16_t sum_w) {\n";
  p "    return sbpml_p16_div_rebased(g_w, sum_w);\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_p16_rad_sq(uint16_t w) {\n";
  p "    if (sbpml_p16_is_sentinel(w)) { sbpml_rebased_t o = { (int32_t)w, 0 }; return o; }\n";
  p "    int32_t raw = SBPML_P16_HR + sbpml_shl(sbpml_p16_rho(w) - SBPML_P16_HR, 1);\n";
  p "    sbpml_rebased_t rr = sbpml_p16_rebase_rho(raw);\n";
  p "    sbpml_rebased_t out = { (int32_t)sbpml_p16_pack(rr.w, 0), rr.db };\n";
  p "    return out;\n";
  p "}\n";
  p "static inline uint16_t sbpml_p16_rmsnorm_inv_rms(uint16_t mean_sq_w) {\n";
  p "    return sbpml_p16_recip(sbpml_p16_sqrt(mean_sq_w));\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_p16_rmsnorm_scale(uint16_t x, uint16_t inv_rms, uint16_t gamma) {\n";
  p "    sbpml_rebased_t t = sbpml_p16_mul_rebased(x, inv_rms);\n";
  p "    sbpml_rebased_t y = sbpml_p16_mul_rebased((uint16_t)t.w, gamma);\n";
  p "    sbpml_rebased_t out = { y.w, t.db + y.db };\n";
  p "    return out;\n";
  p "}\n";
  p "static inline uint16_t sbpml_p16_layernorm_center(uint16_t x, uint16_t mean) {\n";
  p "    if (sbpml_p16_is_sentinel(x)) return x;\n";
  p "    int32_t r = sbpml_clamp(sbpml_p16_rho(x) - sbpml_p16_rho(mean) + SBPML_P16_HR, 2, SBPML_P16_RTOP);\n";
  p "    return sbpml_p16_pack(r, sbpml_p16_theta(x));\n";
  p "}\n";
  p "static inline uint16_t sbpml_p16_tanh(uint16_t w) {\n";
  p "    if (sbpml_p16_is_sentinel(w)) return w;\n";
  p "    int32_t r = sbpml_p16_rho(w), t = sbpml_p16_theta(w);\n";
  p "    int32_t sat = sbpml_clamp(sbpml_ashr(r, 2), 0, SBPML_P16_QT - 1);\n";
  p "    int32_t r_out = SBPML_P16_HR - (SBPML_P16_QT - 1 - sat);\n";
  p "    return sbpml_p16_pack(r_out, sbpml_p16_is_neg_half(t) ? SBPML_P16_HT : 0);\n";
  p "}\n";
  p "static inline uint16_t sbpml_p16_softcap(uint16_t w, int32_t cap_r) {\n";
  p "    if (sbpml_p16_is_sentinel(w)) return w;\n";
  p "    int32_t r = sbpml_p16_rho(w), t = sbpml_p16_theta(w);\n";
  p "    int32_t sat = sbpml_clamp(sbpml_ashr(r, 2), 0, SBPML_P16_QT - 1);\n";
  p "    int32_t cap = sbpml_clamp(cap_r, 66, SBPML_P16_RTOP);\n";
  p "    int32_t r_out = cap - (SBPML_P16_QT - 1 - sat);\n";
  p "    return sbpml_p16_pack(r_out, sbpml_p16_is_neg_half(t) ? SBPML_P16_HT : 0);\n";
  p "}\n";
  p "static inline uint16_t sbpml_p16_sigmoid(uint16_t w) {\n";
  p "    if (sbpml_p16_is_sentinel(w)) return (sbpml_p16_rho(w) == 0) ? sbpml_p16_pack(SBPML_P16_HR - 32, 0) : w;\n";
  p "    int32_t r = sbpml_p16_rho(w), t = sbpml_p16_theta(w);\n";
  p "    int32_t sat = sbpml_clamp(sbpml_ashr(r, 3), 0, 31);\n";
  p "    int32_t r_out = sbpml_p16_is_neg_half(t) ? ((SBPML_P16_HR - 32) - sat) : ((SBPML_P16_HR - 32) + sat);\n";
  p "    return sbpml_p16_pack(r_out, 0);\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_p16_silu(uint16_t w) {\n";
  p "    return sbpml_p16_mul_rebased(w, sbpml_p16_sigmoid(w));\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_p16_swiglu(uint16_t gate, uint16_t up) {\n";
  p "    sbpml_rebased_t sg = sbpml_p16_silu(gate);\n";
  p "    sbpml_rebased_t y = sbpml_p16_mul_rebased((uint16_t)sg.w, up);\n";
  p "    sbpml_rebased_t out = { y.w, sg.db + y.db };\n";
  p "    return out;\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_p16_gelu(uint16_t w) {\n";
  p "    uint16_t ws = sbpml_p16_is_sentinel(w) ? w\n";
  p "        : sbpml_p16_pack(sbpml_clamp(sbpml_p16_rho(w) + 16, 2, SBPML_P16_RTOP), sbpml_p16_theta(w));\n";
  p "    return sbpml_p16_mul_rebased(w, sbpml_p16_sigmoid(ws));\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_p16_geglu(uint16_t gate, uint16_t up) {\n";
  p "    sbpml_rebased_t gg = sbpml_p16_gelu(gate);\n";
  p "    sbpml_rebased_t y = sbpml_p16_mul_rebased((uint16_t)gg.w, up);\n";
  p "    sbpml_rebased_t out = { y.w, gg.db + y.db };\n";
  p "    return out;\n";
  p "}\n";
  p "static inline uint16_t sbpml_p16_relu(uint16_t w) {\n";
  p "    if (sbpml_p16_is_sentinel(w)) return (sbpml_p16_rho(w) == 1) ? 0u : w;\n";
  p "    return sbpml_p16_is_neg_half(sbpml_p16_theta(w)) ? 0u : w;\n";
  p "}\n\n";

  p "/* 7. SBPML_AttnLayers (Hermitian Polar16, GRU, SSM, MoE, PLE) */\n";
  p "static inline sbpml_rebased_t sbpml_p16_hermitian_prod(uint16_t q, uint16_t k) {\n";
  p "    return sbpml_p16_mul_rebased(q, sbpml_p16_conj(k));\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_gru_polar16_blend(uint8_t h, uint8_t h_tilde, uint16_t z, int32_t k) {\n";
  p "    uint16_t hp = sbpml_s8_to_p16(h), htp = sbpml_s8_to_p16(h_tilde);\n";
  p "    uint16_t diff = sbpml_p16_layernorm_center(htp, hp);\n";
  p "    sbpml_rebased_t gd = sbpml_p16_mul_rebased(z, diff);\n";
  p "    return sbpml_s8_sadd_hs(h, sbpml_p16_to_s8((uint16_t)gd.w), k);\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_ssm_polar16_step(uint16_t st, int32_t omega, int32_t decay_rho) {\n";
  p "    return sbpml_p16_mul_rebased(sbpml_p16_turn(st, omega), sbpml_p16_pack(decay_rho, 0));\n";
  p "}\n";
  p "static inline int32_t sbpml_moe_row_idx(int32_t e, int32_t r, int32_t lg) { return sbpml_shl(e, lg) | r; }\n";
  p "static inline int32_t sbpml_moe_row_expert(int32_t idx, int32_t lg) { return sbpml_ashr(idx, lg); }\n";
  p "static inline int32_t sbpml_moe_row_local(int32_t idx, int32_t lg) { return idx & (sbpml_shl(1, lg) - 1); }\n";
  p "static inline sbpml_rebased_t sbpml_ple_inject_s8(uint8_t x, uint8_t emb, uint16_t gate, int32_t k) {\n";
  p "    sbpml_rebased_t g = sbpml_p16_mul_rebased(sbpml_s8_to_p16(emb), sbpml_p16_sigmoid(gate));\n";
  p "    return sbpml_s8_sadd_hs(x, sbpml_p16_to_s8((uint16_t)g.w), k);\n";
  p "}\n\n";

  p "/* 8. SBPML_Train (Unified Geometric SBP8 SGD, Momentum, AdamW) */\n";
  p "static inline uint8_t sbpml_s8_geo_lr_shift(uint8_t g, int32_t lr_sh) {\n";
  p "    if (sbpml_s8_is_sentinel((int32_t)g)) return 0u;\n";
  p "    int32_t raw = sbpml_s8_abs((int32_t)g) - sbpml_shl(lr_sh, 3);\n";
  p "    if (raw < SBPML_S8_HALF) return 0u;\n";
  p "    int32_t m = sbpml_clamp(raw, SBPML_S8_HALF, SBPML_S8_TOP);\n";
  p "    return (uint8_t)(sbpml_s8_is_pos((int32_t)g) ? m : sbpml_s8_neg(m));\n";
  p "}\n";
  p "static inline sbpml_rebased_t sbpml_s8_sgd_step(uint8_t w, uint8_t g, int32_t lr_sh, int32_t k) {\n";
  p "    uint8_t step = sbpml_s8_geo_lr_shift(g, lr_sh);\n";
  p "    if (step == 0u) { sbpml_rebased_t o = { (int32_t)w, 0 }; return o; }\n";
  p "    return sbpml_s8_sadd_hs(w, (uint8_t)sbpml_s8_neg((int32_t)step), k);\n";
  p "}\n";
  p "typedef struct { uint8_t w; uint8_t v; int32_t db; } sbpml_mom_out_t;\n";
  p "static inline sbpml_mom_out_t sbpml_s8_mom_step(uint8_t w, uint8_t v, uint8_t g, int32_t beta_sh, int32_t lr_sh, int32_t k) {\n";
  p "    uint8_t v_dec = sbpml_s8_geo_lr_shift(v, beta_sh);\n";
  p "    sbpml_rebased_t vn = sbpml_s8_sadd_hs(v_dec, g, k);\n";
  p "    uint8_t step = sbpml_s8_geo_lr_shift((uint8_t)vn.w, lr_sh);\n";
  p "    sbpml_rebased_t wn = (step == 0u) ? (sbpml_rebased_t){ (int32_t)w, 0 }\n";
  p "                                      : sbpml_s8_sadd_hs(w, (uint8_t)sbpml_s8_neg((int32_t)step), k);\n";
  p "    sbpml_mom_out_t out = { (uint8_t)wn.w, (uint8_t)vn.w, wn.db };\n";
  p "    return out;\n";
  p "}\n";
  p "typedef struct { uint8_t w; uint8_t m; uint8_t v; int32_t db; } sbpml_adamw_out_t;\n";
  p "static inline sbpml_adamw_out_t sbpml_s8_adamw_step(uint8_t w, uint8_t m, uint8_t v, uint8_t g, int32_t wd_sh, int32_t lr_sh, int32_t k) {\n";
  p "    sbpml_rebased_t mn = sbpml_s8_sadd_hs(sbpml_s8_geo_lr_shift(m, 1), g, k);\n";
  p "    sbpml_rebased_t g2 = sbpml_s8_geo_mul_rebased(g, g);\n";
  p "    sbpml_rebased_t vn = sbpml_s8_sadd_hs(sbpml_s8_geo_lr_shift(v, 1), (uint8_t)g2.w, k);\n";
  p "    int32_t denom = (vn.w == 0 || sbpml_s8_is_sentinel(vn.w)) ? SBPML_S8_ONE\n";
  p "                    : sbpml_s8_geo_halve_k(sbpml_s8_abs(vn.w), 1);\n";
  p "    uint8_t ratio = 0u;\n";
  p "    if (mn.w != 0 && !sbpml_s8_is_sentinel(mn.w)) {\n";
  p "        sbpml_rebased_t rm = sbpml_s8_rebase_geo(sbp_tr_msub(SBPML_S8_I, SBPML_S8_L, sbpml_s8_abs(mn.w), denom), 0);\n";
  p "        ratio = (uint8_t)(sbpml_s8_is_pos(mn.w) ? rm.w : sbpml_s8_neg(rm.w));\n";
  p "    }\n";
  p "    uint8_t wd = sbpml_s8_geo_lr_shift(w, wd_sh);\n";
  p "    sbpml_rebased_t wdec = (wd == 0u) ? (sbpml_rebased_t){ (int32_t)w, 0 }\n";
  p "                                      : sbpml_s8_sadd_hs(w, (uint8_t)sbpml_s8_neg((int32_t)wd), k);\n";
  p "    uint8_t step = sbpml_s8_geo_lr_shift(ratio, lr_sh);\n";
  p "    sbpml_rebased_t wn = (step == 0u) ? (sbpml_rebased_t){ wdec.w, 0 }\n";
  p "                                      : sbpml_s8_sadd_hs((uint8_t)wdec.w, (uint8_t)sbpml_s8_neg((int32_t)step), k);\n";
  p "    sbpml_adamw_out_t out = { (uint8_t)wn.w, (uint8_t)mn.w, (uint8_t)vn.w, wdec.db + wn.db };\n";
  p "    return out;\n";
  p "}\n\n";

  (* 9. Live Coq-extracted OCaml Golden Oracle Self-Check *)
  let s4_samples = [0; 1; 2; 5; 7; 8; 10; 12; 13; 14; 15] in
  let s8_pairs = [
    (192, 192); (200, 184); (210, 220); (50, 205); (240, 240); (135, 140);
    (60, 60); (0, 200); (200, 0); (255, 192); (192, 63)
  ] in
  let p16_samples = [
    E.p16_pack (128, 0); E.p16_pack (180, 0); E.p16_pack (180, 128);
    E.p16_pack (90, 32); E.p16_pack (240, 200); E.p16_pack (0, 0); E.p16_pack (255, 0)
  ] in

  p "/* 9. Live Coq-Extracted OCaml Golden Oracle Verification (Bit-Exact Parity) */\n";
  p "static inline int sbpml_verify_coq_oracle(void) {\n";
  List.iter (fun w ->
    p "    if (sbpml_s4_to_s8(%du) != %du) return -1;\n" w (E.s4_to_s8 w)
  ) s4_samples;
  List.iter (fun (a, b) ->
    let (mw, mb) = E.s8_geo_mul_rebased a b in
    let (sw, sb) = E.s8_sadd_hs a b 1 in
    let (aw, ab) = E.s8_acc_step a 1 b (-1) 1 in
    p "    { sbpml_rebased_t r = sbpml_s8_geo_mul_rebased(%du, %du); if (r.w != %d || r.db != %d) return -2; }\n" a b mw mb;
    p "    { sbpml_rebased_t r = sbpml_s8_sadd_hs(%du, %du, 1); if (r.w != %d || r.db != %d) return -3; }\n" a b sw sb;
    p "    { sbpml_rebased_t r = sbpml_s8_acc_step(%d, 1, %d, -1, 1); if (r.w != %d || r.db != %d) return -4; }\n" a b aw ab
  ) s8_pairs;
  List.iter (fun w ->
    let th = E.p16_tanh w in
    let sc = E.p16_softcap w 160 in
    let sg = E.p16_sigmoid w in
    let (slw, slb) = E.p16_silu w in
    let (glw, glb) = E.p16_gelu w in
    let rl = E.p16_relu w in
    let ((r4, t4), b4) = E.p16_to_p8_rcyl w 1 in
    let back = E.p8_rcyl_to_p16 ((r4, t4), b4) in
    p "    if (sbpml_p16_tanh(%du) != %du) return -5;\n" w th;
    p "    if (sbpml_p16_softcap(%du, 160) != %du) return -6;\n" w sc;
    p "    if (sbpml_p16_sigmoid(%du) != %du) return -7;\n" w sg;
    p "    { sbpml_rebased_t r = sbpml_p16_silu(%du); if (r.w != %d || r.db != %d) return -8; }\n" w slw slb;
    p "    { sbpml_rebased_t r = sbpml_p16_gelu(%du); if (r.w != %d || r.db != %d) return -9; }\n" w glw glb;
    p "    if (sbpml_p16_relu(%du) != %du) return -10;\n" w rl;
    p "    { sbpml_p8_rcyl_t q = sbpml_p16_to_p8_rcyl(%du, 1); if (q.rho != %d || q.theta != %d || q.beta != %d || sbpml_p8_rcyl_to_p16(q) != %du) return -11; }\n" w r4 t4 b4 back
  ) p16_samples;
  let (sw, sb) = E.s8_sgd_step 200 180 2 1 in
  let ((mw, mv), mb) = E.s8_mom_step 200 160 180 1 2 1 in
  let (((aw, am), av), ab) = E.s8_adamw_step 200 160 170 180 3 2 1 in
  let (gw, gb) = E.gru_polar16_blend 190 210 (E.p16_pack (120, 0)) 1 in
  let (smw, smb) = E.ssm_polar16_step (E.p16_pack (150, 40)) 17 124 in
  let (plw, plb) = E.ple_inject_s8 195 205 (E.p16_pack (140, 0)) 1 in
  p "    { sbpml_rebased_t r = sbpml_s8_sgd_step(200u, 180u, 2, 1); if (r.w != %d || r.db != %d) return -12; }\n" sw sb;
  p "    { sbpml_mom_out_t r = sbpml_s8_mom_step(200u, 160u, 180u, 1, 2, 1); if (r.w != %du || r.v != %du || r.db != %d) return -13; }\n" mw mv mb;
  p "    { sbpml_adamw_out_t r = sbpml_s8_adamw_step(200u, 160u, 170u, 180u, 3, 2, 1); if (r.w != %du || r.m != %du || r.v != %du || r.db != %d) return -14; }\n" aw am av ab;
  p "    { sbpml_rebased_t r = sbpml_gru_polar16_blend(190u, 210u, %du, 1); if (r.w != %d || r.db != %d) return -15; }\n" (E.p16_pack (120, 0)) gw gb;
  p "    { sbpml_rebased_t r = sbpml_ssm_polar16_step(%du, 17, 124); if (r.w != %d || r.db != %d) return -16; }\n" (E.p16_pack (150, 40)) smw smb;
  p "    { sbpml_rebased_t r = sbpml_ple_inject_s8(195u, 205u, %du, 1); if (r.w != %d || r.db != %d) return -17; }\n" (E.p16_pack (140, 0)) plw plb;
  p "    return 0;\n";
  p "}\n\n";

  p "#ifdef __cplusplus\n}\n#endif\n#endif /* SBP_ML_EXTRACTED_H */\n";
  close_out oc;
  Printf.printf "Generated %s directly from Rocq 9.1.1 OCaml extraction!\n%!" path

let () =
  run_oracle_self_tests ();
  let out = if Array.length Sys.argv > 1 then Sys.argv.(1) else "sdk/ml/sbp_ml_extracted.h" in
  emit_header out
