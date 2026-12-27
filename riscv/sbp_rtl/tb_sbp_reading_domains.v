// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// tb_sbp_reading_domains.v — Self-checking testbench for sbp_reading_domains.v
// (P00G_ReadingDomains.v + P88_UnaryWordBounds.v Section 6 mode-map conversion)

`timescale 1ns/1ps

module tb_sbp_reading_domains;
  localparam W = 32;
  localparam L = 8; // 2^L = 256 so 2^(2*L) = 65536 fits cleanly for exhaustive P88 tests
  localparam [W-1:0] STRIDE = 32'd1 << L;
  localparam [W-1:0] MIRROR_LIN = 32'h8000_0000;
  localparam [W-1:0] MIRROR_LOG = 32'hC000_0000;
  localparam ANG_BITS = 16;

  localparam [1:0] DOM_INT = 2'd0, DOM_LOG = 2'd1, DOM_LIN = 2'd2, DOM_ANG = 2'd3;
  localparam [2:0] OP_ADD = 3'd0, OP_SUB = 3'd1, OP_REFLECT = 3'd2,
                   OP_TO_LIN = 3'd3, OP_TO_LOG = 3'd4, OP_INDEX_ADD = 3'd5,
                   OP_SHIFT_L = 3'd6, OP_SHIFT_R = 3'd7;

  reg  [1:0] domain;
  reg  [2:0] op;
  reg  [4:0] shift_k;
  reg  [W-1:0] a, b;
  wire [W-1:0] y;
  wire ang_wrap, cancel_zero, overflow;

  sbp_reading_domains #(
    .W(W),
    .L(L),
    .MIRROR_LIN(MIRROR_LIN),
    .MIRROR_LOG(MIRROR_LOG),
    .ANG_BITS(ANG_BITS)
  ) dut (
    .domain(domain),
    .op(op),
    .shift_k(shift_k),
    .a(a),
    .b(b),
    .y(y),
    .ang_wrap(ang_wrap),
    .cancel_zero(cancel_zero),
    .overflow(overflow)
  );

  integer errors = 0;
  reg [W-1:0] tmp_lin, tmp_sum, tmp_rt;

  task check_eq;
    input [255:0] label;
    input [W-1:0] exp_y;
    input exp_wrap;
    input exp_cancel;
    begin
      #1;
      if (y !== exp_y || ang_wrap !== exp_wrap || cancel_zero !== exp_cancel) begin
        $display("FAIL %0s: got y=0x%08x wrap=%b cancel=%b | exp y=0x%08x wrap=%b cancel=%b",
                 label, y, ang_wrap, cancel_zero, exp_y, exp_wrap, exp_cancel);
        errors = errors + 1;
      end
    end
  endtask

  initial begin
    shift_k = 5'd0;

    // 1. INT domain (M = 0)
    domain = DOM_INT;
    a = 32'd17; b = -32'sd5;
    op = OP_ADD;     check_eq("INT_ADD",     32'd12,  1'b0, 1'b0);
    op = OP_SUB;     check_eq("INT_SUB",     32'd22,  1'b0, 1'b0);
    op = OP_REFLECT; check_eq("INT_REFLECT", -32'sd17, 1'b0, 1'b0);
    b = a;
    op = OP_SUB;     check_eq("INT_CANCEL",  32'd0,   1'b0, 1'b1);

    // 2. LOG domain (M = 0xC000_0000)
    domain = DOM_LOG;
    a = MIRROR_LOG + 32'd5000;
    b = MIRROR_LOG - 32'd2000;
    op = OP_ADD;     check_eq("LOG_ADD",     MIRROR_LOG + 32'd3000, 1'b0, 1'b0);
    op = OP_SUB;     check_eq("LOG_SUB",     MIRROR_LOG + 32'd7000, 1'b0, 1'b0);
    op = OP_REFLECT; check_eq("LOG_REFLECT", MIRROR_LOG - 32'd5000, 1'b0, 1'b0);
    shift_k = 5'd3;
    a = MIRROR_LOG + 32'd12345;
    op = OP_SHIFT_L;  check_eq("LOG_SHIFT_L",  MIRROR_LOG + 32'd98760, 1'b0, 1'b0);
    a = MIRROR_LOG + 32'd98760;
    op = OP_SHIFT_R;  check_eq("LOG_SHIFT_R",  MIRROR_LOG + 32'd12345, 1'b0, 1'b0);
    a = MIRROR_LOG + 32'd12345; b = a;
    op = OP_SUB;     check_eq("LOG_CANCEL",  32'd0, 1'b0, 1'b1);

    // 3. P88 Section 6 sign-mirror mode-map conversion on LIN domain (M = 0x8000_0000)
    domain = DOM_LIN; shift_k = 5'd0;
    // 3a. mode_map_sign_mirror_within_slot: 0 <= d < 2^L -> exact roundtrip
    a = MIRROR_LIN + 32'd173;
    op = OP_TO_LIN; #1; tmp_lin = y;
    if (tmp_lin !== a) begin
      $display("FAIL P88_WITHIN_SLOT_LIN: got 0x%08x exp 0x%08x", tmp_lin, a);
      errors = errors + 1;
    end
    a = tmp_lin;
    op = OP_TO_LOG; check_eq("P88_WITHIN_SLOT_RT", MIRROR_LIN + 32'd173, 1'b0, 1'b0);

    // 3b. mode_map_sign_mirror_roundtrip_bounded: 0 <= d < 2^(2*L) -> 0 <= w - rt <= 1
    a = MIRROR_LIN + 32'd12345;
    op = OP_TO_LIN; #1; tmp_lin = y;
    a = tmp_lin;
    op = OP_TO_LOG; #1; tmp_rt = y;
    if (tmp_rt > (MIRROR_LIN + 32'd12345) || ((MIRROR_LIN + 32'd12345) - tmp_rt) > 32'd1) begin
      $display("FAIL P88_RT_BOUND: w=0x%08x rt=0x%08x", MIRROR_LIN + 32'd12345, tmp_rt);
      errors = errors + 1;
    end

    // 3c. mode_map_sign_mirror_index_add: j=5, k=7 -> (j+k)*(2^L - 1) and rt = M + (j+k)*2^L - 1
    a = MIRROR_LIN + 32'd5 * STRIDE;
    b = MIRROR_LIN + 32'd7 * STRIDE;
    op = OP_INDEX_ADD; #1; tmp_sum = y;
    if (tmp_sum !== (MIRROR_LIN + 32'd12 * (STRIDE - 32'd1))) begin
      $display("FAIL P88_INDEX_ADD: got 0x%08x exp 0x%08x", tmp_sum, MIRROR_LIN + 32'd12 * (STRIDE - 32'd1));
      errors = errors + 1;
    end
    a = tmp_sum;
    op = OP_TO_LOG;
    check_eq("P88_INDEX_ADD_RT", MIRROR_LIN + 32'd12 * STRIDE - 32'd1, 1'b0, 1'b0);

    // 4. ANG domain (mod 2^16 = 65536)
    domain = DOM_ANG;
    a = 32'd50000; b = 32'd30000;
    op = OP_ADD;     check_eq("ANG_ADD_WRAP",   32'd14464, 1'b1, 1'b0);
    a = 32'd1000; b = 32'd2000;
    op = OP_ADD;     check_eq("ANG_ADD_NOWRAP", 32'd3000,  1'b0, 1'b0);
    op = OP_SUB;     check_eq("ANG_SUB",        32'd64536, 1'b0, 1'b0);
    op = OP_REFLECT; check_eq("ANG_REFLECT",    32'd64536, 1'b0, 1'b0);

    if (errors == 0) begin
      $display("tb_sbp_reading_domains: ALL TESTS PASSED (0 errors)");
    end else begin
      $display("tb_sbp_reading_domains: FAILED (%0d errors)", errors);
      $fatal(1);
    end
    $finish;
  end
endmodule
