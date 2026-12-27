// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// sbp_reading_domains.v — Synthesizable Verilog-2001 unit for P00G_ReadingDomains.v
// with P88_UnaryWordBounds.v Section 6 sign-mirror mode-map conversion (no sq/half):
//   to_lin L d = d - trunc(d / 2^L)                          (taps: [(0, +1), (L, -1)])
//   to_log L d = d + trunc(d / 2^L) + trunc(d / 2^(2*L))     (taps: [(0, +1), (L, +1), (2*L, +1)])
//
// Domains (input domain[1:0]):
//   2'd0 = INT : M = 0          (exact Z, +, 0, -)
//   2'd1 = LOG : M = MIRROR_LOG (multiplicative mirror: one, e.g. 0xC000_0000)
//   2'd2 = LIN : M = MIRROR_LIN (sign mirror: msb, e.g. 0x8000_0000)
//   2'd3 = ANG : M = 0          (modular Z / 2^ANG_BITS, +, 0, -)
//
// Opcodes (input op[2:0]):
//   3'd0 = OP_ADD       : a + b - M
//   3'd1 = OP_SUB       : a - b + M  (sets cancel_zero when a == b)
//   3'd2 = OP_REFLECT   : 2*M - a
//   3'd3 = OP_TO_LIN    : M + to_lin(L, a - M)         (P88 log_to_sign_pos)
//   3'd4 = OP_TO_LOG    : M + to_log(L, a - M)         (P88 sign_to_log_pos)
//   3'd5 = OP_INDEX_ADD : M + to_lin(L, a-M) + to_lin(L, b-M) (P88 mode_map_sign_mirror_index_add)
//   3'd6 = OP_SHIFT_L   : M + ((a-M) << shift_k)
//   3'd7 = OP_SHIFT_R   : M + round_away((a-M) >> shift_k)

`timescale 1ns/1ps

module sbp_reading_domains #(
  parameter W = 32,
  parameter L = 23,
  parameter [W-1:0] MIRROR_LIN = 32'h8000_0000,
  parameter [W-1:0] MIRROR_LOG = 32'hC000_0000,
  parameter ANG_BITS = 16
) (
  input  wire [1:0]   domain,
  input  wire [2:0]   op,
  input  wire [4:0]   shift_k,
  input  wire [W-1:0] a,
  input  wire [W-1:0] b,
  output reg  [W-1:0] y,
  output wire         ang_wrap,
  output wire         cancel_zero,
  output reg          overflow
);
  localparam [1:0] DOM_INT = 2'd0;
  localparam [1:0] DOM_LOG = 2'd1;
  localparam [1:0] DOM_LIN = 2'd2;
  localparam [1:0] DOM_ANG = 2'd3;

  localparam [2:0] OP_ADD       = 3'd0;
  localparam [2:0] OP_SUB       = 3'd1;
  localparam [2:0] OP_REFLECT   = 3'd2;
  localparam [2:0] OP_TO_LIN    = 3'd3;
  localparam [2:0] OP_TO_LOG    = 3'd4;
  localparam [2:0] OP_INDEX_ADD = 3'd5;
  localparam [2:0] OP_SHIFT_L   = 3'd6;
  localparam [2:0] OP_SHIFT_R   = 3'd7;

  // Mirror selection
  wire [W-1:0] M = (domain == DOM_LOG) ? MIRROR_LOG :
                   (domain == DOM_LIN) ? MIRROR_LIN : {W{1'b0}};

  // Extended signed wires for overflow-free intermediate arithmetic
  wire signed [W+2:0] sa = (domain == DOM_INT) ? {{3{a[W-1]}}, a} : {3'b000, a};
  wire signed [W+2:0] sb = (domain == DOM_INT) ? {{3{b[W-1]}}, b} : {3'b000, b};
  wire signed [W+2:0] sM = {3'b000, M};
  wire signed [W+2:0] da = sa - sM;
  wire signed [W+2:0] db = sb - sM;

  // Signed magnitude of da and db for P88 truncated division by 2^L and 2^(2*L)
  wire da_neg = da[W+2];
  wire db_neg = db[W+2];
  wire [W+2:0] da_abs = da_neg ? (-da) : da;
  wire [W+2:0] db_abs = db_neg ? (-db) : db;

  wire [W+2:0] da_div_L  = da_abs >> L;
  wire [W+2:0] da_div_2L = ((2 * L) < (W + 3)) ? (da_abs >> (2 * L)) : {(W+3){1'b0}};
  wire [W+2:0] db_div_L  = db_abs >> L;

  wire signed [W+2:0] sda_div_L  = da_neg ? -$signed(da_div_L)  : $signed(da_div_L);
  wire signed [W+2:0] sda_div_2L = da_neg ? -$signed(da_div_2L) : $signed(da_div_2L);
  wire signed [W+2:0] sdb_div_L  = db_neg ? -$signed(db_div_L)  : $signed(db_div_L);

  // P88_UnaryWordBounds.v Section 6: mode-map taps
  wire signed [W+2:0] p88_to_lin_a = da - sda_div_L;
  wire signed [W+2:0] p88_to_lin_b = db - sdb_div_L;
  wire signed [W+2:0] p88_to_log_a = da + sda_div_L + sda_div_2L;

  // Displacement shift_l / round-half-away shift_r
  wire [W+2:0] round_bias = (shift_k == 5'd0) ? {(W+3){1'b0}} :
                            ({{(W+2){1'b0}}, 1'b1} << (shift_k - 5'd1));
  wire [W+2:0] da_abs_sr  = (shift_k == 5'd0) ? da_abs : ((da_abs + round_bias) >> shift_k);
  wire signed [W+2:0] dsr = da_neg ? -$signed(da_abs_sr) : $signed(da_abs_sr);
  wire signed [W+2:0] dsl = da <<< shift_k;

  // Angular exact wrap defect (P00G cross_ang_sum_defect_mod)
  wire [ANG_BITS:0] ang_sum_ext = {1'b0, a[ANG_BITS-1:0]} + {1'b0, b[ANG_BITS-1:0]};
  assign ang_wrap = (domain == DOM_ANG) && (op == OP_ADD) && ang_sum_ext[ANG_BITS];

  // O(1) exact cancellation detection on subtraction
  assign cancel_zero = (domain != DOM_ANG) && (op == OP_SUB) && (a == b);

  reg signed [W+2:0] raw;
  wire [ANG_BITS-1:0] ang_a = a[ANG_BITS-1:0];
  wire [ANG_BITS-1:0] ang_b = b[ANG_BITS-1:0];

  always @(*) begin
    raw = {(W+3){1'b0}};
    overflow = 1'b0;
    y = {W{1'b0}};

    if (domain == DOM_ANG) begin
      case (op)
        OP_ADD:       y = {{(W-ANG_BITS){1'b0}}, ang_a + ang_b};
        OP_SUB:       y = {{(W-ANG_BITS){1'b0}}, ang_a - ang_b};
        OP_REFLECT:   y = {{(W-ANG_BITS){1'b0}}, -ang_a};
        OP_TO_LIN:    y = {{(W-ANG_BITS){1'b0}}, ang_a};
        OP_TO_LOG:    y = {{(W-ANG_BITS){1'b0}}, ang_a};
        OP_INDEX_ADD: y = {{(W-ANG_BITS){1'b0}}, ang_a + ang_b};
        OP_SHIFT_L:   y = {{(W-ANG_BITS){1'b0}}, ang_a << shift_k};
        OP_SHIFT_R:   y = {{(W-ANG_BITS){1'b0}}, ang_a >> shift_k};
        default:      y = {W{1'b0}};
      endcase
    end else begin
      case (op)
        OP_ADD:       raw = sa + sb - sM;
        OP_SUB:       raw = sa - sb + sM;
        OP_REFLECT:   raw = (sM <<< 1) - sa;
        OP_TO_LIN:    raw = sM + p88_to_lin_a;
        OP_TO_LOG:    raw = sM + p88_to_log_a;
        OP_INDEX_ADD: raw = sM + p88_to_lin_a + p88_to_lin_b;
        OP_SHIFT_L:   raw = sM + dsl;
        OP_SHIFT_R:   raw = sM + dsr;
        default:      raw = sM;
      endcase

      if (domain == DOM_INT) begin
        if (raw > $signed({4'b0000, {(W-1){1'b1}}}) ||
            raw < -$signed({4'b0001, {(W-1){1'b0}}})) begin
          overflow = 1'b1;
        end
      end else begin
        if (raw < 0 || raw > $signed({3'b000, {W{1'b1}}})) begin
          overflow = 1'b1;
        end
      end

      if (cancel_zero) begin
        y = {W{1'b0}};
        overflow = 1'b0;
      end else begin
        y = raw[W-1:0];
      end
    end
  end
endmodule
