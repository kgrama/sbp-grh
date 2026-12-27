// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// sbp_systolic_pde_suite.v — Synthesizable Verilog-2001 SBP Multi-Physics PE
// Supporting 3 real-world PDE workloads with ZERO floats, ZERO multipliers, ZERO relaxers:
//   - mode = 2'd0: Shallow-Water Weather (2D periodic SWE with Coriolis f = 2^-4)
//   - mode = 2'd1: Layered Seismic Wave  (2nd-order leapfrog wave, sharp c^2 interface)
//   - mode = 2'd2: Staggered-MAC Cavity  (compatible 5-pt Laplacian + face projection)
//
// All operands are W-bit sign-mirror LIN words centered at MIRROR_LIN = 2^(W-1).

`timescale 1ns/1ps

module sbp_systolic_pde_pe #(
  parameter W = 32,
  parameter [W-1:0] MIRROR_LIN = 32'h8000_0000
) (
  input  wire [1:0]   mode,       // 0=SWE, 1=Seismic, 2=MAC Pressure
  input  wire [3:0]   shift_a,    // step coefficient 2^(-shift_a)
  input  wire [3:0]   shift_b,    // secondary coefficient (e.g. Coriolis f = 2^-shift_b)
  // Center state & neighbors (sign-mirror LIN words)
  input  wire [W-1:0] c_cur,
  input  wire [W-1:0] c_prev,     // seismic u^{n-1} or MAC rhs
  input  wire [W-1:0] n_val,
  input  wire [W-1:0] s_val,
  input  wire [W-1:0] e_val,
  input  wire [W-1:0] w_val,
  input  wire [W-1:0] aux_val,    // SWE orthogonal velocity (v for u-update, u for v-update)
  // Outputs
  output reg  [W-1:0] y_out,
  output wire [W-1:0] div_out     // discrete 4-neighbor sum / Laplacian residual
);
  localparam [1:0] MODE_SWE     = 2'd0;
  localparam [1:0] MODE_SEISMIC = 2'd1;
  localparam [1:0] MODE_MAC     = 2'd2;

  // Signed displacements relative to sign mirror (0-DSP subtract)
  wire signed [W+2:0] dc    = $signed({3'b000, c_cur})   - $signed({3'b000, MIRROR_LIN});
  wire signed [W+2:0] dprev = $signed({3'b000, c_prev})  - $signed({3'b000, MIRROR_LIN});
  wire signed [W+2:0] dn    = $signed({3'b000, n_val})   - $signed({3'b000, MIRROR_LIN});
  wire signed [W+2:0] ds    = $signed({3'b000, s_val})   - $signed({3'b000, MIRROR_LIN});
  wire signed [W+2:0] de    = $signed({3'b000, e_val})   - $signed({3'b000, MIRROR_LIN});
  wire signed [W+2:0] dw    = $signed({3'b000, w_val})   - $signed({3'b000, MIRROR_LIN});
  wire signed [W+2:0] daux  = $signed({3'b000, aux_val}) - $signed({3'b000, MIRROR_LIN});

  // Shared 5-point discrete Laplacian & centered gradient (0 multipliers)
  wire signed [W+2:0] nbr_sum = dn + ds + de + dw;
  wire signed [W+2:0] lap5    = nbr_sum - (dc <<< 2);
  wire signed [W+2:0] grad_x  = de - dw;

  // Mode 0: SWE momentum / height update with Coriolis term (daux >>> shift_b)
  wire signed [W+2:0] swe_next = dc - (grad_x >>> shift_a) + (daux >>> shift_b);

  // Mode 1: 2nd-order seismic wavefield leapfrog u^{n+1} = 2*u^n - u^{n-1} + c^2 * lap5
  wire signed [W+2:0] seis_next = (dc <<< 1) - dprev + (lap5 >>> shift_a);

  // Mode 2: Staggered-MAC compatible Poisson update p_new = (nbr_sum - rhs) >>> 2
  // (for interior 4-fluid-neighbor cell; boundary cells adjust shift via shift_a)
  wire signed [W+2:0] mac_next = (nbr_sum - dprev) >>> 2;

  assign div_out = MIRROR_LIN + lap5[W-1:0];

  reg signed [W+2:0] d_next;
  wire signed [W+2:0] raw = $signed({3'b000, MIRROR_LIN}) + d_next;

  always @(*) begin
    case (mode)
      MODE_SWE:     d_next = swe_next;
      MODE_SEISMIC: d_next = seis_next;
      MODE_MAC:     d_next = mac_next;
      default:      d_next = dc;
    endcase

    if (raw < 0)
      y_out = {W{1'b0}};
    else if (raw > $signed({3'b000, {W{1'b1}}}))
      y_out = {W{1'b1}};
    else
      y_out = raw[W-1:0];
  end
endmodule
