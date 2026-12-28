// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// sbp_systolic_pe.v — Microsequenced SBP Processing Element (PE) for
//   Mode 0 (Complex Polar PE):  rho_out = rho_a + rho_b - MIRROR_LOG (with rebase sf)
//                               th_out  = (th_a + th_b) mod 2^WT
//                               (0 multipliers, 0 sin/cos, 0 drift, exact 1/z)
//   Mode 1 (PDE 5-pt Stencil):  u_next  = u + ((u_N + u_S + u_E + u_W - 4*u) >>> alpha_shift)
//                               (NO Fejer projection, NO damping relaxers!)
//
// Per-PE microsequencer FSM (uc_state[1:0]):
//   2'd0 = UC_IDLE   : ready for next wave tick
//   2'd1 = UC_LOAD   : capture wave-front operands & issue domain op
//   2'd2 = UC_EXEC   : execute complex polar MAC or 5-point PDE stencil update
//   2'd3 = UC_WB     : register output to east/south systolic links & assert done

`timescale 1ns/1ps

module sbp_systolic_pe #(
  parameter WR = 16,
  parameter WT = 16,
  parameter [WR-1:0] MIRROR_LOG = 16'hC000,
  parameter [WR-1:0] MIRROR_LIN = 16'h8000,
  parameter ALPHA_SHIFT = 3 // diffusion step alpha = 2^(-3) = 0.125 (explicit 3D/2D stable CFL)
) (
  input  wire             clk,
  input  wire             rst_n,
  input  wire             start,
  input  wire             mode,       // 0 = Complex Polar PE, 1 = PDE 5-pt Stencil (no relaxers)
  // Polar Complex PE inputs (mode = 0)
  input  wire [WR-1:0]    rho_in,
  input  wire [WT-1:0]    th_in,
  input  wire [WR-1:0]    w_rho,
  input  wire [WT-1:0]    w_th,
  // PDE 5-point Stencil neighbor inputs (mode = 1, sign-mirror LIN domain)
  input  wire [WR-1:0]    u_n,
  input  wire [WR-1:0]    u_s,
  input  wire [WR-1:0]    u_e,
  input  wire [WR-1:0]    u_w,
  // Registered systolic outputs
  output reg  [WR-1:0]    rho_out,
  output reg  [WT-1:0]    th_out,
  output reg  [WR-1:0]    u_out,
  output reg  [3:0]       rebase_sf,  // scale-factor bump count on rho overflow
  output reg  [1:0]       uc_state,
  output reg              done
);
  localparam [1:0] UC_IDLE = 2'd0;
  localparam [1:0] UC_LOAD = 2'd1;
  localparam [1:0] UC_EXEC = 2'd2;
  localparam [1:0] UC_WB   = 2'd3;

  // Latch inputs during UC_LOAD
  reg             mode_r;
  reg [WR-1:0]    rho_r, wr_r;
  reg [WT-1:0]    th_r, wt_r;
  reg [WR-1:0]    un_r, us_r, ue_r, uw_r;

  // Polar Complex PE datapath (multiplicative mirror + modular angle ring)
  localparam [WR-1:0] RHO_Q  = {2'b01, {(WR-2){1'b0}}};             // Q = 16'h4000 for WR=16
  localparam [WR-1:0] RHO_LO = {1'b1,  {(WR-1){1'b0}}};             // H = 16'h8000 for WR=16
  localparam [WR-1:0] RHO_HI = {WR{1'b1}} - {{(WR-2){1'b0}}, 2'd2}; // TOP = 16'hFFFD for WR=16

  wire signed [WR+1:0] d_rho_a = $signed({2'b00, rho_r}) - $signed({2'b00, MIRROR_LOG});
  wire signed [WR+1:0] d_rho_b = $signed({2'b00, wr_r})  - $signed({2'b00, MIRROR_LOG});
  wire signed [WR+1:0] d_rho_sum = d_rho_a + d_rho_b;
  wire signed [WR+1:0] rho_raw = $signed({2'b00, MIRROR_LOG}) + d_rho_sum;
  wire rho_ovf_hi = (rho_raw > $signed({2'b00, RHO_HI}));
  wire rho_ovf_lo = (rho_raw < $signed({2'b00, RHO_LO}));
  // Constant-step +/-Q rebase (matches sbp_rebasing_mirror_adder_lowered.v; preserves log scale)
  wire signed [WR+1:0] rho_rebased = rho_ovf_hi ? (rho_raw - $signed({2'b00, RHO_Q})) :
                                     rho_ovf_lo ? (rho_raw + $signed({2'b00, RHO_Q})) :
                                     rho_raw;
  wire [WR-1:0] rho_next = (rho_rebased < $signed({2'b00, RHO_LO})) ? RHO_LO :
                           (rho_rebased > $signed({2'b00, RHO_HI})) ? RHO_HI :
                           rho_rebased[WR-1:0];
  wire [WT-1:0] th_next  = th_r + wt_r; // exact wrap mod 2^WT

  // PDE 5-point Stencil datapath (sign-mirror LIN domain, NO relaxers!)
  wire signed [WR+2:0] du_c = $signed({3'b000, u_out}) - $signed({3'b000, MIRROR_LIN});
  wire signed [WR+2:0] du_n = $signed({3'b000, un_r})  - $signed({3'b000, MIRROR_LIN});
  wire signed [WR+2:0] du_s = $signed({3'b000, us_r})  - $signed({3'b000, MIRROR_LIN});
  wire signed [WR+2:0] du_e = $signed({3'b000, ue_r})  - $signed({3'b000, MIRROR_LIN});
  wire signed [WR+2:0] du_w = $signed({3'b000, uw_r})  - $signed({3'b000, MIRROR_LIN});
  wire signed [WR+2:0] lap5 = (du_n + du_s + du_e + du_w) - (du_c <<< 2);
  wire signed [WR+2:0] du_next = du_c + (lap5 >>> ALPHA_SHIFT);
  wire signed [WR+2:0] u_raw = $signed({3'b000, MIRROR_LIN}) + du_next;
  wire [WR-1:0] u_next = (u_raw < 0) ? {WR{1'b0}} :
                         (u_raw > $signed({3'b000, {WR{1'b1}}})) ? {WR{1'b1}} :
                         u_raw[WR-1:0];

  reg [WR-1:0] rho_exec, u_exec;
  reg [WT-1:0] th_exec;
  reg          ovf_hi_exec, ovf_lo_exec;

  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      uc_state  <= UC_IDLE;
      done      <= 1'b0;
      mode_r    <= 1'b0;
      rho_r     <= MIRROR_LOG;
      wr_r      <= MIRROR_LOG;
      th_r      <= {WT{1'b0}};
      wt_r      <= {WT{1'b0}};
      un_r      <= MIRROR_LIN;
      us_r      <= MIRROR_LIN;
      ue_r      <= MIRROR_LIN;
      uw_r      <= MIRROR_LIN;
      rho_exec  <= MIRROR_LOG;
      th_exec   <= {WT{1'b0}};
      u_exec    <= MIRROR_LIN;
      ovf_hi_exec <= 1'b0;
      ovf_lo_exec <= 1'b0;
      rho_out   <= MIRROR_LOG;
      th_out    <= {WT{1'b0}};
      u_out     <= MIRROR_LIN;
      rebase_sf <= 4'd0;
    end else begin
      done <= 1'b0;
      case (uc_state)
        UC_IDLE: begin
          if (start) begin
            mode_r   <= mode;
            rho_r    <= rho_in;
            th_r     <= th_in;
            wr_r     <= w_rho;
            wt_r     <= w_th;
            un_r     <= u_n;
            us_r     <= u_s;
            ue_r     <= u_e;
            uw_r     <= u_w;
            uc_state <= UC_LOAD;
          end
        end
        UC_LOAD: begin
          uc_state <= UC_EXEC;
        end
        UC_EXEC: begin
          if (!mode_r) begin
            rho_exec    <= rho_next;
            th_exec     <= th_next;
            ovf_hi_exec <= rho_ovf_hi;
            ovf_lo_exec <= rho_ovf_lo;
          end else begin
            u_exec      <= u_next;
            ovf_hi_exec <= 1'b0;
            ovf_lo_exec <= 1'b0;
          end
          uc_state <= UC_WB;
        end
        UC_WB: begin
          if (!mode_r) begin
            rho_out <= rho_exec;
            th_out  <= th_exec;
            if (ovf_hi_exec && rebase_sf != 4'hF)
              rebase_sf <= rebase_sf + 4'd1;
            else if (ovf_lo_exec && rebase_sf != 4'd0)
              rebase_sf <= rebase_sf - 4'd1;
          end else begin
            u_out <= u_exec;
          end
          done     <= 1'b1;
          uc_state <= UC_IDLE;
        end
        default: uc_state <= UC_IDLE;
      endcase
    end
  end
endmodule
