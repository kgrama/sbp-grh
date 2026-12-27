// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// sbp_systolic_array.v — Parameterized ROWS x COLS SBP Systolic Array
// with per-PE microsequencers implementing:
//   - mode = 0: Complex Polar PE wave propagation (eastward rho/theta systolic links)
//   - mode = 1: 2D PDE 5-point stencil mesh (zero Fejer projection, zero relaxers!)

`timescale 1ns/1ps

module sbp_systolic_array #(
  parameter ROWS = 4,
  parameter COLS = 4,
  parameter WR   = 16,
  parameter WT   = 16,
  parameter [WR-1:0] MIRROR_LOG = 16'hC000,
  parameter [WR-1:0] MIRROR_LIN = 16'h8000,
  parameter ALPHA_SHIFT = 3
) (
  input  wire                        clk,
  input  wire                        rst_n,
  input  wire                        start,
  input  wire                        mode,
  // West edge polar injection (one (rho, theta) per row)
  input  wire [ROWS*WR-1:0]          west_rho_in,
  input  wire [ROWS*WT-1:0]          west_th_in,
  // Shared rotation/weight word per column
  input  wire [COLS*WR-1:0]          col_w_rho,
  input  wire [COLS*WT-1:0]          col_w_th,
  // Boundary PDE values (Dirichlet MIRROR_LIN = 0 displacement on outer walls)
  input  wire [WR-1:0]               pde_bc_north,
  input  wire [WR-1:0]               pde_bc_south,
  input  wire [WR-1:0]               pde_bc_west,
  input  wire [WR-1:0]               pde_bc_east,
  // East edge polar outputs (one (rho, theta) per row)
  output wire [ROWS*WR-1:0]          east_rho_out,
  output wire [ROWS*WT-1:0]          east_th_out,
  // Full PDE state readout (ROWS*COLS cells)
  output wire [ROWS*COLS*WR-1:0]     pde_u_out,
  output wire [ROWS*COLS-1:0]        pe_done,
  output wire [ROWS*COLS*4-1:0]      pe_rebase_sf
);
  wire [WR-1:0] pe_rho [0:ROWS-1][0:COLS-1];
  wire [WT-1:0] pe_th  [0:ROWS-1][0:COLS-1];
  wire [WR-1:0] pe_u   [0:ROWS-1][0:COLS-1];

  genvar r, c;
  generate
    for (r = 0; r < ROWS; r = r + 1) begin : gen_row
      for (c = 0; c < COLS; c = c + 1) begin : gen_col
        localparam integer IDX = r * COLS + c;

        // Eastward polar systolic links (boundary-guarded for zero warnings)
        wire [WR-1:0] in_rho;
        wire [WT-1:0] in_th;
        if (c == 0) begin : gen_w_bc
          assign in_rho = west_rho_in[r*WR +: WR];
          assign in_th  = west_th_in[r*WT +: WT];
        end else begin : gen_w_pe
          assign in_rho = pe_rho[r][c-1];
          assign in_th  = pe_th[r][c-1];
        end

        // 2D 5-point PDE neighbor links (no relaxers, boundary-guarded)
        wire [WR-1:0] nb_n, nb_s, nb_w, nb_e;
        if (r == 0) begin : gen_n_bc
          assign nb_n = pde_bc_north;
        end else begin : gen_n_pe
          assign nb_n = pe_u[r-1][c];
        end
        if (r == ROWS - 1) begin : gen_s_bc
          assign nb_s = pde_bc_south;
        end else begin : gen_s_pe
          assign nb_s = pe_u[r+1][c];
        end
        if (c == 0) begin : gen_pw_bc
          assign nb_w = pde_bc_west;
        end else begin : gen_pw_pe
          assign nb_w = pe_u[r][c-1];
        end
        if (c == COLS - 1) begin : gen_pe_bc
          assign nb_e = pde_bc_east;
        end else begin : gen_pe_pe
          assign nb_e = pe_u[r][c+1];
        end

        sbp_systolic_pe #(
          .WR(WR),
          .WT(WT),
          .MIRROR_LOG(MIRROR_LOG),
          .MIRROR_LIN(MIRROR_LIN),
          .ALPHA_SHIFT(ALPHA_SHIFT)
        ) u_pe (
          .clk(clk),
          .rst_n(rst_n),
          .start(start),
          .mode(mode),
          .rho_in(in_rho),
          .th_in(in_th),
          .w_rho(col_w_rho[c*WR +: WR]),
          .w_th(col_w_th[c*WT +: WT]),
          .u_n(nb_n),
          .u_s(nb_s),
          .u_e(nb_e),
          .u_w(nb_w),
          .rho_out(pe_rho[r][c]),
          .th_out(pe_th[r][c]),
          .u_out(pe_u[r][c]),
          .rebase_sf(pe_rebase_sf[IDX*4 +: 4]),
          .uc_state(),
          .done(pe_done[IDX])
        );

        assign pde_u_out[IDX*WR +: WR] = pe_u[r][c];
      end
      assign east_rho_out[r*WR +: WR] = pe_rho[r][COLS-1];
      assign east_th_out[r*WT +: WT]  = pe_th[r][COLS-1];
    end
  endgenerate
endmodule
