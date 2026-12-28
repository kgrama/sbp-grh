// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// tb_sbp_systolic_array.v — Self-checking testbench for 4x4 SBP Systolic Array
//   Test 1: Mode 0 — Complex Polar PE wave propagation (4 hops, 0-LSB rho drift, exact theta sum)
//   Test 2: Mode 1 — 2D PDE 5-point stencil diffusion (20 steps, NO relaxers, monotonic smoothing)

`timescale 1ns/1ps

module tb_sbp_systolic_array;
  localparam ROWS = 4, COLS = 4, WR = 16, WT = 16;
  localparam [WR-1:0] MIRROR_LOG = 16'hC000;
  localparam [WR-1:0] MIRROR_LIN = 16'h8000;

  reg clk = 0, rst_n = 0, start = 0, mode = 0;
  always #5 clk = ~clk;

  reg  [ROWS*WR-1:0] west_rho_in;
  reg  [ROWS*WT-1:0] west_th_in;
  reg  [COLS*WR-1:0] col_w_rho;
  reg  [COLS*WT-1:0] col_w_th;
  reg  [WR-1:0]      pde_bc_north, pde_bc_south, pde_bc_west, pde_bc_east;
  wire [ROWS*WR-1:0] east_rho_out;
  wire [ROWS*WT-1:0] east_th_out;
  wire [ROWS*COLS*WR-1:0] pde_u_out;
  wire [ROWS*COLS-1:0] pe_done;
  wire [ROWS*COLS*4-1:0] pe_rebase_sf;

  sbp_systolic_array #(
    .ROWS(ROWS), .COLS(COLS), .WR(WR), .WT(WT),
    .MIRROR_LOG(MIRROR_LOG), .MIRROR_LIN(MIRROR_LIN), .ALPHA_SHIFT(3)
  ) dut (
    .clk(clk), .rst_n(rst_n), .start(start), .mode(mode),
    .west_rho_in(west_rho_in), .west_th_in(west_th_in),
    .col_w_rho(col_w_rho), .col_w_th(col_w_th),
    .pde_bc_north(pde_bc_north), .pde_bc_south(pde_bc_south),
    .pde_bc_west(pde_bc_west), .pde_bc_east(pde_bc_east),
    .east_rho_out(east_rho_out), .east_th_out(east_th_out),
    .pde_u_out(pde_u_out), .pe_done(pe_done), .pe_rebase_sf(pe_rebase_sf)
  );

  integer i, step, errors = 0;
  reg [WR-1:0] u_row0_prev, u_row0_cur, u_row1_cur;

  task run_wave;
    input m;
    begin
      mode = m;
      @(posedge clk); start = 1'b1;
      @(posedge clk); start = 1'b0;
      @(posedge pe_done[0]);
      @(posedge clk);
    end
  endtask

  initial begin
    west_rho_in = 0; west_th_in = 0; col_w_rho = 0; col_w_th = 0;
    pde_bc_north = MIRROR_LIN + 16'd1024; // hot top wall
    pde_bc_south = MIRROR_LIN;            // zero bottom wall
    pde_bc_west  = MIRROR_LIN;
    pde_bc_east  = MIRROR_LIN;

    for (i = 0; i < ROWS; i = i + 1) begin
      west_rho_in[i*WR +: WR] = MIRROR_LOG + (i + 1) * 16'd100;
      west_th_in[i*WT +: WT]  = i * 16'd1000;
    end
    for (i = 0; i < COLS; i = i + 1) begin
      col_w_rho[i*WR +: WR] = MIRROR_LOG; // |w| = 1.0 -> exact 0-LSB rho drift across all 4 hops!
      col_w_th[i*WT +: WT]  = 16'd4096;   // 22.5 deg per PE -> 90 deg total across 4 PEs!
    end

    #12 rst_n = 1'b1;

    // Test 1: 4 waves through 4x4 Complex Polar PE array
    for (step = 0; step < 4; step = step + 1)
      run_wave(1'b0);

    for (i = 0; i < ROWS; i = i + 1) begin
      if (east_rho_out[i*WR +: WR] !== (MIRROR_LOG + (i + 1) * 16'd100)) begin
        $display("FAIL POLAR_RHO row %0d: got 0x%04x exp 0x%04x",
                 i, east_rho_out[i*WR +: WR], MIRROR_LOG + (i + 1) * 16'd100);
        errors = errors + 1;
      end
      if (east_th_out[i*WT +: WT] !== (i * 16'd1000 + 16'd16384)) begin
        $display("FAIL POLAR_TH row %0d: got %0d exp %0d",
                 i, east_th_out[i*WT +: WT], i * 16'd1000 + 16'd16384);
        errors = errors + 1;
      end
    end
    $display("Test 1 (Complex Polar 4x4): 0-LSB rho drift & exact 90-deg total rotation across 4 hops");

    // Test 2: 20 PDE 5-point stencil steps (NO relaxers!) with hot north wall (+1024)
    u_row0_prev = MIRROR_LIN;
    for (step = 0; step < 20; step = step + 1)
      run_wave(1'b1);
    u_row0_cur = pde_u_out[1*WR +: WR]; // (r=0, c=1)
    u_row1_cur = pde_u_out[5*WR +: WR]; // (r=1, c=1)
    $display("Test 2 (PDE 5-pt, 20 steps, no relaxers): row0=%0d row1=%0d (above mirror %0d)",
             u_row0_cur - MIRROR_LIN, u_row1_cur - MIRROR_LIN, 0);
    if (!(u_row0_cur > MIRROR_LIN && u_row1_cur > MIRROR_LIN && u_row0_cur > u_row1_cur)) begin
      $display("FAIL PDE: expected u_row0 > u_row1 > MIRROR_LIN");
      errors = errors + 1;
    end

    // Test 3: Mode 0 constant-step +/-Q rebase on rho overflow (0xF000 * 0xF000 -> 0xE000, sf +1)
    west_rho_in[0*WR +: WR] = 16'hF000;
    west_th_in[0*WT +: WT]  = 16'h0000;
    col_w_rho[0*WR +: WR]   = 16'hF000;
    for (i = 1; i < COLS; i = i + 1)
      col_w_rho[i*WR +: WR] = MIRROR_LOG;
    run_wave(1'b0);
    if (pe_rebase_sf[0*4 +: 4] !== 4'd1) begin
      $display("FAIL REBASE_SF: got %0d exp 1", pe_rebase_sf[0*4 +: 4]);
      errors = errors + 1;
    end
    // Propagate through remaining 3 columns (col_w_rho = MIRROR_LOG = 1.0)
    col_w_rho[0*WR +: WR] = MIRROR_LOG;
    for (step = 0; step < 3; step = step + 1)
      run_wave(1'b0);
    if (east_rho_out[0*WR +: WR] !== 16'hE000) begin
      $display("FAIL REBASE_RHO: got 0x%04x exp 0xE000", east_rho_out[0*WR +: WR]);
      errors = errors + 1;
    end
    $display("Test 3 (Constant-step -Q rebase): 0xF000 * 0xF000 -> 0xE000 (rebase_sf=%0d)", pe_rebase_sf[0*4 +: 4]);

    if (errors == 0)
      $display("tb_sbp_systolic_array: ALL TESTS PASSED (0 errors)");
    else begin
      $display("tb_sbp_systolic_array: FAILED (%0d errors)", errors);
      $fatal(1);
    end
    $finish;
  end
endmodule
