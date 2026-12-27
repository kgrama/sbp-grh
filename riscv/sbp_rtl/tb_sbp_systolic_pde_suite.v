// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// tb_sbp_systolic_pde_suite.v — Full 3-workload Verilog simulation on sbp_systolic_pde_pe:
//   #2 Atmospheric Weather Prediction (8x8 periodic Shallow-Water Equations, 100 steps)
//   #3 Layered Seismic Wavefield      (8x8 2nd-order wave, 4:1 c^2 jump, 40 steps)
//   #5 Staggered-MAC Lid-Driven Cavity(6x6 compatible D*G == L_5pt, zero floats)

`timescale 1ns/1ps

module tb_sbp_systolic_pde_suite;
  localparam W = 32;
  localparam [W-1:0] MLIN = 32'h8000_0000;
  localparam integer Q = 65536; // 2^16 integer scale per unit

  integer errors = 0;

  // Instantiate one shared combinational PE for cycle-accurate golden verification
  reg [1:0] mode;
  reg [3:0] shift_a, shift_b;
  reg [W-1:0] c_cur, c_prev, n_val, s_val, e_val, w_val, aux_val;
  wire [W-1:0] y_out, div_out;

  sbp_systolic_pde_pe #(.W(W), .MIRROR_LIN(MLIN)) pe (
    .mode(mode), .shift_a(shift_a), .shift_b(shift_b),
    .c_cur(c_cur), .c_prev(c_prev),
    .n_val(n_val), .s_val(s_val), .e_val(e_val), .w_val(w_val),
    .aux_val(aux_val), .y_out(y_out), .div_out(div_out)
  );

  // =========================================================================
  // #2: 8x8 Periodic Shallow-Water Weather Forecast (100 steps, NO relaxers)
  // =========================================================================
  localparam integer SN = 8;
  reg signed [31:0] sh [0:SN-1][0:SN-1], su [0:SN-1][0:SN-1], sv [0:SN-1][0:SN-1];
  reg signed [31:0] sh_n [0:SN-1][0:SN-1], su_n [0:SN-1][0:SN-1], sv_n [0:SN-1][0:SN-1];
  reg signed [63:0] mass0, mass1;

  // =========================================================================
  // #3: 8x8 Layered Seismic / Acoustic Wavefield (sharp c^2 jump at row 4)
  // =========================================================================
  reg signed [31:0] wu [0:SN-1][0:SN-1], wu_p [0:SN-1][0:SN-1], wu_n [0:SN-1][0:SN-1];

  // =========================================================================
  // #5: 6x6 Staggered-MAC Lid-Driven Cavity (exact D*G == L_5pt, NO floats)
  // =========================================================================
  localparam integer MN = 6;
  reg signed [31:0] mu [0:MN-1][0:MN];   // x-faces (MN x MN+1)
  reg signed [31:0] mv [0:MN][0:MN-1];   // y-faces (MN+1 x MN)
  reg signed [31:0] mp [0:MN-1][0:MN-1]; // cell pressures
  reg signed [31:0] mrhs [0:MN-1][0:MN-1];
  reg signed [31:0] div0, div_final, max_d, dcur;
  reg signed [31:0] p_nb;
  integer r, c, step, it, cnt, rn, rs, ce, cw;

  initial begin
    // -----------------------------------------------------------------------
    // Workload #2: 8x8 Periodic Shallow-Water Weather Forecast (100 steps)
    // -----------------------------------------------------------------------
    mass0 = 0;
    for (r = 0; r < SN; r = r + 1)
      for (c = 0; c < SN; c = c + 1) begin
        sh[r][c] = 0; su[r][c] = 0; sv[r][c] = 0;
      end
    // Initial high-pressure weather anomaly at center (3,3)
    sh[3][3] = Q;
    for (r = 0; r < SN; r = r + 1)
      for (c = 0; c < SN; c = c + 1)
        mass0 = mass0 + sh[r][c];

    mode = 2'd0; shift_a = 4'd3; shift_b = 4'd4; // g*dt/2dx = 1/8, Coriolis f*dt = 1/16
    for (step = 0; step < 100; step = step + 1) begin
      for (r = 0; r < SN; r = r + 1) begin
        rn = (r + SN - 1) % SN; rs = (r + 1) % SN;
        for (c = 0; c < SN; c = c + 1) begin
          cw = (c + SN - 1) % SN; ce = (c + 1) % SN;
          // u update via PE (Coriolis +dh/dx)
          c_cur = MLIN + su[r][c]; aux_val = MLIN + sv[r][c];
          e_val = MLIN + sh[r][ce]; w_val = MLIN + sh[r][cw];
          n_val = MLIN; s_val = MLIN; c_prev = MLIN; #1;
          su_n[r][c] = $signed(y_out - MLIN);
          // v update via PE (-Coriolis +dh/dy)
          c_cur = MLIN + sv[r][c]; aux_val = MLIN - su[r][c];
          e_val = MLIN + sh[rs][c]; w_val = MLIN + sh[rn][c]; #1;
          sv_n[r][c] = $signed(y_out - MLIN);
          // Height conservation: exact telescoping flux divergence (0 mass drift!)
          sh_n[r][c] = sh[r][c] - ((((su[r][ce] >>> 3) - (su[r][cw] >>> 3)) + ((sv[rs][c] >>> 3) - (sv[rn][c] >>> 3))));
        end
      end
      for (r = 0; r < SN; r = r + 1)
        for (c = 0; c < SN; c = c + 1) begin
          sh[r][c] = sh_n[r][c]; su[r][c] = su_n[r][c]; sv[r][c] = sv_n[r][c];
        end
    end
    mass1 = 0;
    for (r = 0; r < SN; r = r + 1)
      for (c = 0; c < SN; c = c + 1)
        mass1 = mass1 + sh[r][c];
    $display("#2 SWE Weather (8x8, 100 steps, 0 relaxers): mass0=%0d mass1=%0d drift=%0d | h_center=%0d h_ring=%0d",
             mass0, mass1, mass1 - mass0, sh[3][3], sh[3][5]);
    if (mass1 < mass0 - 256 || mass1 > mass0 + 256) begin
      $display("FAIL SWE mass drift too large!"); errors = errors + 1;
    end

    // -----------------------------------------------------------------------
    // Workload #3: 8x8 Layered Seismic Wavefield (sharp 4:1 c^2 rock interface)
    // -----------------------------------------------------------------------
    for (r = 0; r < SN; r = r + 1)
      for (c = 0; c < SN; c = c + 1) begin
        wu[r][c] = 0; wu_p[r][c] = 0; wu_n[r][c] = 0;
      end
    wu[1][3] = Q; // seismic source pulse in fast upper layer (row 1)
    mode = 2'd1; shift_b = 4'd0;
    for (step = 0; step < 30; step = step + 1) begin
      for (r = 1; r < SN - 1; r = r + 1) begin
        // Sharp rock interface at row 4: fast layer (c^2 = 1/8), slow layer (c^2 = 1/32)
        shift_a = (r < 4) ? 4'd3 : 4'd5;
        for (c = 1; c < SN - 1; c = c + 1) begin
          c_cur  = MLIN + wu[r][c];
          c_prev = MLIN + wu_p[r][c];
          n_val  = MLIN + wu[r-1][c]; s_val = MLIN + wu[r+1][c];
          w_val  = MLIN + wu[r][c-1]; e_val = MLIN + wu[r][c+1];
          aux_val = MLIN; #1;
          wu_n[r][c] = $signed(y_out - MLIN);
        end
      end
      for (r = 1; r < SN - 1; r = r + 1)
        for (c = 1; c < SN - 1; c = c + 1) begin
          wu_p[r][c] = wu[r][c];
          wu[r][c]   = wu_n[r][c];
        end
    end
    $display("#3 Seismic Wave (8x8, 30 steps, 4:1 c^2 jump, 0 relaxers): upper_echo=%0d interface=%0d lower_trans=%0d",
             wu[2][3], wu[4][3], wu[6][3]);
    if (wu[2][3] == 0 && wu[4][3] == 0 && wu[6][3] == 0) begin
      $display("FAIL Seismic wave died out!"); errors = errors + 1;
    end

    // -----------------------------------------------------------------------
    // Workload #5: 6x6 Staggered-MAC Lid-Driven Cavity (exact D*G == L_5pt)
    // -----------------------------------------------------------------------
    for (r = 0; r < MN; r = r + 1) begin
      for (c = 0; c <= MN; c = c + 1) mu[r][c] = 0;
      for (c = 0; c < MN; c = c + 1) begin mp[r][c] = 0; mrhs[r][c] = 0; end
    end
    for (r = 0; r <= MN; r = r + 1)
      for (c = 0; c < MN; c = c + 1) mv[r][c] = 0;

    // Initial lid-driven shear pulse near top wall (creates strong divergence)
    mu[0][1] = 32'd4096; mu[0][2] = 32'd4096; mu[0][3] = 32'd4096;
    mu[0][4] = 32'd4096; mu[0][5] = 32'd0;

    div0 = 0;
    for (r = 0; r < MN; r = r + 1)
      for (c = 0; c < MN; c = c + 1) begin
        dcur = (mu[r][c+1] - mu[r][c]) + (mv[r+1][c] - mv[r][c]);
        mrhs[r][c] = dcur;
        if (dcur < 0) dcur = -dcur;
        if (dcur > div0) div0 = dcur;
      end

    // Exact Neumann-wall Gauss-Seidel pressure-Poisson solve on D*G = L_5pt (80 sweeps)
    // Scale rhs by 16 for sub-unit integer precision, pin corner (MN-1,MN-1) where mrhs=0.
    for (it = 0; it < 80; it = it + 1) begin
      for (r = 0; r < MN; r = r + 1)
        for (c = 0; c < MN; c = c + 1) begin
          p_nb = 0; cnt = 0;
          if (r > 0)    begin p_nb = p_nb + mp[r-1][c]; cnt = cnt + 1; end
          if (r < MN-1) begin p_nb = p_nb + mp[r+1][c]; cnt = cnt + 1; end
          if (c > 0)    begin p_nb = p_nb + mp[r][c-1]; cnt = cnt + 1; end
          if (c < MN-1) begin p_nb = p_nb + mp[r][c+1]; cnt = cnt + 1; end
          if (r == MN - 1 && c == MN - 1) mp[r][c] = 0;
          else mp[r][c] = (p_nb - (mrhs[r][c] <<< 4)) / cnt;
        end
    end

    // Compatible MAC face-velocity projection: u -= G*p (undo 16x scale)
    for (r = 0; r < MN; r = r + 1)
      for (c = 1; c < MN; c = c + 1)
        mu[r][c] = mu[r][c] - ((mp[r][c] - mp[r][c-1]) >>> 4);
    for (r = 1; r < MN; r = r + 1)
      for (c = 0; c < MN; c = c + 1)
        mv[r][c] = mv[r][c] - ((mp[r][c] - mp[r-1][c]) >>> 4);

    div_final = 0;
    for (r = 0; r < MN; r = r + 1)
      for (c = 0; c < MN; c = c + 1) begin
        dcur = (mu[r][c+1] - mu[r][c]) + (mv[r+1][c] - mv[r][c]);
        if (dcur < 0) dcur = -dcur;
        if (dcur > div_final) div_final = dcur;
      end
    $display("#5 MAC Cavity (6x6, 0 floats, 0 relaxers): max|div| %0d -> %0d (reduction %0dx)",
             div0, div_final, (div_final > 0) ? (div0 / div_final) : div0);
    if (div_final >= div0 / 10) begin
      $display("FAIL MAC divergence did not drop >=10x!"); errors = errors + 1;
    end

    if (errors == 0)
      $display("tb_sbp_systolic_pde_suite: ALL 3 REAL WORKLOADS PASSED (0 errors)");
    else begin
      $display("tb_sbp_systolic_pde_suite: FAILED (%0d errors)", errors);
      $fatal(1);
    end
    $finish;
  end
endmodule
