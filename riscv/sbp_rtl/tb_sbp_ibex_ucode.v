// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// tb_sbp_ibex_ucode.v — Self-checking testbench for sbp_ibex_ucode_top
// verifying cycle counts (7 cycles standard, 8 cycles CMUL/CDIV), PC,
// mcycle, minstret, x0=0, standard 0x33 replacements, 0x0B ops, and
// 0x2B rebasing ops.

`timescale 1ns/1ps

module tb_sbp_ibex_ucode;

  reg         clk;
  reg         rst_n;
  reg  [31:0] instr_i;
  wire [31:0] pc_o, mcycle_o, minstret_o, beta_o, acc_o;
  wire [2:0]  phase_o;

  integer pass_cnt = 0;
  integer fail_cnt = 0;

  localparam [31:0] H       = 32'h8000_0000;
  localparam [31:0] ONE     = 32'hC000_0000;
  localparam [31:0] NEG_ONE = 32'h3FFF_FFFF;
  localparam [31:0] E_WORD  = 32'hC080_0000;
  localparam [31:0] E2_WORD = 32'hC100_0000;
  localparam [31:0] POS_INF = 32'hFFFF_FFFE;
  localparam [31:0] NAN_W   = 32'hFFFF_FFFF;

  // R-type packer: {f7[6:0], rs2[4:0], rs1[4:0], f3[2:0], rd[4:0], opc[6:0]}
  function [31:0] rtype;
    input [6:0] opc;
    input [4:0] rd;
    input [2:0] f3;
    input [4:0] rs1;
    input [4:0] rs2;
    input [6:0] f7;
    begin
      rtype = {f7, rs2, rs1, f3, rd, opc};
    end
  endfunction

  sbp_ibex_ucode_top dut (
    .clk        (clk),
    .rst_n      (rst_n),
    .instr_i    (instr_i),
    .pc_o       (pc_o),
    .mcycle_o   (mcycle_o),
    .minstret_o (minstret_o),
    .beta_o     (beta_o),
    .acc_o      (acc_o),
    .phase_o    (phase_o)
  );

  initial clk = 1'b0;
  always #5 clk = ~clk;

  // Run one instruction from PH_FETCH until it returns to PH_FETCH; return cycles
  task run_instr;
    input  [31:0] ins;
    output integer cyc;
    begin
      instr_i = ins;
      cyc = 0;
      @(posedge clk); #1; cyc = cyc + 1;
      while (phase_o != 3'd0 && cyc < 20) begin
        @(posedge clk); #1; cyc = cyc + 1;
      end
    end
  endtask

  task check_eq;
    input [255:0] label;
    input [31:0]  got;
    input [31:0]  exp;
    begin
      if (got === exp) begin
        pass_cnt = pass_cnt + 1;
      end else begin
        $display("FAIL [%0s]: got 0x%08x, expected 0x%08x", label, got, exp);
        fail_cnt = fail_cnt + 1;
      end
    end
  endtask

  integer c;
  reg [31:0] prev_pc, prev_cyc, prev_ins;

  initial begin
    rst_n   = 1'b0;
    instr_i = 32'd0;
    repeat (2) @(posedge clk);
    #1;
    rst_n = 1'b1;

    // Seed registers directly for deterministic arithmetic tests
    dut.regs_q[1] = ONE;
    dut.regs_q[2] = NEG_ONE;
    dut.regs_q[3] = E_WORD;
    dut.regs_q[4] = 32'hFFFF_FFF0; // near saturation for RADD

    check_eq("reset_pc", pc_o, H);
    check_eq("reset_mcycle", mcycle_o, H);
    check_eq("reset_minstret", minstret_o, H);

    // 1. RV32I ADD x5, x1, x2 -> 0x7FFF_FFFF (7 cycles)
    prev_pc = pc_o; prev_cyc = mcycle_o; prev_ins = minstret_o;
    run_instr(rtype(7'h33, 5'd5, 3'h0, 5'd1, 5'd2, 7'h00), c);
    check_eq("ADD_cycles", c, 32'd7);
    check_eq("ADD_res", dut.regs_q[5], 32'h7FFF_FFFF);
    check_eq("ADD_pc", pc_o, prev_pc + 32'd4);
    check_eq("ADD_cyc", mcycle_o, prev_cyc + 32'd1);
    check_eq("ADD_ins", minstret_o, prev_ins + 32'd1);

    // 2. RV32I SUB x6, x3, x3 -> H (mirror identity, 7 cycles)
    run_instr(rtype(7'h33, 5'd6, 3'h0, 5'd3, 5'd3, 7'h20), c);
    check_eq("SUB_cycles", c, 32'd7);
    check_eq("SUB_self", dut.regs_q[6], H);

    // 3. RV32M MUL x7, x3, x3 -> E^2 (7 cycles)
    run_instr(rtype(7'h33, 5'd7, 3'h0, 5'd3, 5'd3, 7'h01), c);
    check_eq("MUL_cycles", c, 32'd7);
    check_eq("MUL_e_sq", dut.regs_q[7], E2_WORD);

    // 4. RV32M DIV x8, x7, x3 -> E (7 cycles)
    run_instr(rtype(7'h33, 5'd8, 3'h4, 5'd7, 5'd3, 7'h01), c);
    check_eq("DIV_cycles", c, 32'd7);
    check_eq("DIV_e", dut.regs_q[8], E_WORD);

    // 5. XNOR_SIGN x9, x1, x3 (same sign -> ONE), x10, x1, x2 (opp -> 0)
    run_instr(rtype(7'h0B, 5'd9, 3'd4, 5'd1, 5'd3, 7'd3), c);
    check_eq("XNOR_same", dut.regs_q[9], ONE);
    run_instr(rtype(7'h0B, 5'd10, 3'd4, 5'd1, 5'd2, 7'd3), c);
    check_eq("XNOR_opp", dut.regs_q[10], 32'd0);

    // 6. CANCEL_ZERO x11, x1, x2 -> 0
    run_instr(rtype(7'h0B, 5'd11, 3'd0, 5'd1, 5'd2, 7'd0), c);
    check_eq("CANCEL_ZERO", dut.regs_q[11], 32'd0);

    // 7. CONST_POS_INF x12, CONST_NAN x13
    run_instr(rtype(7'h0B, 5'd12, 3'd5, 5'd0, 5'd0, 7'd2), c);
    check_eq("CONST_POS_INF", dut.regs_q[12], POS_INF);
    run_instr(rtype(7'h0B, 5'd13, 3'd5, 5'd0, 5'd0, 7'd3), c);
    check_eq("CONST_NAN", dut.regs_q[13], NAN_W);

    // 8. IS_SENTINEL / IS_FINITE / CLASSIFY / SIGN
    run_instr(rtype(7'h0B, 5'd14, 3'd4, 5'd13, 5'd0, 7'd1), c);
    check_eq("IS_SENT_NAN", dut.regs_q[14], ONE);
    run_instr(rtype(7'h0B, 5'd15, 3'd4, 5'd13, 5'd0, 7'd5), c);
    check_eq("SIGN_NAN", dut.regs_q[15], 32'd0);
    run_instr(rtype(7'h0B, 5'd16, 3'd4, 5'd1, 5'd0, 7'd5), c);
    check_eq("SIGN_POS", dut.regs_q[16], ONE);
    run_instr(rtype(7'h0B, 5'd17, 3'd4, 5'd2, 5'd0, 7'd5), c);
    check_eq("SIGN_NEG", dut.regs_q[17], NEG_ONE);

    // 9. NEG x18, x1 -> NEG_ONE; RECIP x19, x1 -> 0xBFFF_FFFF
    run_instr(rtype(7'h0B, 5'd18, 3'd2, 5'd1, 5'd0, 7'd0), c);
    check_eq("NEG_ONE", dut.regs_q[18], NEG_ONE);
    run_instr(rtype(7'h0B, 5'd19, 3'd2, 5'd1, 5'd0, 7'd1), c);
    check_eq("RECIP_ONE", dut.regs_q[19], 32'hBFFF_FFFF);

    // 10. RADD saturating x20, x4, x4 (0xFFFF_FFF0 + 0xFFFF_FFF0 - 0x8000_0000 overflows -> rebases beta!)
    run_instr(rtype(7'h2B, 5'd20, 3'd0, 5'd4, 5'd4, 7'd0), c);
    check_eq("RADD_cycles", c, 32'd7);
    check_eq("RADD_beta_inc", beta_o, H + 32'd1);

    // 11. CMUL x21, x3, x1 (polar complex, 8 cycles!)
    run_instr(rtype(7'h0B, 5'd21, 3'd3, 5'd3, 5'd1, 7'd0), c);
    check_eq("CMUL_cycles", c, 32'd8);

    // 12. Write to x0 stays 0
    run_instr(rtype(7'h33, 5'd0, 3'h0, 5'd3, 5'd3, 7'h00), c);
    check_eq("X0_ZERO", dut.regs_q[0], 32'd0);

    // 13. Invalid opcode does NOT increment minstret (7 cycles)
    prev_ins = minstret_o;
    prev_cyc = mcycle_o;
    run_instr(32'hFFFF_FF7F, c);
    check_eq("INV_cycles", c, 32'd7);
    check_eq("INV_minstret_hold", minstret_o, prev_ins);
    check_eq("INV_mcycle_inc", mcycle_o, prev_cyc + 32'd1);

    $display("========================================");
    $display("TB DONE: %0d passed, %0d failed", pass_cnt, fail_cnt);
    $display("========================================");
    if (fail_cnt != 0) $fatal(1, "Testbench failures detected");
    $finish;
  end

endmodule
