`timescale 1ns/1ps
module tb_sbp_alu_replace;
  localparam [31:0] H       = 32'h8000_0000;
  localparam [31:0] ONE     = 32'hC000_0000;
  localparam [31:0] POS_INF = 32'hFFFF_FFFE;
  localparam [31:0] NAN_W   = 32'hFFFF_FFFF;

  reg  [31:0] instr = 32'd0, op_a = 32'd0, op_b = 32'd0, op_c = 32'd0, beta_in = H;
  reg         phase_sel = 1'b0;
  wire [31:0] res, beta_out;
  wire        same_sign, a_is_sent, b_is_sent, is_ibex_repl, valid, illegal;

  integer pass_cnt = 0, fail_cnt = 0;

  sbp_alu_replace dut (
    .instr(instr), .op_a(op_a), .op_b(op_b), .op_c(op_c),
    .beta_in(beta_in), .phase_sel(phase_sel),
    .res(res), .beta_out(beta_out),
    .same_sign(same_sign), .a_is_sent(a_is_sent), .b_is_sent(b_is_sent),
    .is_ibex_repl(is_ibex_repl), .valid(valid), .illegal(illegal)
  );

  function [31:0] enc;
    input [6:0] opc, f7;
    input [2:0] f3;
    begin
      enc = {f7, 5'd2, 5'd1, f3, 5'd3, opc};
    end
  endfunction

  task check;
    input [127:0] name;
    input [31:0] got, exp;
    begin
      if (got === exp) pass_cnt = pass_cnt + 1;
      else begin
        $display("FAIL %0s: got=%h exp=%h", name, got, exp);
        fail_cnt = fail_cnt + 1;
      end
    end
  endtask

  task apply;
    input [31:0] ins, a, b, c, bi;
    input        ps;
    begin
      instr = ins; op_a = a; op_b = b; op_c = c; beta_in = bi; phase_sel = ps;
      #1;
    end
  endtask

  initial begin
    // 1. 0x33 Drop-in Ibex RV32I/M replacements
    apply(enc(7'h33, 7'h00, 3'd0), H + 32'd5, H + 32'd7, H, H, 1'b0);
    check("repl_flag", {31'd0, is_ibex_repl}, 32'd1);
    check("rv32_add",  res, H + 32'd12);

    apply(enc(7'h33, 7'h20, 3'd0), H + 32'd12, H + 32'd5, H, H, 1'b0);
    check("rv32_sub",  res, H + 32'd7);

    apply(enc(7'h33, 7'h01, 3'd0), ONE + 32'd10, ONE + 32'd20, ONE, H, 1'b0);
    check("rv32_mul",  res, ONE + 32'd30);

    apply(enc(7'h33, 7'h01, 3'd4), ONE + 32'd30, ONE + 32'd10, ONE, H, 1'b0);
    check("rv32_div",  res, ONE + 32'd20);

    // 2. 0x0B Custom-0 ops
    apply(enc(7'h0B, 7'h00, 3'd0), H + 32'd42, H - 32'd43, H, H, 1'b0);
    check("cancel_zero", res, 32'd0);

    apply(enc(7'h0B, 7'h02, 3'd1), ONE + 32'd10, ONE + 32'd20, ONE + 32'd30, H, 1'b0);
    check("mul3", res, ONE + 32'd60);

    apply(enc(7'h0B, 7'h00, 3'd2), 32'h8000_0005, 32'd0, 32'd0, H, 1'b0);
    check("neg", res, ~32'h8000_0005);

    apply(enc(7'h0B, 7'h01, 3'd2), 32'hC000_0005, 32'd0, 32'd0, H, 1'b0);
    check("recip", res, 32'hBFFF_FFFA);

    // CMUL radial (phase_sel=0) + phase (phase_sel=1) on singleton u_the_alu
    apply(enc(7'h0B, 7'h00, 3'd3), ONE + 32'd10, ONE + 32'd5, H + 32'd7, H, 1'b0);
    check("cmul_rad", res, ONE + 32'd15);
    apply(enc(7'h0B, 7'h00, 3'd3), ONE + 32'd10, ONE + 32'd5, H + 32'd7, H, 1'b1);
    check("cmul_ph", res, ONE + 32'd12);

    apply(enc(7'h0B, 7'h01, 3'd4), POS_INF, 32'd0, 32'd0, H, 1'b0);
    check("is_sent", res, ONE);
    check("sent_flag", {31'd0, a_is_sent}, 32'd1);

    apply(enc(7'h0B, 7'h03, 3'd5), 32'd0, 32'd0, 32'd0, H, 1'b0);
    check("const_nan", res, NAN_W);

    // 3. 0x2B Self-scaling ops
    apply(enc(7'h2B, 7'h02, 3'd0), 32'hF000_0000, 32'hF000_0000, ONE, H, 1'b0);
    check("rmul_beta", beta_out, H + 32'd1);

    // 4. Illegal opcode rejected
    apply(enc(7'h7F, 7'h00, 3'd0), 32'd0, 32'd0, 32'd0, H, 1'b0);
    check("illegal", {31'd0, illegal}, 32'd1);

    $display("ALU_REPLACE TB DONE: %0d passed, %0d failed", pass_cnt, fail_cnt);
    if (fail_cnt != 0) $fatal(1);
    $finish;
  end
endmodule
