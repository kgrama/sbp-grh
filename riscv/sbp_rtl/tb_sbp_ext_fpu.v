`timescale 1ns/1ps
module tb_sbp_ext_fpu;
  localparam [31:0] H       = 32'h8000_0000;
  localparam [31:0] ONE     = 32'hC000_0000;
  localparam [31:0] POS_INF = 32'hFFFF_FFFE;
  localparam [31:0] NAN_W   = 32'hFFFF_FFFF;

  reg         clk = 1'b0;
  reg         rst_n = 1'b0;
  reg         req_valid = 1'b0;
  wire        req_ready;
  reg  [31:0] req_instr = 32'd0, req_rs1 = 32'd0, req_rs2 = 32'd0, req_rs3 = 32'd0;
  wire        rsp_valid;
  reg         rsp_ready = 1'b1;
  wire [31:0] rsp_data, rsp_data2, rsp_beta;
  wire        rsp_is_sent, rsp_illegal;

  integer pass_cnt = 0, fail_cnt = 0;

  always #5 clk = ~clk;

  sbp_ext_fpu dut (
    .clk(clk), .rst_n(rst_n),
    .req_valid(req_valid), .req_ready(req_ready),
    .req_instr(req_instr), .req_rs1(req_rs1), .req_rs2(req_rs2), .req_rs3(req_rs3),
    .rsp_valid(rsp_valid), .rsp_ready(rsp_ready),
    .rsp_data(rsp_data), .rsp_data2(rsp_data2), .rsp_beta(rsp_beta),
    .rsp_is_sent(rsp_is_sent), .rsp_illegal(rsp_illegal)
  );

  function [31:0] enc;
    input [6:0] opc, f7;
    input [2:0] f3;
    begin
      enc = {f7, 5'd2, 5'd1, f3, 5'd3, opc};
    end
  endfunction

  task issue;
    input [31:0] ins, a, b, c;
    output integer cyc;
    begin
      cyc = 0;
      @(negedge clk);
      req_instr = ins; req_rs1 = a; req_rs2 = b; req_rs3 = c; req_valid = 1'b1;
      @(posedge clk);
      cyc = 1;
      @(negedge clk);
      req_valid = 1'b0;
      while (!rsp_valid) begin
        @(posedge clk);
        cyc = cyc + 1;
        @(negedge clk);
      end
    end
  endtask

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

  integer c;
  initial begin
    repeat (2) @(posedge clk);
    rst_n = 1'b1;

    // 1. 0x33 stock RV32 ADD must be rejected as illegal by external FPU
    issue(enc(7'h33, 7'h00, 3'd0), H + 32'd5, H + 32'd7, H, c);
    check("reject_0x33", {31'd0, rsp_illegal}, 32'd1);
    check("reject_cyc", c, 32'd1);

    // 2. 0x0B CANCEL_ZERO (exact mirror partners)
    issue(enc(7'h0B, 7'h00, 3'd0), H + 32'd42, H - 32'd43, H, c);
    check("cancel_zero", rsp_data, 32'd0);
    check("cancel_cyc", c, 32'd1);

    // 3. 0x0B NEG & RECIP
    issue(enc(7'h0B, 7'h00, 3'd2), 32'h8000_0005, 32'd0, 32'd0, c);
    check("neg", rsp_data, ~32'h8000_0005);
    issue(enc(7'h0B, 7'h01, 3'd2), 32'hC000_0005, 32'd0, 32'd0, c);
    check("recip", rsp_data, 32'hBFFF_FFFA);

    // 4. 0x0B MUL3 (3-operand exact single cycle)
    issue(enc(7'h0B, 7'h02, 3'd1), ONE + 32'd10, ONE + 32'd20, ONE + 32'd30, c);
    check("mul3", rsp_data, ONE + 32'd60);
    check("mul3_cyc", c, 32'd1);

    // 5. 0x0B CMUL (2 cycles: radial AxMult(rs1,rs2) + phase AxSign(rs2,rs3))
    issue(enc(7'h0B, 7'h00, 3'd3), ONE + 32'd10, ONE + 32'd5, H + 32'd7, c);
    check("cmul_rad", rsp_data, ONE + 32'd15);
    check("cmul_ph",  rsp_data2, ONE + 32'd12);
    check("cmul_cyc", c, 32'd2);

    // 6. 0x0B Sentinel constants & predicates
    issue(enc(7'h0B, 7'h03, 3'd5), 32'd0, 32'd0, 32'd0, c);
    check("const_nan", rsp_data, NAN_W);
    issue(enc(7'h0B, 7'h01, 3'd4), POS_INF, 32'd0, 32'd0, c);
    check("is_sent", rsp_data, ONE);
    check("sent_flag", {31'd0, rsp_is_sent}, 32'd1);

    // 7. 0x2B RMUL self-scaling overflow -> fixed +Q step & beta+1
    issue(enc(7'h2B, 7'h02, 3'd0), 32'hF000_0000, 32'hF000_0000, ONE, c);
    check("rmul_beta", rsp_beta, H + 32'd1);
    check("rmul_cyc", c, 32'd1);

    $display("EXT_FPU TB DONE: %0d passed, %0d failed", pass_cnt, fail_cnt);
    if (fail_cnt != 0) $fatal(1);
    $finish;
  end
endmodule
