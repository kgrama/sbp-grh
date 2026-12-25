// Option 1: Standalone External SBP FPU / Coprocessor (0x0B / 0x2B only)
// Attaches to an unmodified RV32I/M core via a simple valid/ready sidecar interface.
// Strictly ignores 0x33 (handled by stock core); decodes custom-0 (0x0B) and custom-1 (0x2B).
// Uses the singleton Coq-lowered decoder, mirror adder, and self-scaling mirror adder.
module sbp_ext_fpu (
  input  wire        clk,
  input  wire        rst_n,
  input  wire        req_valid,
  output wire        req_ready,
  input  wire [31:0] req_instr,
  input  wire [31:0] req_rs1,
  input  wire [31:0] req_rs2,
  input  wire [31:0] req_rs3,
  output reg         rsp_valid,
  input  wire        rsp_ready,
  output reg  [31:0] rsp_data,
  output reg  [31:0] rsp_data2,
  output reg  [31:0] rsp_beta,
  output reg         rsp_is_sent,
  output reg         rsp_illegal
);
  localparam [31:0] H       = 32'h8000_0000;
  localparam [31:0] ONE     = 32'hC000_0000;
  localparam [31:0] NEG_ONE = 32'h3FFF_FFFF;
  localparam [31:0] TOP     = 32'hFFFF_FFFD;
  localparam [31:0] POS_INF = 32'hFFFF_FFFE;
  localparam [31:0] NAN_W   = 32'hFFFF_FFFF;

  // Singleton Coq-lowered decoder
  wire        dec_valid, dec_is_repl, dec_use_rebase, dec_ax_mult, dec_is_full, dec_is_sub;
  wire [2:0]  dec_f3;
  wire [6:0]  dec_f7;
  wire [4:0]  dec_rd, dec_rs1, dec_rs2;
  wire [31:0] active_instr;

  reg        busy_q;     // 1 while executing phase 2 of CMUL/CDIV
  reg [31:0] instr_q, rs1_q, rs2_q, rs3_q;
  reg [31:0] beta_q;     // persistent self-scaling rebase coordinate

  assign active_instr = busy_q ? instr_q : req_instr;

  sbp_alu_decoder_lowered u_dec (
    .instr        (active_instr),
    .valid        (dec_valid),
    .is_ibex_repl (dec_is_repl),
    .use_rebase   (dec_use_rebase),
    .ax_mult      (dec_ax_mult),
    .is_full      (dec_is_full),
    .is_sub       (dec_is_sub),
    .aux_f3       (dec_f3),
    .aux_f7       (dec_f7),
    .rd           (dec_rd),
    .rs1          (dec_rs1),
    .rs2          (dec_rs2)
  );

  // Only accept 0x0B / 0x2B (reject 0x33 — belongs to stock RV32 core)
  wire is_fpu_op = dec_valid && !dec_is_repl;

  // Singleton Coq-lowered mirror adder (time-multiplexed for CMUL/CDIV phase lane)
  wire [31:0] alu_a    = busy_q ? rs2_q : req_rs1;
  wire [31:0] alu_b    = busy_q ? rs3_q : req_rs2;
  wire [31:0] alu_c    = req_rs3;
  wire        alu_mult = busy_q ? 1'b0  : ((dec_f3 == 3'd3) ? 1'b1 : dec_ax_mult);
  wire        alu_full = busy_q ? 1'b0  : dec_is_full;
  wire        alu_sub  = busy_q ? dec_f7[0] : ((dec_f3 == 3'd3) ? dec_f7[0] : dec_is_sub);
  wire [31:0] alu_y;
  wire        alu_same_sign, alu_a_sent, alu_b_sent;

  sbp_mirror_adder_lowered u_the_alu (
    .ax_mult   (alu_mult),
    .is_full   (alu_full),
    .is_sub    (alu_sub),
    .a         (alu_a),
    .b         (alu_b),
    .c         (alu_c),
    .y         (alu_y),
    .same_sign (alu_same_sign),
    .a_is_sent (alu_a_sent),
    .b_is_sent (alu_b_sent)
  );

  // Singleton Coq-lowered self-scaling (rebasing) mirror adder
  wire [31:0] ralu_y, ralu_beta;
  sbp_rebasing_mirror_adder_lowered u_the_ralu (
    .ax_mult  (dec_ax_mult),
    .is_full  (dec_is_full),
    .is_sub   (dec_is_sub),
    .a        (req_rs1),
    .b        (req_rs2),
    .c        (req_rs3),
    .beta_in  (beta_q),
    .y        (ralu_y),
    .beta_out (ralu_beta)
  );

  // Sentinel classification helper (separated out before sign check)
  reg [31:0] cls_word, sign_word;
  always @(*) begin
    if (req_rs1 == 32'd0)        begin cls_word = 32'd0;   sign_word = 32'd0;   end
    else if (req_rs1 == 32'd1)   begin cls_word = 32'd1;   sign_word = 32'd0;   end
    else if (req_rs1 == POS_INF) begin cls_word = POS_INF; sign_word = 32'd0;   end
    else if (req_rs1 == NAN_W)   begin cls_word = NAN_W;   sign_word = 32'd0;   end
    else if (req_rs1[31])        begin cls_word = ONE;     sign_word = ONE;     end
    else                         begin cls_word = NEG_ONE; sign_word = NEG_ONE; end
  end

  assign req_ready = !busy_q && (!rsp_valid || rsp_ready);

  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      busy_q      <= 1'b0;
      instr_q     <= 32'd0;
      rs1_q       <= 32'd0;
      rs2_q       <= 32'd0;
      rs3_q       <= 32'd0;
      beta_q      <= H;
      rsp_valid   <= 1'b0;
      rsp_data    <= 32'd0;
      rsp_data2   <= 32'd0;
      rsp_beta    <= H;
      rsp_is_sent <= 1'b0;
      rsp_illegal <= 1'b0;
    end else begin
      if (rsp_valid && rsp_ready) begin
        rsp_valid <= 1'b0;
      end

      if (busy_q) begin
        // Phase 2 of CMUL/CDIV: phase lane on singleton u_the_alu
        rsp_data2   <= alu_y;
        rsp_valid   <= 1'b1;
        rsp_illegal <= 1'b0;
        rsp_beta    <= beta_q;
        busy_q      <= 1'b0;
      end else if (req_valid && req_ready) begin
        rsp_is_sent <= alu_a_sent;
        rsp_data2   <= 32'd0;
        rsp_illegal <= 1'b0;
        if (!is_fpu_op) begin
          rsp_valid   <= 1'b1;
          rsp_data    <= 32'd0;
          rsp_beta    <= beta_q;
          rsp_illegal <= 1'b1;
        end else if (dec_use_rebase) begin
          // 0x2B self-scaling ops
          rsp_data  <= ralu_y;
          rsp_beta  <= ralu_beta;
          beta_q    <= ralu_beta;
          rsp_valid <= 1'b1;
        end else begin
          // 0x0B custom-0 ops
          rsp_beta <= beta_q;
          case (dec_f3)
            3'd0: begin // CANCEL_ZERO (XNOR-guarded)
              rsp_data  <= (!alu_same_sign && ((req_rs1 + req_rs2) == 32'hFFFF_FFFF)) ? 32'd0 : alu_y;
              rsp_valid <= 1'b1;
            end
            3'd1: begin // ADD3/SUB3/MUL3/DIV3
              rsp_data  <= alu_y;
              rsp_valid <= 1'b1;
            end
            3'd2: begin // NEG / RECIP / FLIP_MSB / BETA_UP / BETA_DN
              rsp_valid <= 1'b1;
              case (dec_f7)
                7'd0: rsp_data <= ~req_rs1;
                7'd1: rsp_data <= {req_rs1[31], ~req_rs1[30:0]};
                7'd2: rsp_data <= {~req_rs1[31], req_rs1[30:0]};
                7'd3: rsp_data <= (req_rs1 < TOP) ? (req_rs1 + 32'd1) : TOP;
                7'd4: rsp_data <= (req_rs1 > 32'd0) ? (req_rs1 - 32'd1) : 32'd0;
                default: begin rsp_data <= 32'd0; rsp_illegal <= 1'b1; end
              endcase
            end
            3'd3: begin // CMUL/CDIV: radial lane now, phase lane next cycle
              rsp_data <= alu_y;
              instr_q  <= req_instr;
              rs1_q    <= req_rs1;
              rs2_q    <= req_rs2;
              rs3_q    <= req_rs3;
              busy_q   <= 1'b1;
            end
            3'd4: begin // Predicates
              rsp_valid <= 1'b1;
              case (dec_f7)
                7'd0: rsp_data <= req_rs1[31] ? ONE : 32'd0;
                7'd1: rsp_data <= alu_a_sent ? ONE : 32'd0;
                7'd2: rsp_data <= (!alu_a_sent) ? ONE : 32'd0;
                7'd3: rsp_data <= alu_same_sign ? ONE : 32'd0;
                7'd4: rsp_data <= cls_word;
                7'd5: rsp_data <= sign_word;
                default: begin rsp_data <= 32'd0; rsp_illegal <= 1'b1; end
              endcase
            end
            3'd5: begin // Sentinels
              rsp_valid <= 1'b1;
              case (dec_f7)
                7'd0: rsp_data <= 32'd0;
                7'd1: rsp_data <= 32'd1;
                7'd2: rsp_data <= POS_INF;
                7'd3: rsp_data <= NAN_W;
                default: begin rsp_data <= 32'd0; rsp_illegal <= 1'b1; end
              endcase
            end
            default: begin
              rsp_data    <= 32'd0;
              rsp_illegal <= 1'b1;
              rsp_valid   <= 1'b1;
            end
          endcase
        end
      end
    end
  end
endmodule
