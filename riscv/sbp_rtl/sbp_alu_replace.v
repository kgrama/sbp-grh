// Option 2: Standalone Drop-In SBP ALU Replacement (0x33 + 0x0B + 0x2B = 34/34 ops)
// Pure combinational replacement for stock RV32I/M ALU (ibex_alu):
//   - PC, CSRs, and register file remain stock in the host core.
//   - True singleton Coq-lowered u_dec, u_the_alu, and u_the_ralu.
//   - For CMUL/CDIV, pulse phase_sel=0 (radial) then phase_sel=1 (phase) on u_the_alu.
//   - Zero flip-flops, zero BRAM, zero DSP, zero shifters.
module sbp_alu_replace (
  input  wire [31:0] instr,
  input  wire [31:0] op_a,
  input  wire [31:0] op_b,
  input  wire [31:0] op_c,
  input  wire [31:0] beta_in,
  input  wire        phase_sel,
  output reg  [31:0] res,
  output wire [31:0] beta_out,
  output wire        same_sign,
  output wire        a_is_sent,
  output wire        b_is_sent,
  output wire        is_ibex_repl,
  output wire        valid,
  output reg         illegal
);
  localparam [31:0] ONE     = 32'hC000_0000;
  localparam [31:0] NEG_ONE = 32'h3FFF_FFFF;
  localparam [31:0] TOP     = 32'hFFFF_FFFD;
  localparam [31:0] POS_INF = 32'hFFFF_FFFE;
  localparam [31:0] NAN_W   = 32'hFFFF_FFFF;

  wire        dec_valid, dec_is_repl, dec_use_rebase, dec_ax_mult, dec_is_full, dec_is_sub;
  wire [2:0]  dec_f3;
  wire [6:0]  dec_f7;
  wire [4:0]  dec_rd, dec_rs1, dec_rs2;

  sbp_alu_decoder_lowered u_dec (
    .instr        (instr),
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

  assign is_ibex_repl = dec_is_repl;
  assign valid        = dec_valid;

  wire is_complex = dec_valid && !dec_is_repl && !dec_use_rebase && (dec_f3 == 3'd3);

  // Singleton Coq-lowered mirror adder (handles 0x33, 0x0B, and CMUL/CDIV lanes)
  wire        alu_mult = (is_complex && phase_sel) ? 1'b0 : (is_complex ? 1'b1 : dec_ax_mult);
  wire        alu_full = is_complex ? 1'b0 : dec_is_full;
  wire        alu_sub  = is_complex ? dec_f7[0] : dec_is_sub;
  wire [31:0] alu_a    = (is_complex && phase_sel) ? op_b : op_a;
  wire [31:0] alu_b    = (is_complex && phase_sel) ? op_c : op_b;
  wire [31:0] alu_y;

  sbp_mirror_adder_lowered u_the_alu (
    .ax_mult   (alu_mult),
    .is_full   (alu_full),
    .is_sub    (alu_sub),
    .a         (alu_a),
    .b         (alu_b),
    .c         (op_c),
    .y         (alu_y),
    .same_sign (same_sign),
    .a_is_sent (a_is_sent),
    .b_is_sent (b_is_sent)
  );

  // Singleton Coq-lowered self-scaling (rebasing) mirror adder (0x2B)
  wire [31:0] ralu_y, ralu_beta;
  sbp_rebasing_mirror_adder_lowered u_the_ralu (
    .ax_mult  (dec_ax_mult),
    .is_full  (dec_is_full),
    .is_sub   (dec_is_sub),
    .a        (op_a),
    .b        (op_b),
    .c        (op_c),
    .beta_in  (beta_in),
    .y        (ralu_y),
    .beta_out (ralu_beta)
  );

  assign beta_out = (dec_valid && dec_use_rebase) ? ralu_beta : beta_in;

  // Sentinel classification (separated before sign test)
  reg [31:0] cls_word, sign_word;
  always @(*) begin
    if (op_a == 32'd0)        begin cls_word = 32'd0;   sign_word = 32'd0;   end
    else if (op_a == 32'd1)   begin cls_word = 32'd1;   sign_word = 32'd0;   end
    else if (op_a == POS_INF) begin cls_word = POS_INF; sign_word = 32'd0;   end
    else if (op_a == NAN_W)   begin cls_word = NAN_W;   sign_word = 32'd0;   end
    else if (op_a[31])        begin cls_word = ONE;     sign_word = ONE;     end
    else                      begin cls_word = NEG_ONE; sign_word = NEG_ONE; end
  end

  always @(*) begin
    res     = 32'd0;
    illegal = 1'b0;
    if (!dec_valid) begin
      res     = 32'd0;
      illegal = 1'b1;
    end else if (dec_use_rebase) begin
      res = ralu_y;
    end else if (dec_is_repl) begin
      res = alu_y;
    end else begin
      case (dec_f3)
        3'd0: res = (!same_sign && ((op_a + op_b) == 32'hFFFF_FFFF)) ? 32'd0 : alu_y;
        3'd1: res = alu_y;
        3'd2: begin
          case (dec_f7)
            7'd0: res = ~op_a;
            7'd1: res = {op_a[31], ~op_a[30:0]};
            7'd2: res = {~op_a[31], op_a[30:0]};
            7'd3: res = (op_a < TOP) ? (op_a + 32'd1) : TOP;
            7'd4: res = (op_a > 32'd0) ? (op_a - 32'd1) : 32'd0;
            default: illegal = 1'b1;
          endcase
        end
        3'd3: res = alu_y;
        3'd4: begin
          case (dec_f7)
            7'd0: res = op_a[31] ? ONE : 32'd0;
            7'd1: res = a_is_sent ? ONE : 32'd0;
            7'd2: res = (!a_is_sent) ? ONE : 32'd0;
            7'd3: res = same_sign ? ONE : 32'd0;
            7'd4: res = cls_word;
            7'd5: res = sign_word;
            default: illegal = 1'b1;
          endcase
        end
        3'd5: begin
          case (dec_f7)
            7'd0: res = 32'd0;
            7'd1: res = 32'd1;
            7'd2: res = POS_INF;
            7'd3: res = NAN_W;
            default: illegal = 1'b1;
          endcase
        end
        default: illegal = 1'b1;
      endcase
    end
  end
endmodule
