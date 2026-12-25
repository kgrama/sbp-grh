// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// sbp_ibex_ucode_top.v — Full 34-op SBP microcode sequencer with TRUE
// SINGLETON Coq-lowered mirror adders (1x u_the_alu + 1x u_the_ralu).
//
// Time-multiplexes the single u_the_alu across:
//   - ALU execution (all 0x33 replacements + all 0x0B ops)
//   - Polar complex second lane (CMUL / CDIV phase add/sub)
//   - PC + 4, mcycle + 1, minstret + 1

module sbp_ibex_ucode_top (
  input  wire        clk,
  input  wire        rst_n,
  input  wire [31:0] instr_i,
  output wire [31:0] pc_o,
  output wire [31:0] mcycle_o,
  output wire [31:0] minstret_o,
  output wire [31:0] beta_o,
  output wire [31:0] acc_o,
  output wire [2:0]  phase_o
);

  localparam [31:0] Q       = 32'h4000_0000;
  localparam [31:0] H       = 32'h8000_0000;
  localparam [31:0] ONE     = 32'hC000_0000;
  localparam [31:0] NEG_ONE = 32'h3FFF_FFFF;
  localparam [31:0] TOP     = 32'hFFFF_FFFD;
  localparam [31:0] POS_INF = 32'hFFFF_FFFE;
  localparam [31:0] NAN_W   = 32'hFFFF_FFFF;
  localparam [31:0] STEP1   = 32'h8000_0001;
  localparam [31:0] STEP4   = 32'h8000_0004;

  localparam [2:0] PH_FETCH     = 3'd0;
  localparam [2:0] PH_READ1     = 3'd1;
  localparam [2:0] PH_READ2     = 3'd2;
  localparam [2:0] PH_EXEC      = 3'd3;
  localparam [2:0] PH_EXEC2     = 3'd4; // complex phase lane (CMUL/CDIV)
  localparam [2:0] PH_PC_INC    = 3'd5; // PC += 4 via singleton u_the_alu
  localparam [2:0] PH_CYC_INC   = 3'd6; // mcycle += 1 via singleton u_the_alu
  localparam [2:0] PH_INS_WB    = 3'd7; // minstret += 1 via u_the_alu + writeback

  reg [2:0]  phase_q;
  reg [31:0] ir_q;
  reg [31:0] pc_q, mcycle_q, minstret_q, beta_q, acc_q;
  reg [31:0] regs_q [0:31];
  reg [31:0] u_a_q, u_b_q, u_res_q, u_res2_q, u_beta_q;
  reg        u_we_q, u_we_acc_q, u_we_beta_q, u_valid_q;

  // Coq-lowered split RV32 decoder (0x33 / 0x0B / 0x2B)
  wire       dec_valid, dec_is_repl, dec_use_rebase, dec_ax_mult, dec_is_full, dec_is_sub;
  wire [2:0] dec_f3;
  wire [6:0] dec_f7;
  wire [4:0] dec_rd, dec_rs1, dec_rs2;

  sbp_alu_decoder_lowered u_dec (
    .instr        (ir_q),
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

  // TRUE SINGLETON carry-free mirror adder (shared across ALU, complex, PC, counters)
  reg         alu_ax_mult, alu_is_full, alu_is_sub;
  reg  [31:0] alu_a, alu_b, alu_c;
  wire [31:0] alu_y;
  wire        alu_same_sign, alu_a_sent, alu_b_sent;

  sbp_mirror_adder_lowered u_the_alu (
    .ax_mult   (alu_ax_mult),
    .is_full   (alu_is_full),
    .is_sub    (alu_is_sub),
    .a         (alu_a),
    .b         (alu_b),
    .c         (alu_c),
    .y         (alu_y),
    .same_sign (alu_same_sign),
    .a_is_sent (alu_a_sent),
    .b_is_sent (alu_b_sent)
  );

  // TRUE SINGLETON shifter-free rebasing mirror adder
  wire [31:0] ralu_y, ralu_beta;

  sbp_rebasing_mirror_adder_lowered u_the_ralu (
    .ax_mult  (dec_ax_mult),
    .is_full  (dec_is_full),
    .is_sub   (dec_is_sub),
    .a        (u_a_q),
    .b        (u_b_q),
    .c        (acc_q),
    .beta_in  (beta_q),
    .y        (ralu_y),
    .beta_out (ralu_beta)
  );

  wire is_custom0 = dec_valid && !dec_is_repl && !dec_use_rebase;
  wire is_cmplx   = is_custom0 && (dec_f3 == 3'd3) && (dec_f7 <= 7'd1);

  // Time-multiplexing mux into the single u_the_alu instance
  always @(*) begin
    alu_ax_mult = dec_ax_mult;
    alu_is_full = dec_is_full;
    alu_is_sub  = dec_is_sub;
    alu_a       = u_a_q;
    alu_b       = u_b_q;
    alu_c       = acc_q;
    case (phase_q)
      PH_EXEC: begin
        if (is_cmplx) begin
          // CMUL/CDIV radial lane: MUL/DIV(u_a_q, acc_q)
          alu_ax_mult = 1'b1;
          alu_is_full = 1'b0;
          alu_is_sub  = dec_f7[0];
          alu_a       = u_a_q;
          alu_b       = acc_q;
        end
      end
      PH_EXEC2: begin
        // CMUL/CDIV phase lane: ADD/SUB(u_b_q, beta_q)
        alu_ax_mult = 1'b0;
        alu_is_full = 1'b0;
        alu_is_sub  = dec_f7[0];
        alu_a       = u_b_q;
        alu_b       = beta_q;
      end
      PH_PC_INC: begin
        alu_ax_mult = 1'b0; alu_is_full = 1'b0; alu_is_sub = 1'b0;
        alu_a = pc_q; alu_b = STEP4;
      end
      PH_CYC_INC: begin
        alu_ax_mult = 1'b0; alu_is_full = 1'b0; alu_is_sub = 1'b0;
        alu_a = mcycle_q; alu_b = STEP1;
      end
      PH_INS_WB: begin
        alu_ax_mult = 1'b0; alu_is_full = 1'b0; alu_is_sub = 1'b0;
        alu_a = minstret_q; alu_b = STEP1;
      end
      default: ;
    endcase
  end

  // Helper: classify_to_sw (all 4 sentinels separated out)
  reg [31:0] cls_word, sign_word;
  always @(*) begin
    if (u_a_q == 32'd0)         begin cls_word = 32'd0;   sign_word = 32'd0;   end
    else if (u_a_q == 32'd1)    begin cls_word = 32'd1;   sign_word = 32'd0;   end
    else if (u_a_q == POS_INF)  begin cls_word = POS_INF; sign_word = 32'd0;   end
    else if (u_a_q == NAN_W)    begin cls_word = NAN_W;   sign_word = 32'd0;   end
    else if (u_a_q[31])         begin cls_word = ONE;     sign_word = ONE;     end
    else                        begin cls_word = NEG_ONE; sign_word = NEG_ONE; end
  end

  integer i;
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      phase_q     <= PH_FETCH;
      ir_q        <= 32'd0;
      pc_q        <= H;
      mcycle_q    <= H;
      minstret_q  <= H;
      beta_q      <= H;
      acc_q       <= H;
      u_a_q       <= 32'd0;
      u_b_q       <= 32'd0;
      u_res_q     <= 32'd0;
      u_res2_q    <= 32'd0;
      u_beta_q    <= H;
      u_we_q      <= 1'b0;
      u_we_acc_q  <= 1'b0;
      u_we_beta_q <= 1'b0;
      u_valid_q   <= 1'b0;
      for (i = 0; i < 32; i = i + 1) regs_q[i] <= 32'd0;
    end else begin
      case (phase_q)
        PH_FETCH: begin
          ir_q        <= instr_i;
          u_we_q      <= 1'b0;
          u_we_acc_q  <= 1'b0;
          u_we_beta_q <= 1'b0;
          u_valid_q   <= 1'b0;
          phase_q     <= PH_READ1;
        end

        PH_READ1: begin
          u_a_q   <= (dec_rs1 == 5'd0) ? 32'd0 : regs_q[dec_rs1];
          phase_q <= PH_READ2;
        end

        PH_READ2: begin
          u_b_q   <= (dec_rs2 == 5'd0) ? 32'd0 : regs_q[dec_rs2];
          phase_q <= PH_EXEC;
        end

        PH_EXEC: begin
          u_we_q      <= 1'b0;
          u_we_acc_q  <= 1'b0;
          u_we_beta_q <= 1'b0;
          u_valid_q   <= 1'b0;
          if (!dec_valid) begin
            phase_q <= PH_PC_INC;
          end else if (dec_use_rebase) begin
            // 0x2B: RADD/RSUB/RMUL/RDIV & RADD3/RSUB3/RMUL3/RDIV3
            u_res_q     <= ralu_y;
            u_res2_q    <= ralu_y;
            u_beta_q    <= ralu_beta;
            u_we_q      <= 1'b1;
            u_we_acc_q  <= dec_is_full;
            u_we_beta_q <= 1'b1;
            u_valid_q   <= 1'b1;
            phase_q     <= PH_PC_INC;
          end else if (dec_is_repl) begin
            // 0x33: ADD/SUB/MUL/DIV
            u_res_q   <= alu_y;
            u_we_q    <= 1'b1;
            u_valid_q <= 1'b1;
            phase_q   <= PH_PC_INC;
          end else begin
            // 0x0B: ALL custom-0 ops
            u_valid_q <= 1'b1;
            u_we_q    <= 1'b1;
            case (dec_f3)
              3'd0: begin // CANCEL_ZERO (XNOR-guarded)
                u_res_q <= (!alu_same_sign && ((u_a_q + u_b_q) == 32'hFFFF_FFFF)) ? 32'd0 : alu_y;
                phase_q <= PH_PC_INC;
              end
              3'd1: begin // ADD3/SUB3/MUL3/DIV3
                u_res_q    <= alu_y;
                u_res2_q   <= alu_y;
                u_we_acc_q <= 1'b1;
                phase_q    <= PH_PC_INC;
              end
              3'd2: begin // NEG / RECIP / FLIP_MSB / BETA_UP / BETA_DN
                case (dec_f7)
                  7'd0: u_res_q <= ~u_a_q;
                  7'd1: u_res_q <= {u_a_q[31], ~u_a_q[30:0]};
                  7'd2: u_res_q <= {~u_a_q[31], u_a_q[30:0]};
                  7'd3: u_res_q <= (u_a_q < TOP) ? (u_a_q + 32'd1) : TOP;
                  7'd4: u_res_q <= (u_a_q > 32'd0) ? (u_a_q - 32'd1) : 32'd0;
                  default: begin u_we_q <= 1'b0; u_valid_q <= 1'b0; end
                endcase
                phase_q <= PH_PC_INC;
              end
              3'd3: begin // CMUL / CDIV radial lane now, phase lane in PH_EXEC2
                u_res_q <= alu_y;
                phase_q <= PH_EXEC2;
              end
              3'd4: begin // IS_EXT / IS_SENTINEL / IS_FINITE / XNOR_SIGN / CLASSIFY / SIGN
                case (dec_f7)
                  7'd0: u_res_q <= u_a_q[31] ? ONE : 32'd0;
                  7'd1: u_res_q <= alu_a_sent ? ONE : 32'd0;
                  7'd2: u_res_q <= (!alu_a_sent) ? ONE : 32'd0;
                  7'd3: u_res_q <= alu_same_sign ? ONE : 32'd0;
                  7'd4: u_res_q <= cls_word;
                  7'd5: u_res_q <= sign_word;
                  default: begin u_we_q <= 1'b0; u_valid_q <= 1'b0; end
                endcase
                phase_q <= PH_PC_INC;
              end
              3'd5: begin // CONST_ZERO / CONST_NEG_INF / CONST_POS_INF / CONST_NAN
                case (dec_f7)
                  7'd0: u_res_q <= 32'd0;
                  7'd1: u_res_q <= 32'd1;
                  7'd2: u_res_q <= POS_INF;
                  7'd3: u_res_q <= NAN_W;
                  default: begin u_we_q <= 1'b0; u_valid_q <= 1'b0; end
                endcase
                phase_q <= PH_PC_INC;
              end
              default: begin
                u_we_q    <= 1'b0;
                u_valid_q <= 1'b0;
                phase_q   <= PH_PC_INC;
              end
            endcase
          end
        end

        PH_EXEC2: begin
          // CMUL / CDIV phase lane result
          u_res2_q   <= alu_y;
          u_we_acc_q <= 1'b1;
          phase_q    <= PH_PC_INC;
        end

        PH_PC_INC: begin
          pc_q    <= alu_y;
          phase_q <= PH_CYC_INC;
        end

        PH_CYC_INC: begin
          mcycle_q <= alu_y;
          phase_q  <= PH_INS_WB;
        end

        PH_INS_WB: begin
          if (u_valid_q)   minstret_q <= alu_y;
          if (u_we_beta_q) beta_q     <= u_beta_q;
          if (u_we_acc_q)  acc_q      <= u_res2_q;
          if (u_we_q && dec_rd != 5'd0) regs_q[dec_rd] <= u_res_q;
          u_we_q      <= 1'b0;
          u_we_acc_q  <= 1'b0;
          u_we_beta_q <= 1'b0;
          u_valid_q   <= 1'b0;
          phase_q     <= PH_FETCH;
        end

        default: phase_q <= PH_FETCH;
      endcase
    end
  end

  assign pc_o       = pc_q;
  assign mcycle_o   = mcycle_q;
  assign minstret_o = minstret_q;
  assign beta_o     = beta_q;
  assign acc_o      = acc_q;
  assign phase_o    = phase_q;

endmodule
