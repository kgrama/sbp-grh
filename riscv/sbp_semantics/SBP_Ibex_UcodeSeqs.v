(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_Ibex_UcodeSeqs.v — Multi-Instruction Microcode Sequences for the
      Higher-Level N01–N33 Algorithms Using Only the 34 Encoded SBP Opcodes.

    Every sequence is a `list (SbpWord 32)` executed through the verified
    5-phase microcode sequencer `urun_instr` ([SBP_Ibex_Microcode.v]):
      - `seq_det2`             (N13 / N17 / N31: 2x2 determinant / Gram / minor)
      - `seq_hadamard_bfly`    (N22: FWHT butterfly)
      - `seq_hadamard_rbfly`   (N22: rebasing FWHT butterfly)
      - `seq_cmul_div`         (N07 / N10 / N26: polar complex mul/div pair)
      - `seq_kuttaka_step`     (N13 / N13a-f: Kuttaka CF pivot & reciprocal)
      - `seq_gaussian_eval`    (N11: Gaussian t * x * x kernel)
      - `seq_conv_acc`         (N09b / N14 / N15: Riemann / divisor / Chebyshev step)
      - `seq_minkowski_boost`  (N28 / N29: hyperbolic boost + Minkowski pair)
      - `seq_elliptic_chord`   (N30: chord slope (y2 - y1) / (x2 - x1))
      - `seq_tensor_tracefree` (N33: 2D contraction, trace-free & conformal step)
      - `seq_qleg_pair`        (N12: Legendre XNOR sign + mirror cancel)
      - `seq_sentinel_guard`   (N08: classify, sentinel, finite, sign)
      - `seq_idele_norm3`      (N23: 3-place idele norm product & quotient)
      - `seq_cocycle_cup`      (N20 / N20a: 1-cocycle, coboundary & cup product)
      - `seq_eisenstein_norm`  (N21 / N21a: Eisenstein norm parity step)

    Zero casts, zero carry chains, zero shifters.
    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia List Bool.
Require Import SBP_MirrorAdder SBP_RebasingMirrorAdder
               SBP_ALU_ISA SBP_ALU_Encoding SBP_Ibex SBP_Ibex_Microcode.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** 1. MULTI-INSTRUCTION MICROCODE SEQUENCES (ENCODED AS `SbpWord 32`)        *)
(** ========================================================================= *)

(** N13 / N17 / N31: 2x2 determinant `r5 = r1*r4 - r2*r3` (temps: r6, r7). *)
Definition seq_det2 (r1 r2 r3 r4 rd rt1 rt2 : Z) : list (SbpWord 32) :=
  [ encode_instr (IOp2 RV_MUL) rt1 r1 r4;
    encode_instr (IOp2 RV_MUL) rt2 r2 r3;
    encode_instr (IOp2 RV_SUB) rd  rt1 rt2 ].

(** N22: Walsh-Hadamard butterfly `(rd1, rd2) = (a + b, a - b)`. *)
Definition seq_hadamard_bfly (ra rb rd1 rd2 : Z) : list (SbpWord 32) :=
  [ encode_instr (IOp2 RV_ADD) rd1 ra rb;
    encode_instr (IOp2 RV_SUB) rd2 ra rb ].

(** N22: Rebasing Walsh-Hadamard butterfly. *)
Definition seq_hadamard_rbfly (ra rb rd1 rd2 : Z) : list (SbpWord 32) :=
  [ encode_instr (IROp2 RV_RADD) rd1 ra rb;
    encode_instr (IROp2 RV_RSUB) rd2 ra rb ].

(** N07 / N10 / N26: Polar complex multiply then divide round-trip. *)
Definition seq_cmul_div (zr zi rd1 rd2 : Z) : list (SbpWord 32) :=
  [ encode_instr (ICOp2 RV_CMUL) rd1 zr zi;
    encode_instr (ICOp2 RV_CDIV) rd2 rd1 zi ].

(** N13 / N13a-f: Signed Kuttaka continued-fraction step & reciprocal. *)
Definition seq_kuttaka_step (ra rb rd1 rd2 rd3 : Z) : list (SbpWord 32) :=
  [ encode_instr (IOp2 RV_SUB)   rd1 ra rb;
    encode_instr (IOp1 RV_RECIP) rd2 rd1 0;
    encode_instr (IOp3 RV_SUB3)  rd3 ra rd2 ].

(** N11: Gaussian kernel exponent `t * x * x` (carry-free + rebasing). *)
Definition seq_gaussian_eval (rt rx rd1 rd2 : Z) : list (SbpWord 32) :=
  [ encode_instr (IOp3 RV_MUL3)   rd1 rt rx;
    encode_instr (IROp3 RV_RMUL3) rd2 rt rx ].

(** N09b / N14 / N15: Riemann / divisor-convolution / Chebyshev MAC step. *)
Definition seq_conv_acc (racc rf rdx rd : Z) : list (SbpWord 32) :=
  [ encode_instr (IROp2 RV_RMUL) rd rf rdx;
    encode_instr (IROp2 RV_RADD) rd racc rd ].

(** N28 / N29: Hyperbolic boost + Minkowski pair. *)
Definition seq_minkowski_boost (ra rb rd1 rd2 rd3 : Z) : list (SbpWord 32) :=
  [ encode_instr (IOp2 RV_ADD) rd1 ra rb;
    encode_instr (IOp2 RV_SUB) rd2 ra rb;
    encode_instr (IOp2 RV_MUL) rd3 ra rb ].

(** N30: Elliptic chord slope `(y2 - y1) / (x2 - x1)`. *)
Definition seq_elliptic_chord (rx1 rx2 ry1 ry2 rdy rdx rd : Z) : list (SbpWord 32) :=
  [ encode_instr (IROp2 RV_RSUB) rdy ry2 ry1;
    encode_instr (IROp2 RV_RSUB) rdx rx2 rx1;
    encode_instr (IROp2 RV_RDIV) rd  rdy rdx ].

(** N33: 2D tensor contraction, trace-free step, conformal scale & curvature. *)
Definition seq_tensor_tracefree (ra rb rd1 rd2 rd3 rd4 : Z) : list (SbpWord 32) :=
  [ encode_instr (IROp2 RV_RADD)  rd1 ra rb;
    encode_instr (IROp2 RV_RSUB)  rd2 ra rb;
    encode_instr (IROp2 RV_RMUL)  rd3 ra rb;
    encode_instr (IROp3 RV_RSUB3) rd4 rd1 rd2 ].

(** N12: Quadratic Legendre XNOR sign + mirror cancel guard. *)
Definition seq_qleg_pair (ra rb rd1 rd2 : Z) : list (SbpWord 32) :=
  [ encode_instr IXnorSign           rd1 ra rb;
    encode_instr (IOp2 RV_CANCEL_ZERO) rd2 ra rb ].

(** N08: Full sentinel separation guard sequence. *)
Definition seq_sentinel_guard (ra rd1 rd2 rd3 rd4 : Z) : list (SbpWord 32) :=
  [ encode_instr IClassify            rd1 ra 0;
    encode_instr (IPred1 RV_IS_SENTINEL) rd2 ra 0;
    encode_instr (IPred1 RV_IS_FINITE)   rd3 ra 0;
    encode_instr ISign                rd4 ra 0 ].

(** N23: 3-place idele norm product & principal quotient. *)
Definition seq_idele_norm3 (ra rb rc rd1 rd2 : Z) : list (SbpWord 32) :=
  [ encode_instr (IROp3 RV_RMUL3) rd1 ra rb;
    encode_instr (IROp2 RV_RDIV)  rd2 rd1 rc ].

(** N20 / N20a: Affine 1-cocycle, coboundary, and cup product. *)
Definition seq_cocycle_cup (ra rb rd1 rd2 rd3 : Z) : list (SbpWord 32) :=
  [ encode_instr (IOp3 RV_ADD3) rd1 ra rb;
    encode_instr (IOp2 RV_SUB)  rd2 ra rb;
    encode_instr (IOp2 RV_MUL)  rd3 ra rb ].

(** N21 / N21a: Eisenstein norm parity step. *)
Definition seq_eisenstein_norm (ra rb rd1 rd2 : Z) : list (SbpWord 32) :=
  [ encode_instr (IOp3 RV_ADD3)  rd1 ra rb;
    encode_instr (IROp2 RV_RADD) rd2 rd1 ra ].

(** Table-free, shifter-free SBP CORDIC (polar offset math, zero atan ROM):
    - `seq_cordic_rotate`:       theta' = theta + phi  (1 ADD, 7 cycles)
    - `seq_cordic_scale_rotate`: (rho', theta') = CMUL (8 cycles)
    - `seq_cordic_vector`:       (rho', theta') = CDIV (8 cycles) *)
Definition seq_cordic_rotate (rtheta rphi rd : Z) : list (SbpWord 32) :=
  [ encode_instr (IOp2 RV_ADD) rd rtheta rphi ].

Definition seq_cordic_scale_rotate (zr zi rd : Z) : list (SbpWord 32) :=
  [ encode_instr (ICOp2 RV_CMUL) rd zr zi ].

Definition seq_cordic_vector (zr zi rd : Z) : list (SbpWord 32) :=
  [ encode_instr (ICOp2 RV_CDIV) rd zr zi ].

(** ========================================================================= *)
(** 2. MICROCODE SEQUENCE EXECUTOR & SOUNDNESS THEOREMS                       *)
(** ========================================================================= *)

Section UcodeSeqExec.

Variable W : Z.
Hypothesis HW : 4 <= W.

Fixpoint exec_seq (st : IbexState W) (prog : list (SbpWord 32)) : IbexState W :=
  match prog with
  | []        => st
  | i :: rest => exec_seq (u_arch W (urun_instr W HW st i)) rest
  end.

Theorem exec_seq_nil : forall st : IbexState W,
  exec_seq st [] = st.
Proof. reflexivity. Qed.

Theorem exec_seq_app : forall (st : IbexState W) (p1 p2 : list (SbpWord 32)),
  exec_seq st (p1 ++ p2) = exec_seq (exec_seq st p1) p2.
Proof.
  intros st p1 p2. revert st.
  induction p1 as [| i rest IH]; intros st; simpl.
  - reflexivity.
  - apply IH.
Qed.

Theorem exec_seq_refines_ibex_step : forall (st : IbexState W) (prog : list (SbpWord 32)),
  exec_seq st prog = fold_left (fun s i => ibex_step W HW s i) prog st.
Proof.
  intros st prog. revert st.
  induction prog as [| i rest IH]; intros st; simpl.
  - reflexivity.
  - rewrite (proj2 (microcode_refines_ibex_step W HW st i)).
    apply IH.
Qed.

Theorem exec_seq_preserves_x0 : forall (st : IbexState W) (prog : list (SbpWord 32)),
  reg_read W HW (exec_seq st prog) 0 = sw_zero W HW.
Proof.
  intros st prog. unfold reg_read. reflexivity.
Qed.

End UcodeSeqExec.

(** Macro-instruction length summary for the microcode sequences. *)
Example ucode_seq_lengths :
  length (seq_det2 1 2 3 4 5 6 7) = 3%nat /\
  length (seq_hadamard_bfly 1 2 3 4) = 2%nat /\
  length (seq_kuttaka_step 1 2 3 4 5) = 3%nat /\
  length (seq_elliptic_chord 1 2 3 4 5 6 7) = 3%nat /\
  length (seq_tensor_tracefree 1 2 3 4 5 6) = 4%nat /\
  length (seq_sentinel_guard 1 2 3 4 5) = 4%nat /\
  length (seq_cordic_rotate 1 2 3) = 1%nat /\
  length (seq_cordic_scale_rotate 1 2 3) = 1%nat /\
  length (seq_cordic_vector 1 2 3) = 1%nat.
Proof. repeat split; reflexivity. Qed.
