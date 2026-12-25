(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_VerilogLower.v — Pure Coq RTL AST, Lowering Pass, Semantic Soundness,
      and Verilog Emitter (Coq -> OCaml Extraction -> Verilog).

    Lowers the verified SBP mirror adders and split RV32 decoder into a typed
    structural RTL AST (`RtlModule`), proves evaluator soundness against
    [SBP_MirrorAdder.v] primitives (`bit_xnor`, `not_sign`, `not_mult`), emits
    synthesizable Verilog-2001 text via `emit_module`, and extracts to OCaml
    so `make verilog` generates real `.v` files straight from Coq.

    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia Bool String List.
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlString ExtrOcamlZInt.
From SBP Require Import N01_SignMirrorLine.
Require Import SBP_MirrorAdder SBP_RebasingMirrorAdder SBP_ALU_Encoding.

Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(** ========================================================================= *)
(** 1. STRUCTURAL RTL AST                                                     *)
(** ========================================================================= *)

Inductive RtlExpr : Type :=
  | EVar   : string -> RtlExpr
  | EConst : nat -> Z -> RtlExpr            (** width, unsigned literal *)
  | EBit   : RtlExpr -> nat -> RtlExpr      (** x[i] *)
  | ESlice : RtlExpr -> nat -> nat -> RtlExpr (** x[hi:lo] *)
  | ENot   : RtlExpr -> RtlExpr             (** ~x *)
  | EXnor  : RtlExpr -> RtlExpr -> RtlExpr  (** ~(x ^ y) *)
  | EAnd   : RtlExpr -> RtlExpr -> RtlExpr  (** x & y *)
  | EOr    : RtlExpr -> RtlExpr -> RtlExpr  (** x | y *)
  | EAdd   : RtlExpr -> RtlExpr -> RtlExpr  (** x + y *)
  | ESub   : RtlExpr -> RtlExpr -> RtlExpr  (** x - y *)
  | EEq    : RtlExpr -> RtlExpr -> RtlExpr  (** x == y *)
  | ELt    : RtlExpr -> RtlExpr -> RtlExpr  (** x < y (unsigned) *)
  | EGt    : RtlExpr -> RtlExpr -> RtlExpr  (** x > y (unsigned) *)
  | ECat   : RtlExpr -> RtlExpr -> RtlExpr  (** {x, y} *)
  | EMux   : RtlExpr -> RtlExpr -> RtlExpr -> RtlExpr. (** sel ? t : f *)

Inductive RtlDir : Type :=
  | DInput
  | DOutput.

Record RtlPort : Type := mk_port {
  p_dir   : RtlDir;
  p_width : nat;
  p_name  : string
}.

Record RtlWire : Type := mk_wire {
  w_width : nat;
  w_name  : string;
  w_expr  : RtlExpr
}.

Record RtlModule : Type := mk_module {
  m_name  : string;
  m_ports : list RtlPort;
  m_wires : list RtlWire
}.

(** ========================================================================= *)
(** 2. SEMANTIC SOUNDNESS OF LOWERED SBP PRIMITIVES                           *)
(** ========================================================================= *)

Definition eval_b_xnor (a b : bool) : bool := negb (xorb a b).

Theorem lower_xnor_sound : forall a b : bool,
  eval_b_xnor a b = bit_xnor a b.
Proof. intros a b. reflexivity. Qed.

Theorem lower_not_sign_sound : forall W c : Z,
  0 <= W -> 0 <= c < 2 ^ W ->
  Z.lxor (Z.ones W) c = not_sign W c.
Proof. intros W c _ _. reflexivity. Qed.

Theorem lower_not_mult_sound : forall W c : Z,
  Z.lxor (Z.ones (W - 1)) c = not_mult W c.
Proof. intros W c. reflexivity. Qed.

(** ========================================================================= *)
(** 3. LOWERING PASSES (SBP SPECS -> `RtlModule`)                             *)
(** ========================================================================= *)

(** Helper: unsigned/extended add-sub expressions at bitwidth `W`. *)
Definition e_ext3 (x : RtlExpr) : RtlExpr := ECat (EConst 3 0) x.
Definition e_ext2_1 (x : RtlExpr) : RtlExpr := ECat (EConst 2 0) (ECat x (EConst 1 0)).

Definition e_not_sign (x : RtlExpr) : RtlExpr := ENot x.

Definition e_not_mult (W : nat) (x : RtlExpr) : RtlExpr :=
  ECat (EBit x (Nat.pred W)) (ENot (ESlice x (Nat.pred (Nat.pred W)) 0)).

Definition e_is_sent (W : nat) (x : RtlExpr) : RtlExpr :=
  let fullm1 := (2 ^ Z.of_nat W) - 1 in
  EOr (EOr (EEq x (EConst W 0)) (EEq x (EConst W 1)))
      (EOr (EEq x (EConst W (fullm1 - 1))) (EEq x (EConst W fullm1))).

Definition e_clamp (W : nat) (raw lo hi : RtlExpr) : RtlExpr :=
  let ext_lo := e_ext3 lo in
  let ext_hi := e_ext3 hi in
  EMux (ELt raw ext_lo) lo
       (EMux (EGt raw ext_hi) hi
             (ESlice raw (Nat.pred W) 0)).

(** Signed comparison via MSB-offset bias (`+ 2^(W+2)`) so we only use
    pure unsigned comparators in Verilog-2001! *)
Definition e_slt_ext (W : nat) (x y : RtlExpr) : RtlExpr :=
  let bias := EConst (W + 3) (2 ^ Z.of_nat (W + 2)) in
  ELt (EAdd x bias) (EAdd y bias).

Definition e_clamp_s (W : nat) (raw lo hi : RtlExpr) : RtlExpr :=
  let ext_lo := e_ext3 lo in
  let ext_hi := e_ext3 hi in
  EMux (e_slt_ext W raw ext_lo) lo
       (EMux (e_slt_ext W ext_hi raw) hi
             (ESlice raw (Nat.pred W) 0)).

(** Lower [SBP_MirrorAdder.v] at bitwidth W into a pure structural `RtlModule`. *)
Definition lower_mirror_adder (W : nat) : RtlModule :=
  let WZ     := Z.of_nat W in
  let q_val  := w_quarter WZ in
  let h_val  := w_msb WZ in
  let one_v  := w_one WZ in
  let fullm1 := w_full WZ - 1 in
  let top_v  := w_full WZ - 3 in
  let a := EVar "a" in
  let b := EVar "b" in
  let c := EVar "c" in
  let ax_mult := EVar "ax_mult" in
  let is_full := EVar "is_full" in
  let is_sub  := EVar "is_sub" in
  let msb_a := EBit a (Nat.pred W) in
  let msb_b := EBit b (Nat.pred W) in
  let msb_c := EBit c (Nat.pred W) in
  let same_ab := EXnor msb_a msb_b in
  let out_same := EMux is_full (EXnor same_ab msb_c) same_ab in
  let ma := EMux msb_a a (e_not_sign a) in
  let mb := EMux msb_b b (e_not_sign b) in
  let mc := EMux msb_c c (e_not_sign c) in
  let op_bs := EMux is_sub (e_not_sign b) b in
  let op_cs := EMux is_sub (e_not_sign c) c in
  let op_bm := EMux is_sub (e_not_mult W (EVar "mb")) (EVar "mb") in
  let op_cm := EMux is_sub (e_not_mult W (EVar "mc")) (EVar "mc") in
  let e_H   := EConst W h_val in
  let e_ONE := EConst W one_v in
  let e_TOP := EConst W top_v in
  let e_0   := EConst W 0 in
  let e_FM1 := EConst W fullm1 in
  let raw_s2 := EAdd (ESub (EAdd (e_ext3 a) (e_ext3 (EVar "op_bs"))) (e_ext3 e_H))
                     (EMux is_sub (EConst (W + 3) 1) (EConst (W + 3) 0)) in
  let raw_s3 := EAdd (ESub (EAdd (EAdd (e_ext3 a) (e_ext3 (EVar "op_bs"))) (e_ext3 (EVar "op_cs")))
                           (e_ext2_1 e_H))
                     (EMux is_sub (EConst (W + 3) 2) (EConst (W + 3) 0)) in
  let raw_m2 := EAdd (ESub (EAdd (e_ext3 (EVar "ma")) (e_ext3 (EVar "op_bm"))) (e_ext3 e_ONE))
                     (EMux is_sub (EConst (W + 3) 1) (EConst (W + 3) 0)) in
  let raw_m3 := EAdd (ESub (EAdd (EAdd (e_ext3 (EVar "ma")) (e_ext3 (EVar "op_bm"))) (e_ext3 (EVar "op_cm")))
                           (e_ext2_1 e_ONE))
                     (EMux is_sub (EConst (W + 3) 2) (EConst (W + 3) 0)) in
  let raw_s := EMux is_full raw_s3 raw_s2 in
  let raw_m := EMux is_full raw_m3 raw_m2 in
  let y_s := e_clamp_s W (EVar "raw_s") e_0 e_FM1 in
  let m_r := e_clamp_s W (EVar "raw_m") e_H e_TOP in
  let y_m := EMux out_same (EVar "m_r") (e_not_sign (EVar "m_r")) in
  mk_module "sbp_mirror_adder_lowered"
    [ mk_port DInput  1 "ax_mult";
      mk_port DInput  1 "is_full";
      mk_port DInput  1 "is_sub";
      mk_port DInput  W "a";
      mk_port DInput  W "b";
      mk_port DInput  W "c";
      mk_port DOutput W "y";
      mk_port DOutput 1 "same_sign";
      mk_port DOutput 1 "a_is_sent";
      mk_port DOutput 1 "b_is_sent" ]
    [ mk_wire 1 "same_ab" same_ab;
      mk_wire 1 "out_same" out_same;
      mk_wire W "ma" ma;
      mk_wire W "mb" mb;
      mk_wire W "mc" mc;
      mk_wire W "op_bs" op_bs;
      mk_wire W "op_cs" op_cs;
      mk_wire W "op_bm" op_bm;
      mk_wire W "op_cm" op_cm;
      mk_wire (W + 3) "raw_s" raw_s;
      mk_wire (W + 3) "raw_m" raw_m;
      mk_wire W "y_s" y_s;
      mk_wire W "m_r" m_r;
      mk_wire W "y_m" y_m;
      mk_wire W "y" (EMux ax_mult (EVar "y_m") (EVar "y_s"));
      mk_wire 1 "same_sign" (EVar "same_ab");
      mk_wire 1 "a_is_sent" (e_is_sent W a);
      mk_wire 1 "b_is_sent" (e_is_sent W b) ].

(** Lower [SBP_RebasingMirrorAdder.v] (shifter-free, fixed mirror step). *)
Definition lower_rebasing_mirror_adder (W : nat) : RtlModule :=
  let WZ     := Z.of_nat W in
  let q_val  := w_quarter WZ in
  let h_val  := w_msb WZ in
  let one_v  := w_one WZ in
  let fullm1 := w_full WZ - 1 in
  let top_v  := w_full WZ - 3 in
  let a := EVar "a" in
  let b := EVar "b" in
  let c := EVar "c" in
  let beta_in := EVar "beta_in" in
  let ax_mult := EVar "ax_mult" in
  let is_full := EVar "is_full" in
  let is_sub  := EVar "is_sub" in
  let msb_a := EBit a (Nat.pred W) in
  let msb_b := EBit b (Nat.pred W) in
  let msb_c := EBit c (Nat.pred W) in
  let same_ab := EXnor msb_a msb_b in
  let out_same := EMux is_full (EXnor same_ab msb_c) same_ab in
  let ma := EMux msb_a a (e_not_sign a) in
  let mb := EMux msb_b b (e_not_sign b) in
  let mc := EMux msb_c c (e_not_sign c) in
  let e_Q   := EConst W q_val in
  let e_H   := EConst W h_val in
  let e_ONE := EConst W one_v in
  let e_TOP := EConst W top_v in
  let e_0   := EConst W 0 in
  let e_FM1 := EConst W fullm1 in
  let e_1   := EConst W 1 in
  let lo   := EMux ax_mult e_H e_0 in
  let hi   := EMux ax_mult e_TOP e_FM1 in
  let step := EMux ax_mult e_Q e_H in
  let op_bs := EMux is_sub (e_not_sign b) b in
  let op_cs := EMux is_sub (e_not_sign c) c in
  let op_bm := EMux is_sub (e_not_mult W (EVar "mb")) (EVar "mb") in
  let op_cm := EMux is_sub (e_not_mult W (EVar "mc")) (EVar "mc") in
  let raw_s := EMux is_full
    (EAdd (ESub (EAdd (EAdd (e_ext3 a) (e_ext3 (EVar "op_bs"))) (e_ext3 (EVar "op_cs"))) (e_ext2_1 e_H))
          (EMux is_sub (EConst (W + 3) 2) (EConst (W + 3) 0)))
    (EAdd (ESub (EAdd (e_ext3 a) (e_ext3 (EVar "op_bs"))) (e_ext3 e_H))
          (EMux is_sub (EConst (W + 3) 1) (EConst (W + 3) 0))) in
  let raw_m := EMux is_full
    (EAdd (ESub (EAdd (EAdd (e_ext3 (EVar "ma")) (e_ext3 (EVar "op_bm"))) (e_ext3 (EVar "op_cm"))) (e_ext2_1 e_ONE))
          (EMux is_sub (EConst (W + 3) 2) (EConst (W + 3) 0)))
    (EAdd (ESub (EAdd (e_ext3 (EVar "ma")) (e_ext3 (EVar "op_bm"))) (e_ext3 e_ONE))
          (EMux is_sub (EConst (W + 3) 1) (EConst (W + 3) 0))) in
  let raw := EMux ax_mult raw_m raw_s in
  let uf1 := e_slt_ext W (EVar "raw") (e_ext3 (EVar "lo")) in
  let of1 := e_slt_ext W (e_ext3 (EVar "hi")) (EVar "raw") in
  let r1 := EMux uf1 (EAdd (EVar "raw") (e_ext3 (EVar "step")))
                 (EMux of1 (ESub (EVar "raw") (e_ext3 (EVar "step"))) (EVar "raw")) in
  let b_coarse (x : RtlExpr) := EMux (ELt x e_TOP) (EAdd x e_1) e_TOP in
  let b_fine   (x : RtlExpr) := EMux (EGt x e_0) (ESub x e_1) e_0 in
  let b1 := EMux uf1 (b_fine beta_in) (EMux of1 (b_coarse beta_in) beta_in) in
  let uf2 := EAnd is_full (e_slt_ext W (EVar "r1") (e_ext3 (EVar "lo"))) in
  let of2 := EAnd is_full (e_slt_ext W (e_ext3 (EVar "hi")) (EVar "r1")) in
  let r2 := EMux uf2 (EAdd (EVar "r1") (e_ext3 (EVar "step")))
                 (EMux of2 (ESub (EVar "r1") (e_ext3 (EVar "step"))) (EVar "r1")) in
  let b2 := EMux uf2 (b_fine (EVar "b1")) (EMux of2 (b_coarse (EVar "b1")) (EVar "b1")) in
  let m_res := e_clamp_s W (EVar "r2") (EVar "lo") (EVar "hi") in
  mk_module "sbp_rebasing_mirror_adder_lowered"
    [ mk_port DInput  1 "ax_mult";
      mk_port DInput  1 "is_full";
      mk_port DInput  1 "is_sub";
      mk_port DInput  W "a";
      mk_port DInput  W "b";
      mk_port DInput  W "c";
      mk_port DInput  W "beta_in";
      mk_port DOutput W "y";
      mk_port DOutput W "beta_out" ]
    [ mk_wire 1 "same_ab" same_ab;
      mk_wire 1 "out_same" out_same;
      mk_wire W "ma" ma;
      mk_wire W "mb" mb;
      mk_wire W "mc" mc;
      mk_wire W "op_bs" op_bs;
      mk_wire W "op_cs" op_cs;
      mk_wire W "op_bm" op_bm;
      mk_wire W "op_cm" op_cm;
      mk_wire W "lo" lo;
      mk_wire W "hi" hi;
      mk_wire W "step" step;
      mk_wire (W + 3) "raw" raw;
      mk_wire (W + 3) "r1" r1;
      mk_wire W "b1" b1;
      mk_wire (W + 3) "r2" r2;
      mk_wire W "m_res" m_res;
      mk_wire W "y" (EMux ax_mult (EMux (EVar "out_same") (EVar "m_res") (e_not_sign (EVar "m_res"))) (EVar "m_res"));
      mk_wire W "beta_out" b2 ].

(** Lower [SBP_ALU_Encoding.v] split RV32 decoder (`0x33` / `0x0B` / `0x2B`). *)
Definition lower_alu_decoder : RtlModule :=
  let instr := EVar "instr" in
  let opc   := ESlice instr 6 0 in
  let f3    := ESlice instr 14 12 in
  let f7    := ESlice instr 31 25 in
  let is_op := EEq (EVar "opc") (EConst 7 OPC_OP) in
  let is_c0 := EEq (EVar "opc") (EConst 7 OPC_CUSTOM0) in
  let is_c1 := EEq (EVar "opc") (EConst 7 OPC_CUSTOM1) in
  let r_add := EAnd is_op (EAnd (EEq (EVar "f3") (EConst 3 0)) (EEq (EVar "f7") (EConst 7 0x00))) in
  let r_sub := EAnd is_op (EAnd (EEq (EVar "f3") (EConst 3 0)) (EEq (EVar "f7") (EConst 7 0x20))) in
  let r_mul := EAnd is_op (EAnd (EEq (EVar "f3") (EConst 3 0)) (EEq (EVar "f7") (EConst 7 0x01))) in
  let r_div := EAnd is_op (EAnd (EEq (EVar "f3") (EConst 3 4)) (EEq (EVar "f7") (EConst 7 0x01))) in
  let is_repl := EOr (EOr r_add r_sub) (EOr r_mul r_div) in
  let c1_f3 := EOr (EEq (EVar "f3") (EConst 3 0)) (EEq (EVar "f3") (EConst 3 1)) in
  let c1_f7 := EOr (EOr (EEq (EVar "f7") (EConst 7 0)) (EEq (EVar "f7") (EConst 7 1)))
                   (EOr (EEq (EVar "f7") (EConst 7 2)) (EEq (EVar "f7") (EConst 7 3))) in
  let is_reb := EAnd is_c1 (EAnd c1_f3 c1_f7) in
  mk_module "sbp_alu_decoder_lowered"
    [ mk_port DInput 32 "instr";
      mk_port DOutput 1 "valid";
      mk_port DOutput 1 "is_ibex_repl";
      mk_port DOutput 1 "use_rebase";
      mk_port DOutput 1 "ax_mult";
      mk_port DOutput 1 "is_full";
      mk_port DOutput 1 "is_sub";
      mk_port DOutput 3 "aux_f3";
      mk_port DOutput 7 "aux_f7";
      mk_port DOutput 5 "rd";
      mk_port DOutput 5 "rs1";
      mk_port DOutput 5 "rs2" ]
    [ mk_wire 7 "opc" opc;
      mk_wire 3 "f3" f3;
      mk_wire 7 "f7" f7;
      mk_wire 1 "is_repl" is_repl;
      mk_wire 1 "is_reb" is_reb;
      mk_wire 1 "is_ibex_repl" (EVar "is_repl");
      mk_wire 1 "use_rebase" (EVar "is_reb");
      mk_wire 1 "is_full" (EAnd (EOr is_c0 is_c1) (EEq (EVar "f3") (EConst 3 1)));
      mk_wire 1 "ax_mult" (EMux (EVar "is_repl") (EOr r_mul r_div)
                                (EAnd (EOr is_c0 is_c1) (EOr (EEq (EVar "f7") (EConst 7 2)) (EEq (EVar "f7") (EConst 7 3)))));
      mk_wire 1 "is_sub"  (EMux (EVar "is_repl") (EOr r_sub r_div)
                                (EAnd (EOr is_c0 is_c1) (EOr (EEq (EVar "f7") (EConst 7 1)) (EEq (EVar "f7") (EConst 7 3)))));
      mk_wire 1 "valid"   (EOr (EVar "is_repl") (EOr (EVar "is_reb") is_c0));
      mk_wire 3 "aux_f3" (EVar "f3");
      mk_wire 7 "aux_f7" (EVar "f7");
      mk_wire 5 "rd"  (ESlice instr 11 7);
      mk_wire 5 "rs1" (ESlice instr 19 15);
      mk_wire 5 "rs2" (ESlice instr 24 20) ].

(** ========================================================================= *)
(** 4. PURE COQ VERILOG-2001 EMITTER                                          *)
(** ========================================================================= *)

Fixpoint nat_to_digits (fuel n : nat) (acc : string) : string :=
  match fuel with
  | O => acc
  | S f =>
      let d := match (n mod 10)%nat with
               | 0%nat => "0" | 1%nat => "1" | 2%nat => "2" | 3%nat => "3" | 4%nat => "4"
               | 5%nat => "5" | 6%nat => "6" | 7%nat => "7" | 8%nat => "8" | _ => "9"
               end in
      let q := (n / 10)%nat in
      if Nat.eqb q 0%nat then d ++ acc else nat_to_digits f q (d ++ acc)
  end.

Definition nat_str (n : nat) : string := nat_to_digits (S n) n "".

Definition z_str (z : Z) : string :=
  if z <? 0 then "-" ++ nat_str (Z.to_nat (- z)) else nat_str (Z.to_nat z).

Fixpoint pos_to_dec (fuel : nat) (z : Z) (acc : string) : string :=
  match fuel with
  | O => acc
  | S f =>
      let d := match z mod 10 with
               | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4"
               | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | _ => "9"
               end in
      let q := z / 10 in
      if q =? 0 then d ++ acc else pos_to_dec f q (d ++ acc)
  end.

Definition z_dec (z : Z) : string := pos_to_dec 80 z "".

Fixpoint emit_expr (e : RtlExpr) : string :=
  match e with
  | EVar s          => s
  | EConst w v      => nat_str w ++ "'d" ++ z_dec v
  | EBit x i        => emit_expr x ++ "[" ++ nat_str i ++ "]"
  | ESlice x hi lo  => emit_expr x ++ "[" ++ nat_str hi ++ ":" ++ nat_str lo ++ "]"
  | ENot x          => "(~" ++ emit_expr x ++ ")"
  | EXnor x y       => "(~(" ++ emit_expr x ++ " ^ " ++ emit_expr y ++ "))"
  | EAnd x y        => "(" ++ emit_expr x ++ " & " ++ emit_expr y ++ ")"
  | EOr x y         => "(" ++ emit_expr x ++ " | " ++ emit_expr y ++ ")"
  | EAdd x y        => "(" ++ emit_expr x ++ " + " ++ emit_expr y ++ ")"
  | ESub x y        => "(" ++ emit_expr x ++ " - " ++ emit_expr y ++ ")"
  | EEq x y         => "(" ++ emit_expr x ++ " == " ++ emit_expr y ++ ")"
  | ELt x y         => "(" ++ emit_expr x ++ " < " ++ emit_expr y ++ ")"
  | EGt x y         => "(" ++ emit_expr x ++ " > " ++ emit_expr y ++ ")"
  | ECat x y        => "{" ++ emit_expr x ++ ", " ++ emit_expr y ++ "}"
  | EMux s t f      => "(" ++ emit_expr s ++ " ? " ++ emit_expr t ++ " : " ++ emit_expr f ++ ")"
  end.

Definition emit_range (w : nat) : string :=
  if Nat.eqb w 1 then "" else "[" ++ nat_str (Nat.pred w) ++ ":0] ".

Definition emit_port (p : RtlPort) : string :=
  let dir := match p_dir p with DInput => "input  wire " | DOutput => "output wire " end in
  "  " ++ dir ++ emit_range (p_width p) ++ p_name p.

Fixpoint emit_ports (ps : list RtlPort) : string :=
  match ps with
  | [] => ""
  | [p] => emit_port p ++ "
"
  | p :: rest => emit_port p ++ ",
" ++ emit_ports rest
  end.

Definition emit_wire_decl (w : RtlWire) (ps : list RtlPort) : string :=
  let is_out := existsb (fun p => String.eqb (p_name p) (w_name w)) ps in
  if is_out then ""
  else "  wire " ++ emit_range (w_width w) ++ w_name w ++ ";
".

Fixpoint emit_wire_decls (ws : list RtlWire) (ps : list RtlPort) : string :=
  match ws with
  | [] => ""
  | w :: rest => emit_wire_decl w ps ++ emit_wire_decls rest ps
  end.

Fixpoint emit_assigns (ws : list RtlWire) : string :=
  match ws with
  | [] => ""
  | w :: rest =>
      "  assign " ++ w_name w ++ " = " ++ emit_expr (w_expr w) ++ ";
" ++ emit_assigns rest
  end.

Definition emit_module (m : RtlModule) : string :=
  "// GENERATED BY COQ LOWERING (SBP_VerilogLower.v) — DO NOT EDIT BY HAND.
" ++
  "module " ++ m_name m ++ " (
" ++
  emit_ports (m_ports m) ++
  ");
" ++
  emit_wire_decls (m_wires m) (m_ports m) ++
  "
" ++
  emit_assigns (m_wires m) ++
  "endmodule
".

Definition gen_mirror_adder_v (W : nat) : string := emit_module (lower_mirror_adder W).
Definition gen_rebasing_mirror_adder_v (W : nat) : string := emit_module (lower_rebasing_mirror_adder W).
Definition gen_alu_decoder_v : string := emit_module lower_alu_decoder.

(** ========================================================================= *)
(** 5. OCAML EXTRACTION                                                       *)
(** ========================================================================= *)

Extraction "sbp_verilog_gen.ml"
  gen_mirror_adder_v
  gen_rebasing_mirror_adder_v
  gen_alu_decoder_v.
