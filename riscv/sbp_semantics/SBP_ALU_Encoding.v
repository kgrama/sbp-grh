(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_ALU_Encoding.v — Split Binary RV32 Encodings into `SbpWord 32`:
      Standard Ibex ALU Replacements (`0x33`) vs New SBP Instructions (`0x0B`/`0x2B`).

    Packs every SBP mirror-ALU instruction from [SBP_ALU_ISA.v] into a standard
    32-bit RISC-V R-type word wrapped strictly as **`SbpWord 32`**:

      [31:25] funct7 | [24:20] rs2 | [19:15] rs1 | [14:12] funct3 | [11:7] rd | [6:0] opcode

    Opcode allocation split into TWO disjoint spaces:
      1. **Replacements for default Ibex RV32I/M ALU** (`OPC_OP = 0x33`):
           - `RV_ADD` -> `(0x33, 0x0, 0x00)`  (RV32I `ADD`)
           - `RV_SUB` -> `(0x33, 0x0, 0x20)`  (RV32I `SUB`)
           - `RV_MUL` -> `(0x33, 0x0, 0x01)`  (RV32M `MUL`)
           - `RV_DIV` -> `(0x33, 0x4, 0x01)`  (RV32M `DIV`)
      2. **New SBP instructions** (RISC-V reserved custom opcode spaces):
           - `OPC_CUSTOM0 = 0x0B`: 3-word carry-free mirror ops, 1-word mirror
                                   & rebase-step ops, polar complex ops, XNOR
                                   sign/predicates/classifiers, sentinel consts.
           - `OPC_CUSTOM1 = 0x2B`: rebasing-on-saturation mirror ops.

    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia Bool.
Require Import SBP_MirrorAdder SBP_ALU_ISA.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. UNIFIED INSTRUCTION SUM TYPE & SPLIT OPCODE SPACES                     *)
(** ========================================================================= *)

Inductive SbpInstr : Type :=
  | IOp1       : SbpOp1   -> SbpInstr
  | IOp2       : SbpOp2   -> SbpInstr
  | IOp3       : SbpOp3   -> SbpInstr
  | IROp2      : SbpROp2  -> SbpInstr
  | IROp3      : SbpROp3  -> SbpInstr
  | ICOp2      : SbpCOp2  -> SbpInstr
  | IPred1     : SbpPred1 -> SbpInstr
  | IConst     : SbpConst -> SbpInstr
  | IXnorSign  : SbpInstr
  | IClassify  : SbpInstr
  | ISign      : SbpInstr.

Inductive EncSpace : Type :=
  | SpaceReplaceIbex  (** drop-in RV32I/M OP = 0x33 replacement *)
  | SpaceNewCustom0   (** new SBP instruction,  custom-0 = 0x0B *)
  | SpaceNewCustom1.  (** new rebasing op,      custom-1 = 0x2B *)

Definition OPC_OP      : Z := 0x33. (** standard RV32I/M ALU opcode *)
Definition OPC_CUSTOM0 : Z := 0x0B. (** new carry-free / logic / sentinel *)
Definition OPC_CUSTOM1 : Z := 0x2B. (** new rebasing-on-saturation          *)

Definition instr_space (op : SbpInstr) : EncSpace :=
  match op with
  | IOp2 RV_ADD | IOp2 RV_SUB | IOp2 RV_MUL | IOp2 RV_DIV => SpaceReplaceIbex
  | IROp2 _ | IROp3 _ => SpaceNewCustom1
  | _ => SpaceNewCustom0
  end.

Definition is_ibex_replacement (op : SbpInstr) : bool :=
  match instr_space op with
  | SpaceReplaceIbex => true
  | _ => false
  end.

Definition is_new_sbp_instr (op : SbpInstr) : bool :=
  negb (is_ibex_replacement op).

Theorem space_partition : forall op : SbpInstr,
  is_ibex_replacement op = negb (is_new_sbp_instr op).
Proof. intros op. unfold is_new_sbp_instr. rewrite negb_involutive. reflexivity. Qed.

(** Unique `(opcode, funct3, funct7)` triple for every instruction. *)
Definition instr_key (op : SbpInstr) : Z * Z * Z :=
  match op with
  (* --- 1. DEFAULT IBEX RV32I/M ALU REPLACEMENTS (OPC_OP = 0x33) --- *)
  | IOp2 RV_ADD          => (OPC_OP, 0x0, 0x00)
  | IOp2 RV_SUB          => (OPC_OP, 0x0, 0x20)
  | IOp2 RV_MUL          => (OPC_OP, 0x0, 0x01)
  | IOp2 RV_DIV          => (OPC_OP, 0x4, 0x01)
  (* --- 2. NEW SBP INSTRUCTIONS (OPC_CUSTOM0 = 0x0B) --- *)
  (* funct3 = 0: extra 2-word carry-free mirror op *)
  | IOp2 RV_CANCEL_ZERO  => (OPC_CUSTOM0, 0, 0)
  (* funct3 = 1: 3-word carry-free mirror ops *)
  | IOp3 RV_ADD3         => (OPC_CUSTOM0, 1, 0)
  | IOp3 RV_SUB3         => (OPC_CUSTOM0, 1, 1)
  | IOp3 RV_MUL3         => (OPC_CUSTOM0, 1, 2)
  | IOp3 RV_DIV3         => (OPC_CUSTOM0, 1, 3)
  (* funct3 = 2: 1-word mirror & rebase-step ops *)
  | IOp1 RV_NEG          => (OPC_CUSTOM0, 2, 0)
  | IOp1 RV_RECIP        => (OPC_CUSTOM0, 2, 1)
  | IOp1 RV_FLIP_MSB     => (OPC_CUSTOM0, 2, 2)
  | IOp1 RV_BETA_UP      => (OPC_CUSTOM0, 2, 3)
  | IOp1 RV_BETA_DN      => (OPC_CUSTOM0, 2, 4)
  (* funct3 = 3: polar complex ops *)
  | ICOp2 RV_CMUL        => (OPC_CUSTOM0, 3, 0)
  | ICOp2 RV_CDIV        => (OPC_CUSTOM0, 3, 1)
  (* funct3 = 4: predicates & classifiers *)
  | IPred1 RV_IS_EXT      => (OPC_CUSTOM0, 4, 0)
  | IPred1 RV_IS_SENTINEL => (OPC_CUSTOM0, 4, 1)
  | IPred1 RV_IS_FINITE   => (OPC_CUSTOM0, 4, 2)
  | IXnorSign             => (OPC_CUSTOM0, 4, 3)
  | IClassify             => (OPC_CUSTOM0, 4, 4)
  | ISign                 => (OPC_CUSTOM0, 4, 5)
  (* funct3 = 5: sentinel constants *)
  | IConst RV_CONST_ZERO    => (OPC_CUSTOM0, 5, 0)
  | IConst RV_CONST_NEG_INF => (OPC_CUSTOM0, 5, 1)
  | IConst RV_CONST_POS_INF => (OPC_CUSTOM0, 5, 2)
  | IConst RV_CONST_NAN     => (OPC_CUSTOM0, 5, 3)
  (* --- 3. NEW REBASING SBP INSTRUCTIONS (OPC_CUSTOM1 = 0x2B) --- *)
  (* funct3 = 0: 2-word rebasing mirror ops *)
  | IROp2 RV_RADD        => (OPC_CUSTOM1, 0, 0)
  | IROp2 RV_RSUB        => (OPC_CUSTOM1, 0, 1)
  | IROp2 RV_RMUL        => (OPC_CUSTOM1, 0, 2)
  | IROp2 RV_RDIV        => (OPC_CUSTOM1, 0, 3)
  (* funct3 = 1: 3-word rebasing mirror ops *)
  | IROp3 RV_RADD3       => (OPC_CUSTOM1, 1, 0)
  | IROp3 RV_RSUB3       => (OPC_CUSTOM1, 1, 1)
  | IROp3 RV_RMUL3       => (OPC_CUSTOM1, 1, 2)
  | IROp3 RV_RDIV3       => (OPC_CUSTOM1, 1, 3)
  end.

(** ========================================================================= *)
(** 2. R-TYPE PACKING & UNPACKING AS `SbpWord 32`                             *)
(** ========================================================================= *)

Definition pack_r_type (opc rd f3 rs1 rs2 f7 : Z) : Z :=
  (opc mod 128) +
  (rd  mod 32)  * 128 +
  (f3  mod 8)   * 4096 +
  (rs1 mod 32)  * 32768 +
  (rs2 mod 32)  * 1048576 +
  (f7  mod 128) * 33554432.

Lemma pack_r_type_bound : forall opc rd f3 rs1 rs2 f7,
  0 <= pack_r_type opc rd f3 rs1 rs2 f7 < w_full 32.
Proof.
  intros opc rd f3 rs1 rs2 f7.
  unfold pack_r_type.
  pose proof (Z.mod_pos_bound opc 128 ltac:(lia)).
  pose proof (Z.mod_pos_bound rd  32  ltac:(lia)).
  pose proof (Z.mod_pos_bound f3  8   ltac:(lia)).
  pose proof (Z.mod_pos_bound rs1 32  ltac:(lia)).
  pose proof (Z.mod_pos_bound rs2 32  ltac:(lia)).
  pose proof (Z.mod_pos_bound f7  128 ltac:(lia)).
  change (w_full 32) with 4294967296.
  lia.
Qed.

Definition encode_r_type (opc rd f3 rs1 rs2 f7 : Z) : SbpWord 32 :=
  sw_mk 32 (pack_r_type opc rd f3 rs1 rs2 f7)
           (pack_r_type_bound opc rd f3 rs1 rs2 f7).

Definition encode_instr (op : SbpInstr) (rd rs1 rs2 : Z) : SbpWord 32 :=
  let '(opc, f3, f7) := instr_key op in
  encode_r_type opc rd f3 rs1 rs2 f7.

Definition dec_opcode (w : SbpWord 32) : Z := sw_code 32 w mod 128.
Definition dec_rd     (w : SbpWord 32) : Z := (sw_code 32 w / 128) mod 32.
Definition dec_funct3 (w : SbpWord 32) : Z := (sw_code 32 w / 4096) mod 8.
Definition dec_rs1    (w : SbpWord 32) : Z := (sw_code 32 w / 32768) mod 32.
Definition dec_rs2    (w : SbpWord 32) : Z := (sw_code 32 w / 1048576) mod 32.
Definition dec_funct7 (w : SbpWord 32) : Z := (sw_code 32 w / 33554432) mod 128.

Definition decode_key (opc f3 f7 : Z) : option SbpInstr :=
  if opc =? OPC_OP then
    if f3 =? 0x0 then
      if f7 =? 0x00 then Some (IOp2 RV_ADD)
      else if f7 =? 0x20 then Some (IOp2 RV_SUB)
      else if f7 =? 0x01 then Some (IOp2 RV_MUL)
      else None
    else if f3 =? 0x4 then
      if f7 =? 0x01 then Some (IOp2 RV_DIV)
      else None
    else None
  else if opc =? OPC_CUSTOM0 then
    if f3 =? 0 then
      if f7 =? 0 then Some (IOp2 RV_CANCEL_ZERO)
      else None
    else if f3 =? 1 then
      if f7 =? 0 then Some (IOp3 RV_ADD3)
      else if f7 =? 1 then Some (IOp3 RV_SUB3)
      else if f7 =? 2 then Some (IOp3 RV_MUL3)
      else if f7 =? 3 then Some (IOp3 RV_DIV3)
      else None
    else if f3 =? 2 then
      if f7 =? 0 then Some (IOp1 RV_NEG)
      else if f7 =? 1 then Some (IOp1 RV_RECIP)
      else if f7 =? 2 then Some (IOp1 RV_FLIP_MSB)
      else if f7 =? 3 then Some (IOp1 RV_BETA_UP)
      else if f7 =? 4 then Some (IOp1 RV_BETA_DN)
      else None
    else if f3 =? 3 then
      if f7 =? 0 then Some (ICOp2 RV_CMUL)
      else if f7 =? 1 then Some (ICOp2 RV_CDIV)
      else None
    else if f3 =? 4 then
      if f7 =? 0 then Some (IPred1 RV_IS_EXT)
      else if f7 =? 1 then Some (IPred1 RV_IS_SENTINEL)
      else if f7 =? 2 then Some (IPred1 RV_IS_FINITE)
      else if f7 =? 3 then Some IXnorSign
      else if f7 =? 4 then Some IClassify
      else if f7 =? 5 then Some ISign
      else None
    else if f3 =? 5 then
      if f7 =? 0 then Some (IConst RV_CONST_ZERO)
      else if f7 =? 1 then Some (IConst RV_CONST_NEG_INF)
      else if f7 =? 2 then Some (IConst RV_CONST_POS_INF)
      else if f7 =? 3 then Some (IConst RV_CONST_NAN)
      else None
    else None
  else if opc =? OPC_CUSTOM1 then
    if f3 =? 0 then
      if f7 =? 0 then Some (IROp2 RV_RADD)
      else if f7 =? 1 then Some (IROp2 RV_RSUB)
      else if f7 =? 2 then Some (IROp2 RV_RMUL)
      else if f7 =? 3 then Some (IROp2 RV_RDIV)
      else None
    else if f3 =? 1 then
      if f7 =? 0 then Some (IROp3 RV_RADD3)
      else if f7 =? 1 then Some (IROp3 RV_RSUB3)
      else if f7 =? 2 then Some (IROp3 RV_RMUL3)
      else if f7 =? 3 then Some (IROp3 RV_RDIV3)
      else None
    else None
  else None.

Definition decode_instr (w : SbpWord 32) : option SbpInstr :=
  decode_key (dec_opcode w) (dec_funct3 w) (dec_funct7 w).

(** ========================================================================= *)
(** 3. FIELD EXTRACTION, SPACE SEPARATION & ROUND-TRIP SOUNDNESS              *)
(** ========================================================================= *)

Lemma extract_fields_roundtrip : forall opc rd f3 rs1 rs2 f7,
  let w := encode_r_type opc rd f3 rs1 rs2 f7 in
  dec_opcode w = opc mod 128 /\
  dec_rd     w = rd  mod 32  /\
  dec_funct3 w = f3  mod 8   /\
  dec_rs1    w = rs1 mod 32  /\
  dec_rs2    w = rs2 mod 32  /\
  dec_funct7 w = f7  mod 128.
Proof.
  intros opc rd f3 rs1 rs2 f7 w.
  pose proof (Z.mod_pos_bound opc 128 ltac:(lia)).
  pose proof (Z.mod_pos_bound rd  32  ltac:(lia)).
  pose proof (Z.mod_pos_bound f3  8   ltac:(lia)).
  pose proof (Z.mod_pos_bound rs1 32  ltac:(lia)).
  pose proof (Z.mod_pos_bound rs2 32  ltac:(lia)).
  pose proof (Z.mod_pos_bound f7  128 ltac:(lia)).
  unfold dec_opcode, dec_rd, dec_funct3, dec_rs1, dec_rs2, dec_funct7,
         w, encode_r_type, sw_mk, pack_r_type.
  cbn [sw_code].
  repeat split.
  - symmetry. apply Z.mod_unique with (q := rd mod 32 + f3 mod 8 * 32 + rs1 mod 32 * 256 + rs2 mod 32 * 8192 + f7 mod 128 * 262144); [left; lia | ring].
  - replace ((opc mod 128 + rd mod 32 * 128 + f3 mod 8 * 4096 + rs1 mod 32 * 32768 + rs2 mod 32 * 1048576 + f7 mod 128 * 33554432) / 128)
      with (rd mod 32 + (f3 mod 8 + rs1 mod 32 * 8 + rs2 mod 32 * 256 + f7 mod 128 * 8192) * 32)
      by (apply Z.div_unique with (r := opc mod 128); [left; lia | ring]).
    symmetry. apply Z.mod_unique with (q := f3 mod 8 + rs1 mod 32 * 8 + rs2 mod 32 * 256 + f7 mod 128 * 8192); [left; lia | ring].
  - replace ((opc mod 128 + rd mod 32 * 128 + f3 mod 8 * 4096 + rs1 mod 32 * 32768 + rs2 mod 32 * 1048576 + f7 mod 128 * 33554432) / 4096)
      with (f3 mod 8 + (rs1 mod 32 + rs2 mod 32 * 32 + f7 mod 128 * 1024) * 8)
      by (apply Z.div_unique with (r := opc mod 128 + rd mod 32 * 128); [left; lia | ring]).
    symmetry. apply Z.mod_unique with (q := rs1 mod 32 + rs2 mod 32 * 32 + f7 mod 128 * 1024); [left; lia | ring].
  - replace ((opc mod 128 + rd mod 32 * 128 + f3 mod 8 * 4096 + rs1 mod 32 * 32768 + rs2 mod 32 * 1048576 + f7 mod 128 * 33554432) / 32768)
      with (rs1 mod 32 + (rs2 mod 32 + f7 mod 128 * 32) * 32)
      by (apply Z.div_unique with (r := opc mod 128 + rd mod 32 * 128 + f3 mod 8 * 4096); [left; lia | ring]).
    symmetry. apply Z.mod_unique with (q := rs2 mod 32 + f7 mod 128 * 32); [left; lia | ring].
  - replace ((opc mod 128 + rd mod 32 * 128 + f3 mod 8 * 4096 + rs1 mod 32 * 32768 + rs2 mod 32 * 1048576 + f7 mod 128 * 33554432) / 1048576)
      with (rs2 mod 32 + f7 mod 128 * 32)
      by (apply Z.div_unique with (r := opc mod 128 + rd mod 32 * 128 + f3 mod 8 * 4096 + rs1 mod 32 * 32768); [left; lia | ring]).
    symmetry. apply Z.mod_unique with (q := f7 mod 128); [left; lia | ring].
  - replace ((opc mod 128 + rd mod 32 * 128 + f3 mod 8 * 4096 + rs1 mod 32 * 32768 + rs2 mod 32 * 1048576 + f7 mod 128 * 33554432) / 33554432)
      with (f7 mod 128)
      by (apply Z.div_unique with (r := opc mod 128 + rd mod 32 * 128 + f3 mod 8 * 4096 + rs1 mod 32 * 32768 + rs2 mod 32 * 1048576); [left; lia | ring]).
    apply Z.mod_small. lia.
Qed.

Theorem replacement_uses_rv32_op : forall op rd rs1 rs2,
  is_ibex_replacement op = true ->
  dec_opcode (encode_instr op rd rs1 rs2) = OPC_OP.
Proof.
  intros op rd rs1 rs2 Hrep.
  unfold encode_instr.
  destruct (instr_key op) as [[opc f3] f7] eqn:Ek.
  destruct (extract_fields_roundtrip opc rd f3 rs1 rs2 f7) as [Ho _].
  cbv zeta in Ho. rewrite Ho.
  destruct op as [[]|[]|[]|[]|[]|[]|[]|[]| | |];
    cbn [is_ibex_replacement instr_space instr_key] in Hrep, Ek;
    try discriminate;
    inversion Ek; subst; reflexivity.
Qed.

Theorem new_uses_custom_op : forall op rd rs1 rs2,
  is_new_sbp_instr op = true ->
  dec_opcode (encode_instr op rd rs1 rs2) = OPC_CUSTOM0 \/
  dec_opcode (encode_instr op rd rs1 rs2) = OPC_CUSTOM1.
Proof.
  intros op rd rs1 rs2 Hnew.
  unfold encode_instr.
  destruct (instr_key op) as [[opc f3] f7] eqn:Ek.
  destruct (extract_fields_roundtrip opc rd f3 rs1 rs2 f7) as [Ho _].
  cbv zeta in Ho. rewrite Ho.
  destruct op as [[]|[]|[]|[]|[]|[]|[]|[]| | |];
    cbn [is_new_sbp_instr is_ibex_replacement instr_space instr_key] in Hnew, Ek;
    try discriminate;
    inversion Ek; subst;
    first [left; reflexivity | right; reflexivity].
Qed.

Theorem decode_encode_roundtrip : forall (op : SbpInstr) (rd rs1 rs2 : Z),
  decode_instr (encode_instr op rd rs1 rs2) = Some op.
Proof.
  intros op rd rs1 rs2.
  unfold decode_instr, encode_instr.
  destruct (instr_key op) as [[opc f3] f7] eqn:Ek.
  destruct (extract_fields_roundtrip opc rd f3 rs1 rs2 f7) as [Ho [_ [Hf3 [_ [_ Hf7]]]]].
  cbv zeta in Ho, Hf3, Hf7.
  rewrite Ho, Hf3, Hf7.
  destruct op as [[]|[]|[]|[]|[]|[]|[]|[]| | |];
    cbn [instr_key] in Ek; inversion Ek; subst; reflexivity.
Qed.

Theorem instr_key_injective : forall op1 op2 : SbpInstr,
  instr_key op1 = instr_key op2 -> op1 = op2.
Proof.
  intros op1 op2 Heq.
  pose proof (decode_encode_roundtrip op1 0 0 0) as H1.
  pose proof (decode_encode_roundtrip op2 0 0 0) as H2.
  unfold encode_instr in H1, H2. rewrite Heq in H1.
  rewrite H1 in H2. inversion H2. reflexivity.
Qed.

(** Concrete checks: replacements match standard RV32I/M encodings identically. *)
Example enc_rv32_add_x3_x1_x2 :
  sw_code 32 (encode_instr (IOp2 RV_ADD) 3 1 2) = 0x002081B3.
Proof. vm_compute. reflexivity. Qed.

Example enc_rv32_sub_x3_x1_x2 :
  sw_code 32 (encode_instr (IOp2 RV_SUB) 3 1 2) = 0x402081B3.
Proof. vm_compute. reflexivity. Qed.

Example enc_rv32_mul_x3_x1_x2 :
  sw_code 32 (encode_instr (IOp2 RV_MUL) 3 1 2) = 0x022081B3.
Proof. vm_compute. reflexivity. Qed.

Example enc_rv32_div_x3_x1_x2 :
  sw_code 32 (encode_instr (IOp2 RV_DIV) 3 1 2) = 0x0220C1B3.
Proof. vm_compute. reflexivity. Qed.

Example enc_new_radd_x3_x1_x2 :
  sw_code 32 (encode_instr (IROp2 RV_RADD) 3 1 2) = 0x002081AB.
Proof. vm_compute. reflexivity. Qed.
