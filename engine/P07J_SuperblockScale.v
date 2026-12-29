(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P07J_SuperblockScale.v — Superblock-Scale Number-Line Arithmetic.
 *
 *  Treats the SBP base multiple [Q] as a superblock scale.
 *  A number at dissimilar scale is represented by [(d, s) : sb_num], where:
 *    - [d : Z] is the offset delta on the number line (relative to the mirror),
 *    - [s : Z] is the superblock scale index,
 *    - canonical unified number-line position is [sb_pos Q (d, s) = d + s * Q].
 *
 *  Two numbers [a = (da, sa)] and [b = (db, sb)] of DISSIMILAR scales
 *  can be added, subtracted, multiplied, and divided directly on the single
 *  number line by applying the relative scale [sb - sa] to the offset delta:
 *
 *    - [align_delta Q db sb sa := db + (sb - sa) * Q]
 *    - [sb_add] (sum):  exact position [sb_pos Q a + sb_pos Q b]
 *    - [sb_sub] (diff): exact position [sb_pos Q a - sb_pos Q b]
 *    - [sb_mul] (log-domain product): exact position [sb_pos Q a + sb_pos Q b]
 *    - [sb_div] (log-domain quotient): exact position [sb_pos Q a - sb_pos Q b]
 *
 *  Proves:
 *    1. Zero-loss alignment to any target superblock [st].
 *    2. Exact sum, diff, mul, and div correctness on the unified number line.
 *    3. Symmetry / target-scale independence (aligning to [sa], [sb], or any [st]).
 *    4. Exact inverse laws: [sb_sub (sb_add a b) b] and [sb_mul (sb_div a b) b].
 *    5. Shared superblock cancellation in [sb_div] (exact scale invariance).
 *    6. Constant-step [+/- k*Q] rebasing invariance for all 4 operations.
 *    7. Direct mirror-relative bridge to [P00E_NumberLineOps.line_add]/[line_sub].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical], zero hardcoded bit widths.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List.
Import ListNotations.
From SBP Require Import P00E_NumberLineOps.

Open Scope Z_scope.

Record sb_num : Type := mk_sb {
  sb_delta : Z;   (* offset delta relative to mirror *)
  sb_scale : Z    (* superblock scale index *)
}.

Section P07J_SuperblockScale.

  Variable Q : Z.      (* base / superblock stride, e.g. 2^LIN *)
  Variable M : Z.      (* mirror anchor: MSB for linear, ONE for geometric *)
  Hypothesis HQ : 0 < Q.

  (** Canonical position on the unified number line. *)
  Definition sb_pos (x : sb_num) : Z :=
    sb_delta x + sb_scale x * Q.

  (** Apply relative scale [s_from - s_to] directly to an offset delta. *)
  Definition align_delta (d s_from s_to : Z) : Z :=
    d + (s_from - s_to) * Q.

  (** Align a superblock number [x] to any target superblock scale [st]. *)
  Definition sb_align (st : Z) (x : sb_num) : sb_num :=
    mk_sb (align_delta (sb_delta x) (sb_scale x) st) st.

  (** Rebase [x] by [k] superblocks: shift delta by [-k*Q], scale by [+k]. *)
  Definition sb_rebase (k : Z) (x : sb_num) : sb_num :=
    mk_sb (sb_delta x - k * Q) (sb_scale x + k).

  (* --------------------------------------------------------------------- *)
  (* 1. Exact Alignment & Rebase Preservation                              *)
  (* --------------------------------------------------------------------- *)

  Theorem sb_align_preserves_pos : forall st x,
    sb_pos (sb_align st x) = sb_pos x.
  Proof.
    intros st x. unfold sb_pos, sb_align, align_delta. simpl. lia.
  Qed.

  Theorem sb_rebase_preserves_pos : forall k x,
    sb_pos (sb_rebase k x) = sb_pos x.
  Proof.
    intros k x. unfold sb_pos, sb_rebase. simpl. lia.
  Qed.

  Theorem sb_align_id : forall x,
    sb_align (sb_scale x) x = x.
  Proof.
    intros [d s]. unfold sb_align, align_delta. simpl.
    f_equal. lia.
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 2. The Four Operations With Relative Scale Applied to Offset Delta    *)
  (* --------------------------------------------------------------------- *)

  (** Sum at anchor scale [sa]: apply relative scale [sb - sa] to [db]. *)
  Definition sb_add (a b : sb_num) : sb_num :=
    mk_sb (sb_delta a + align_delta (sb_delta b) (sb_scale b) (sb_scale a))
          (sb_scale a + sb_scale a).

  (** Diff at anchor scale [sa]: relative scale cancels common [sa] to scale [0]. *)
  Definition sb_sub (a b : sb_num) : sb_num :=
    mk_sb (sb_delta a - align_delta (sb_delta b) (sb_scale b) (sb_scale a))
          0.

  (** Geometric reading multiply (log-domain add) using relative scale on delta:
      shifts [b] into [a]'s superblock, combines deltas, keeps scale [2 * sa]. *)
  Definition sb_mul (a b : sb_num) : sb_num :=
    mk_sb (sb_delta a + align_delta (sb_delta b) (sb_scale b) (sb_scale a))
          (sb_scale a + sb_scale a).

  (** Geometric reading divide (log-domain sub) using relative scale on delta:
      cancels the common anchor superblock so the result sits at scale [0]. *)
  Definition sb_div (a b : sb_num) : sb_num :=
    mk_sb (sb_delta a - align_delta (sb_delta b) (sb_scale b) (sb_scale a))
          0.

  (** Symmetric form aligning both operands to an arbitrary target scale [st]. *)
  Definition sb_add_at (st : Z) (a b : sb_num) : sb_num :=
    mk_sb (align_delta (sb_delta a) (sb_scale a) st +
           align_delta (sb_delta b) (sb_scale b) st)
          (st + st).

  Definition sb_sub_at (st : Z) (a b : sb_num) : sb_num :=
    mk_sb (align_delta (sb_delta a) (sb_scale a) st -
           align_delta (sb_delta b) (sb_scale b) st)
          0.

  (* --------------------------------------------------------------------- *)
  (* 3. Exact Number-Line Correctness Theorems (Dissimilar Scales)         *)
  (* --------------------------------------------------------------------- *)

  Theorem sb_add_correct : forall a b,
    sb_pos (sb_add a b) = sb_pos a + sb_pos b.
  Proof.
    intros a b. unfold sb_pos, sb_add, align_delta. simpl. lia.
  Qed.

  Theorem sb_sub_correct : forall a b,
    sb_pos (sb_sub a b) = sb_pos a - sb_pos b.
  Proof.
    intros a b. unfold sb_pos, sb_sub, align_delta. simpl. lia.
  Qed.

  Theorem sb_mul_correct : forall a b,
    sb_pos (sb_mul a b) = sb_pos a + sb_pos b.
  Proof.
    intros a b. unfold sb_pos, sb_mul, align_delta. simpl. lia.
  Qed.

  Theorem sb_div_correct : forall a b,
    sb_pos (sb_div a b) = sb_pos a - sb_pos b.
  Proof.
    intros a b. unfold sb_pos, sb_div, align_delta. simpl. lia.
  Qed.

  (** Target-scale independence: aligning to [st] gives the exact same position. *)
  Theorem sb_add_at_independent : forall st a b,
    sb_pos (sb_add_at st a b) = sb_pos (sb_add a b).
  Proof.
    intros st a b. unfold sb_pos, sb_add_at, sb_add, align_delta. simpl. lia.
  Qed.

  Theorem sb_sub_at_independent : forall st a b,
    sb_pos (sb_sub_at st a b) = sb_pos (sb_sub a b).
  Proof.
    intros st a b. unfold sb_pos, sb_sub_at, sb_sub, align_delta. simpl. lia.
  Qed.

  (** Commutativity of sum and mul on the unified number line. *)
  Theorem sb_add_comm_pos : forall a b,
    sb_pos (sb_add a b) = sb_pos (sb_add b a).
  Proof.
    intros a b. rewrite !sb_add_correct. lia.
  Qed.

  Theorem sb_mul_comm_pos : forall a b,
    sb_pos (sb_mul a b) = sb_pos (sb_mul b a).
  Proof.
    intros a b. rewrite !sb_mul_correct. lia.
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 4. Exact Inverse Laws & Shared Superblock Cancellation                *)
  (* --------------------------------------------------------------------- *)

  Theorem sb_add_sub_inverse : forall a b,
    sb_pos (sb_sub (sb_add a b) b) = sb_pos a.
  Proof.
    intros a b. rewrite sb_sub_correct, sb_add_correct. lia.
  Qed.

  Theorem sb_mul_div_inverse : forall a b,
    sb_pos (sb_mul (sb_div a b) b) = sb_pos a.
  Proof.
    intros a b. rewrite sb_mul_correct, sb_div_correct. lia.
  Qed.

  Theorem sb_div_self_zero : forall a,
    sb_div a a = mk_sb 0 0.
  Proof.
    intros [d s]. unfold sb_div, align_delta. simpl. f_equal; lia.
  Qed.

  (** Shared superblock shift [k] cancels identically in division/difference. *)
  Theorem sb_div_cancels_shared_scale : forall k a b,
    sb_div (sb_rebase k a) (sb_rebase k b) = sb_div a b.
  Proof.
    intros k [da sa] [db sb]. unfold sb_div, sb_rebase, align_delta. simpl.
    f_equal. lia.
  Qed.

  (** Rebase invariance for all four operations on the unified number line. *)
  Theorem sb_all_ops_rebase_invariant : forall ka kb a b,
    let a' := sb_rebase ka a in
    let b' := sb_rebase kb b in
    sb_pos (sb_add a' b') = sb_pos (sb_add a b) /\
    sb_pos (sb_sub a' b') = sb_pos (sb_sub a b) /\
    sb_pos (sb_mul a' b') = sb_pos (sb_mul a b) /\
    sb_pos (sb_div a' b') = sb_pos (sb_div a b).
  Proof.
    intros ka kb a b a' b'.
    rewrite sb_add_correct, sb_sub_correct, sb_mul_correct, sb_div_correct.
    rewrite sb_add_correct, sb_sub_correct, sb_mul_correct, sb_div_correct.
    unfold a', b'. rewrite !sb_rebase_preserves_pos.
    repeat split; reflexivity.
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 5. Direct Bridge to Existing Mirror-Relative Number Line Ops (P00E)   *)
  (* --------------------------------------------------------------------- *)

  (** Word-encoded numbers around mirror [M] compose directly with [line_add]
      and [line_sub] from [P00E_NumberLineOps] after applying relative scale. *)
  Theorem sb_bridge_line_add : forall a b,
    line_add M (M + sb_delta a) (M + align_delta (sb_delta b) (sb_scale b) (sb_scale a))
    = M + sb_delta (sb_add a b).
  Proof.
    intros a b. unfold line_add, P00_NumberLine.omul_raw, sb_add, align_delta. simpl. lia.
  Qed.

  Theorem sb_bridge_line_sub : forall a b,
    line_sub M (M + sb_delta a) (M + align_delta (sb_delta b) (sb_scale b) (sb_scale a))
    = M + sb_delta (sb_sub a b).
  Proof.
    intros a b. unfold line_sub, sb_sub, align_delta. simpl. lia.
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 6. Hoisting Superblock Scale Outside the Hot Loop                     *)
  (* --------------------------------------------------------------------- *)

  (** Pure hot-loop sum of raw deltas (zero scale math inside the loop). *)
  Fixpoint sb_sum_deltas (xs : list sb_num) : Z :=
    match xs with
    | [] => 0
    | x :: rest => sb_delta x + sb_sum_deltas rest
    end.

  (** Separate sum of superblock scales (applied ONCE outside the loop). *)
  Fixpoint sb_sum_scales (xs : list sb_num) : Z :=
    match xs with
    | [] => 0
    | x :: rest => sb_scale x + sb_sum_scales rest
    end.

  (** Full scaled sum (applies relative scale on every step). *)
  Fixpoint sb_sum_scaled (xs : list sb_num) : Z :=
    match xs with
    | [] => 0
    | x :: rest => sb_pos x + sb_sum_scaled rest
    end.

  (** Main hoisting theorem: for ANY list of numbers with DISSIMILAR scales,
      doing ALL additions purely on raw deltas inside the hot loop and
      applying [sb_sum_scales xs * Q] ONCE outside the loop equals the
      per-element scaled sum EXACTLY (zero drift). *)
  Theorem sb_hoist_scale_out_of_loop : forall xs,
    sb_sum_scaled xs = sb_sum_deltas xs + sb_sum_scales xs * Q.
  Proof.
    induction xs as [| x rest IH]; simpl.
    - lia.
    - unfold sb_pos. lia.
  Qed.

  (** Packaged superblock-hoisted result as a single [sb_num]. *)
  Definition sb_hoisted_sum (xs : list sb_num) : sb_num :=
    mk_sb (sb_sum_deltas xs) (sb_sum_scales xs).

  Theorem sb_hoisted_sum_exact : forall xs,
    sb_pos (sb_hoisted_sum xs) = sb_sum_scaled xs.
  Proof.
    intros xs. unfold sb_pos, sb_hoisted_sum. simpl.
    symmetry. exact (sb_hoist_scale_out_of_loop xs).
  Qed.

  (** Weighted hot-loop dot product / attention accumulation:
      weights [w_i] multiply raw deltas inside the loop, and the single
      total scale [(sum w_i * s_i) * Q] is applied ONCE outside. *)
  Fixpoint sb_wsum_deltas (ws : list Z) (xs : list sb_num) : Z :=
    match ws, xs with
    | w :: ws', x :: xs' => w * sb_delta x + sb_wsum_deltas ws' xs'
    | _, _ => 0
    end.

  Fixpoint sb_wsum_scales (ws : list Z) (xs : list sb_num) : Z :=
    match ws, xs with
    | w :: ws', x :: xs' => w * sb_scale x + sb_wsum_scales ws' xs'
    | _, _ => 0
    end.

  Fixpoint sb_wsum_scaled (ws : list Z) (xs : list sb_num) : Z :=
    match ws, xs with
    | w :: ws', x :: xs' => w * sb_pos x + sb_wsum_scaled ws' xs'
    | _, _ => 0
    end.

  Theorem sb_hoist_weighted_loop : forall ws xs,
    sb_wsum_scaled ws xs = sb_wsum_deltas ws xs + sb_wsum_scales ws xs * Q.
  Proof.
    induction ws as [| w ws' IH]; intros [| x xs']; simpl; try lia.
    unfold sb_pos. rewrite (IH xs'). lia.
  Qed.

  (** Uniform-superblock tile corollary: if every element shares scale [s],
      the hot loop runs purely on deltas and applies [length xs * s * Q] once. *)
  Theorem sb_hoist_uniform_tile : forall s xs,
    Forall (fun x => sb_scale x = s) xs ->
    sb_sum_scaled xs = sb_sum_deltas xs + Z.of_nat (length xs) * s * Q.
  Proof.
    intros s xs H. rewrite sb_hoist_scale_out_of_loop. f_equal. f_equal.
    induction H as [| x rest Hx _ IH]; cbn [sb_sum_scales length].
    - reflexivity.
    - rewrite Hx, IH, Nat2Z.inj_succ. lia.
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 7. 3-Stage Hoisted GEMM Pipeline                                      *)
  (*    Stage 1 (hot loop): mul on ONE mirror -> raw delta (w_d + x_d)     *)
  (*    Stage 2 (hot loop): sum on MSB mirror -> acc delta + rebase scale  *)
  (*    Stage 3 (epilogue): resolve hoisted factor (sum (w_s + x_s)) * Q   *)
  (* --------------------------------------------------------------------- *)

  Fixpoint sb_gemm_scaled_dot (ws xs : list sb_num) : Z :=
    match ws, xs with
    | w :: ws', x :: xs' => (sb_pos w + sb_pos x) + sb_gemm_scaled_dot ws' xs'
    | _, _ => 0
    end.

  Fixpoint sb_gemm_delta_dot (ws xs : list sb_num) : Z :=
    match ws, xs with
    | w :: ws', x :: xs' => (sb_delta w + sb_delta x) + sb_gemm_delta_dot ws' xs'
    | _, _ => 0
    end.

  Fixpoint sb_gemm_scale_dot (ws xs : list sb_num) : Z :=
    match ws, xs with
    | w :: ws', x :: xs' => (sb_scale w + sb_scale x) + sb_gemm_scale_dot ws' xs'
    | _, _ => 0
    end.

  (** Exact 3-stage SBP GEMM theorem:
      Stage 1 (ONE-mirror add) + Stage 2 (MSB-mirror delta sum) +
      Stage 3 (single epilogue scale resolve) equals per-op scaled GEMM exactly. *)
  Theorem sb_gemm_hoisted_exact : forall ws xs,
    sb_pos (mk_sb (sb_gemm_delta_dot ws xs) (sb_gemm_scale_dot ws xs))
    = sb_gemm_scaled_dot ws xs.
  Proof.
    unfold sb_pos; simpl.
    induction ws as [| w ws' IH]; intros [| x xs']; simpl; try lia.
    unfold sb_pos. rewrite <- (IH xs'). lia.
  Qed.

  (** Direct mirror-relative bridge for a single hoisted MAC step:
      [line_add M_one] (Stage 1) followed by [line_add M_msb] (Stage 2)
      preserves the exact delta with zero mirror mixing. *)
  Theorem sb_gemm_stage12_step : forall M_one M_msb acc_d w_d x_d,
    let prod_one := line_add M_one (M_one + w_d) (M_one + x_d) in
    let prod_msb := prod_one - M_one + M_msb in
    line_add M_msb (M_msb + acc_d) prod_msb = M_msb + (acc_d + w_d + x_d).
  Proof.
    intros M_one M_msb acc_d w_d x_d prod_one prod_msb.
    unfold prod_msb, prod_one, line_add, P00_NumberLine.omul_raw.
    lia.
  Qed.

End P07J_SuperblockScale.

(* ------------------------------------------------------------------------- *)
(* 8. Unified Single-Primitive Dispatch (SBP16, SBP8, Polar16, Polar8)       *)
(*    Mirrors the single hardware ALU & sdk/ml/sbp_ai_cylinders_simd.h §13.  *)
(* ------------------------------------------------------------------------- *)

Record uop_cfg : Type := mk_uop_cfg {
  uop_msb       : Z;
  uop_one       : Z;
  uop_mask      : Z;
  uop_phase_mod : Z;
  uop_r_mid     : Z;
  uop_signed    : bool
}.

Definition cfg_sbp16   : uop_cfg := mk_uop_cfg 32768 49152 65535   0   0 true.
Definition cfg_sbp8    : uop_cfg := mk_uop_cfg   128   192   255   0   0 true.
Definition cfg_polar16 : uop_cfg := mk_uop_cfg 32768 32768 65535 256 128 false.
Definition cfg_polar8  : uop_cfg := mk_uop_cfg   128   128   255  16   8 false.

Definition uop_neg_flag (c : uop_cfg) (w : Z) : bool :=
  Z.ltb w (uop_msb c).

Definition uop_mag (c : uop_cfg) (w : Z) : Z :=
  if uop_neg_flag c w then uop_mask c - w else w.

(** Single structural-sign displacement op matching sbp_uop_delta in C. *)
Definition uop_signed_delta (c : uop_cfg) (w b : Z) : Z :=
  let sw := uop_neg_flag c w in
  let sb := uop_neg_flag c b in
  let dw := uop_mag c w - uop_one c in
  let db := uop_mag c b - uop_one c in
  if Bool.eqb sw sb then dw + db else -(dw + db).

(** When both words are non-negative (structural MSB set), matches Stage 1. *)
Theorem uop_signed_delta_pos : forall c w b,
  uop_msb c <= w ->
  uop_msb c <= b ->
  uop_signed_delta c w b = (w - uop_one c) + (b - uop_one c).
Proof.
  intros c w b Hw Hb.
  unfold uop_signed_delta, uop_mag, uop_neg_flag.
  assert (H1 : (w <? uop_msb c) = false) by (apply Z.ltb_ge; exact Hw).
  assert (H2 : (b <? uop_msb c) = false) by (apply Z.ltb_ge; exact Hb).
  rewrite H1, H2. simpl. reflexivity.
Qed.

(** Structural sign reflection law: reflecting w across the mirror negates
    the displacement identically (for any finite word with mask = 2*msb - 1). *)
Theorem uop_signed_delta_reflect_l : forall c w b,
  uop_mask c = 2 * uop_msb c - 1 ->
  uop_signed_delta c (uop_mask c - w) b = - uop_signed_delta c w b.
Proof.
  intros c w b Hmask.
  unfold uop_signed_delta, uop_mag, uop_neg_flag.
  rewrite Hmask.
  destruct (Z.ltb_spec w (uop_msb c)) as [Hw | Hw];
  destruct (Z.ltb_spec (2 * uop_msb c - 1 - w) (uop_msb c)) as [Hrw | Hrw];
  try lia;
  destruct (Z.ltb_spec b (uop_msb c)) as [Hb | Hb]; simpl; lia.
Qed.

(** Double sign reflection preserves the displacement identically. *)
Theorem uop_signed_delta_reflect_both : forall c w b,
  uop_mask c = 2 * uop_msb c - 1 ->
  uop_signed_delta c (uop_mask c - w) (uop_mask c - b) = uop_signed_delta c w b.
Proof.
  intros c w b Hmask.
  rewrite uop_signed_delta_reflect_l by exact Hmask.
  unfold uop_signed_delta, uop_mag, uop_neg_flag.
  rewrite Hmask.
  destruct (Z.ltb_spec w (uop_msb c)) as [Hw | Hw];
  destruct (Z.ltb_spec b (uop_msb c)) as [Hb | Hb];
  destruct (Z.ltb_spec (2 * uop_msb c - 1 - b) (uop_msb c)) as [Hrb | Hrb];
  try lia; simpl; lia.
Qed.

(** Wrap-free Polar phase turn: four quarter-turns return exact original phase. *)
Definition uop_phase_turn (c : uop_cfg) (th dth : Z) : Z :=
  (th + dth) mod uop_phase_mod c.

Theorem uop_polar_4x90_identity : forall c th,
  0 < uop_phase_mod c ->
  let q := uop_phase_mod c / 4 in
  uop_phase_mod c = 4 * q ->
  uop_phase_turn c (uop_phase_turn c (uop_phase_turn c (uop_phase_turn c th q) q) q) q
  = th mod uop_phase_mod c.
Proof.
  intros c th Hpos q Hdiv.
  unfold uop_phase_turn.
  repeat rewrite Zplus_mod_idemp_l.
  rewrite <- Z.add_assoc, Zplus_mod_idemp_l.
  replace (th + q + q + (q + q)) with (th + 1 * uop_phase_mod c) by lia.
  exact (Z_mod_plus_full th 1 (uop_phase_mod c)).
Qed.

Corollary uop_polar8_4x90_exact : forall th,
  0 <= th < 16 ->
  uop_phase_turn cfg_polar8 (uop_phase_turn cfg_polar8 (uop_phase_turn cfg_polar8 (uop_phase_turn cfg_polar8 th 4) 4) 4) 4 = th.
Proof.
  intros th Hth.
  assert (H := uop_polar_4x90_identity cfg_polar8 th ltac:(simpl; lia) ltac:(simpl; lia)).
  simpl in H. rewrite Z.mod_small in H by lia. exact H.
Qed.

Corollary uop_polar16_4x90_exact : forall th,
  0 <= th < 256 ->
  uop_phase_turn cfg_polar16 (uop_phase_turn cfg_polar16 (uop_phase_turn cfg_polar16 (uop_phase_turn cfg_polar16 th 64) 64) 64) 64 = th.
Proof.
  intros th Hth.
  assert (H := uop_polar_4x90_identity cfg_polar16 th ltac:(simpl; lia) ltac:(simpl; lia)).
  simpl in H. rewrite Z.mod_small in H by lia. exact H.
Qed.
