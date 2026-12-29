(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P07O_FractalTokenizer.v — Dual Structure + Content Fractal Tokenizer
 *  on SBP Finite Words & Wrap-Free Polar Phase (inherits [P07N_SBP8TrainFinite]
 *  and [P07J_SuperblockScale]).
 *
 *  Each token [ftok] pairs:
 *    - Structure : [ft_depth] (tree level), [ft_path] (branch index),
 *                  [ft_phase] (wrap-free S^1 role angle mod M_TH).
 *    - Content   : [ft_content] (finite SBP8 word in [2, 253]),
 *                  [ft_scale] (parent-node hoisted superblock scale).
 *
 *  Proves:
 *    1. Every encoded content word is strictly finite SBP8 (NEVER 0, -INF,
 *       +INF, or NaN) via [P07N_SBP8TrainFinite.from_disp_is_finite].
 *    2. Exact structure/content independence: changing content never alters
 *       structure; changing depth/path/phase never alters content.
 *    3. Matching structural roles share exact zero phase difference
 *       ([ft_phase_diff_zero_same_role]).
 *    4. Exact self-similar token merge & split round-trip ([ft_pack_unpack_exact]):
 *       encoding a pair (parent_path, child_idx) at depth + 1 with branching
 *       factor [B] recovers both [parent_path] and [child_idx] losslessly.
 *    5. Wrap-free phase turn preserves exact 4x90 identity across all depths.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical].
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List.
Import ListNotations.
From SBP Require Import P07J_SuperblockScale P07N_SBP8TrainFinite.

Open Scope Z_scope.

Record ftok : Type := mk_ftok {
  ft_depth   : Z;    (* tree depth: 0=doc, 1=section, 2=clause, 3=word, 4=byte *)
  ft_path    : Z;    (* radix-B hierarchical branch path *)
  ft_phase   : Z;    (* wrap-free S^1 structural role angle *)
  ft_content : Z;    (* finite SBP8 content word in [2, 253] *)
  ft_scale   : Z     (* hoisted parent superblock scale *)
}.

(* ------------------------------------------------------------------------- *)
(* 1. Byte -> Finite SBP8 Content Encoding (Never Hits Sentinels)            *)
(* ------------------------------------------------------------------------- *)

Definition ftok_encode_content (raw_byte : Z) : Z :=
  from_disp (raw_byte - 125).

Definition ftok_make (depth path phase raw_byte scale : Z) : ftok :=
  mk_ftok depth path phase (ftok_encode_content raw_byte) scale.

Theorem ftok_content_always_finite : forall depth path phase raw_byte scale,
  is_finite_sbp8 (ft_content (ftok_make depth path phase raw_byte scale)).
Proof.
  intros. unfold ftok_make, ftok_encode_content; simpl.
  apply from_disp_is_finite.
Qed.

Corollary ftok_content_never_nan_or_zero : forall depth path phase raw_byte scale,
  ~ is_sentinel_sbp8 (ft_content (ftok_make depth path phase raw_byte scale)).
Proof.
  intros. apply finite_disjoint_sentinel. apply ftok_content_always_finite.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2. Exact Structure / Content Separation                                   *)
(* ------------------------------------------------------------------------- *)

Definition ftok_with_content (t : ftok) (raw_byte : Z) : ftok :=
  mk_ftok (ft_depth t) (ft_path t) (ft_phase t) (ftok_encode_content raw_byte) (ft_scale t).

Definition ftok_with_role (t : ftok) (new_depth new_path new_phase : Z) : ftok :=
  mk_ftok new_depth new_path new_phase (ft_content t) (ft_scale t).

Theorem ftok_content_preserves_structure : forall t raw_byte,
  let t' := ftok_with_content t raw_byte in
  ft_depth t' = ft_depth t /\ ft_path t' = ft_path t /\ ft_phase t' = ft_phase t.
Proof.
  intros; unfold ftok_with_content; simpl; repeat split; reflexivity.
Qed.

Theorem ftok_role_preserves_content : forall t nd np nph,
  let t' := ftok_with_role t nd np nph in
  ft_content t' = ft_content t /\ ft_scale t' = ft_scale t.
Proof.
  intros; unfold ftok_with_role; simpl; repeat split; reflexivity.
Qed.

(** Two tokens sharing the same structural role have exact 0 phase difference. *)
Definition ftok_phase_diff (mod_t : Z) (a b : ftok) : Z :=
  (ft_phase a - ft_phase b) mod mod_t.

Theorem ftok_phase_diff_zero_same_role : forall mod_t a b,
  0 < mod_t ->
  ft_phase a = ft_phase b ->
  ftok_phase_diff mod_t a b = 0.
Proof.
  intros mod_t a b Hm Heq.
  unfold ftok_phase_diff. rewrite Heq, Z.sub_diag. apply Z.mod_0_l; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3. Self-Similar Fractal Radix-B Branch Path (Lossless Split / Merge)      *)
(* ------------------------------------------------------------------------- *)

Definition ftok_child_path (B parent_path child_idx : Z) : Z :=
  parent_path * B + child_idx.

Definition ftok_parent_path (B path : Z) : Z := path / B.
Definition ftok_child_idx   (B path : Z) : Z := path mod B.

Theorem ftok_split_merge_exact : forall B parent child,
  0 < B ->
  0 <= child < B ->
  ftok_parent_path B (ftok_child_path B parent child) = parent /\
  ftok_child_idx   B (ftok_child_path B parent child) = child.
Proof.
  intros B parent child HB Hc.
  unfold ftok_parent_path, ftok_child_idx, ftok_child_path.
  split.
  - rewrite Z.div_add_l by lia.
    rewrite (Z.div_small child B) by lia. lia.
  - rewrite Z.add_comm, Z.mod_add by lia.
    apply Z.mod_small; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4. Wrap-Free Polar Phase Turn Across Any Depth (4x90 Exact Identity)      *)
(* ------------------------------------------------------------------------- *)

Definition ftok_turn (mod_t dth : Z) (t : ftok) : ftok :=
  mk_ftok (ft_depth t) (ft_path t) ((ft_phase t + dth) mod mod_t)
          (ft_content t) (ft_scale t).

Theorem ftok_turn_4x90_exact : forall mod_t q t,
  0 < mod_t ->
  mod_t = 4 * q ->
  0 <= ft_phase t < mod_t ->
  ftok_turn mod_t q (ftok_turn mod_t q (ftok_turn mod_t q (ftok_turn mod_t q t))) = t.
Proof.
  intros mod_t q [d p ph c s] Hm Hdiv Hph.
  cbn [ft_phase] in Hph.
  unfold ftok_turn; cbn [ft_depth ft_path ft_phase ft_content ft_scale]. f_equal.
  assert (Hstep : forall a b, (a mod mod_t + b) mod mod_t = (a + b) mod mod_t)
    by (intros a b; apply Zplus_mod_idemp_l).
  repeat rewrite Hstep.
  rewrite <- Z.add_assoc, Hstep, Z.add_assoc.
  replace (ph + q + q + q + q) with (ph + 1 * mod_t) by lia.
  exact (eq_trans (Z_mod_plus_full ph 1 mod_t) (Z.mod_small ph mod_t Hph)).
Qed.

(* ------------------------------------------------------------------------- *)
(* 5. Superblock Scale Hoisting Across Token Spans (P07J_SuperblockScale)    *)
(* ------------------------------------------------------------------------- *)

Definition ftok_to_sb (t : ftok) : sb_num :=
  mk_sb (to_disp (ft_content t)) (ft_scale t).

Theorem ftok_span_hoist_exact : forall Q ts,
  sb_sum_scaled Q (map ftok_to_sb ts)
  = sb_sum_deltas (map ftok_to_sb ts) + sb_sum_scales (map ftok_to_sb ts) * Q.
Proof.
  intros Q ts. exact (sb_hoist_scale_out_of_loop Q (map ftok_to_sb ts)).
Qed.
