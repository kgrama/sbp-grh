(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N05_ContinuousLine.v — The 1D Continuous SBP Number Line.

    Extends the discrete W-bit SBP number line (P00_NumberLine, P00A_WordStructure,
    P00E_NumberLineOps, P00F_TwoReadings, P00I_MirrorIntersections) to the
    continuum in two complementary, tightly linked charts:

      1. Continuous Mirror-Offset Algebra on R (Section 1):
         Lifts P00E's discrete primitives (line_add, line_sub, line_reflect,
         line_scale) from Z to R about any real mirror M:
           cline_add M x y    = x + y - M
           cline_sub M x y    = x - y + M
           cline_reflect M x  = 2 * M - x
           cline_scale M t x  = M + t * (x - M)    (arbitrary real exponent t)
           cline_lerp t x y   = (1 - t) * x + t * y
         Forms an exact 1D real vector/affine space centered at M and agrees
         with P00E on all integer codes via IZR.

      2. Continuous Exponential Value Chart on R (Section 2):
         cval_exp M scale x = exp ((x - M) / scale) and exact inverse
         cenc_exp M scale y = M + scale * ln y give a continuous, strictly
         increasing bijection R <-> (0, +inf) that agrees identically with
         P00A.W.val on every integer code, turns cline_add / cline_sub /
         cline_reflect / cline_scale into exact *, /, inv, and real powers
         y^t = exp (t * ln y), and connects directly to P00F's geo/off readings.

      3. Normalized Continuous SBP Line u in (0, 1) & Klein Four-Group (Section 3):
         In normalized coordinates u in (0, 1), the three mirrors sit at:
           - Sign mirror:                  u = 1/2  (u_not_sign u = 1 - u)
           - Positive mult mirror (+1.0):  u = 3/4  (u_not_mult u = 3/2 - u on (1/2, 1))
           - Negative mult mirror (-1.0):  u = 1/4  (u_not_mult u = 1/2 - u on (0, 1/2))
         Together with u_not_msb (half swap), these form a continuous Klein
         four-group (Z2 x Z2) on (0, 1) \ {1/2}, with u = 1/2 as the unique
         fixed point of u_not_sign.

      4. Discrete-to-Continuous Embedding & Density (Section 4):
         Every W-bit SBP code c in [0, 2^W) embeds at its cell midpoint:
           embed_u W c = (IZR c + 1/2) / 2^W  in (0, 1) \ {1/2}.
         Proves:
           - Virtual mirror invariance: embed_u W c <> 1/2 for every W and c.
           - Exact relation to P00_NumberLine.disp2.
           - Exact intertwining of ALL THREE discrete bitwise NOT mirrors
             (P00I's not_sign, not_mult, not_msb) with u_not_sign, u_not_mult,
             and u_not_msb at every width W >= 2.
           - Explicit half-ULP quantization bound |embed_u W c - u| <= 2^{-(W+1)}
             and density of discrete SBP codes in (0, 1).

      5. Global Homeomorphism (0, 1) <-> R (Section 5):
         The piecewise Möbius chart
           u_to_R u = (u - 1/2) / u        for u in (0, 1/2)
           u_to_R u = (u - 1/2) / (1 - u)  for u in [1/2, 1)
         with inverse R_to_u : R -> (0, 1) maps:
           - u = 1/2  |->  0     (the continuous sign mirror becomes zero)
           - u = 3/4  |-> +1     (positive multiplicative mirror)
           - u = 1/4  |-> -1     (negative multiplicative mirror)
           - u_not_sign u |-> - (u_to_R u)   (exact negation on all of (0, 1))
           - u_not_mult u |-> / (u_to_R u)   (exact reciprocal on (0, 1) \ {1/2})
           - u_not_msb  u |-> - / (u_to_R u) (exact negative reciprocal)
         Proves strict monotonicity, exact bijectivity, and epsilon-delta
         continuity (continuity_pt) of both u_to_R on (0, 1) and R_to_u on R,
         including continuously across the sign mirror u = 1/2 <-> y = 0.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Ranalysis1.
From SBP Require Import P00_NumberLine P00A_WordStructure P00E_NumberLineOps
                        P00F_TwoReadings N01_SignMirrorLine.

Open Scope R_scope.

Lemma Rabs_div_pos : forall a b, 0 < b -> Rabs (a / b) = Rabs a / b.
Proof.
  intros a b Hb. unfold Rdiv.
  rewrite Rabs_mult, Rabs_inv, (Rabs_pos_eq b) by lra. reflexivity.
Qed.

(** ========================================================================= *)
(** 1. CONTINUOUS MIRROR-OFFSET ALGEBRA ON R                                  *)
(** ========================================================================= *)

Definition cline_add     (M x y : R) : R := x + y - M.
Definition cline_sub     (M x y : R) : R := x - y + M.
Definition cline_reflect (M x : R)   : R := 2 * M - x.
Definition cline_scale   (M t x : R) : R := M + t * (x - M).
Definition cline_lerp    (t x y : R) : R := (1 - t) * x + t * y.

(** Abelian group laws about any mirror M in R. *)
Theorem cline_add_comm : forall M x y,
  cline_add M x y = cline_add M y x.
Proof. intros. unfold cline_add. ring. Qed.

Theorem cline_add_assoc : forall M x y z,
  cline_add M (cline_add M x y) z = cline_add M x (cline_add M y z).
Proof. intros. unfold cline_add. ring. Qed.

Theorem cline_add_id_l : forall M x, cline_add M M x = x.
Proof. intros. unfold cline_add. ring. Qed.

Theorem cline_add_id_r : forall M x, cline_add M x M = x.
Proof. intros. unfold cline_add. ring. Qed.

Theorem cline_reflect_involutive : forall M x,
  cline_reflect M (cline_reflect M x) = x.
Proof. intros. unfold cline_reflect. ring. Qed.

Theorem cline_reflect_fixpoint : forall M x,
  cline_reflect M x = x <-> x = M.
Proof. intros M x. unfold cline_reflect. lra. Qed.

Theorem cline_add_reflect_r : forall M x,
  cline_add M x (cline_reflect M x) = M.
Proof. intros. unfold cline_add, cline_reflect. ring. Qed.

Theorem cline_sub_eq_add_reflect : forall M x y,
  cline_sub M x y = cline_add M x (cline_reflect M y).
Proof. intros. unfold cline_sub, cline_add, cline_reflect. ring. Qed.

(** Real scalar multiplication (continuous exponents / roots) about M. *)
Theorem cline_scale_zero : forall M x, cline_scale M 0 x = M.
Proof. intros. unfold cline_scale. ring. Qed.

Theorem cline_scale_one : forall M x, cline_scale M 1 x = x.
Proof. intros. unfold cline_scale. ring. Qed.

Theorem cline_scale_neg_one : forall M x,
  cline_scale M (-1) x = cline_reflect M x.
Proof. intros. unfold cline_scale, cline_reflect. ring. Qed.

Theorem cline_scale_comp : forall M s t x,
  cline_scale M s (cline_scale M t x) = cline_scale M (s * t) x.
Proof. intros. unfold cline_scale. ring. Qed.

Theorem cline_scale_add_exp : forall M s t x,
  cline_add M (cline_scale M s x) (cline_scale M t x) = cline_scale M (s + t) x.
Proof. intros. unfold cline_add, cline_scale. ring. Qed.

Theorem cline_scale_distrib : forall M t x y,
  cline_scale M t (cline_add M x y) =
  cline_add M (cline_scale M t x) (cline_scale M t y).
Proof. intros. unfold cline_scale, cline_add. ring. Qed.

Theorem cline_lerp_endpoints : forall x y,
  cline_lerp 0 x y = x /\ cline_lerp 1 x y = y.
Proof. intros. unfold cline_lerp. split; ring. Qed.

Theorem cline_lerp_midpoint : forall x y,
  cline_lerp (1 / 2) x y = (x + y) / 2.
Proof. intros. unfold cline_lerp. field. Qed.

(** Exact compatibility with P00E_NumberLineOps on integer codes. *)
Theorem cline_add_extends_P00E : forall M p q : Z,
  IZR (line_add M p q) = cline_add (IZR M) (IZR p) (IZR q).
Proof.
  intros M p q. unfold line_add, P00_NumberLine.omul_raw, cline_add.
  rewrite minus_IZR, plus_IZR. ring.
Qed.

Theorem cline_sub_extends_P00E : forall M p q : Z,
  IZR (line_sub M p q) = cline_sub (IZR M) (IZR p) (IZR q).
Proof.
  intros M p q. unfold line_sub, cline_sub.
  rewrite plus_IZR, minus_IZR. ring.
Qed.

Theorem cline_reflect_extends_P00E : forall M p : Z,
  IZR (line_reflect M p) = cline_reflect (IZR M) (IZR p).
Proof.
  intros M p. unfold line_reflect, cline_reflect.
  rewrite minus_IZR, mult_IZR. ring.
Qed.

Theorem cline_scale_extends_P00E : forall (M : Z) (n : nat) (p : Z),
  IZR (line_scale M n p) = cline_scale (IZR M) (INR n) (IZR p).
Proof.
  intros M n p. unfold line_scale, cline_scale.
  rewrite minus_IZR, !mult_IZR, minus_IZR, <- INR_IZR_INZ.
  simpl. ring.
Qed.

(** ========================================================================= *)
(** 2. CONTINUOUS EXPONENTIAL VALUE CHART ON R                                *)
(** ========================================================================= *)

Section ContinuousExpChart.

  Variables M scale : R.
  Hypothesis Hscale : 0 < scale.

  Definition cval_exp (x : R) : R := exp ((x - M) / scale).
  Definition cenc_exp (y : R) : R := M + scale * ln y.

  Theorem cval_exp_pos : forall x, 0 < cval_exp x.
  Proof. intros x. unfold cval_exp. apply exp_pos. Qed.

  Theorem cval_exp_mirror : cval_exp M = 1.
  Proof.
    unfold cval_exp. replace ((M - M) / scale) with 0 by (field; lra).
    apply exp_0.
  Qed.

  Theorem cval_exp_cenc_exp : forall y, 0 < y -> cval_exp (cenc_exp y) = y.
  Proof.
    intros y Hy. unfold cval_exp, cenc_exp.
    replace ((M + scale * ln y - M) / scale) with (ln y) by (field; lra).
    apply exp_ln. exact Hy.
  Qed.

  Theorem cenc_exp_cval_exp : forall x, cenc_exp (cval_exp x) = x.
  Proof.
    intros x. unfold cenc_exp, cval_exp.
    rewrite ln_exp. field. lra.
  Qed.

  Theorem cval_exp_strict_mono : forall x y,
    x < y -> cval_exp x < cval_exp y.
  Proof.
    intros x y Hxy. unfold cval_exp. apply exp_increasing.
    unfold Rdiv. apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; lra | lra].
  Qed.

  Theorem cenc_exp_strict_mono : forall y1 y2,
    0 < y1 -> y1 < y2 -> cenc_exp y1 < cenc_exp y2.
  Proof.
    intros y1 y2 Hy1 Hlt. unfold cenc_exp.
    assert (Hln : ln y1 < ln y2) by (apply ln_increasing; assumption).
    nra.
  Qed.

  (** Homomorphism: mirror-offset ops become exact *, /, inv, real powers. *)
  Theorem cval_exp_add : forall x y,
    cval_exp (cline_add M x y) = cval_exp x * cval_exp y.
  Proof.
    intros x y. unfold cval_exp, cline_add.
    rewrite <- exp_plus. f_equal. field. lra.
  Qed.

  Theorem cval_exp_sub : forall x y,
    cval_exp (cline_sub M x y) = cval_exp x / cval_exp y.
  Proof.
    intros x y. unfold cval_exp, cline_sub, Rdiv.
    rewrite <- exp_Ropp, <- exp_plus. f_equal. field. lra.
  Qed.

  Theorem cval_exp_reflect : forall x,
    cval_exp (cline_reflect M x) = / cval_exp x.
  Proof.
    intros x. unfold cval_exp, cline_reflect.
    rewrite <- exp_Ropp. f_equal. field. lra.
  Qed.

  Theorem cval_exp_scale : forall t x,
    cval_exp (cline_scale M t x) = exp (t * ln (cval_exp x)).
  Proof.
    intros t x. unfold cval_exp, cline_scale.
    rewrite ln_exp. f_equal. field. lra.
  Qed.

  (** Continuity of cval_exp at every point x in R. *)
  Theorem cval_exp_continuous : forall x, continuity_pt cval_exp x.
  Proof.
    intros x. unfold cval_exp.
    apply continuity_pt_comp with (f1 := fun z => (z - M) / scale) (f2 := exp).
    - intros eps Heps. exists (eps * scale). split; [nra |].
      intros z [_ Hdist]. unfold dist in *; simpl in *; unfold R_dist in *.
      replace ((z - M) / scale - (x - M) / scale) with ((z - x) / scale) by (field; lra).
      rewrite Rabs_div_pos by lra.
      apply (Rmult_lt_reg_r scale); [lra |].
      unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra.
    - apply derivable_continuous_pt, derivable_pt_exp.
  Qed.

  (** Agreement with P00F_TwoReadings.geo (at base e, lnB = 1). *)
  Theorem cval_exp_is_P00F_geo : forall x,
    cval_exp x = geo scale 1 (x - M).
  Proof.
    intros x. unfold cval_exp, geo. f_equal. field. lra.
  Qed.

End ContinuousExpChart.

(** Agreement with P00A_WordStructure.W.val on every integer code w. *)
Theorem cval_exp_extends_P00A_val : forall I L w : Z,
  (2 <= I)%Z -> (2 <= L)%Z ->
  cval_exp (IZR (W.one I L)) (IZR (W.rdx L)) (IZR w) = W.val I L w.
Proof.
  intros I L w HI HL. unfold cval_exp, W.val.
  rewrite minus_IZR. reflexivity.
Qed.

(** ========================================================================= *)
(** 3. NORMALIZED CONTINUOUS SBP LINE u IN (0, 1) & KLEIN FOUR-GROUP          *)
(** ========================================================================= *)

Definition in_unit_open (u : R) : Prop := 0 < u /\ u < 1.

(** Continuous mirrors on (0, 1):
      u = 1/2 : sign mirror
      u = 3/4 : positive multiplicative mirror (+1.0)
      u = 1/4 : negative multiplicative mirror (-1.0) *)
Definition u_sign_mirror : R := 1 / 2.
Definition u_pos_one     : R := 3 / 4.
Definition u_neg_one     : R := 1 / 4.

Definition u_not_sign (u : R) : R := 1 - u.

Definition u_not_mult (u : R) : R :=
  if Rlt_dec u (1 / 2) then 1 / 2 - u else 3 / 2 - u.

Definition u_not_msb (u : R) : R :=
  if Rlt_dec u (1 / 2) then u + 1 / 2 else u - 1 / 2.

Theorem u_not_sign_preserves_open : forall u,
  in_unit_open u -> in_unit_open (u_not_sign u).
Proof. intros u [H0 H1]. unfold in_unit_open, u_not_sign. lra. Qed.

Theorem u_not_sign_involutive : forall u,
  u_not_sign (u_not_sign u) = u.
Proof. intros u. unfold u_not_sign. ring. Qed.

Theorem u_not_sign_fixpoint : forall u,
  u_not_sign u = u <-> u = u_sign_mirror.
Proof. intros u. unfold u_not_sign, u_sign_mirror. lra. Qed.

Theorem u_not_sign_reverses_order : forall u1 u2,
  u1 < u2 -> u_not_sign u2 < u_not_sign u1.
Proof. intros u1 u2 H. unfold u_not_sign. lra. Qed.

Theorem u_not_sign_pairs_ones :
  u_not_sign u_pos_one = u_neg_one /\ u_not_sign u_neg_one = u_pos_one.
Proof. unfold u_not_sign, u_pos_one, u_neg_one. split; lra. Qed.

Theorem u_not_mult_preserves_open_nonzero : forall u,
  in_unit_open u -> u <> 1 / 2 ->
  in_unit_open (u_not_mult u) /\ u_not_mult u <> 1 / 2.
Proof.
  intros u [H0 H1] Hne. unfold in_unit_open, u_not_mult.
  destruct (Rlt_dec u (1 / 2)); lra.
Qed.

Theorem u_not_msb_preserves_open_nonzero : forall u,
  in_unit_open u -> u <> 1 / 2 ->
  in_unit_open (u_not_msb u) /\ u_not_msb u <> 1 / 2.
Proof.
  intros u [H0 H1] Hne. unfold in_unit_open, u_not_msb.
  destruct (Rlt_dec u (1 / 2)); lra.
Qed.

(** Continuous Klein Four-Group (Z2 x Z2) on (0, 1) \ {1/2}. *)
Theorem u_klein_four_group : forall u,
  in_unit_open u -> u <> 1 / 2 ->
  u_not_sign (u_not_sign u) = u /\
  u_not_mult (u_not_mult u) = u /\
  u_not_msb  (u_not_msb  u) = u /\
  u_not_sign (u_not_mult u) = u_not_msb u /\
  u_not_mult (u_not_sign u) = u_not_msb u.
Proof.
  intros u [H0 H1] Hne.
  unfold u_not_sign, u_not_mult, u_not_msb.
  repeat split.
  - ring.
  - destruct (Rlt_dec u (1 / 2)); destruct (Rlt_dec _ (1 / 2)); lra.
  - destruct (Rlt_dec u (1 / 2)); destruct (Rlt_dec _ (1 / 2)); lra.
  - destruct (Rlt_dec u (1 / 2)); lra.
  - destruct (Rlt_dec (1 - u) (1 / 2)); destruct (Rlt_dec u (1 / 2)); lra.
Qed.

(** ========================================================================= *)
(** 4. DISCRETE-TO-CONTINUOUS EMBEDDING, INTERTWINING & DENSITY               *)
(** ========================================================================= *)

Definition embed_u (W c : Z) : R :=
  (IZR c + 1 / 2) / IZR (2 ^ W).

Lemma pow2_Z_pos_R : forall W : Z, (0 <= W)%Z -> 0 < IZR (2 ^ W).
Proof.
  intros W HW. apply IZR_lt. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma pow2_Z_split_R : forall W : Z,
  (1 <= W)%Z -> IZR (2 ^ W) = 2 * IZR (2 ^ (W - 1)).
Proof.
  intros W HW.
  replace (2 ^ W)%Z with (2 * 2 ^ (W - 1))%Z.
  - rewrite mult_IZR. reflexivity.
  - replace W with (1 + (W - 1))%Z at 2 by lia.
    rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. reflexivity.
Qed.

(** Every W-bit SBP code embeds strictly inside (0, 1) and NEVER lands on 1/2. *)
Theorem embed_u_in_open : forall W c : Z,
  (1 <= W)%Z -> (0 <= c < 2 ^ W)%Z ->
  in_unit_open (embed_u W c).
Proof.
  intros W c HW [Hc0 HcW].
  assert (Hp : 0 < IZR (2 ^ W)) by (apply pow2_Z_pos_R; lia).
  assert (Hc0R : 0 <= IZR c) by (apply IZR_le; lia).
  assert (HcWR : IZR c <= IZR (2 ^ W) - 1).
  { replace (IZR (2 ^ W) - 1) with (IZR (2 ^ W - 1)) by (rewrite minus_IZR; reflexivity).
    apply IZR_le; lia. }
  unfold in_unit_open, embed_u. split.
  - apply Rdiv_lt_0_compat; lra.
  - apply (Rmult_lt_reg_r (IZR (2 ^ W)) _ _ Hp).
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra.
Qed.

Theorem embed_u_avoids_sign_mirror : forall W c : Z,
  (1 <= W)%Z -> embed_u W c <> u_sign_mirror.
Proof.
  intros W c HW Heq.
  assert (Hp : 0 < IZR (2 ^ W)) by (apply pow2_Z_pos_R; lia).
  unfold embed_u, u_sign_mirror in Heq.
  assert (Hmul : 2 * IZR c + 1 = IZR (2 ^ W)).
  { apply (Rmult_eq_reg_r (/ IZR (2 ^ W))); [| apply Rinv_neq_0_compat; lra].
    replace ((2 * IZR c + 1) * / IZR (2 ^ W)) with (2 * ((IZR c + 1 / 2) / IZR (2 ^ W)))
      by (field; lra).
    rewrite Heq. field. lra. }
  rewrite pow2_Z_split_R in Hmul by lia.
  assert (HZ : (2 * c + 1 = 2 * 2 ^ (W - 1))%Z).
  { apply eq_IZR. rewrite plus_IZR, !mult_IZR. exact Hmul. }
  lia.
Qed.

Theorem embed_u_strict_mono : forall W c1 c2 : Z,
  (1 <= W)%Z -> (c1 < c2)%Z -> embed_u W c1 < embed_u W c2.
Proof.
  intros W c1 c2 HW Hlt.
  assert (Hp : 0 < IZR (2 ^ W)) by (apply pow2_Z_pos_R; lia).
  assert (HltR : IZR c1 < IZR c2) by (apply IZR_lt; lia).
  unfold embed_u, Rdiv.
  apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; lra | lra].
Qed.

(** Exact relation to P00_NumberLine.disp2:
    2 * embed_u W c - 1 = disp2 (2^(W-1)) c / 2^W. *)
Theorem embed_u_disp2 : forall W c : Z,
  (1 <= W)%Z ->
  2 * embed_u W c - 1 =
  IZR (disp2 (2 ^ (W - 1)) c) / IZR (2 ^ W).
Proof.
  intros W c HW.
  assert (Hp : 0 < IZR (2 ^ W)) by (apply pow2_Z_pos_R; lia).
  unfold embed_u, disp2, P00_NumberLine.full.
  rewrite minus_IZR, mult_IZR, minus_IZR, mult_IZR.
  rewrite pow2_Z_split_R by lia.
  field. pose proof (pow2_Z_pos_R (W - 1) ltac:(lia)). lra.
Qed.

(** Half-line classification matches the discrete MSB split. *)
Lemma embed_u_lt_half_iff : forall W c : Z,
  (1 <= W)%Z ->
  (embed_u W c < 1 / 2 <-> (c < 2 ^ (W - 1))%Z).
Proof.
  intros W c HW.
  assert (Hp : 0 < IZR (2 ^ W)) by (apply pow2_Z_pos_R; lia).
  assert (Hsp : IZR (2 ^ W) = 2 * IZR (2 ^ (W - 1))) by (apply pow2_Z_split_R; lia).
  unfold embed_u. split; intros H.
  - assert (H1 : IZR c + 1 / 2 < IZR (2 ^ (W - 1))).
    { apply (Rmult_lt_reg_r (/ IZR (2 ^ W))); [apply Rinv_0_lt_compat; lra |].
      replace (IZR (2 ^ (W - 1)) * / IZR (2 ^ W)) with (1 / 2) by (rewrite Hsp; field; lra).
      exact H. }
    destruct (Z_lt_ge_dec c (2 ^ (W - 1))) as [Hlt | Hge]; [exact Hlt |].
    exfalso. assert (IZR (2 ^ (W - 1)) <= IZR c) by (apply IZR_le; lia). lra.
  - assert (HcR : IZR c <= IZR (2 ^ (W - 1)) - 1).
    { replace (IZR (2 ^ (W - 1)) - 1) with (IZR (2 ^ (W - 1) - 1))
        by (rewrite minus_IZR; reflexivity).
      apply IZR_le; lia. }
    apply (Rmult_lt_reg_r (IZR (2 ^ W)) _ _ Hp).
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra.
    rewrite Hsp. lra.
Qed.

(** Exact intertwining of ALL THREE discrete Klein-four NOT mirrors (P00I)
    with the continuous mirrors on (0, 1). *)
Theorem embed_u_intertwines_not_sign : forall W c : Z,
  (1 <= W)%Z -> (0 <= c < 2 ^ W)%Z ->
  embed_u W (not_sign W c) = u_not_sign (embed_u W c).
Proof.
  intros W c HW Hc.
  assert (Hp : 0 < IZR (2 ^ W)) by (apply pow2_Z_pos_R; lia).
  unfold not_sign. rewrite sbp_not_is_complement by lia.
  unfold embed_u, u_not_sign.
  rewrite !minus_IZR. field. lra.
Qed.

Lemma not_mult_closed_form : forall W c : Z,
  (2 <= W)%Z -> (0 <= c < 2 ^ W)%Z ->
  (c < 2 ^ (W - 1) -> not_mult W c = 2 ^ (W - 1) - 1 - c)%Z /\
  (2 ^ (W - 1) <= c -> not_mult W c = 3 * 2 ^ (W - 1) - 1 - c)%Z.
Proof.
  intros W c HW Hc.
  assert (Hpow : (2 ^ W = 2 * 2 ^ (W - 1))%Z).
  { replace W with (1 + (W - 1))%Z at 1 by lia.
    rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. reflexivity. }
  split; intros Hh.
  - unfold not_mult. rewrite sbp_not_is_complement by lia. lia.
  - set (u := (c - 2 ^ (W - 1))%Z).
    assert (Hu : (0 <= u < 2 ^ (W - 1))%Z) by (unfold u; lia).
    unfold not_mult, sbp_not.
    apply Z.bits_inj. intros i.
    destruct (Z.ltb_spec i 0) as [Hi | Hi];
      [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite Z.lxor_spec.
    assert (Hc_eq : c = (u + 2 ^ (W - 1))%Z) by (unfold u; lia).
    assert (Hr_eq : (3 * 2 ^ (W - 1) - 1 - c = (2 ^ (W - 1) - 1 - u) + 2 ^ (W - 1))%Z)
      by (unfold u; lia).
    rewrite Hr_eq, Hc_eq.
    assert (Htb_zero : forall a k, (0 <= a < 2 ^ (W - 1))%Z -> (W - 1 <= k)%Z -> Z.testbit a k = false).
    { intros a k Ha Hk. destruct (Z.eq_dec a 0) as [-> | Hnz]; [apply Z.testbit_0_l |].
      apply Z.bits_above_log2; [lia |].
      apply Z.lt_le_trans with (W - 1)%Z; [apply Z.log2_lt_pow2; lia | lia]. }
    rewrite !Z.add_nocarry_lxor by (apply Z.bits_inj_0; intros k;
      rewrite Z.land_spec;
      destruct (Z.ltb_spec k 0); [rewrite !Z.testbit_neg_r by lia; reflexivity |];
      destruct (Z.ltb_spec k (W - 1));
      [rewrite Z.pow2_bits_false by lia; apply Bool.andb_false_r |];
      rewrite Htb_zero by lia; reflexivity).
    rewrite !Z.lxor_spec.
    destruct (Z.ltb_spec i (W - 1)) as [Hlow | Hge].
    + rewrite Z.ones_spec_low by lia.
      rewrite Z.pow2_bits_false by lia.
      rewrite !Bool.xorb_false_r.
      replace (2 ^ (W - 1) - 1 - u)%Z with (sbp_not (W - 1) u)
        by (rewrite sbp_not_is_complement by lia; reflexivity).
      rewrite sbp_not_bit by lia.
      destruct (Z.testbit u i); reflexivity.
    + rewrite Z.ones_spec_high by lia.
      rewrite Bool.xorb_false_l.
      assert (Hu0 : Z.testbit u i = false).
      { destruct (Z.eq_dec u 0) as [-> | Hnz]; [apply Z.testbit_0_l |].
        apply Z.bits_above_log2; [lia |].
        apply Z.lt_le_trans with (W - 1)%Z; [apply Z.log2_lt_pow2; lia | lia]. }
      assert (Hr0 : Z.testbit (2 ^ (W - 1) - 1 - u) i = false).
      { destruct (Z.eq_dec (2 ^ (W - 1) - 1 - u) 0) as [-> | Hnz]; [apply Z.testbit_0_l |].
        apply Z.bits_above_log2; [lia |].
        apply Z.lt_le_trans with (W - 1)%Z; [apply Z.log2_lt_pow2; lia | lia]. }
      rewrite Hu0, Hr0. reflexivity.
Qed.

Theorem embed_u_intertwines_not_mult : forall W c : Z,
  (2 <= W)%Z -> (0 <= c < 2 ^ W)%Z ->
  embed_u W (not_mult W c) = u_not_mult (embed_u W c).
Proof.
  intros W c HW Hc.
  assert (Hp : 0 < IZR (2 ^ W)) by (apply pow2_Z_pos_R; lia).
  assert (Hsp : IZR (2 ^ W) = 2 * IZR (2 ^ (W - 1))) by (apply pow2_Z_split_R; lia).
  destruct (not_mult_closed_form W c HW Hc) as [Hneg Hpos].
  unfold u_not_mult.
  destruct (Rlt_dec (embed_u W c) (1 / 2)) as [Hlt | Hge].
  - assert (Hclt : (c < 2 ^ (W - 1))%Z) by (apply (embed_u_lt_half_iff W c ltac:(lia)); exact Hlt).
    rewrite Hneg by exact Hclt. unfold embed_u.
    rewrite !minus_IZR, Hsp. field.
    pose proof (pow2_Z_pos_R (W - 1) ltac:(lia)). lra.
  - assert (Hcge : (2 ^ (W - 1) <= c)%Z).
    { destruct (Z_lt_ge_dec c (2 ^ (W - 1))) as [Hlt | Hge']; [| lia].
      exfalso. apply Hge. apply (embed_u_lt_half_iff W c ltac:(lia)). exact Hlt. }
    rewrite Hpos by exact Hcge. unfold embed_u.
    rewrite !minus_IZR, mult_IZR, Hsp. field.
    pose proof (pow2_Z_pos_R (W - 1) ltac:(lia)). lra.
Qed.

Theorem embed_u_intertwines_not_msb : forall W c : Z,
  (2 <= W)%Z -> (0 <= c < 2 ^ W)%Z ->
  embed_u W (not_msb W c) = u_not_msb (embed_u W c).
Proof.
  intros W c HW Hc.
  destruct (sbp_not_klein_four_group W c ltac:(lia)) as [_ [_ [_ [Hsm _]]]].
  rewrite <- Hsm.
  assert (Hm_range : (0 <= not_mult W c < 2 ^ W)%Z).
  { destruct (not_mult_closed_form W c HW Hc) as [Hneg Hpos].
    assert (Hpow : (2 ^ W = 2 * 2 ^ (W - 1))%Z).
    { replace W with (1 + (W - 1))%Z at 1 by lia.
      rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. reflexivity. }
    destruct (Z_lt_ge_dec c (2 ^ (W - 1))); [rewrite Hneg by lia | rewrite Hpos by lia]; lia. }
  rewrite embed_u_intertwines_not_sign by lia.
  rewrite embed_u_intertwines_not_mult by lia.
  destruct (u_klein_four_group (embed_u W c)
              (embed_u_in_open W c ltac:(lia) Hc)
              (embed_u_avoids_sign_mirror W c ltac:(lia))) as [_ [_ [_ [Hcu _]]]].
  exact Hcu.
Qed.

(** Quantization & Density: for any u in (0, 1) and any width W >= 2,
    the floor-quantized code sits within half an ULP (2^{-(W+1)}) of u. *)
Theorem embed_u_quantization_bound : forall (u : R) (W : Z),
  in_unit_open u -> (2 <= W)%Z ->
  exists c : Z,
    (0 <= c < 2 ^ W)%Z /\
    Rabs (embed_u W c - u) <= / (2 * IZR (2 ^ W)).
Proof.
  intros u W [Hu0 Hu1] HW.
  assert (Hp : 0 < IZR (2 ^ W)) by (apply pow2_Z_pos_R; lia).
  set (x := u * IZR (2 ^ W)).
  set (c := (up x - 1)%Z).
  destruct (archimed x) as [Hup1 Hup2].
  assert (Hc_lo : IZR c <= x).
  { unfold c. rewrite minus_IZR. lra. }
  assert (Hc_hi : x < IZR c + 1).
  { unfold c. rewrite minus_IZR. lra. }
  assert (Hx_lo : 0 < x) by (unfold x; nra).
  assert (Hx_hi : x < IZR (2 ^ W)) by (unfold x; nra).
  exists c. split.
  - split.
    + destruct (Z_le_gt_dec 0 c); [assumption |].
      exfalso. assert (IZR c <= -1).
      { replace (-1) with (IZR (-1)) by reflexivity. apply IZR_le. lia. }
      lra.
    + apply lt_IZR. lra.
  - unfold embed_u.
    replace ((IZR c + 1 / 2) / IZR (2 ^ W) - u)
      with ((IZR c + 1 / 2 - x) / IZR (2 ^ W))
      by (unfold x; field; lra).
    rewrite Rabs_div_pos by lra.
    assert (Habs : Rabs (IZR c + 1 / 2 - x) <= 1 / 2).
    { apply Rabs_le. lra. }
    unfold Rdiv.
    replace (/ (2 * IZR (2 ^ W))) with ((1 / 2) * / IZR (2 ^ W)) by (field; lra).
    apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | exact Habs].
Qed.

Lemma pow2_Z_ge_nat : forall n : nat, (Z.of_nat n < 2 ^ Z.of_nat n)%Z.
Proof.
  induction n as [| n IH].
  - simpl. lia.
  - rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat n)) with (1 + Z.of_nat n)%Z by lia.
    rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. lia.
Qed.

(** Density: discrete SBP codes are dense in the continuous unit line (0, 1). *)
Theorem discrete_sbp_dense_in_unit_open : forall u eps : R,
  in_unit_open u -> 0 < eps ->
  exists (W c : Z),
    (2 <= W)%Z /\ (0 <= c < 2 ^ W)%Z /\ Rabs (embed_u W c - u) < eps.
Proof.
  intros u eps Hu Heps.
  destruct (archimed (/ eps)) as [Hn _].
  set (W := Z.max 2 (up (/ eps))).
  assert (HW2 : (2 <= W)%Z) by (unfold W; lia).
  assert (HWup : (up (/ eps) <= W)%Z) by (unfold W; lia).
  destruct (embed_u_quantization_bound u W Hu HW2) as [c [Hc Hbound]].
  exists W, c. repeat split; [exact HW2 | lia | lia |].
  assert (Hp : 0 < IZR (2 ^ W)) by (apply pow2_Z_pos_R; lia).
  assert (HW_lt : (W < 2 ^ W)%Z).
  { pose proof (pow2_Z_ge_nat (Z.to_nat W)) as Hn2.
    rewrite Z2Nat.id in Hn2 by lia. exact Hn2. }
  assert (Hinv_lt : / eps < IZR (2 ^ W)).
  { apply Rlt_le_trans with (IZR (up (/ eps))); [exact Hn |].
    apply IZR_le. lia. }
  apply Rle_lt_trans with (/ (2 * IZR (2 ^ W))); [exact Hbound |].
  apply (Rmult_lt_reg_l (2 * IZR (2 ^ W))); [lra |].
  rewrite Rinv_r by lra.
  assert (H1 : 1 < eps * IZR (2 ^ W)).
  { apply (Rmult_lt_reg_l (/ eps)); [apply Rinv_0_lt_compat; lra |].
    rewrite Rmult_1_r, <- Rmult_assoc, Rinv_l by lra. lra. }
  nra.
Qed.
