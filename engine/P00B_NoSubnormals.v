(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00B_NoSubnormals.v — SBP has no subnormal range: every finite code is
    normal.

    In an IEEE format the codes below the normal minimum are subnormal: they
    sit on an absolute grid k * 2^(1-bias-M), so the relative step at k is
    1/k, 100% at the smallest subnormal (ieee_sub_relative_step). In SBP
    (P00A_WordStructure.v) every finite positive code w has value
    e^((w - one)/2^L), so

      code_ratio            val (w + 1) = e^(1/2^L) * val w, for every w
      relative_step_uniform (val (w+1) - val w) / val w = e^(1/2^L) - 1,
                            the same at the smallest positive code as at 1.0
      nearest_code          every x in [val msb, val top] has a finite
                            positive code w with |ln x - ln (val w)| <= 1/2^(L+1)
      negative_half         the same on the negative half, by complement

    At 9:23 (SBP32) the window covers f32 down to its subnormal minimum
    (P00A sbp32_covers_f32), so

      f32_subnormals_are_normal   every x in [2^-149, f32 max] has an SBP32
                                  code within 2^-24 neper, the bound that holds
                                  at 1.0; for x below 2^-126 (f32 subnormal)
                                  as for x above it.

    The same holds in any base B > 1 (section AnyBase): one code is the
    factor B^(1/2^L) at every code (code_ratio_B, relative_step_uniform_B)
    and every value in the window has a code within ln B / 2^(L+1) neper
    (nearest_code_B). The window's bottom is B^(-2^(I-2)), so whether it
    reaches an IEEE format's subnormal minimum depends on B and I.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Reals Lra Lia.
From SBP Require Import P00A_WordStructure.

Open Scope R_scope.

Section Uniform.

Variables I L : Z.
Hypothesis HI : (2 <= I)%Z.
Hypothesis HL : (2 <= L)%Z.

Let R_ := IZR (W.rdx L).

Lemma ln_val : forall w, ln (W.val I L w) = IZR (w - W.one I L) / R_.
Proof. intros w. unfold W.val. rewrite ln_exp. reflexivity. Qed.

(** One code multiplies the value by e^(1/2^L), at every code. *)
Theorem code_ratio : forall w,
  W.val I L (w + 1) = exp (/ R_) * W.val I L w.
Proof.
  intros w. pose proof (W.rdx_R_pos L HL) as HR. fold R_ in HR. unfold W.val. fold R_. rewrite <- exp_plus. f_equal.
  replace (w + 1 - W.one I L)%Z with ((w - W.one I L) + 1)%Z by ring.
  rewrite plus_IZR. field. lra.
Qed.

(** The relative step is one constant on the whole line. *)
Theorem relative_step_uniform : forall w,
  (W.val I L (w + 1) - W.val I L w) / W.val I L w = exp (/ R_) - 1.
Proof.
  intros w. rewrite code_ratio. pose proof (exp_pos (IZR (w - W.one I L) / IZR (W.rdx L))).
  unfold W.val in *. field. lra.
Qed.

(** The smallest positive code and 1.0 have the same relative step. *)
Corollary smallest_code_is_normal :
  (W.val I L (W.msb I L + 1) - W.val I L (W.msb I L)) / W.val I L (W.msb I L)
  = (W.val I L (W.one I L + 1) - W.val I L (W.one I L)) / W.val I L (W.one I L).
Proof. rewrite !relative_step_uniform. reflexivity. Qed.

(** Every value in the finite positive window has a code within half a code
    in log, that is within 1/2^(L+1) neper. *)
Theorem nearest_code : forall x,
  W.val I L (W.msb I L) <= x <= W.val I L (W.top I L) ->
  exists w, (W.msb I L <= w <= W.top I L)%Z /\
            Rabs (ln x - ln (W.val I L w)) <= / (2 * R_).
Proof.
  intros x [Hlo Hhi]. pose proof (W.rdx_R_pos L HL) as HR. fold R_ in HR.
  assert (Hx : 0 < x) by (eapply Rlt_le_trans; [unfold W.val; apply exp_pos | exact Hlo]).
  set (r := ln x * R_ + / 2).
  destruct (archimed r) as [Hup1 Hup2].
  set (k := (up r - 1)%Z).
  assert (Hk : r - 1 < IZR k <= r) by (unfold k; rewrite minus_IZR; lra).
  assert (Hlx1 : IZR (W.msb I L - W.one I L) / R_ <= ln x).
  { rewrite <- ln_val. destruct (Req_dec (W.val I L (W.msb I L)) x) as [E | E].
    - rewrite E. lra.
    - left. apply ln_increasing; [unfold W.val; apply exp_pos | lra]. }
  assert (Hlx2 : ln x <= IZR (W.top I L - W.one I L) / R_).
  { rewrite <- ln_val. destruct (Req_dec x (W.val I L (W.top I L))) as [E | E].
    - rewrite E. lra.
    - left. apply ln_increasing; [exact Hx | lra]. }
  assert (Hm : IZR (W.msb I L - W.one I L) <= ln x * R_).
  { apply (Rmult_le_compat_r R_) in Hlx1; [| lra].
    unfold Rdiv in Hlx1. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Hlx1 by lra. exact Hlx1. }
  assert (Ht : ln x * R_ <= IZR (W.top I L - W.one I L)).
  { apply (Rmult_le_compat_r R_) in Hlx2; [| lra].
    unfold Rdiv in Hlx2. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Hlx2 by lra. exact Hlx2. }
  exists (W.one I L + k)%Z. split.
  - assert (H1 : (W.msb I L - W.one I L - 1 < k)%Z).
    { apply lt_IZR. rewrite minus_IZR. unfold r in Hk. lra. }
    assert (H2 : (k < W.top I L - W.one I L + 1)%Z).
    { apply lt_IZR. rewrite plus_IZR. unfold r in Hk. lra. }
    lia.
  - rewrite ln_val. replace (W.one I L + k - W.one I L)%Z with k by ring.
    apply Rabs_le. unfold r in Hk.
    assert (E : ln x - IZR k / R_ = (ln x * R_ - IZR k) / R_) by (field; lra).
    rewrite E. split.
    + apply (Rmult_le_reg_r R_); [lra |]. unfold Rdiv.
      rewrite Rmult_assoc, Rinv_l by lra. field_simplify; lra.
    + apply (Rmult_le_reg_r R_); [lra |]. unfold Rdiv.
      rewrite Rmult_assoc, Rinv_l by lra. field_simplify; lra.
Qed.

(** The negative half is the complement of the positive half (P00A
    sval_complement), so -x has the complement code at the same distance. *)
Theorem negative_half : forall x,
  W.val I L (W.msb I L) <= x <= W.val I L (W.top I L) ->
  exists w, (2 <= w <= W.msb I L - 1)%Z /\
            W.sval I L w = - W.val I L (W.full I L - 1 - w) /\
            Rabs (ln x - ln (W.val I L (W.full I L - 1 - w))) <= / (2 * R_).
Proof.
  intros x Hx. destruct (nearest_code x Hx) as [v [Hv Hd]].
  exists (W.full I L - 1 - v)%Z.
  assert (Hn : (2 <= W.full I L - 1 - v <= W.msb I L - 1)%Z)
    by (eapply W.complement_pos_to_neg; eauto).
  replace (W.full I L - 1 - (W.full I L - 1 - v))%Z with v by ring.
  split; [exact Hn | split; [| exact Hd]].
  unfold W.sval. destruct (Z.leb_spec (W.msb I L) (W.full I L - 1 - v)); [lia |].
  replace (W.full I L - 1 - (W.full I L - 1 - v))%Z with v by ring. reflexivity.
Qed.

End Uniform.


(** ** Any base B

    In base B the value of a code is B^((w - one)/2^L) = e^(c (w - one)/2^L)
    with c = ln B > 0. One code is the factor B^(1/2^L) everywhere, and every
    value in the window has a code within c/2^(L+1) neper. *)

Lemma exp_le_iff : forall a b, exp a <= exp b <-> a <= b.
Proof.
  intros a b. split; intros H.
  - destruct (Rle_or_lt a b) as [Hl | Hl]; [exact Hl |].
    apply exp_increasing in Hl. lra.
  - destruct (Req_dec a b) as [E | E]; [subst; lra |].
    left. apply exp_increasing. lra.
Qed.

Section AnyBase.

Variables I L : Z.
Hypothesis HL : (2 <= L)%Z.
Variable c : R.
Hypothesis Hc : 0 < c.

Definition valB (w : Z) : R := exp (c * (IZR (w - W.one I L) / IZR (W.rdx L))).

Lemma valB_is_power : forall w, valB w = exp (c * ln (W.val I L w)).
Proof. intros w. unfold valB, W.val. rewrite ln_exp. reflexivity. Qed.

Theorem code_ratio_B : forall w, valB (w + 1) = exp (c / IZR (W.rdx L)) * valB w.
Proof.
  intros w. pose proof (W.rdx_R_pos L HL). unfold valB. rewrite <- exp_plus. f_equal.
  replace (w + 1 - W.one I L)%Z with ((w - W.one I L) + 1)%Z by ring.
  rewrite plus_IZR. field. lra.
Qed.

Theorem relative_step_uniform_B : forall w,
  (valB (w + 1) - valB w) / valB w = exp (c / IZR (W.rdx L)) - 1.
Proof.
  intros w. rewrite code_ratio_B. pose proof (exp_pos (c * (IZR (w - W.one I L) / IZR (W.rdx L)))).
  unfold valB in *. field. lra.
Qed.

Theorem nearest_code_B : forall x,
  valB (W.msb I L) <= x <= valB (W.top I L) ->
  exists w, (W.msb I L <= w <= W.top I L)%Z /\
            Rabs (ln x - ln (valB w)) <= c / (2 * IZR (W.rdx L)).
Proof.
  intros x [Hlo Hhi].
  assert (Hx : 0 < x) by (eapply Rlt_le_trans; [unfold valB; apply exp_pos | exact Hlo]).
  set (y := exp (ln x / c)).
  assert (Hdiv : forall u, c * u <= ln x <-> u <= ln x / c).
  { intros u. split; intros H.
    - apply (Rmult_le_reg_l c); [lra |]. field_simplify; lra.
    - apply (Rmult_le_compat_l c) in H; [| lra]. field_simplify in H; lra. }
  assert (Hdiv2 : forall u, ln x <= c * u <-> ln x / c <= u).
  { intros u. split; intros H.
    - apply (Rmult_le_reg_l c); [lra |]. field_simplify; lra.
    - apply (Rmult_le_compat_l c) in H; [| lra]. field_simplify in H; lra. }
  assert (Hv : forall w, W.val I L w = exp (ln (W.val I L w)))
    by (intros w; rewrite exp_ln; [reflexivity | unfold W.val; apply exp_pos]).
  assert (Hxe : x = exp (ln x)) by (rewrite exp_ln; [reflexivity | exact Hx]).
  assert (Hmono : forall w, valB w <= x <-> W.val I L w <= y).
  { intros w. rewrite valB_is_power. unfold y. rewrite Hxe at 1. rewrite (Hv w) at 2.
    rewrite !exp_le_iff. apply Hdiv. }
  assert (Hmono2 : forall w, x <= valB w <-> y <= W.val I L w).
  { intros w. rewrite valB_is_power. unfold y. rewrite Hxe at 1. rewrite (Hv w) at 2.
    rewrite !exp_le_iff. apply Hdiv2. }
  apply Hmono in Hlo. apply Hmono2 in Hhi.
  destruct (nearest_code I L HL y (conj Hlo Hhi)) as [w [Hw Hd]].
  exists w. split; [exact Hw |].
  rewrite valB_is_power, ln_exp.
  unfold y in Hd. rewrite ln_exp in Hd.
  replace (ln x - c * ln (W.val I L w)) with (c * (ln x / c - ln (W.val I L w))) by (field; lra).
  rewrite Rabs_mult, (Rabs_right c) by lra.
  replace (c / (2 * IZR (W.rdx L))) with (c * / (2 * IZR (W.rdx L))) by (unfold Rdiv; ring).
  apply Rmult_le_compat_l; [lra | exact Hd].
Qed.

End AnyBase.

(** ** IEEE subnormals: an absolute grid *)

(** On a grid of step s, the relative step at the k-th point is 1/k. *)
Theorem ieee_sub_relative_step : forall s k, 0 < s -> 0 < k ->
  ((k + 1) * s - k * s) / (k * s) = / k.
Proof. intros s k Hs Hk. field. lra. Qed.

(** At the smallest subnormal (k = 1) that is 100%. *)
Corollary ieee_smallest_subnormal_step : forall s, 0 < s ->
  ((1 + 1) * s - 1 * s) / (1 * s) = 1.
Proof. intros s Hs. rewrite ieee_sub_relative_step by lra. apply Rinv_1. Qed.

(** ** SBP32 against f32, subnormals included *)

Theorem f32_subnormals_are_normal : forall x,
  W.ieee_sub 9 23 <= x <= W.ieee_max 9 23 ->
  exists w, (W.msb 9 23 <= w <= W.top 9 23)%Z /\
            Rabs (ln x - ln (W.val 9 23 w)) <= / (2 * IZR (W.rdx 23)).
Proof.
  intros x Hx. destruct W.sbp32_covers_f32 as [Hs Hm]. unfold W.reaches_max in Hm.
  apply (nearest_code 9 23); first [lia | lra].
Qed.

(** The bound is 2^-24 neper. *)
Theorem f32_bound_value : / (2 * IZR (W.rdx 23)) = / 16777216.
Proof. unfold W.rdx. rewrite <- mult_IZR. reflexivity. Qed.

(** f32's subnormal range [2^-149, 2^-126) lies inside the window. *)
Theorem f32_subnormal_range_inside : W.ieee_sub 9 23 < W.ieee_norm 9.
Proof.
  unfold W.ieee_sub, W.ieee_norm. apply Rinv_lt_contravar.
  - rewrite <- mult_IZR. apply IZR_lt. vm_compute. reflexivity.
  - apply IZR_lt. vm_compute. reflexivity.
Qed.
