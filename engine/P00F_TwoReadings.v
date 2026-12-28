(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00F_TwoReadings.v — two readings of one displacement add.

    geo d = exp(lnB*d/Q): adding displacements is the product.
    off d = lnB*d/Q: adding displacements is the sum, error u*v.
    Sign mirror relative add/sub = sum/difference (offset reading, no exp/ln).
    1.0-word relative add/sub = multiply/divide (geometric reading).
    Reflection about the mirror (ONEG, orecip) = reciprocal (geometric) and
    negation (offset) (one_neg_two_readings).
    The switch geo d - 1 is the geometric reading summed code by code from
    the mirror, (geo 1 - 1) * sum_{j<d} geo j, exactly (switch_is_integral).

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals.
From Stdlib Require Import Lra.
From Stdlib Require Import ZArith.
From SBP Require Import P00A_WordStructure P00E_NumberLineOps.

Open Scope R_scope.

Section Readings.

  (** The format: Q is the fraction scale (2^LIN), lnB the base step. One
      position ULP is eps = lnB / Q in relative terms. *)
  Variable Q lnB : R.
  Hypothesis HQ : 0 < Q.
  Hypothesis HB : 0 < lnB.

  Definition eps : R := lnB / Q.

  Lemma eps_pos : 0 < eps.
  Proof. unfold eps. apply Rdiv_lt_0_compat; assumption. Qed.

  Definition geo (d : R) : R := exp (lnB * d / Q).
  Definition off (d : R) : R := lnB * d / Q.

  (** ===================================================================== *)
  (** 1. THE SAME ADD, TWO RESULTS                                          *)
  (** ===================================================================== *)

  Theorem geo_add_is_product : forall da db,
    geo (da + db) = geo da * geo db.
  Proof.
    intros da db. unfold geo.
    assert (HQ0 : Q <> 0) by lra.
    replace (lnB * (da + db) / Q) with (lnB * da / Q + lnB * db / Q)
      by (field; exact HQ0).
    apply exp_plus.
  Qed.

  Theorem off_add_is_sum : forall da db,
    off (da + db) = off da + off db.
  Proof.
    intros da db. unfold off.
    assert (HQ0 : Q <> 0) by lra.
    field; exact HQ0.
  Qed.

  Theorem one_op_two_readings : forall da db,
    geo (da + db) = geo da * geo db /\ off (da + db) = off da + off db.
  Proof.
    intros da db. split; [apply geo_add_is_product | apply off_add_is_sum].
  Qed.

  (** The same reflection, two results: ONEG = 2*MIRROR - a (P00_NumberLine
      section 8, P73_RTLShannon.v:71) and SbpWire.orecip (sbp_wire.py:64)
      negate the displacement, which the geometric reading takes to the
      reciprocal and the offset reading to the negation. *)
  Theorem geo_neg_is_reciprocal : forall d, geo (- d) = / geo d.
  Proof.
    intros d. unfold geo.
    assert (HQ0 : Q <> 0) by lra.
    replace (lnB * - d / Q) with (- (lnB * d / Q)) by (field; exact HQ0).
    apply exp_Ropp.
  Qed.

  Theorem off_neg_is_negation : forall d, off (- d) = - off d.
  Proof.
    intros d. unfold off.
    assert (HQ0 : Q <> 0) by lra.
    field; exact HQ0.
  Qed.

  Theorem one_neg_two_readings : forall d,
    geo (- d) = / geo d /\ off (- d) = - off d.
  Proof.
    intros d. split; [apply geo_neg_is_reciprocal | apply off_neg_is_negation].
  Qed.

  (** ===================================================================== *)
  (** 2. THE READINGS COINCIDE ONLY AT THE MIRROR                           *)
  (** ===================================================================== *)

  Theorem reading_gap_nonneg : forall d, 1 + off d <= geo d.
  Proof. intros d. unfold geo, off. apply exp_ineq1_le. Qed.

  Theorem readings_agree_at_mirror : 1 + off 0 = geo 0.
  Proof.
    unfold geo, off.
    assert (HQ0 : Q <> 0) by lra.
    replace (lnB * 0 / Q) with 0 by (field; exact HQ0).
    rewrite exp_0. ring.
  Qed.

  Theorem readings_agree_only_at_mirror : forall d,
    d <> 0 -> 1 + off d < geo d.
  Proof.
    intros d Hd. unfold geo, off. apply exp_ineq1.
    intros Hzero.
    apply Hd.
    apply (Rmult_eq_reg_l lnB); [| lra].
    apply (Rmult_eq_reg_r (/ Q)).
    - unfold Rdiv in Hzero. rewrite Hzero. lra.
    - apply Rinv_neq_0_compat. lra.
  Qed.

  (** ===================================================================== *)
  (** 3. THE ADD UNDER THE OFFSET READING: ERROR IS EXACTLY u*v             *)
  (** ===================================================================== *)

  Theorem offset_sum_error_is_uv : forall u v,
    ((1 + u) * (1 + v) - 1) - (u + v) = u * v.
  Proof. intros u v. ring. Qed.

  Corollary offset_sum_exact_at_mirror : forall u,
    ((1 + u) * (1 + 0) - 1) - (u + 0) = 0.
  Proof. intros u. ring. Qed.

  Theorem second_order_under_ulp : forall u v,
    Rabs u <= sqrt eps -> Rabs v <= sqrt eps ->
    Rabs (u * v) <= eps.
  Proof.
    intros u v Hu Hv.
    pose proof eps_pos as He.
    assert (Hs : 0 <= sqrt eps) by (apply sqrt_pos).
    rewrite Rabs_mult.
    assert (Hprod : Rabs u * Rabs v <= sqrt eps * sqrt eps).
    { apply Rmult_le_compat; try apply Rabs_pos; assumption. }
    rewrite sqrt_sqrt in Hprod by lra.
    exact Hprod.
  Qed.

  Theorem offset_sum_relative_error : forall u v,
    u + v <> 0 ->
    Rabs ((((1 + u) * (1 + v) - 1) - (u + v)) / (u + v))
      = Rabs (u * v) / Rabs (u + v).
  Proof.
    intros u v Hne.
    rewrite offset_sum_error_is_uv.
    unfold Rdiv. rewrite Rabs_mult, Rabs_inv. reflexivity.
  Qed.

  (** ===================================================================== *)
  (** 3b. SUBTRACT: THE SAME TWO READINGS, AND NO CANCELLATION AMPLIFIER    *)
  (** ===================================================================== *)

  Theorem geo_sub_is_quotient : forall da db,
    geo (da - db) = geo da / geo db.
  Proof.
    intros da db. unfold geo.
    assert (HQ0 : Q <> 0) by lra.
    replace (lnB * (da - db) / Q) with (lnB * da / Q + (- (lnB * db / Q)))
      by (field; exact HQ0).
    rewrite exp_plus, exp_Ropp. unfold Rdiv. reflexivity.
  Qed.

  Theorem off_sub_is_difference : forall da db,
    off (da - db) = off da - off db.
  Proof.
    intros da db. unfold off.
    assert (HQ0 : Q <> 0) by lra.
    field; exact HQ0.
  Qed.

  Theorem offset_diff_error_exact : forall u v,
    1 + v <> 0 ->
    (((1 + u) / (1 + v) - 1) - (u - v)) = - (v * (u - v)) / (1 + v).
  Proof.
    intros u v Hv. field. exact Hv.
  Qed.

  Theorem offset_diff_relative_error : forall u v,
    1 + v <> 0 -> u - v <> 0 ->
    Rabs ((((1 + u) / (1 + v) - 1) - (u - v)) / (u - v))
      = Rabs v / Rabs (1 + v).
  Proof.
    intros u v Hv Hne.
    rewrite offset_diff_error_exact by exact Hv.
    replace (- (v * (u - v)) / (1 + v) / (u - v))
      with (- v / (1 + v)) by (field; split; assumption).
    unfold Rdiv. rewrite Rabs_mult, Rabs_inv, Rabs_Ropp. reflexivity.
  Qed.

  Corollary offset_diff_exact_at_mirror : forall u,
    ((1 + u) / (1 + 0) - 1) - (u - 0) = 0.
  Proof. intros u. field. Qed.

  Theorem diff_second_order_under_ulp : forall u v,
    Rabs u <= sqrt eps -> Rabs v <= sqrt eps -> Rabs v <= 1 / 2 ->
    Rabs (- (v * (u - v)) / (1 + v)) <= 4 * eps.
  Proof.
    intros u v Hu Hv Hhalf.
    pose proof eps_pos as He.
    pose proof (sqrt_pos eps) as Hs.
    assert (Hd : Rabs (u - v) <= 2 * sqrt eps).
    { pose proof (Rabs_triang u (- v)) as Ht.
      rewrite Rabs_Ropp in Ht.
      replace (u + - v) with (u - v) in Ht by ring. lra. }
    assert (Hnum : Rabs (v * (u - v)) <= 2 * eps).
    { rewrite Rabs_mult.
      assert (Hvv : Rabs v * Rabs (u - v) <= sqrt eps * (2 * sqrt eps)).
      { apply Rmult_le_compat; try apply Rabs_pos; assumption. }
      replace (sqrt eps * (2 * sqrt eps)) with (2 * (sqrt eps * sqrt eps))
        in Hvv by ring.
      rewrite sqrt_sqrt in Hvv by lra. exact Hvv. }
    assert (Hvr : - (1 / 2) <= v <= 1 / 2).
    { pose proof (Rle_abs v). pose proof (Rabs_Ropp v).
      pose proof (Rle_abs (- v)). lra. }
    assert (Hden : 1 / 2 <= Rabs (1 + v)).
    { rewrite Rabs_pos_eq by lra. lra. }
    unfold Rdiv. rewrite Rabs_mult, Rabs_Ropp, Rabs_inv.
    assert (Hinv : / Rabs (1 + v) <= 2).
    { replace 2 with (/ (1 / 2)) by field.
      apply Rinv_le_contravar; lra. }
    apply Rle_trans with (2 * eps * 2).
    - apply Rmult_le_compat; [apply Rabs_pos | | exact Hnum | exact Hinv].
      apply Rlt_le, Rinv_0_lt_compat.
      apply Rlt_le_trans with (1 / 2); lra.
    - lra.
  Qed.

  (** ===================================================================== *)
  (** 4. NO EXPONENTIAL IS EVALUATED                                        *)
  (** ===================================================================== *)

  Theorem rebase_preserves_offset_reading : forall c d,
    off (c * d) = c * off d.
  Proof.
    intros c d. unfold off.
    assert (HQ0 : Q <> 0) by lra.
    field; exact HQ0.
  Qed.

  (** ===================================================================== *)
  (** 4b. THE READING SWITCH IS AN INTEGRAL OF THE GEOMETRIC READING        *)
  (** ===================================================================== *)

  (** Sum of the geometric readings of the codes 0 .. n - 1 from the mirror. *)
  Fixpoint geo_sum (n : nat) : R :=
    match n with O => 0 | S k => geo_sum k + geo (INR k) end.

  (** geo d - 1 = (geo 1 - 1) * sum_{j < d} geo j, exactly: the offset of
      word d is the geometric reading integrated code by code from the
      mirror, each code weighted by the one-code step geo 1 - 1. *)
  Theorem switch_is_integral : forall n,
    geo (INR n) - 1 = (geo 1 - 1) * geo_sum n.
  Proof.
    induction n as [| k IH].
    - cbn [geo_sum INR]. unfold geo.
      replace (lnB * 0 / Q) with 0 by (field; lra). rewrite exp_0. ring.
    - cbn [geo_sum]. rewrite S_INR, geo_add_is_product.
      replace (geo (INR k) * geo 1 - 1)
        with ((geo (INR k) - 1) + geo (INR k) * (geo 1 - 1)) by ring.
      rewrite IH. ring.
  Qed.

  (** One code step of the switch adds the geometric reading of that code. *)
  Corollary switch_increment : forall n,
    (geo (INR (S n)) - 1) - (geo (INR n) - 1) = (geo 1 - 1) * geo (INR n).
  Proof.
    intros n. rewrite !switch_is_integral. cbn [geo_sum]. ring.
  Qed.

  (** ===================================================================== *)
  (** 5. WHICH MIRROR THE INTEGER ADD IS TAKEN AGAINST DECIDES THE READING  *)
  (** ===================================================================== *)

  (** The sign mirror is virtual (P00A sign_mirror_virtual); a side is taken
      against its flank word mp: msb on the positive side, msb - 1 on the
      negative side (P00A sign_mirror_flanks, P102 side_rebase).  The
      multiplicative mirror is the 1.0 word one (P00A one, P04 p_mirror,
      P05 sbp_mul, P36 omul/odiv). *)

  Variables I L : Z.

  Definition sdisp (mp w : Z) : Z := (w - mp)%Z.
  Definition sadd (mp a b : Z) : Z := line_add mp a b.
  Definition ssub (mp a b : Z) : Z := line_sub mp a b.

  Definition mdisp (w : Z) : Z := (w - W.one I L)%Z.
  Definition madd (a b : Z) : Z := line_add (W.one I L) a b.
  Definition msub (a b : Z) : Z := line_sub (W.one I L) a b.

  (** Lemma 1. Against the sign mirror the integer add/sub of displacements
      is their sum/difference in the log domain: the offset reading, which
      is linear, so no exp and no ln is evaluated. *)
  Theorem sign_mirror_add_is_sum : forall mp a b,
    sdisp mp (sadd mp a b) = (sdisp mp a + sdisp mp b)%Z /\
    off (IZR (sdisp mp (sadd mp a b)))
      = off (IZR (sdisp mp a)) + off (IZR (sdisp mp b)).
  Proof.
    intros mp a b.
    assert (Hd : sdisp mp (sadd mp a b) = (sdisp mp a + sdisp mp b)%Z)
      by (unfold sdisp, sadd; apply line_add_disp).
    split; [exact Hd |].
    rewrite Hd, plus_IZR.
    apply off_add_is_sum.
  Qed.

  Theorem sign_mirror_sub_is_difference : forall mp a b,
    sdisp mp (ssub mp a b) = (sdisp mp a - sdisp mp b)%Z /\
    off (IZR (sdisp mp (ssub mp a b)))
      = off (IZR (sdisp mp a)) - off (IZR (sdisp mp b)).
  Proof.
    intros mp a b.
    assert (Hd : sdisp mp (ssub mp a b) = (sdisp mp a - sdisp mp b)%Z)
      by (unfold sdisp, ssub; apply line_sub_disp).
    split; [exact Hd |].
    rewrite Hd, minus_IZR.
    apply off_sub_is_difference.
  Qed.

  (** Lemma 2. Against the multiplicative mirror (the 1.0 word) the same
      integer add/sub is log add/sub: multiply and divide under the
      geometric reading. *)
  Theorem mult_mirror_add_is_product : forall a b,
    mdisp (madd a b) = (mdisp a + mdisp b)%Z /\
    geo (IZR (mdisp (madd a b))) = geo (IZR (mdisp a)) * geo (IZR (mdisp b)).
  Proof.
    intros a b.
    assert (Hd : mdisp (madd a b) = (mdisp a + mdisp b)%Z)
      by (unfold mdisp, madd; apply line_add_disp).
    split; [exact Hd |].
    rewrite Hd, plus_IZR.
    apply geo_add_is_product.
  Qed.

  Theorem mult_mirror_sub_is_quotient : forall a b,
    mdisp (msub a b) = (mdisp a - mdisp b)%Z /\
    geo (IZR (mdisp (msub a b))) = geo (IZR (mdisp a)) / geo (IZR (mdisp b)).
  Proof.
    intros a b.
    assert (Hd : mdisp (msub a b) = (mdisp a - mdisp b)%Z)
      by (unfold mdisp, msub; apply line_sub_disp).
    split; [exact Hd |].
    rewrite Hd, minus_IZR.
    apply geo_sub_is_quotient.
  Qed.

  (** The two adds are one integer add; only the subtracted mirror differs,
      by one - msb = quarter idx steps (P00A one_offset_from_sign_mirror). *)
  Theorem the_two_adds_differ_by_the_mirror_gap : forall a b,
    madd a b = (sadd (W.msb I L) a b - (W.one I L - W.msb I L))%Z.
  Proof.
    intros a b. unfold madd, sadd, line_add, P00_NumberLine.omul_raw. ring.
  Qed.

  Theorem mirror_gap_is_quarter_idx :
    (W.one I L - W.msb I L = W.quarter I * W.rdx L)%Z.
  Proof.
    unfold W.one, W.msb, W.word, W.idx_one. ring.
  Qed.

  (** ===================================================================== *)
  (** 6. VIRTUAL SIGN-MIRROR FLANKS AND P88 MODE-MAP CONVERSION             *)
  (** ===================================================================== *)

  Local Open Scope Z_scope.

  (** Positive flank mp_pos = msb and negative flank mp_neg = msb - 1 across
      the virtual sign mirror at msb - 1/2 (P00A sign_mirror_flanks). *)
  Definition mp_pos : Z := W.msb I L.
  Definition mp_neg : Z := (W.msb I L - 1)%Z.

  (** Unified virtual sign-mirror adder:
        vadd a b_eff cin = a + b_eff - mp_pos + cin
      with cin = 0 or 1 selected by two-side XNOR MSB and carry-out. *)
  Definition vadd (a b_eff cin : Z) : Z := (a + b_eff - mp_pos + cin)%Z.

  (** Across all four sign/magnitude cases, vadd produces the exact displacement
      on the appropriate flank (mp_pos for positive, mp_neg for negative):
        1. Both positive (cin = 0): mp_pos + (da + db)
        2. Both negative (cin = 1): mp_neg - (da + db)
        3. Two sides, positive wins (cin = 1): mp_pos + (dp - dn)
        4. Two sides, negative wins (cin = 0): mp_neg - (dn - dp) *)
  Theorem virtual_sign_mirror_four_cases : forall da db dp dn : Z,
    vadd (mp_pos + da)%Z (mp_pos + db)%Z 0 = (mp_pos + (da + db))%Z /\
    vadd (mp_neg - da)%Z (mp_neg - db)%Z 1 = (mp_neg - (da + db))%Z /\
    vadd (mp_pos + dp)%Z (mp_neg - dn)%Z 1 = (mp_pos + (dp - dn))%Z /\
    vadd (mp_pos + dp)%Z (mp_neg - dn)%Z 0 = (mp_neg - (dn - dp))%Z.
  Proof.
    intros da db dp dn.
    unfold vadd, mp_pos, mp_neg.
    repeat split; ring.
  Qed.

  (** ===================================================================== *)
  (** 6. HALVING (sqrt) AND SQUARING IN LOG REDUCE SECOND-ORDER ERROR 4^k   *)
  (** ===================================================================== *)

  (** In the geometric (log) reading, halving a displacement is [sqrt] and
      doubling a displacement is squaring — both are single bit shifts. *)
  Local Open Scope R_scope.

  Theorem geo_halve_is_sqrt : forall d,
    geo (d / 2) * geo (d / 2) = geo d.
  Proof.
    intros d. unfold geo.
    rewrite <- exp_plus.
    f_equal. field. lra.
  Qed.

  Theorem geo_double_is_square : forall d,
    geo (2 * d) = geo d * geo d.
  Proof.
    intros d. unfold geo.
    rewrite <- exp_plus.
    f_equal. field. lra.
  Qed.

  (** One halve-and-square step cuts the exact second-order cross-term u*v by 4x. *)
  Theorem halve_scales_second_order : forall u v,
    (u / 2) * (v / 2) = (u * v) / 4.
  Proof.
    intros u v. field.
  Qed.

  (** After k halving shifts, the second-order error shrinks by 4^k. *)
  Theorem halve_k_scales_second_order : forall (k : nat) u v,
    (u / 2 ^ k) * (v / 2 ^ k) = (u * v) / 4 ^ k.
  Proof.
    intros k u v.
    assert (Hp : (2 : R) ^ k <> 0) by (apply pow_nonzero; lra).
    assert (H4 : (4 : R) ^ k = (2 : R) ^ k * (2 : R) ^ k).
    { rewrite <- Rpow_mult_distr. replace (2 * 2) with 4 by lra. reflexivity. }
    rewrite H4. field. exact Hp.
  Qed.

  (** Halving by k shifts expands the <= 1-ULP (eps) region by 2^k per operand. *)
  Theorem halve_k_under_ulp : forall (k : nat) u v,
    Rabs u <= 2 ^ k * sqrt eps ->
    Rabs v <= 2 ^ k * sqrt eps ->
    Rabs ((u / 2 ^ k) * (v / 2 ^ k)) <= eps.
  Proof.
    intros k u v Hu Hv.
    assert (Hpk : 0 < (2 : R) ^ k) by (apply pow_lt; lra).
    apply second_order_under_ulp.
    - unfold Rdiv. rewrite Rabs_mult, Rabs_inv, (Rabs_pos_eq ((2 : R) ^ k)) by lra.
      apply Rmult_le_reg_r with (r := (2 : R) ^ k); [exact Hpk |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
      lra.
    - unfold Rdiv. rewrite Rabs_mult, Rabs_inv, (Rabs_pos_eq ((2 : R) ^ k)) by lra.
      apply Rmult_le_reg_r with (r := (2 : R) ^ k); [exact Hpk |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
      lra.
  Qed.

End Readings.
