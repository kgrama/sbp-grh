(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P02c2_PrimePolarCylinder.v — Prime Polar Mirror Cylinder & Prime Gray
 *   Polar Cylinder (Prime Lift of [P00J] & [P00K] + Continuous [P02b]).
 *
 *  Composes [P02c1_PrimeGrayLine] and [P02b_PrimePositionCylinder] onto:
 *    1. Discrete Prime Polar Cylinder [ppolar_pt] on [P00J_PolarMirrorCylinder]:
 *       exterior placement, radial mirror to disk, reciprocal mirror to disk,
 *       involution laws, and odd-prime phase parity preservation.
 *    2. Prime Gray Polar Cylinder [ppolar_gray] on [P00K_GrayPolarCylinder]:
 *       exact decode/encode roundtrip, 2-bit packed XOR reciprocal, and
 *       1-bit packed MSB radial mirror.
 *    3. Continuous Prime Polar coordinates ([pp_polar_re], [pp_polar_im]) from
 *       [P02b]: exact magnitude/norm, 0-ULP rebase invariance, and polar
 *       multiplication identity [p * q <-> (t1 + t2)].
 *
 *  Zero [P85+]/[P108+] imports, zero [Admitted], zero custom [Axiom],
 *  zero [Parameter], zero [vm_compute], zero [Classical].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia Reals Lra.
From SBP Require Import P00_NumberLine P00C_Integers P00H_SignMirrorPlane
                        P00J_PolarMirrorCylinder
                        P00K_GrayPolarCylinder
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P02c1_PrimeGrayLine.

(** ========================================================================= *)
(** 1. DISCRETE PRIME POLAR CYLINDER (ON P00J_PolarMirrorCylinder)            *)
(** ========================================================================= *)

Section DiscretePrimePolar.
  Open Scope Z_scope.

  Definition ppolar_rad (Wr : Z) (k : nat) : Z := Hr Wr + Z.of_nat k.
  Definition ppolar_phase (Wt : Z) (p : nat) : Z := (Z.of_nat p) mod (Ft Wt).
  Definition ppolar_pt (Wr Wt : Z) (k p : nat) : pt :=
    (ppolar_rad Wr k, ppolar_phase Wt p).

  Lemma ppolar_phase_range :
    forall (Wt : Z) (p : nat),
      2 <= Wt ->
      is_phase_code Wt (ppolar_phase Wt p).
  Proof.
    intros Wt p HWt.
    unfold is_phase_code, ppolar_phase.
    apply Z.mod_pos_bound.
    unfold Ft; apply Z.pow_pos_nonneg; lia.
  Qed.

  Theorem ppolar_is_exterior :
    forall (Wr Wt : Z) (k p : nat),
      3 <= Wr -> 2 <= Wt ->
      0 <= Z.of_nat k < Hr Wr - 2 ->
      is_cyl_exterior Wr Wt (ppolar_pt Wr Wt k p) /\
      is_cyl_finite Wr Wt (ppolar_pt Wr Wt k p) /\
      is_cyl_code Wr Wt (ppolar_pt Wr Wt k p).
  Proof.
    intros Wr Wt k p HWr HWt Hk.
    pose proof (Fr_is_full_Hr Wr HWr) as Hfr.
    pose proof (ppolar_phase_range Wt p HWt) as Hph.
    assert (Hrad_ext : is_rad_exterior Wr (ppolar_rad Wr k)).
    { unfold is_rad_exterior, is_finite_pos, ppolar_rad, full.
      pose proof (Hr_ge_4 Wr HWr); lia. }
    assert (Hrad_fin : is_rad_finite Wr (ppolar_rad Wr k)).
    { unfold is_rad_finite, is_finite_line. right; exact Hrad_ext. }
    assert (Hrad_code : is_rad_code Wr (ppolar_rad Wr k)).
    { unfold is_rad_code, ppolar_rad; unfold full in Hfr; lia. }
    exact (conj (conj Hrad_ext Hph)
                (conj (conj Hrad_fin Hph)
                      (conj Hrad_code Hph))).
  Qed.

  Theorem ppolar_rad_mirror_is_disk :
    forall (Wr Wt : Z) (k p : nat),
      3 <= Wr -> 2 <= Wt ->
      0 <= Z.of_nat k < Hr Wr - 2 ->
      is_cyl_disk Wr Wt (cyl_not_rad Wr (ppolar_pt Wr Wt k p)) /\
      cyl_not_rad Wr (cyl_not_rad Wr (ppolar_pt Wr Wt k p)) = ppolar_pt Wr Wt k p.
  Proof.
    intros Wr Wt k p HWr HWt Hk.
    pose proof (Fr_is_full_Hr Wr HWr) as Hfr; unfold Fr, full in Hfr.
    pose proof (Hr_ge_4 Wr HWr) as Hr4.
    pose proof (ppolar_phase_range Wt p HWt) as Hph.
    split.
    - unfold is_cyl_disk, cyl_not_rad, is_rad_disk, is_finite_neg, not_sign; simpl.
      split; [| exact Hph].
      rewrite sbp_not_is_complement by (unfold ppolar_rad; lia).
      unfold ppolar_rad; lia.
    - unfold cyl_not_rad, not_sign, ppolar_pt; simpl.
      f_equal.
      apply sbp_not_involutive.
  Qed.

  Theorem ppolar_recip_is_disk_and_inv :
    forall (Wr Wt : Z) (k p : nat),
      3 <= Wr -> 2 <= Wt ->
      0 <= Z.of_nat k < Hr Wr - 2 ->
      is_cyl_disk Wr Wt (cyl_not_recip Wr Wt (ppolar_pt Wr Wt k p)) /\
      cyl_not_recip Wr Wt (cyl_not_recip Wr Wt (ppolar_pt Wr Wt k p)) = ppolar_pt Wr Wt k p.
  Proof.
    intros Wr Wt k p HWr HWt Hk.
    pose proof (Fr_is_full_Hr Wr HWr) as Hfr; unfold Fr, full in Hfr.
    pose proof (Hr_ge_4 Wr HWr) as Hr4.
    pose proof (ppolar_phase_range Wt p HWt) as Hph.
    unfold is_phase_code in Hph.
    split.
    - unfold is_cyl_disk, cyl_not_recip, is_rad_disk, is_finite_neg, not_sign; simpl.
      split.
      + rewrite sbp_not_is_complement by (unfold ppolar_rad; lia).
        unfold ppolar_rad; lia.
      + unfold is_phase_code.
        rewrite sbp_not_is_complement by (unfold Ft in *; lia).
        unfold Ft in *; lia.
    - unfold cyl_not_recip, not_sign, ppolar_pt; simpl.
      f_equal; apply sbp_not_involutive.
  Qed.

  Theorem ppolar_odd_prime_phase_odd :
    forall (Wt : Z) (p : nat),
      2 <= Wt ->
      Z.odd (Z.of_nat p) = true ->
      Z.odd (ppolar_phase Wt p) = true.
  Proof.
    intros Wt p HWt Hodd.
    unfold ppolar_phase.
    assert (HFt_pos : 0 < Ft Wt) by (unfold Ft; apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_mod (Z.of_nat p) (Ft Wt) ltac:(lia)) as Hdm.
    assert (HFt_even : Ft Wt = 2 * Ht Wt) by exact (Ft_is_2Ht Wt HWt).
    rewrite Hdm in Hodd at 1.
    rewrite Z.odd_add, Z.odd_mul in Hodd.
    assert (HFt_odd : Z.odd (Ft Wt) = false)
      by (rewrite HFt_even, Z.odd_mul; reflexivity).
    rewrite HFt_odd in Hodd; simpl in Hodd; exact Hodd.
  Qed.

End DiscretePrimePolar.

(** ========================================================================= *)
(** 2. PRIME GRAY POLAR CYLINDER (ON P00K_GrayPolarCylinder)                  *)
(** ========================================================================= *)

Section PrimeGrayPolar.
  Open Scope Z_scope.

  Definition ppolar_gray (Wr Wt : Z) (k p : nat) : pt :=
    cyl_gray_encode (ppolar_pt Wr Wt k p).

  Theorem ppolar_gray_roundtrip_and_2bit_recip :
    forall (Wr_n Wt_n k p : nat),
      let Wr := Z.of_nat Wr_n in
      let Wt := Z.of_nat Wt_n in
      3 <= Wr -> 2 <= Wt ->
      0 <= Z.of_nat k < Hr Wr - 2 ->
      cyl_gray_decode Wr_n Wt_n (ppolar_gray Wr Wt k p) = ppolar_pt Wr Wt k p /\
      Z.lxor (2 ^ (Wr + Wt - 1) + 2 ^ (Wt - 1)) (pack_polar Wt (ppolar_gray Wr Wt k p)) =
        pack_polar Wt (cyl_gray_encode (cyl_not_recip Wr Wt (ppolar_pt Wr Wt k p))) /\
      Z.lxor (pack_polar Wt (ppolar_gray Wr Wt k p))
             (pack_polar Wt (gcyl_rad Wr_n (ppolar_gray Wr Wt k p))) =
        2 ^ (Wr + Wt - 1).
  Proof.
    intros Wr_n Wt_n k p Wr Wt HWr HWt Hk.
    destruct (ppolar_is_exterior Wr Wt k p HWr HWt Hk) as [_ [_ Hcode]].
    split.
    - unfold ppolar_gray.
      exact (cyl_gray_decode_encode Wr_n Wt_n (ppolar_pt Wr Wt k p) Hcode).
    - split.
      + unfold ppolar_gray.
        exact (P00K_GrayPolarCylinderCore.packed_gray_recip_is_2bit_xor
                 Wr_n Wt_n HWr HWt (ppolar_pt Wr Wt k p) Hcode).
      + unfold ppolar_gray.
        exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2
                 (gcyl_radial_mirror_intercept_bounds Wr_n Wt_n HWr HWt
                    (ppolar_pt Wr Wt k p) Hcode))))))).
  Qed.

End PrimeGrayPolar.

(** ========================================================================= *)
(** 3. CONTINUOUS PRIME POLAR COORDINATES (ON P02b_PrimePositionCylinder)     *)
(** ========================================================================= *)

Section ContinuousPrimePolar.
  Open Scope R_scope.

  Definition pp_polar_re (lnB : R) (p : nat) (theta : R) : R :=
    exp (bvcyl_inv_rho (pp_cyl lnB p)) * cos theta.

  Definition pp_polar_im (lnB : R) (p : nat) (theta : R) : R :=
    exp (bvcyl_inv_rho (pp_cyl lnB p)) * sin theta.

  Theorem pp_polar_exact_norm_mul_and_rebase :
    forall (lnB1 lnB2 : R) (p q : nat) (t1 t2 : R),
      lnB1 <> 0 -> lnB2 <> 0 ->
      (1 <= p)%nat -> (1 <= q)%nat ->
      pp_polar_re lnB1 p t1 = INR p * cos t1 /\
      pp_polar_im lnB1 p t1 = INR p * sin t1 /\
      pp_polar_re lnB1 p t1 ^ 2 + pp_polar_im lnB1 p t1 ^ 2 = INR p ^ 2 /\
      pp_polar_re lnB2 p t1 = pp_polar_re lnB1 p t1 /\
      pp_polar_im lnB2 p t1 = pp_polar_im lnB1 p t1 /\
      pp_polar_re lnB1 (p * q) (t1 + t2) =
        pp_polar_re lnB1 p t1 * pp_polar_re lnB1 q t2 -
        pp_polar_im lnB1 p t1 * pp_polar_im lnB1 q t2 /\
      pp_polar_im lnB1 (p * q) (t1 + t2) =
        pp_polar_re lnB1 p t1 * pp_polar_im lnB1 q t2 +
        pp_polar_im lnB1 p t1 * pp_polar_re lnB1 q t2.
  Proof.
    intros lnB1 lnB2 p q t1 t2 H1 H2 Hp Hq.
    assert (Hp_pos : 0 < INR p) by (apply lt_0_INR; lia).
    assert (Hq_pos : 0 < INR q) by (apply lt_0_INR; lia).
    assert (Hpq_pos : 0 < INR (p * q)) by (apply lt_0_INR; nia).
    assert (Hre : forall lnB n, lnB <> 0 -> (1 <= n)%nat ->
              pp_polar_re lnB n t1 = INR n * cos t1).
    { intros lnB n Hln Hn; unfold pp_polar_re.
      rewrite (pp_inv_rho_eq_ln lnB n Hln), exp_ln by (apply lt_0_INR; lia); reflexivity. }
    assert (Him : forall lnB n, lnB <> 0 -> (1 <= n)%nat ->
              pp_polar_im lnB n t1 = INR n * sin t1).
    { intros lnB n Hln Hn; unfold pp_polar_im.
      rewrite (pp_inv_rho_eq_ln lnB n Hln), exp_ln by (apply lt_0_INR; lia); reflexivity. }
    assert (Hre_p1 : pp_polar_re lnB1 p t1 = INR p * cos t1) by exact (Hre lnB1 p H1 Hp).
    assert (Him_p1 : pp_polar_im lnB1 p t1 = INR p * sin t1) by exact (Him lnB1 p H1 Hp).
    assert (Hre_q1 : pp_polar_re lnB1 q t2 = INR q * cos t2).
    { unfold pp_polar_re.
      rewrite (pp_inv_rho_eq_ln lnB1 q H1), exp_ln by exact Hq_pos; reflexivity. }
    assert (Him_q1 : pp_polar_im lnB1 q t2 = INR q * sin t2).
    { unfold pp_polar_im.
      rewrite (pp_inv_rho_eq_ln lnB1 q H1), exp_ln by exact Hq_pos; reflexivity. }
    split; [exact Hre_p1 |].
    split; [exact Him_p1 |].
    split.
    - rewrite Hre_p1, Him_p1.
      pose proof (sin2_cos2 t1) as Hsc; unfold Rsqr in Hsc; nra.
    - split.
      + rewrite (Hre lnB2 p H2 Hp), Hre_p1; reflexivity.
      + split.
        * rewrite (Him lnB2 p H2 Hp), Him_p1; reflexivity.
        * split.
          -- unfold pp_polar_re at 1.
             rewrite (pp_inv_rho_eq_ln lnB1 (p * q) H1), exp_ln by exact Hpq_pos.
             rewrite mult_INR, cos_plus, Hre_p1, Him_p1, Hre_q1, Him_q1; ring.
          -- unfold pp_polar_im at 1.
             rewrite (pp_inv_rho_eq_ln lnB1 (p * q) H1), exp_ln by exact Hpq_pos.
             rewrite mult_INR, sin_plus, Hre_p1, Him_p1, Hre_q1, Him_q1; ring.
  Qed.

End ContinuousPrimePolar.
