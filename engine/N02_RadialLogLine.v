(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N02_RadialLogLine.v — The 1D Radial Log-Magnitude Number Line L_rho.
    A Wr-bit SBP number line (Wr >= 3, Hr = 2^(Wr-1), Fr = 2^Wr) representing
    positive radial magnitudes |z| > 0 centered at the virtual unit-circle
    mirror |z| = 1 at Hr - 1/2:
      - Sub-unit disk    (2 <= rho <= Hr - 1, MSB = 0): 0 < |z| < 1
      - Super-unit ext   (Hr <= rho <= Fr - 3, MSB = 1): |z| > 1
      - 4 sentinels      (0, 1, Fr - 2, Fr - 1)
      - Unit-circle inversion |z| |-> 1/|z| is carry-free bitwise NOT (`not_sign Wr`).
      - Scalar-to-polar seam `scalar_pos_to_polar_rho` intertwines scalar `not_mult`
        with radial `not_sign`.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Bool.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings
                        N01_SignMirrorLine.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. RADIAL LOG-MAGNITUDE LINE TOPOLOGY                                     *)
(** ========================================================================= *)

Section RadialLineTopology.

  Variable Wr : Z.
  Hypothesis HWr : 3 <= Wr.

  Definition Hr : Z := 2 ^ (Wr - 1).
  Definition Fr : Z := 2 ^ Wr.

  Lemma Hr_ge_4 : 4 <= Hr.
  Proof using HWr.
    unfold Hr. change 4 with (2 ^ 2). apply Z.pow_le_mono_r; lia.
  Qed.

  Lemma Fr_is_full_Hr : Fr = full Hr.
  Proof using HWr.
    unfold Fr, Hr, full.
    replace Wr with (Z.succ (Wr - 1)) at 1 by lia.
    rewrite Z.pow_succ_r by lia. ring.
  Qed.

  Definition is_rad_code     (r : Z) : Prop := 0 <= r < Fr.
  Definition is_rad_finite   (r : Z) : Prop := is_finite_line Hr r.
  Definition is_rad_disk     (r : Z) : Prop := is_finite_neg Hr r.
  Definition is_rad_exterior (r : Z) : Prop := is_finite_pos Hr r.
  Definition is_rad_sentinel (r : Z) : Prop := is_sentinel Hr r.

  Theorem rad_partition : forall r,
    is_rad_code r ->
    is_rad_sentinel r \/ is_rad_disk r \/ is_rad_exterior r.
  Proof.
    intros r Hr_c.
    apply line_partition.
    unfold is_code, is_rad_code in *. pose proof Fr_is_full_Hr. lia.
  Qed.

  Theorem rad_state_accounting :
    0 < Hr - 2 /\ 4 + (Hr - 2) + (Hr - 2) = Fr.
  Proof.
    pose proof Hr_ge_4. pose proof Fr_is_full_Hr. unfold full in *. lia.
  Qed.

  Theorem rad_unit_circle_virtual : forall r,
    disp2 Hr r <> 0 /\ Z.odd (disp2 Hr r) = true.
  Proof.
    intros r. unfold disp2, full.
    assert (Er : 2 * r - (2 * Hr - 1) = 2 * (r - Hr) + 1) by ring.
    rewrite Er. split; [lia | rewrite Z.odd_add, Z.odd_mul; reflexivity].
  Qed.

End RadialLineTopology.

(** ========================================================================= *)
(** 2. RADIAL NOT SYMMETRY, EXACT RECIPROCAL & SCALAR-TO-POLAR SEAM           *)
(** ========================================================================= *)

Section RadialLineSemantics.

  Local Open Scope R_scope.

  Variables Q lnB : R.
  Hypothesis HQ : 0 < Q.

  Variable Wr : Z.
  Hypothesis HWr : (3 <= Wr)%Z.

  Definition cyl_mag (rho : Z) : R :=
    geo Q lnB (IZR (rho - Hr Wr) + / 2).

  Theorem rad_not_exact_reciprocal : forall r,
    (0 <= r < Fr Wr)%Z ->
    cyl_mag (not_sign Wr r) = / cyl_mag r.
  Proof.
    intros r Hr_c. unfold not_sign.
    pose proof (Fr_is_full_Hr Wr HWr) as Hfull. unfold Fr, full in *.
    rewrite (sbp_not_is_complement Wr r) by lia.
    unfold cyl_mag, geo.
    rewrite <- exp_Ropp. f_equal.
    replace (2 ^ Wr - 1 - r - Hr Wr)%Z with (- (r - Hr Wr) - 1)%Z by lia.
    rewrite minus_IZR, opp_IZR. field. lra.
  Qed.

End RadialLineSemantics.

Definition scalar_pos_to_polar_rho (W w : Z) : Z :=
  (w - 2 ^ (W - 2)) mod (2 ^ W).

Theorem scalar_mult_not_becomes_polar_rad_not : forall W w,
  2 <= W -> 2 ^ (W - 1) <= w < 2 ^ W ->
  scalar_pos_to_polar_rho W (not_mult W w) =
    not_sign W (scalar_pos_to_polar_rho W w).
Proof.
  intros W w HW Hw.
  set (Q := 2 ^ (W - 2)).
  set (F := 2 ^ W).
  assert (HQ : 0 < Q) by (unfold Q; apply Z.pow_pos_nonneg; lia).
  assert (HH : 2 ^ (W - 1) = 2 * Q).
  { replace (W - 1) with (Z.succ (W - 2)) by lia.
    rewrite Z.pow_succ_r by lia. unfold Q; ring. }
  assert (HF : F = 4 * Q).
  { unfold F. replace W with ((W - 2) + 2) by lia.
    rewrite Z.pow_add_r by lia. change (2 ^ 2) with 4. unfold Q; ring. }
  set (rho := w - Q).
  assert (Hrho : 0 <= rho < F) by (unfold rho; lia).
  assert (Hw_eq : w = (rho + Q) mod F)
    by (unfold rho; rewrite Z.mod_small by lia; lia).
  unfold scalar_pos_to_polar_rho. fold Q F.
  replace ((w - Q) mod F) with rho
    by (unfold rho; symmetry; apply Z.mod_small; lia).
  rewrite Hw_eq.
  pose proof (quarter_shift_conjugates_not_sign_to_not_mult W rho HW Hrho) as Hconj.
  cbv zeta in Hconj. fold Q F in Hconj.
  rewrite Hconj.
  assert (Hns : 0 <= not_sign W rho < F)
    by (unfold not_sign, F; apply sbp_not_preserves_word_range; unfold F in *; lia).
  assert (Hns_val : not_sign W rho = F - 1 - rho)
    by (unfold not_sign, F; apply sbp_not_is_complement; unfold F in *; lia).
  rewrite (Z.mod_small (not_sign W rho + Q) F) by lia.
  replace (not_sign W rho + Q - Q) with (not_sign W rho) by ring.
  apply Z.mod_small; lia.
Qed.
