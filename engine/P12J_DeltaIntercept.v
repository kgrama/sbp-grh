(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12J_DeltaIntercept.v — where the delta line meets the sign mirror plane.

    The plane (P00H) has the product's line across and the sum's line up, each
    an SBP16 line, crossing at their sign mirrors. The code n from the
    multiplicative mirror is the point

      across   one + n
      up       its distance from the sign mirror after the switch,
               GAP + n + delta n

      intercept   n = - GAP: the product's code is on its sign-mirror flank
                  and its own distance is 0. The height there is delta alone.
                  On the continuous line it is G / e, for every base
      other axis  never met: the height is G geo d, above 0 for every d
      negation    the sum's side is NOT on the line up, so the two sides meet
                  the product's sign mirror at two heights, one the NOT of the
                  other

    The heights in codes are proved between the flank and 1.0; their rounding
    is measured, not proved.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Lra ZArith Lia.
From SBP Require Import P00_NumberLine P00F_TwoReadings P00H_SignMirrorPlane
                        P12A_RebaseAccWord P12B_RebaseGemmWord P12F1_BaseDeltaLine.

(** ** 1. On the continuous line *)

Open Scope R_scope.

Section Line.
Variables Q lnB G : R.
Hypothesis HQ : 0 < Q.
Hypothesis HB : 0 < lnB.
Hypothesis HG : 0 < G.

(** The code's own distance is 0 at one position only. *)
Theorem intercept_at : forall d, G + G * off Q lnB d = 0 <-> d = - (Q / lnB).
Proof.
  intros d. unfold off. split; intros H.
  - assert (E : lnB * d / Q = -1).
    { apply (Rmult_eq_reg_l G); [| lra]. lra. }
    replace d with (lnB * d / Q * (Q / lnB)) by (field; lra). rewrite E. ring.
  - subst d. field. lra.
Qed.

(** The height there is delta alone, 1 / e of the gap. No base is in it. *)
Theorem intercept_height :
  G * rdelta Q lnB (- (Q / lnB)) = G * exp (-1) /\
  G * geo Q lnB (- (Q / lnB)) = G * exp (-1).
Proof.
  assert (E : lnB * - (Q / lnB) / Q = -1) by (field; lra).
  unfold rdelta, geo, off. rewrite E. split; ring.
Qed.

(** The sum's sign mirror is never met. *)
Theorem height_positive : forall d, 0 < G * geo Q lnB d.
Proof. intros d. apply Rmult_lt_0_compat; [exact HG | apply exp_pos]. Qed.
End Line.

(** ** 2. In codes *)

Open Scope Z_scope.

Definition height (n : Z) : Z := GAP + n + delta n.
Definition dpoint (n : Z) : pt := (fone sbp16 + n, fmsb sbp16 + height n).

(** Half of SBP16: both lines of the plane. *)
Definition H16 : Z := fmsb sbp16.

Theorem intercept_only : forall n, height n = delta n <-> n = - GAP.
Proof. intros n. unfold height. lia. Qed.

(** The point: across, the flank of the product's sign mirror; up, delta. *)
Theorem intercept_point :
  dpoint (- GAP) = (c_smallest_pos H16, fmsb sbp16 + delta (- GAP)).
Proof.
  unfold dpoint. rewrite (proj2 (intercept_only (- GAP)) eq_refl).
  f_equal.
Qed.

(** From the intercept to the multiplicative mirror the line is in the
    quadrant ++ ; the other side of the sum is in +- , by NOT. *)
Theorem line_quadrants : forall n, 0 < n <= GAP ->
  quad_pp H16 H16 (dpoint (- n)) /\
  quad_pn H16 H16 (plane_not_y 16 (dpoint (- n))).
Proof.
  intros n H. pose proof (delta_dn_bound n H) as B.
  assert (G : GAP = 16384) by reflexivity.
  assert (M : fmsb sbp16 = 32768) by reflexivity.
  assert (O : fone sbp16 = 49152) by reflexivity.
  unfold quad_pp, quad_pn, plane_not_y, dpoint, height, H16.
  cbn [fst snd]. rewrite sbp_not_is_complement by (change (2 ^ 16) with 65536; lia).
  change (2 ^ 16) with 65536.
  unfold is_finite_pos, is_finite_neg, full. repeat split; lia.
Qed.

(** The two sides at the intercept: heights that are NOT of each other, the
    same distance from the sum's sign mirror. *)
Theorem intercept_sides :
  disp2 H16 (snd (plane_not_y 16 (dpoint (- GAP)))) = - disp2 H16 (snd (dpoint (- GAP))).
Proof.
  assert (G : GAP = 16384) by reflexivity.
  assert (M : fmsb sbp16 = 32768) by reflexivity.
  pose proof (delta_dn_bound GAP ltac:(lia)) as B.
  rewrite intercept_point. unfold plane_not_y, H16, disp2, full. cbn [fst snd].
  rewrite sbp_not_is_complement by (change (2 ^ 16) with 65536; lia).
  change (2 ^ 16) with 65536. lia.
Qed.
