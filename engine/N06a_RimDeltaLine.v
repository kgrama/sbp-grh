(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N06a_RimDeltaLine.v — Pure 1D Rim-Open Punctured Line & Continuous Delta Line.

    Standalone 1D number-line foundation (strictly 1D; ZERO 2D/cylinder/ML imports),
    shared by both the [P12*] rebase/quantization stack and the [P108*] Riemann/GRH
    stack:

      1. 1D Rim-Open Punctured Unit Line ([1 > w > -1; w <> 0]):
           - Open interval [in_rim_interval w := -1 < w < 1]
           - Punctured interior [in_rim_open w := -1 < w < 1 /\ w <> 0]
           - Rim boundary [on_rim w := w = 1 \/ w = -1]
           - Sign-mirror negation [rim_neg w := -w] (fixing off-line sentinel [0])
           - Exact 1D chart [unit_to_rim u := 2 * u - 1] <-> [rim_to_unit w := (w + 1) / 2]
             sending [u_sign_mirror = 1/2 |-> 0], [u = 0, 1 |-> -1, +1],
             [u_not_sign u |-> - (unit_to_rim u)], and every discrete W-bit SBP code
             [embed_u W c] strictly into [in_rim_open] ([1 > w > -1 /\ w <> 0]).
           - 1D top-normalization [rim_normalize_top] / [rim_normalize_open]:
             dividing any 1D point [x] by a positive envelope [M >= |x|] places
             extremal points [|x| = M] on [on_rim], [x = 0] on the off-line sentinel [0],
             and every strictly interior nonzero point [0 < |x| < M] in [in_rim_open].

      2. 1D Continuous Delta Line & Rebase-Scale Switch:
           - [rdelta Q lnB d := geo Q lnB d - 1 - off Q lnB d]
           - Exact switch [delta_switch], nonnegativity [delta_nonneg],
             uniqueness at the mirror [delta_zero_iff], multiplicative law [delta_mul],
             doubling law [delta_double], halving [halving], mirror-side excess
             [delta_sides] (strictly positive on [in_rim_open]), base-code switch
             [base_is_switch], [base_delta_pos], and base ratio [base_ratio].

    Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Lra ZArith Lia.
From SBP Require Import N01_SignMirrorLine N05_ContinuousLine N06_RebaseLine
                        P00F_TwoReadings.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. 1D RIM-OPEN PUNCTURED UNIT LINE (1 > w > -1; w <> 0)                   *)
(** ========================================================================= *)

Definition in_rim_interval (w : R) : Prop := - 1 < w < 1.

Definition in_rim_open (w : R) : Prop := - 1 < w < 1 /\ w <> 0.

Definition on_rim (w : R) : Prop := w = 1 \/ w = - 1.

Definition rim_neg (w : R) : R := - w.

Definition unit_to_rim (u : R) : R := 2 * u - 1.

Definition rim_to_unit (w : R) : R := (w + 1) / 2.

Theorem rim_to_unit_inv : forall w : R,
  unit_to_rim (rim_to_unit w) = w.
Proof. intros w. unfold unit_to_rim, rim_to_unit. field. Qed.

Theorem unit_to_rim_inv : forall u : R,
  rim_to_unit (unit_to_rim u) = u.
Proof. intros u. unfold unit_to_rim, rim_to_unit. field. Qed.

Theorem rim_neg_involutive : forall w : R,
  rim_neg (rim_neg w) = w.
Proof. intros w. unfold rim_neg. ring. Qed.

Theorem rim_neg_fixpoint : forall w : R,
  rim_neg w = w <-> w = 0.
Proof. intros w. unfold rim_neg. lra. Qed.

Theorem unit_to_rim_in_interval_iff : forall u : R,
  in_unit_open u <-> in_rim_interval (unit_to_rim u).
Proof.
  intros u. unfold in_unit_open, in_rim_interval, unit_to_rim. lra.
Qed.

Theorem unit_to_rim_mirror_zero :
  unit_to_rim u_sign_mirror = 0 /\
  (forall u : R, unit_to_rim u = 0 <-> u = u_sign_mirror).
Proof.
  unfold unit_to_rim, u_sign_mirror. split; [field | intros u; lra].
Qed.

Theorem unit_to_rim_open_iff : forall u : R,
  (in_unit_open u /\ u <> u_sign_mirror) <-> in_rim_open (unit_to_rim u).
Proof.
  intros u. unfold in_unit_open, in_rim_open, unit_to_rim, u_sign_mirror. lra.
Qed.

Theorem unit_to_rim_not_sign : forall u : R,
  unit_to_rim (u_not_sign u) = rim_neg (unit_to_rim u).
Proof.
  intros u. unfold unit_to_rim, u_not_sign, rim_neg. ring.
Qed.

Theorem unit_to_rim_boundaries :
  unit_to_rim 1 = 1 /\ unit_to_rim 0 = - 1 /\
  on_rim (unit_to_rim 1) /\ on_rim (unit_to_rim 0).
Proof.
  unfold unit_to_rim, on_rim. repeat split; lra.
Qed.

Theorem rim_interval_neg_closed : forall w : R,
  in_rim_interval w <-> in_rim_interval (rim_neg w).
Proof. intros w. unfold in_rim_interval, rim_neg. lra. Qed.

Theorem rim_open_neg_closed : forall w : R,
  in_rim_open w <-> in_rim_open (rim_neg w).
Proof. intros w. unfold in_rim_open, rim_neg. lra. Qed.

Theorem rim_interval_partition : forall w : R,
  in_rim_interval w -> w = 0 \/ in_rim_open w.
Proof.
  intros w Hw. destruct (Req_dec w 0) as [-> | Hne]; [left; reflexivity | right; exact (conj Hw Hne)].
Qed.

Theorem rim_open_sides : forall w : R,
  in_rim_open w <-> (0 < w < 1 \/ - 1 < w < 0).
Proof. intros w. unfold in_rim_open. lra. Qed.

Theorem unit_to_rim_abs_eq : forall u : R,
  Rabs (unit_to_rim u) = 2 * Rabs (u - u_sign_mirror).
Proof.
  intros u. unfold unit_to_rim, u_sign_mirror.
  replace (2 * u - 1) with (2 * (u - 1 / 2)) by field.
  rewrite Rabs_mult, Rabs_pos_eq by lra. reflexivity.
Qed.

(** 1D top-normalization: dividing [x] by a positive envelope [M >= |x|] puts
    maximal entries on the rim [±1], [0] on the off-line sentinel [0], and
    every strictly interior nonzero entry into [in_rim_open] ([1 > w > -1 /\ w <> 0]). *)
Theorem rim_normalize_top : forall M x : R,
  0 < M ->
  (on_rim (x / M) <-> Rabs x = M).
Proof.
  intros M x HM. unfold on_rim. split.
  - intros [H1 | Hm1].
    + assert (Hx : x = M).
      { apply Rmult_eq_reg_r with (/ M); [| apply Rinv_neq_0_compat; lra].
        rewrite Rinv_r by lra. exact H1. }
      rewrite Hx, Rabs_pos_eq by lra. reflexivity.
    + assert (Hx : x = - M).
      { apply Rmult_eq_reg_r with (/ M); [| apply Rinv_neq_0_compat; lra].
        replace (- M * / M) with (- (M * / M)) by ring.
        rewrite Rinv_r by lra. exact Hm1. }
      rewrite Hx, Rabs_Ropp, Rabs_pos_eq by lra. reflexivity.
  - intros Hax. unfold Rabs in Hax. destruct (Rcase_abs x).
    + right. replace x with (- M) by lra. field. lra.
    + left. rewrite Hax. field. lra.
Qed.

Theorem rim_normalize_open : forall M x : R,
  0 < M ->
  (in_rim_open (x / M) <-> 0 < Rabs x /\ Rabs x < M).
Proof.
  intros M x HM.
  assert (Hinv : 0 < / M) by (apply Rinv_0_lt_compat; exact HM).
  unfold in_rim_open. split.
  - intros [[Hlo Hhi] Hne].
    assert (Hxne : x <> 0).
    { intros ->. apply Hne. unfold Rdiv. ring. }
    split; [apply Rabs_pos_lt; exact Hxne |].
    apply Rabs_def1.
    + apply Rmult_lt_reg_r with (/ M); [exact Hinv | rewrite Rinv_r by lra; exact Hhi].
    + apply Rmult_lt_reg_r with (/ M); [exact Hinv |].
      replace (- M * / M) with (- (M * / M)) by ring.
      rewrite Rinv_r by lra. exact Hlo.
  - intros [Hpos Hlt].
    assert (Hxne : x <> 0) by (intros ->; rewrite Rabs_R0 in Hpos; lra).
    destruct (Rabs_def2 x M Hlt) as [Hhi Hlo].
    split; [split |].
    + unfold Rdiv.
      replace (- 1) with (- M * / M) by (field; lra).
      apply Rmult_lt_compat_r; [exact Hinv | exact Hlo].
    + unfold Rdiv.
      replace 1 with (M * / M) by (field; lra).
      apply Rmult_lt_compat_r; [exact Hinv | exact Hhi].
    + unfold Rdiv. apply Rmult_integral_contrapositive_currified; [exact Hxne | apply Rinv_neq_0_compat; lra].
Qed.

(** Every discrete W-bit SBP code [0 <= c < 2^W] embeds strictly into the
    1D punctured rim-open line [1 > w > -1 /\ w <> 0], with bitwise [not_sign W]
    intertwining with [rim_neg]. *)
Theorem embed_u_in_rim_open : forall W c : Z,
  (2 <= W)%Z -> (0 <= c < 2 ^ W)%Z ->
  in_rim_open (unit_to_rim (embed_u W c)) /\
  unit_to_rim (embed_u W (not_sign W c)) = rim_neg (unit_to_rim (embed_u W c)).
Proof.
  intros W c HW Hc.
  pose proof (embed_u_in_open W c ltac:(lia) Hc) as Hu.
  pose proof (embed_u_avoids_sign_mirror W c ltac:(lia)) as Hnm.
  split.
  - apply (proj1 (unit_to_rim_open_iff (embed_u W c))). exact (conj Hu Hnm).
  - rewrite embed_u_intertwines_not_sign by lia.
    apply unit_to_rim_not_sign.
Qed.

(** ========================================================================= *)
(** 2. 1D CONTINUOUS DELTA LINE & REBASE-SCALE SWITCH                         *)
(** ========================================================================= *)

Section Line.
Variables Q lnB : R.
Hypothesis HQ : 0 < Q.
Hypothesis HB : 0 < lnB.
Let g := geo Q lnB.
Let o := off Q lnB.

Definition rdelta (d : R) : R := geo Q lnB d - 1 - off Q lnB d.

(** The code as it stands, moved by delta, is the value. *)
Theorem delta_switch : forall G d, G + G * o d + G * rdelta d = G * g d.
Proof. intros. unfold rdelta, g, o. ring. Qed.

Theorem delta_nonneg : forall d, 0 <= rdelta d.
Proof. intros d. unfold rdelta. pose proof (reading_gap_nonneg Q lnB d). lra. Qed.

Theorem delta_zero_iff : forall d, rdelta d = 0 <-> d = 0.
Proof.
  intros d. unfold rdelta. split; intros H.
  - destruct (Req_dec d 0) as [E | E]; [exact E |].
    pose proof (readings_agree_only_at_mirror Q lnB HQ HB d E). lra.
  - subst d. pose proof (readings_agree_at_mirror Q lnB HQ). lra.
Qed.

(** A product adds positions; its delta is the two deltas and the product of
    the two switches. *)
Theorem delta_mul : forall a b,
  rdelta (a + b) = rdelta a + rdelta b + (g a - 1) * (g b - 1).
Proof.
  intros a b. unfold rdelta, g. rewrite geo_add_is_product by exact HQ.
  rewrite off_add_is_sum by exact HQ. ring.
Qed.

(** One position twice: the switch past the gap, G (geo d - 1), doubles and
    adds its square over the gap. *)
Theorem delta_double : forall G d, 0 < G ->
  let h x := G * o x + G * rdelta x in h (2 * d) = 2 * h d + h d * h d / G.
Proof.
  intros G d HG. cbv zeta. unfold rdelta, o. replace (2 * d) with (d + d) by ring.
  rewrite geo_add_is_product by exact HQ. field. lra.
Qed.

(** h codes that read 2: h codes down is half the distance. *)
Theorem halving : forall h d, g h = 2 -> g (d - h) = g d / 2.
Proof. intros h d H. unfold g in *. rewrite geo_sub_is_quotient, H by exact HQ. reflexivity. Qed.

(** The two sides of the mirror. *)
Theorem delta_sides : forall d, rdelta d + rdelta (- d) = (g d - 1) * (1 - g (- d)).
Proof.
  intros d. pose proof (delta_mul d (- d)) as M. replace (d + - d) with 0 in M by ring.
  rewrite (proj2 (delta_zero_iff 0) eq_refl) in M. lra.
Qed.

(** Mirror-pair delta excess is strictly positive off the mirror (e.g. on [in_rim_open]). *)
Theorem delta_sides_pos_of_nonzero : forall d,
  d <> 0 -> 0 < rdelta d + rdelta (- d).
Proof.
  intros d Hd.
  pose proof (delta_nonneg d) as H1.
  pose proof (delta_nonneg (- d)) as H2.
  destruct (Rle_lt_or_eq_dec _ _ H1) as [Hlt | Heq]; [lra |].
  exfalso. apply Hd. apply (proj1 (delta_zero_iff d)). symmetry. exact Heq.
Qed.
End Line.

(** Unit-scale specialization: [1 + x <= exp x] directly from [delta_nonneg 1 1]. *)
Theorem exp_ge_one_plus : forall x : R,
  1 + x <= exp x.
Proof.
  intros x. pose proof (delta_nonneg 1 1 x) as H.
  unfold rdelta, geo, off in H.
  replace (1 * x / 1) with x in H by field. lra.
Qed.

(** A base of the rebase line: its position, and delta there, is its scale. *)
Section Base.
Variables Qb lnBb : R.
Hypothesis HQ : 0 < Qb.
Hypothesis HB : 0 < lnBb.
Variable Wb : Z.

Definition base_at (beta : Z) : R := IZR (beta - Hb Wb) + / 2.

Theorem base_is_switch : forall G beta,
  G + G * off Qb lnBb (base_at beta) + G * rdelta Qb lnBb (base_at beta)
  = G * rebase_alpha Qb lnBb Wb beta.
Proof. intros. apply delta_switch. Qed.

(** No base code is on the mirror, so none has delta 0. *)
Theorem base_delta_pos : forall beta, 0 < rdelta Qb lnBb (base_at beta).
Proof.
  intros beta. pose proof (delta_nonneg Qb lnBb (base_at beta)) as N.
  destruct (Rle_lt_or_eq_dec _ _ N) as [L | E]; [exact L |]. symmetry in E.
  apply (proj1 (delta_zero_iff Qb lnBb HQ HB _)) in E. unfold base_at in E. exfalso.
  generalize dependent (beta - Hb Wb)%Z. intros z E.
  assert (H : IZR (2 * z + 1) = IZR 0).
  { rewrite plus_IZR, mult_IZR. replace (IZR z) with (- / 2) by lra. field. }
  apply eq_IZR in H. lia.
Qed.

(** From one base to another the distances scale by the reading at the
    difference of the codes. *)
Theorem base_ratio : forall b1 b2,
  rebase_alpha Qb lnBb Wb b1 / rebase_alpha Qb lnBb Wb b2 = geo Qb lnBb (IZR (b1 - b2)).
Proof.
  intros b1 b2. unfold rebase_alpha. rewrite <- geo_sub_is_quotient by exact HQ.
  f_equal. rewrite !minus_IZR. ring.
Qed.
End Base.
