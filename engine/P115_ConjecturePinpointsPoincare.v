(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P115_ConjecturePinpointsPoincare.v — Universal Poincare Ricci-Flow
 *   Equivalence, Defect-Dominance Transport, and Contraction Closures Across
 *   P115 / P115a / P115b / P115c
 *
 *  Part of the P115 minimal unproven-surface pinpoint ledger:
 *    - Unconditional equivalence between [P03e] polyhedron feasibility and
 *      Poincare discrete Ricci-flow contraction ([universal_poincare_polyhedron_pinch]).
 *    - Defect-dominance substitution ([ricci_pinpoint_substitute]).
 *    - Closing the Poincare contraction half across ABC, Roth, Class Groups,
 *      Lang-Silverman, BMY, height ceilings, and slope polyhedra.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith List Reals Rpower Lra.
From SBP Require Import P03e_HalfSpacePolyhedron
                        P87ad_HilbertPolyaSpectral
                        P109_ABC
                        P110_Roth
                        P115a_ArithmeticPinpoints
                        P115b_HigherAGPinpoints
                        P115c_VariantPinpoints
                        P115_ConjecturePinpointsDiophantine.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. UNIVERSAL POINCARE RICCI-FLOW EQUIVALENCE FOR EVERY P03e PINPOINT      *)
(** ========================================================================= *)

(** Every [P03e] polyhedron pinpoint across [P108]-[P116b] is unconditionally
    equivalent to the existence of a Poincare discrete Ricci-flow contraction
    pinching its half-space violation defects to 0. *)
Theorem universal_poincare_polyhedron_pinch :
  forall H pt,
  in_polyhedron H pt <->
  exists c R0, polyhedron_ricci_contracted c R0 H pt.
Proof.
  exact in_polyhedron_iff_exists_ricci_contraction.
Qed.

(** Universal Pinpoint Substitution / Transport:
    if every half-space defect of [H2] at [pt2] is dominated by [M] times some
    half-space defect of [H1] at [pt1] (with [0 <= M]), then ANY Poincare
    Ricci-flow contraction solving [H1] substitutes directly for [H2] with
    rescaled initial radius [M * R0], discharging [in_polyhedron H2 pt2]. *)
Theorem ricci_pinpoint_substitute :
  forall (c R0 M : R) (H1 H2 : list HalfSpace) (pt1 pt2 : list R),
  0 <= M ->
  polyhedron_ricci_contracted c R0 H1 pt1 ->
  Forall (fun hs2 => exists hs1, In hs1 H1 /\ hs_defect hs2 pt2 <= M * hs_defect hs1 pt1) H2 ->
  polyhedron_ricci_contracted c (M * R0) H2 pt2 /\ in_polyhedron H2 pt2.
Proof.
  intros c R0 M H1 H2 pt1 pt2 HM [Hc0 [Hc1 [HR0 Hall1]]] Hdom.
  assert (Hrc2 : polyhedron_ricci_contracted c (M * R0) H2 pt2).
  { repeat split; try assumption; [nra |].
    induction Hdom as [| hs2 rest [hs1 [Hin Hle]] Hrest IH]; constructor; [| exact IH].
    intro k.
    rewrite Forall_forall in Hall1.
    pose proof (Hall1 hs1 Hin k) as Hk.
    unfold ricci_flow_iter in *.
    apply Rle_trans with (M * hs_defect hs1 pt1); [exact Hle |].
    replace (pow (1 - c) k * (M * R0)) with (M * (pow (1 - c) k * R0)) by ring.
    apply Rmult_le_compat_l; [exact HM | exact Hk]. }
  split; [exact Hrc2 | exact (ricci_flow_pinches_polyhedron c (M * R0) H2 pt2 Hrc2)].
Qed.

(** ========================================================================= *)
(** 2. CLOSING THE POINCARE CONTRACTION HALF ACROSS ALL P115 / a / b / c      *)
(** ========================================================================= *)

Theorem abc_poincare_sub_discharges_abc :
  (forall eps : R, 0 < eps ->
     exists K : R, 0 < K /\
       forall a b c : nat, abc_triple a b c ->
         exists c_r R0 u_a u_b,
           polyhedron_ricci_contracted c_r R0 (abc_polyhedron_3 K eps a b c) [u_a; u_b]) ->
  abc_conjecture.
Proof.
  intros Hrc. apply (proj1 abc_pinpoint_iff_abc_conjecture).
  intros eps Heps. destruct (Hrc eps Heps) as [K [HK Htr]].
  exists K. split; [exact HK |].
  intros a b c Habc. destruct (Htr a b c Habc) as [c_r [R0 [u_a [u_b Hp]]]].
  exists u_a, u_b. exact (ricci_flow_pinches_polyhedron c_r R0 _ [u_a; u_b] Hp).
Qed.

Theorem roth_poincare_sub_discharges_roth :
  forall alpha : R,
  (forall eps : R, 0 < eps ->
     exists C0 : R, 0 < C0 /\
       forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q ->
         exists c_r R0 u_err u_q,
           polyhedron_ricci_contracted c_r R0 (roth_polyhedron_2 alpha p q C0 eps) [u_err; u_q]) ->
  roth_statement alpha.
Proof.
  intros alpha Hrc. apply (proj1 (roth_pinpoint_iff_roth_statement alpha)).
  intros eps Heps. destruct (Hrc eps Heps) as [C0 [HC Hpq]].
  exists C0. split; [exact HC |].
  intros p q Hq Hne. destruct (Hpq p q Hq Hne) as [c_r [R0 [u_err [u_q Hp]]]].
  exists u_err, u_q. exact (ricci_flow_pinches_polyhedron c_r R0 _ [u_err; u_q] Hp).
Qed.

Theorem class_groups_poincare_sub_discharges_bound :
  forall hR_of D_of,
  (forall eps : R, 0 < eps ->
     exists C0 : R, 0 < C0 /\
       forall k : nat, 0 < hR_of k -> 1 <= D_of k ->
         exists c_r R0 u_hR u_D,
           polyhedron_ricci_contracted c_r R0
             (brauer_siegel_polyhedron (hR_of k) (D_of k) C0 eps) [u_hR; u_D]) ->
  forall eps : R, 0 < eps ->
    exists C0 : R, 0 < C0 /\
      forall k : nat, 0 < hR_of k -> 1 <= D_of k ->
        hR_of k <= C0 * Rpower (D_of k) (1 / 2 + eps).
Proof.
  intros hR_of D_of Hrc.
  apply (proj1 (class_groups_pinpoint_iff_bound hR_of D_of)).
  intros eps Heps. destruct (Hrc eps Heps) as [C0 [HC Hk]].
  exists C0. split; [exact HC |].
  intros k H1 H2. destruct (Hk k H1 H2) as [c_r [R0 [u_hR [u_D Hp]]]].
  exists u_hR, u_D. exact (ricci_flow_pinches_polyhedron c_r R0 _ [u_hR; u_D] Hp).
Qed.

Theorem lang_silverman_poincare_sub_discharges_lower :
  forall (is_non_tors : nat -> nat -> Prop) h_hat Delta,
  (exists c c2 : R, 0 < c /\
     forall E P : nat, is_non_tors E P ->
       exists c_r R0 u_h u_D,
         polyhedron_ricci_contracted c_r R0
           (lang_silverman_polyhedron (h_hat E P) (Delta E) c c2) [u_h; u_D]) ->
  exists c c2 : R, 0 < c /\
    forall E P : nat, is_non_tors E P -> c * ln (Delta E) + c2 <= h_hat E P.
Proof.
  intros is_non_tors h_hat Delta Hrc.
  apply (proj1 (lang_silverman_pinpoint_iff_height_lower is_non_tors h_hat Delta)).
  destruct Hrc as [c [c2 [Hc HP]]].
  exists c, c2. split; [exact Hc |].
  intros E P Hnt. destruct (HP E P Hnt) as [c_r [R0 [u_h [u_D Hp]]]].
  exists u_h, u_D. exact (ricci_flow_pinches_polyhedron c_r R0 _ [u_h; u_D] Hp).
Qed.

Theorem bmy_poincare_sub_discharges_chern_ineq :
  forall (is_gt : nat -> Prop) c1_sq c2,
  (forall S : nat, is_gt S ->
     exists c_r R0 u_1 u_2,
       polyhedron_ricci_contracted c_r R0 (bmy_chern_polyhedron (c1_sq S) (c2 S)) [u_1; u_2]) ->
  forall S : nat, is_gt S -> c1_sq S <= 3 * c2 S.
Proof.
  intros is_gt c1_sq c2 Hrc.
  apply (proj1 (bmy_pinpoint_iff_inequality is_gt c1_sq c2)).
  intros S HS. destruct (Hrc S HS) as [c_r [R0 [u_1 [u_2 Hp]]]].
  exists u_1, u_2. exact (ricci_flow_pinches_polyhedron c_r R0 _ [u_1; u_2] Hp).
Qed.

(** Covers Bombieri-Lang Heights, Effective Faltings, and Zilber-Pink Heights. *)
Theorem height_ceiling_poincare_sub_discharges_bound :
  forall hP B c_r R0 u : R,
  polyhedron_ricci_contracted c_r R0 (height_ceiling_polyhedron hP B) [u] ->
  hP <= B.
Proof.
  intros hP B c_r R0 u Hrc.
  apply (proj1 (height_ceiling_polyhedron_feasible_iff hP B)).
  exists u. exact (ricci_flow_pinches_polyhedron c_r R0 _ [u] Hrc).
Qed.

(** Covers all 12 P115c variants (Vojta, ABC Fields/Relative, Ridout, Subspace,
    Erdos-Szemeredi, Szpiro Sharp, Uniform/Sharp/Plane-Curve Mordell). *)
Theorem slope_polyhedron_2_poincare_sub_discharges_bound :
  forall y x m b c_r R0 u_y u_x : R,
  0 <= m ->
  polyhedron_ricci_contracted c_r R0 (slope_polyhedron_2 y x m b) [u_y; u_x] ->
  y <= m * x + b.
Proof.
  intros y x m b c_r R0 u_y u_x Hm Hrc.
  apply (proj1 (slope_polyhedron_2_feasible_iff y x m b Hm)).
  exists u_y, u_x. exact (ricci_flow_pinches_polyhedron c_r R0 _ [u_y; u_x] Hrc).
Qed.
