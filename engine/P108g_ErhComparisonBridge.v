(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108g_ErhComparisonBridge.v — OpenAI ERH Finite-Comparison Contradiction
 *   Bridge & Quasi-RH 7/8 Symmetric Critical-Strip Confinement.
 *
 *  Ported from OpenAI Lean (`OAI/NumberTheory/ExtendedRiemannHypothesis/`
 *  `Comparison/CriticalLine.lean`) + bilateral mirror bridge on `P87d`/`P108a`.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Lra Classical.
From SBP Require Import N05_ContinuousLine P00R_CylinderEquivalence
                        P85f_ComplexDirichlet
                        P87d_EtaZeroMirror P108a_RiemannStripEta
                        P108e_GrhLayerContracts.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. ABSTRACT ERH FINITE-COMPARISON BRIDGE (Comparison/CriticalLine.lean)   *)
(** ========================================================================= *)

Definition critical_line_eta : Prop :=
  forall s : C, in_critical_strip s -> eta_zero s -> fst s = 1 / 2.

Record ErhComparisonSimple
    (Data : Type)
    (erh_admissible     : Data -> Prop)
    (erh_bounded_excess : Data -> Prop)
    (erh_gain           : Data -> R) : Prop := mk_erh_comparison_simple {
  erh_s_upper :
    (~ critical_line_eta) ->
    exists B : R, forall d : Data, erh_bounded_excess d -> erh_admissible d -> erh_gain d <= B;
  erh_s_lower :
    (~ critical_line_eta) ->
    forall R_bnd : R, exists d : Data, erh_admissible d /\ erh_bounded_excess d /\ R_bnd < erh_gain d
}.

Theorem critical_line_of_comparison :
  forall (Data : Type)
         (erh_admissible erh_bounded_excess : Data -> Prop)
         (erh_gain : Data -> R),
    ErhComparisonSimple Data erh_admissible erh_bounded_excess erh_gain ->
    critical_line_eta.
Proof.
  intros Data erh_admissible erh_bounded_excess erh_gain Hcomp.
  apply NNPP. intro Hfail.
  destruct (erh_s_upper Data erh_admissible erh_bounded_excess erh_gain Hcomp Hfail) as [B Hupper].
  destruct (erh_s_lower Data erh_admissible erh_bounded_excess erh_gain Hcomp Hfail (B + 1))
    as [d [Hadm [Hexc Hlow]]].
  pose proof (Hupper d Hexc Hadm) as Hle.
  lra.
Qed.

Theorem critical_line_implies_sbp_rh :
  critical_line_eta ->
  riemann_hypothesis /\
  (forall zeta_full : C -> C,
     (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
     (forall s, ~ in_critical_strip s ->
        (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
        s <> (1, 0) ->
        ~ c_is_zero (zeta_full s)) ->
     riemann_hypothesis_mathlib_form zeta_full).
Proof.
  intro Hcrit.
  assert (Hrh : riemann_hypothesis).
  { intros s Hs Hz. unfold u_sign_mirror. exact (Hcrit s Hs Hz). }
  split; [exact Hrh |].
  intros zeta_full Hin Hout.
  exact (proj2 (riemann_hypothesis_mathlib_iff_strip zeta_full Hin Hout) Hrh).
Qed.

(** ========================================================================= *)
(** 2. QUASI-RH 7/8 SYMMETRIC STRIP CONFINEMENT BRIDGE                        *)
(** ========================================================================= *)

Theorem quasi_rh_7_8_implies_symmetric_strip_confinement :
  (forall s : C, 7 / 8 < fst s < 1 -> ~ eta_zero s) ->
  forall s : C,
    in_critical_strip s ->
    eta_zero s ->
    1 / 8 <= fst s <= 7 / 8.
Proof.
  intros H78 [sg t] [Hgt0 Hlt1] Hz; cbn [fst snd] in *.
  destruct (Rle_lt_dec sg (7 / 8)) as [Hle78 | Hgt78].
  - destruct (Rle_lt_dec (1 / 8) sg) as [Hge18 | Hlt18].
    + split; assumption.
    + exfalso.
      assert (Hmir_range : 7 / 8 < u_not_sign sg < 1) by (unfold u_not_sign; lra).
      apply (H78 (u_not_sign sg, t) ltac:(cbn [fst]; exact Hmir_range)).
      destruct Hz as [E [HE HE0]].
      apply (proj1 (eta_zero_mirror_iff sg t (conj Hgt0 Hlt1))).
      exists E. split; assumption.
  - exfalso. exact (H78 (sg, t) ltac:(cbn [fst]; lra) Hz).
Qed.
