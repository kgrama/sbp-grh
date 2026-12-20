(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P202b_PlaneCurveGenus.v — Smooth Projective Plane Curves & Genus Trichotomy
 *
 *  Formalizes smooth projective plane curves of degree [d >= 1], the
 *  genus-degree formula [g(d) = (d - 1)(d - 2) / 2], and the unified
 *  genus 0 / 1 / >= 2 trichotomy on [int_master] ([P201_IntegerMasterBridge]).
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Lia Reals.
From SBP Require Import N16_RadicalLine P02d_IntegerMaster
                        P109_ABC P111_MordellShafarevich
                        P201_IntegerMasterBridge.

Open Scope R_scope.

(** Smooth projective plane curve of degree [d >= 1]. *)
Record PlaneCurve : Type := mk_plane_curve {
  pc_deg     : nat;
  pc_deg_pos : (1 <= pc_deg)%nat
}.

(** Smooth plane curve genus-degree formula: [g(d) = (d - 1)(d - 2) / 2]. *)
Definition smooth_plane_genus (d : nat) : nat :=
  (((d - 1) * (d - 2)) / 2)%nat.

Lemma genus_deg_le2_zero : forall d,
  (1 <= d <= 2)%nat -> smooth_plane_genus d = 0%nat.
Proof.
  intros d Hd. unfold smooth_plane_genus.
  assert (d = 1%nat \/ d = 2%nat) as [-> | ->] by lia; reflexivity.
Qed.

Lemma genus_deg3_one : smooth_plane_genus 3 = 1%nat.
Proof. reflexivity. Qed.

Lemma genus_deg_ge4_ge3 : forall d,
  (4 <= d)%nat -> (3 <= smooth_plane_genus d)%nat.
Proof.
  intros d Hd. unfold smooth_plane_genus.
  assert (Hprod : (6 <= (d - 1) * (d - 2))%nat) by nia.
  apply (Nat.Div0.div_le_mono 6 ((d - 1) * (d - 2)) 2 Hprod).
Qed.

(** Unified geometric trichotomy on [int_master] ([P201_IntegerMasterBridge]):
    - Genus 0 (degree 2 conic): infinite rational parametrization on [int_master];
    - Genus 1 (degree 3 elliptic curve): effective Shafarevich finiteness;
    - Genus >= 2 (degree >= 4 Fermat curve): uniform effective Mordell ceiling. *)
Theorem geometric_curve_trichotomy_on_int_master :
  abc_conjecture ->
  (smooth_plane_genus 2 = 0%nat /\
   forall mu mv : int_master,
     let u := im_signed mu in
     let v := im_signed mv in
     ((u * u - v * v) * (u * u - v * v) + (2 * u * v) * (2 * u * v) =
      (u * u + v * v) * (u * u + v * v))%Z) /\
  (smooth_plane_genus 3 = 1%nat /\
   forall R0 : nat, (1 <= R0)%nat ->
     exists M : R, 0 < M /\
       forall mA mB : int_master,
         (1 <= im_n mA)%nat -> (1 <= im_n mB)%nat ->
         Nat.gcd (4 * im_n mA ^ 3) (27 * im_n mB ^ 2) = 1%nat ->
         (rad (im_n mA) * rad (im_n mB) * rad (weierstrass_disc_core (im_n mA) (im_n mB)) <= R0)%nat ->
         INR (im_n mA) <= M /\ INR (im_n mB) <= M) /\
  ((forall d, (4 <= d)%nat -> (2 <= smooth_plane_genus d)%nat) /\
   exists Zmax : R, 0 < Zmax /\
     forall mx my mz : int_master, forall d : nat,
       (4 <= d)%nat ->
       im_fermat_solution mx my mz d ->
       INR (im_n mx) < Zmax /\ INR (im_n my) < Zmax /\ INR (im_n mz) <= Zmax).
Proof.
  intros Habc. repeat split.
  - exact im_genus0_pythagorean.
  - intros R0 HR0. exact (im_abc_implies_shafarevich_g1 Habc R0 HR0).
  - intros d Hd. pose proof (genus_deg_ge4_ge3 d Hd). lia.
  - exact (im_abc_implies_fermat_effective_mordell Habc).
Qed.
