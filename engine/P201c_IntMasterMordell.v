(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P201c_IntMasterMordell.v — P111 (Mordell-Shafarevich) on [int_master]
 *
 *  Lifts genus 0 (Pythagorean line), genus 1 (effective Shafarevich finiteness),
 *  and genus >= 2 (uniform effective Mordell & asymptotic FLT via [im_euler_pow])
 *  onto [P02d_IntegerMaster.int_master].
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Reals.
From SBP Require Import N16_RadicalLine P02d_IntegerMaster
                        P109_ABC P111_MordellShafarevich.

Open Scope R_scope.

(** Genus 0: any pair of [int_master] states generates an exact Pythagorean
    triple via their signed integer readings [im_signed]. *)
Theorem im_genus0_pythagorean : forall mu mv : int_master,
  let u := im_signed mu in
  let v := im_signed mv in
  ((u * u - v * v) * (u * u - v * v) + (2 * u * v) * (2 * u * v) =
   (u * u + v * v) * (u * u + v * v))%Z.
Proof.
  intros mu mv. apply genus0_pythagorean_line.
Qed.

(** Genus 1: effective Shafarevich finiteness on [int_master] Weierstrass
    pairs [(mA, mB)] with bad-prime radical ceiling [R0]. *)
Theorem im_abc_implies_shafarevich_g1 :
  abc_conjecture ->
  forall R0 : nat, (1 <= R0)%nat ->
    exists M : R, 0 < M /\
      forall mA mB : int_master,
        (1 <= im_n mA)%nat -> (1 <= im_n mB)%nat ->
        Nat.gcd (4 * im_n mA ^ 3) (27 * im_n mB ^ 2) = 1%nat ->
        (rad (im_n mA) * rad (im_n mB) * rad (weierstrass_disc_core (im_n mA) (im_n mB)) <= R0)%nat ->
        INR (im_n mA) <= M /\ INR (im_n mB) <= M.
Proof.
  intros Habc R0 HR0.
  destruct (abc_implies_shafarevich_g1_bounded Habc R0 HR0) as [M [HM Hbound]].
  exists M. split; [exact HM |].
  intros mA mB HA HB Hcop Hrad.
  exact (Hbound (im_n mA) (im_n mB) HA HB Hcop Hrad).
Qed.

(** Fermat solution on three [int_master] states via [im_euler_pow n]. *)
Definition im_fermat_solution (mx my mz : int_master) (n : nat) : Prop :=
  (1 <= im_n mx)%nat /\ (1 <= im_n my)%nat /\ (1 <= im_n mz)%nat /\
  Nat.gcd (im_n mx) (im_n my) = 1%nat /\
  (im_n (im_euler_pow n mx) + im_n (im_euler_pow n my) = im_n (im_euler_pow n mz))%nat.

Lemma im_fermat_to_nat : forall mx my mz n,
  im_fermat_solution mx my mz n ->
  fermat_solution (im_n mx) (im_n my) (im_n mz) n.
Proof.
  intros mx my mz n H. exact H.
Qed.

(** Genus >= 2: uniform effective Mordell ceiling on all [int_master] Fermat
    triples of exponent [n >= 4] (genus [(n-1)(n-2)/2 >= 3]). *)
Theorem im_abc_implies_fermat_effective_mordell :
  abc_conjecture ->
  exists Zmax : R, 0 < Zmax /\
    forall mx my mz : int_master, forall n : nat,
      (4 <= n)%nat ->
      im_fermat_solution mx my mz n ->
      INR (im_n mx) < Zmax /\ INR (im_n my) < Zmax /\ INR (im_n mz) <= Zmax.
Proof.
  intros Habc.
  destruct (abc_implies_fermat_effective_mordell Habc) as [Zmax [HZ Hbound]].
  exists Zmax. split; [exact HZ |].
  intros mx my mz n Hn Hsol.
  exact (Hbound (im_n mx) (im_n my) (im_n mz) n Hn (im_fermat_to_nat _ _ _ _ Hsol)).
Qed.

(** Asymptotic Fermat's Last Theorem on [int_master] triples. *)
Theorem im_abc_implies_asymptotic_flt :
  abc_conjecture ->
  exists N0 : nat,
    forall mx my mz : int_master, forall n : nat,
      (N0 <= n)%nat -> ~ im_fermat_solution mx my mz n.
Proof.
  intros Habc.
  destruct (abc_implies_asymptotic_flt Habc) as [N0 Hflt].
  exists N0. intros mx my mz n Hn Hsol.
  exact (Hflt (im_n mx) (im_n my) (im_n mz) n Hn (im_fermat_to_nat _ _ _ _ Hsol)).
Qed.
