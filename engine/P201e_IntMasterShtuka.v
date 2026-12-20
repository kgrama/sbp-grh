(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P201e_IntMasterShtuka.v — P87y (Frobenius) & P114 (Absolute Shtuka)
 *   Directly on [int_master]
 *
 *  Constructs the sentinel-free *kuttaka* local shtuka [im_kuttaka_shtuka]
 *  (unit-mirror leg [1], pole-leg [im_signed m]) and lifts its exact roundtrip
 *  and CM elliptic supersingular trace vanishing onto [int_master].
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Znumtheory Lia.
From SBP Require Import P02d_IntegerMaster P87y_FrobeniusOp P114_AbsoluteShtuka.

Open Scope Z_scope.

(** Build a unimodular *kuttaka* local shtuka directly from an [int_master]
    state [m]: prime [im_p m], unit-mirror leg [1] (never sentinel [0]),
    pole-leg [im_signed m] (never [0] by [im_signed_never_zero]), and
    shift matrix [kuttaka_mat (im_w m)]. *)
Definition im_kuttaka_shtuka (m : int_master) : LocalShtuka :=
  kuttaka_shtuka (im_p m) 1 (im_signed m) (im_w m).

Definition im_kuttaka_shtuka_inv (m : int_master) : LocalShtuka :=
  kuttaka_shtuka_inv (im_p m) 1 (im_signed m) (im_w m).

(** Exact F_p-linearity and *kuttaka* invertibility of the [int_master] shtuka. *)
Theorem im_kuttaka_shtuka_roundtrip : forall m x y,
  Z.prime (im_p m) ->
  ls_apply (im_kuttaka_shtuka_inv m) (ls_apply (im_kuttaka_shtuka m) (x, y)) =
  (x mod im_p m, y mod im_p m).
Proof.
  intros m x y Hp.
  apply kuttaka_shtuka_roundtrip; exact Hp.
Qed.

(** CM elliptic absolute shtuka fiber evaluated on an [int_master] state [m]:
    whenever [im_p m == 3 (mod 4)], its Frobenius trace vanishes identically. *)
Theorem im_abs_shtuka_cm_supersingular_zero : forall m : int_master,
  Z.prime (im_p m) ->
  (im_p m) mod 4 = 3 ->
  ls_trace (as_local (cm_elliptic_shtuka_family (im_signed m)) (Z.to_nat (im_p m))) = 0.
Proof.
  intros m Hp Hmod4.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  apply abs_shtuka_cm_supersingular_trace_zero; rewrite Z2Nat.id by lia; assumption.
Qed.
