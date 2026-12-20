(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85i_JacobiTheta.v — Composed Jacobi Theta & Psi Values (P85 sum/ops series).

    Pure composition of `N11_GaussianLine`, `P85g_FourierIntegral`, and
    `P85h_PoissonPeriodize`:
      - `psi_partial t N = sum_{n=1}^N exp(-PI * t * n^2)`
      - `theta_partial t N = 1 + 2 * psi_partial t N`
      - `psi_partial_converges`:   converges for ALL `0 < t` to `P > 0`
      - `theta_partial_converges`: converges for ALL `0 < t` to `T > 1`
      - `theta_is_periodized_at_0`: `gauss_shift_partial t 0 N = theta_partial t N`

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith Reals Lra Lia Rseries SeqProp.
From SBP Require Import N09_RadialDecayLine N11_GaussianLine
                        P85g_FourierIntegral P85h_PoissonPeriodize.

Open Scope R_scope.

Definition psi_partial (t : R) (N : nat) : R :=
  Rsum_nat (fun k => gauss_kernel t (INR (S k))) N.

Definition theta_partial (t : R) (N : nat) : R :=
  1 + 2 * psi_partial t N.

Theorem theta_is_periodized_at_0 : forall t N,
  gauss_shift_partial t 0 N = theta_partial t N.
Proof.
  intros t N. unfold gauss_shift_partial, theta_partial, psi_partial.
  rewrite gauss_kernel_0.
  assert (Hsum : Rsum_nat (fun k => gauss_kernel t (0 + INR (S k)) + gauss_kernel t (0 - INR (S k))) N =
                 2 * Rsum_nat (fun k => gauss_kernel t (INR (S k))) N).
  { induction N as [| k IH]; cbn [Rsum_nat]; [ring |].
    rewrite IH. replace (0 + INR (S k)) with (INR (S k)) by ring.
    replace (0 - INR (S k)) with (- INR (S k)) by ring.
    rewrite gauss_kernel_even. ring. }
  rewrite Hsum. reflexivity.
Qed.

Theorem psi_partial_converges : forall t,
  0 < t -> exists P : R, Un_cv (psi_partial t) P /\ 0 < P.
Proof.
  intros t Ht.
  set (r := exp (- PI * t)).
  pose proof PI_RGT_0.
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (rewrite <- exp_0; unfold r; apply exp_increasing; nra).
  assert (Hdom : forall k, Rabs (gauss_kernel t (INR (S k))) <= r * pow r k).
  { intros k. rewrite Rabs_pos_eq by apply gauss_kernel_nonneg.
    pose proof (gauss_decay_le_geom t k Ht) as Hd.
    cbn [pow] in Hd. exact Hd. }
  destruct (Rsum_nat_converges_of_geom_dom _ r r ltac:(lra) Hr0 Hr1 Hdom) as [P HP].
  exists P. split; [exact HP |].
  assert (Hge1 : gauss_kernel t 1 <= P).
  { destruct (Rle_lt_dec (gauss_kernel t 1) P) as [Hle | Hgt]; [exact Hle |].
    exfalso.
    set (eps := (gauss_kernel t 1 - P) / 2).
    destruct (HP eps ltac:(unfold eps; lra)) as [N HN].
    set (M := Nat.max 1 N).
    pose proof (Rsum_nat_mono (fun k => gauss_kernel t (INR (S k))) 1 M
                  (fun k => gauss_kernel_nonneg t (INR (S k))) ltac:(unfold M; lia)) as Hmono.
    cbn [Rsum_nat] in Hmono. change (INR 1) with 1 in Hmono.
    pose proof (HN M ltac:(unfold M; lia)) as HM.
    unfold R_dist, psi_partial in HM. apply Rabs_def2 in HM. unfold eps in HM. lra. }
  pose proof (gauss_kernel_pos t 1). lra.
Qed.

Theorem theta_partial_converges : forall t,
  0 < t -> exists T : R, Un_cv (theta_partial t) T /\ 1 < T.
Proof.
  intros t Ht.
  destruct (psi_partial_converges t Ht) as [P [HP HP0]].
  exists (1 + 2 * P). split; [| lra].
  intros eps Heps. destruct (HP (eps / 2) ltac:(lra)) as [N HN].
  exists N. intros n Hn.
  specialize (HN n Hn). unfold R_dist, theta_partial in *.
  replace (1 + 2 * psi_partial t n - (1 + 2 * P)) with (2 * (psi_partial t n - P)) by ring.
  rewrite Rabs_mult, (Rabs_pos_eq 2) by lra. lra.
Qed.
