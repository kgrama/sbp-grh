(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P01a_EulerBaseStep.v — Base-Line Euler Steps on P01_BaseVariantCylinder.

    Singular focused module (~65 lines):
      1. `bvcyl_nat_base s n`: sets base `lnB = ln (INR n)` at fixed variant
         coordinate `(- fst s, - snd s)`, decoding to `nat_cpow_neg n s`.
      2. `bvcyl_euler_base_step`: Euler multiplication `p^{-s} * q^{-s} = (pq)^{-s}`
         is exact base-line addition `ln p + ln q = ln (p * q)`.
      3. `bvcyl_euler_pow_step`: scaling the base `ln p -> k * ln p` generates
         the k-th Euler-factor term `p^{-ks}`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith PeanoNat Lia Reals Lra.
From SBP Require Import P00R_CylinderEquivalence P01_BaseVariantCylinder.

Open Scope R_scope.

Definition bvcyl_nat_base (s : C) (n : nat) : bvcyl :=
  mk_bvcyl (- fst s) (- snd s) (ln (INR n)).

Theorem bvcyl_nat_base_decode : forall s n,
  bvcyl_decode (bvcyl_nat_base s n) = nat_cpow_neg n s.
Proof.
  intros [sg t] n.
  unfold bvcyl_decode, bvcyl_nat_base, bvcyl_inv_rho, bvcyl_inv_theta,
         nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [bv_rho bv_theta bv_lnB fst snd].
  replace (ln (INR n) * - sg) with (- sg * ln (INR n)) by ring.
  replace (ln (INR n) * - t) with (- t * ln (INR n)) by ring.
  reflexivity.
Qed.

Theorem bvcyl_euler_base_step : forall s p q,
  (1 <= p)%nat -> (1 <= q)%nat ->
  c_mul (bvcyl_decode (bvcyl_nat_base s p))
        (bvcyl_decode (bvcyl_nat_base s q)) =
  bvcyl_decode (mk_bvcyl (- fst s) (- snd s) (ln (INR p) + ln (INR q))) /\
  bvcyl_decode (mk_bvcyl (- fst s) (- snd s) (ln (INR p) + ln (INR q))) =
  bvcyl_decode (bvcyl_nat_base s (p * q)).
Proof.
  intros s p q Hp Hq.
  assert (Hln : ln (INR p) + ln (INR q) = ln (INR (p * q))).
  { rewrite mult_INR, ln_mult by (apply lt_0_INR; lia); reflexivity. }
  split.
  - rewrite !bvcyl_nat_base_decode, Hln.
    change (mk_bvcyl (- fst s) (- snd s) (ln (INR (p * q)))) with (bvcyl_nat_base s (p * q)).
    rewrite bvcyl_nat_base_decode; symmetry; apply nat_cpow_neg_mul; assumption.
  - rewrite Hln; reflexivity.
Qed.

Theorem bvcyl_euler_pow_step : forall s p k,
  (1 <= p)%nat ->
  bvcyl_decode (mk_bvcyl (- fst s) (- snd s) (INR k * ln (INR p))) =
  c_pow (bvcyl_decode (bvcyl_nat_base s p)) k /\
  bvcyl_decode (mk_bvcyl (- fst s) (- snd s) (INR k * ln (INR p))) =
  nat_cpow_neg (p ^ k) s.
Proof.
  intros s p k Hp.
  assert (Hln : INR k * ln (INR p) = ln (INR (p ^ k))).
  { induction k as [| k' IH].
    - cbn [Nat.pow INR]; replace (INR 1) with 1 by reflexivity; rewrite ln_1; ring.
    - cbn [Nat.pow]; rewrite S_INR, mult_INR, ln_mult, <- IH
        by (apply lt_0_INR; (lia || (pose proof (Nat.pow_lower_bound p k' ltac:(lia)); lia))); ring. }
  assert (H2 : bvcyl_decode (mk_bvcyl (- fst s) (- snd s) (INR k * ln (INR p))) =
               nat_cpow_neg (p ^ k) s).
  { rewrite Hln; apply bvcyl_nat_base_decode. }
  split; [| exact H2].
  rewrite H2; clear H2 Hln; induction k as [| k' IH].
  - cbn [Nat.pow c_pow]; apply nat_cpow_neg_one.
  - cbn [Nat.pow c_pow]; rewrite <- IH, bvcyl_nat_base_decode.
    apply nat_cpow_neg_mul; [lia | apply Nat.pow_lower_bound; lia].
Qed.
