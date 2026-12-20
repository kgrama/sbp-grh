(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116k_IntegerDynamicsAndPrimes.v — Goldbach & Collatz Open-Problem
 *   Modules, Ternary Goldbach Reduction, Even Cases <= 20, Prime-Cylinder
 *   AM-GM Bound, Compressed Collatz Syracuse Step, Cycle-Elimination Bridge,
 *   and SBP Half-Space Polyhedra.
 *
 *  Composes:
 *    - P02b_PrimePositionCylinder (`pp_rho`, `pp_mul_is_add`, `pp_strictly_ordered`)
 *    - P03d_PrimeKuttakaCF        (`is_prime_b_Zprime`)
 *    - P03e_HalfSpacePolyhedron   (`HalfSpace`, `mk_halfspace`, `in_polyhedron`)
 *    - P116b_ClassicNTFrameworks  (`goldbach_at`, `goldbach_pinpoint`,
 *                                  `collatz_step`, `collatz_iter`,
 *                                  `collatz_reaches_1`, `collatz_pinpoint`)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra.
From SBP Require Import P02b_PrimePositionCylinder P03d_PrimeKuttakaCF
                        P03e_HalfSpacePolyhedron P116b_ClassicNTFrameworks.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 1. GOLDBACH CONJECTURE, TERNARY REDUCTION & CYLINDER POLYHEDRON           *)
(** ========================================================================= *)

Definition goldbach_ternary_at (n : Z) : Prop :=
  exists p q r : Z, Z.prime p /\ Z.prime q /\ Z.prime r /\ (p + q + r = n)%Z.

Definition weak_goldbach_pinpoint : Prop :=
  forall n : Z, (7 <= n)%Z -> Z.Odd n -> goldbach_ternary_at n.

Theorem goldbach_implies_weak_goldbach :
  goldbach_pinpoint -> weak_goldbach_pinpoint.
Proof.
  intros Hgold n Hn [k Hk].
  assert (Hge4 : (4 <= n - 3)%Z) by lia.
  assert (Hev : Z.Even (n - 3)%Z) by (exists (k - 1)%Z; lia).
  destruct (Hgold (n - 3)%Z Hge4 Hev) as [p [q [Hp [Hq Hsum]]]].
  pose proof (is_prime_b_Zprime 3%nat eq_refl) as Hp3.
  exists p, q, 3%Z. split; [exact Hp | split; [exact Hq | split; [exact Hp3 | lia]]].
Qed.

Theorem goldbach_odd_sum_forces_two : forall p q : Z,
  Z.prime p -> Z.prime q -> Z.Odd (p + q)%Z -> p = 2%Z \/ q = 2%Z.
Proof.
  intros p q Hp Hq [k Hk].
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  pose proof (Z.prime_ge_2 q Hq) as Hq2.
  destruct (Z.eq_dec p 2) as [-> | Hnp2]; [left; reflexivity |].
  destruct (Z.eq_dec q 2) as [-> | Hnq2]; [right; reflexivity |].
  exfalso.
  destruct (Z.Even_or_Odd p) as [[a Ha] | [a Ha]].
  - destruct Hp as [_ Hndiv]. apply (Hndiv 2%Z ltac:(lia)). exists a. lia.
  - destruct (Z.Even_or_Odd q) as [[b Hb] | [b Hb]].
    + destruct Hq as [_ Hndiv]. apply (Hndiv 2%Z ltac:(lia)). exists b. lia.
    + lia.
Qed.

Theorem goldbach_even_cases_to_20 :
  goldbach_at 4%Z /\ goldbach_at 6%Z /\ goldbach_at 8%Z /\
  goldbach_at 10%Z /\ goldbach_at 12%Z /\ goldbach_at 14%Z /\
  goldbach_at 16%Z /\ goldbach_at 18%Z /\ goldbach_at 20%Z.
Proof.
  pose proof (is_prime_b_Zprime 2%nat eq_refl) as Hp2.
  pose proof (is_prime_b_Zprime 3%nat eq_refl) as Hp3.
  pose proof (is_prime_b_Zprime 5%nat eq_refl) as Hp5.
  pose proof (is_prime_b_Zprime 7%nat eq_refl) as Hp7.
  pose proof (is_prime_b_Zprime 11%nat eq_refl) as Hp11.
  pose proof (is_prime_b_Zprime 13%nat eq_refl) as Hp13.
  pose proof (is_prime_b_Zprime 17%nat eq_refl) as Hp17.
  repeat split.
  - exists 2%Z, 2%Z. exact (conj Hp2 (conj Hp2 eq_refl)).
  - exists 3%Z, 3%Z. exact (conj Hp3 (conj Hp3 eq_refl)).
  - exists 3%Z, 5%Z. exact (conj Hp3 (conj Hp5 eq_refl)).
  - exists 3%Z, 7%Z. exact (conj Hp3 (conj Hp7 eq_refl)).
  - exists 5%Z, 7%Z. exact (conj Hp5 (conj Hp7 eq_refl)).
  - exists 3%Z, 11%Z. exact (conj Hp3 (conj Hp11 eq_refl)).
  - exists 3%Z, 13%Z. exact (conj Hp3 (conj Hp13 eq_refl)).
  - exists 5%Z, 13%Z. exact (conj Hp5 (conj Hp13 eq_refl)).
  - exists 3%Z, 17%Z. exact (conj Hp3 (conj Hp17 eq_refl)).
Qed.

Theorem goldbach_cylinder_product_bound : forall (lnB : R) (p q m : nat),
  0 < lnB -> (1 <= p)%nat -> (1 <= q)%nat -> (p + q = 2 * m)%nat ->
  pp_rho lnB p + pp_rho lnB q <= 2 * pp_rho lnB m.
Proof.
  intros lnB p q m HlnB Hp Hq Hsum.
  assert (Hm : (1 <= m)%nat) by lia.
  assert (Hineq : (p * q <= m * m)%nat).
  { destruct (Nat.le_ge_cases p q) as [Hpq | Hqp].
    - set (d := (q - p)%nat). assert (Hq_eq : q = (p + d)%nat) by lia.
      rewrite Hq_eq in Hsum |- *. nia.
    - set (d := (p - q)%nat). assert (Hp_eq : p = (q + d)%nat) by lia.
      rewrite Hp_eq in Hsum |- *. nia. }
  rewrite <- (pp_mul_is_add lnB p q ltac:(lra) Hp Hq).
  replace (2 * pp_rho lnB m) with (pp_rho lnB m + pp_rho lnB m) by ring.
  rewrite <- (pp_mul_is_add lnB m m ltac:(lra) Hm Hm).
  destruct (Nat.eq_dec (p * q) (m * m)) as [Heq | Hne].
  - rewrite Heq. right; reflexivity.
  - left. apply pp_strictly_ordered; [exact HlnB | nia | lia].
Qed.

Definition goldbach_polyhedron (rho_p rho_q rho_m : R) : list HalfSpace :=
  [ mk_halfspace [-1; 0; 0] (- rho_p);
    mk_halfspace [1; 0; 0] rho_p;
    mk_halfspace [0; -1; 0] (- rho_q);
    mk_halfspace [0; 1; 0] rho_q;
    mk_halfspace [0; 0; -1] (- rho_m);
    mk_halfspace [0; 0; 1] rho_m;
    mk_halfspace [1; 1; -2] 0 ].

Theorem goldbach_polyhedron_feasible_iff : forall rho_p rho_q rho_m : R,
  (exists up uq um : R,
     in_polyhedron (goldbach_polyhedron rho_p rho_q rho_m) [up; uq; um]) <->
  rho_p + rho_q <= 2 * rho_m.
Proof.
  intros rho_p rho_q rho_m. unfold goldbach_polyhedron, in_polyhedron. split.
  - intros [up [uq [um Hp]]].
    repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
    unfold in_halfspace in *. cbn [hs_normal hs_rhs rdot] in *. lra.
  - intros Hle. exists rho_p, rho_q, rho_m.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
    apply Forall_nil.
Qed.

(** ========================================================================= *)
(** 2. COLLATZ DYNAMICS, COMPRESSED SYRACUSE STEP, CYCLES & DRIFT POLYHEDRON  *)
(** ========================================================================= *)

Theorem collatz_cycle_1_4_2 :
  collatz_step 1%nat = 4%nat /\
  collatz_step 4%nat = 2%nat /\
  collatz_step 2%nat = 1%nat /\
  collatz_iter 3%nat 1%nat = 1%nat.
Proof.
  repeat split; reflexivity.
Qed.

Lemma collatz_iter_add : forall a b n : nat,
  collatz_iter (a + b)%nat n = collatz_iter b (collatz_iter a n).
Proof.
  intros a b. induction a as [| a' IH]; intros n; cbn [Nat.add collatz_iter].
  - reflexivity.
  - exact (IH (collatz_step n)).
Qed.

Lemma collatz_step_even : forall k : nat,
  collatz_step (2 * k)%nat = k.
Proof.
  intros k. unfold collatz_step.
  assert (Hev : Nat.even (2 * k)%nat = true)
    by (apply (proj2 (Nat.even_spec (2 * k)%nat)); exists k; lia).
  rewrite Hev. apply Nat.div2_double.
Qed.

Lemma collatz_step_odd : forall k : nat,
  collatz_step (2 * k + 1)%nat = (6 * k + 4)%nat.
Proof.
  intros k. unfold collatz_step.
  destruct (Nat.even (2 * k + 1)%nat) eqn:Hev.
  - exfalso. apply (proj1 (Nat.even_spec _)) in Hev as [m Hm]. lia.
  - lia.
Qed.

Theorem collatz_two_step_odd : forall k : nat,
  collatz_iter 2%nat (2 * k + 1)%nat = (3 * k + 2)%nat.
Proof.
  intros k. cbn [collatz_iter]. rewrite collatz_step_odd.
  replace (6 * k + 4)%nat with (2 * (3 * k + 2))%nat by lia.
  apply collatz_step_even.
Qed.

Theorem collatz_pow2_reaches_1 : forall k : nat,
  collatz_iter k (2 ^ k)%nat = 1%nat /\ collatz_reaches_1 (2 ^ k)%nat.
Proof.
  induction k as [| k' [IH _]].
  - split; [reflexivity | exists 0%nat; reflexivity].
  - assert (Hstep : collatz_iter (S k') (2 ^ S k')%nat = 1%nat).
    { cbn [collatz_iter Nat.pow].
      replace (2 ^ k' + 0)%nat with (2 ^ k')%nat by lia.
      replace (2 ^ k' + 2 ^ k')%nat with (2 * 2 ^ k')%nat by lia.
      rewrite collatz_step_even. exact IH. }
    split; [exact Hstep | exists (S k'); exact Hstep].
Qed.

Theorem collatz_reaches_1_step_iff : forall n : nat,
  (1 <= n)%nat -> (collatz_reaches_1 n <-> collatz_reaches_1 (collatz_step n)).
Proof.
  intros n Hn. split.
  - intros [[| k'] Hk]; cbn [collatz_iter] in Hk.
    + rewrite Hk. exists 2%nat. reflexivity.
    + exists k'. exact Hk.
  - intros [k Hk]. exists (S k). cbn [collatz_iter]. exact Hk.
Qed.

Theorem collatz_iter_cycle_1 : forall q : nat,
  collatz_iter (3 * q)%nat 1%nat = 1%nat.
Proof.
  induction q as [| q' IH]; [reflexivity |].
  replace (3 * S q')%nat with (3 + 3 * q')%nat by lia.
  rewrite collatz_iter_add.
  replace (collatz_iter 3%nat 1%nat) with 1%nat by reflexivity.
  exact IH.
Qed.

Lemma collatz_iter_mul_fix : forall p q n : nat,
  collatz_iter p n = n -> collatz_iter (q * p)%nat n = n.
Proof.
  intros p q n Hfix. induction q as [| q' IH]; [reflexivity |].
  cbn [Nat.mul]. rewrite collatz_iter_add, Hfix. exact IH.
Qed.

Theorem collatz_pinpoint_no_nontrivial_cycle :
  collatz_pinpoint ->
  forall n p : nat,
    (1 <= n)%nat -> (1 <= p)%nat -> collatz_iter p n = n ->
    exists r : nat, (r < p)%nat /\ collatz_iter r n = 1%nat.
Proof.
  intros Hcol n p Hn Hp Hcyc.
  destruct (Hcol n Hn) as [k Hk].
  set (q := (k / p)%nat).
  set (r := (k mod p)%nat).
  assert (Hk_eq : k = (q * p + r)%nat) by (unfold q, r; rewrite Nat.mul_comm; apply Nat.div_mod; lia).
  assert (Hr_lt : (r < p)%nat) by (unfold r; apply Nat.mod_upper_bound; lia).
  exists r. split; [exact Hr_lt |].
  rewrite Hk_eq, collatz_iter_add, (collatz_iter_mul_fix p q n Hcyc) in Hk.
  exact Hk.
Qed.

Definition collatz_drift_polyhedron (k m : nat) : list HalfSpace :=
  [ mk_halfspace [-1; 0] (- INR k);
    mk_halfspace [1; 0] (INR k);
    mk_halfspace [0; -1] (- INR m);
    mk_halfspace [0; 1] (INR m);
    mk_halfspace [ln 3; - ln 2] 0 ].

Theorem collatz_drift_polyhedron_feasible_iff : forall k m : nat,
  (exists uk um : R, in_polyhedron (collatz_drift_polyhedron k m) [uk; um]) <->
  INR k * ln 3 <= INR m * ln 2.
Proof.
  intros k m. unfold collatz_drift_polyhedron, in_polyhedron. split.
  - intros [uk [um Hp]].
    repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
    unfold in_halfspace in *. cbn [hs_normal hs_rhs rdot] in *.
    assert (Huk : uk = INR k) by lra.
    assert (Hum : um = INR m) by lra.
    subst uk um. lra.
  - intros Hle. exists (INR k), (INR m).
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
    apply Forall_nil.
Qed.
