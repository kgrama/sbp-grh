(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P115_ConjecturePinpointsDiophantine.v — ABC, Roth, Shimura/Ribet,
 *   Mordell/Shafarevich, Thue/Hall/Fermat-Catalan, and Full-Exponent FLT
 *   Polyhedron Pinpoints
 *
 *  Part of the P115 minimal unproven-surface pinpoint ledger:
 *    - ABC ([abc_polyhedron_pinpoint]):
 *      1 [P03e] 3-half-space polyhedron feasibility point
 *      <-> [abc_conjecture], AND unconditionally discharges Szpiro,
 *      Shafarevich (genus 1), asymptotic FLT, Roth for n-th roots,
 *      Effective Thue, Hall/Mordell curve bounds, and Fermat-Catalan.
 *    - Roth ([roth_polyhedron_pinpoint]):
 *      1 [P03e] 2-half-space polyhedron feasibility point
 *      <-> [roth_statement alpha].
 *    - Shimura / Ribet ([shimura_level2_pinpoint]):
 *      1 level-2 cusp-form descent point -> prime-exponent FLT ([p >= 5])
 *      and, paired with [n = 3, 4], full-exponent FLT ([n >= 3]).
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith List Reals Rpower Lra Lia.
From SBP Require Import N16_RadicalLine
                        P03e_HalfSpacePolyhedron
                        P109_ABC
                        P110_Roth
                        P111_MordellShafarevich
                        P112_ShimuraModularity
                        P113_DiophantineCorollaries.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. ABC PINPOINT (P03e 3-HALF-SPACE POLYHEDRON)                            *)
(** ========================================================================= *)

Definition abc_polyhedron_pinpoint : Prop :=
  forall eps : R, 0 < eps ->
    exists K : R, 0 < K /\
      forall a b c : nat,
        abc_triple a b c ->
        exists u_a u_b, in_polyhedron (abc_polyhedron_3 K eps a b c) [u_a; u_b].

Theorem abc_pinpoint_iff_abc_conjecture :
  abc_polyhedron_pinpoint <-> abc_conjecture.
Proof.
  split.
  - intros Hpin eps Heps.
    destruct (Hpin eps Heps) as [K [HK Hpoly]].
    exists K. split; [exact HK |].
    intros a b c Htr.
    pose proof (proj1 (abc_polyhedron_3_feasible_iff K eps a b c) (Hpoly a b c Htr)) as Hln.
    destruct Htr as [Ha [Hb [Hsum _]]].
    assert (Hc_pos : 0 < INR c) by (apply lt_0_INR; lia).
    rewrite <- (exp_ln (INR c) Hc_pos).
    replace (K * Rpower (INR (rad (a * b * c)%nat)) (1 + eps))
      with (exp ((1 + eps) * ln (INR (rad (a * b * c)%nat)) + ln K)).
    + destruct Hln as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | rewrite Heq; right; reflexivity].
    + rewrite exp_plus, exp_ln by exact HK. unfold Rpower. ring.
  - intros Habc eps Heps.
    destruct (Habc eps Heps) as [K [HK Hbnd]].
    exists K. split; [exact HK |].
    intros a b c Htr.
    apply (proj2 (abc_polyhedron_3_feasible_iff K eps a b c)).
    pose proof (Hbnd a b c Htr) as Hle.
    destruct Htr as [Ha [Hb [Hsum _]]].
    assert (Hc_pos : 0 < INR c) by (apply lt_0_INR; lia).
    assert (Hln : ln (INR c) <= ln (K * Rpower (INR (rad (a * b * c)%nat)) (1 + eps))).
    { destruct Hle as [Hlt | ->]; [left; apply ln_increasing; assumption | right; reflexivity]. }
    rewrite ln_mult in Hln by (try exact HK; unfold Rpower; apply exp_pos).
    unfold Rpower in Hln. rewrite ln_exp in Hln. lra.
Qed.

(** ========================================================================= *)
(** 2. ROTH PINPOINT (P03e 2-HALF-SPACE POLYHEDRON)                           *)
(** ========================================================================= *)

Definition roth_polyhedron_pinpoint (alpha : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C0 : R, 0 < C0 /\
      forall (p : Z) (q : nat),
        (1 <= q)%nat -> alpha <> IZR p / INR q ->
        exists u_err u_q, in_polyhedron (roth_polyhedron_2 alpha p q C0 eps) [u_err; u_q].

Theorem roth_pinpoint_iff_roth_statement : forall alpha : R,
  roth_polyhedron_pinpoint alpha <-> roth_statement alpha.
Proof.
  intros alpha. split.
  - intros Hpin eps Heps.
    destruct (Hpin eps Heps) as [C0 [HC Hpoly]].
    exists C0. split; [exact HC |].
    intros p q Hq Hne.
    pose proof (proj1 (roth_polyhedron_2_feasible_iff alpha p q C0 eps ltac:(lra))
                      (Hpoly p q Hq Hne)) as Hln.
    set (d := Rabs (alpha - IZR p / INR q)) in *.
    assert (Hd_pos : 0 < d) by (unfold d; apply Rabs_pos_lt; intros H0; apply Hne; lra).
    set (E := exp ((2 + eps) * ln (INR q))).
    assert (HE : 0 < E) by (unfold E; apply exp_pos).
    assert (Hexp : exp (ln (/ d) - (2 + eps) * ln (INR q)) <= exp (- ln C0)).
    { destruct Hln as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | rewrite Heq; right; reflexivity]. }
    unfold Rminus in Hexp.
    rewrite exp_plus, exp_Ropp, exp_Ropp, exp_ln in Hexp by (apply Rinv_0_lt_compat; exact Hd_pos).
    rewrite exp_ln in Hexp by exact HC.
    fold E in Hexp. unfold Rpower. fold E.
    pose proof (Rmult_le_compat_l (C0 * d) (/ d * / E) (/ C0) ltac:(nra) Hexp) as Hm.
    replace (C0 * d * (/ d * / E)) with (C0 / E) in Hm by (field; lra).
    replace (C0 * d * / C0) with d in Hm by (field; lra).
    exact Hm.
  - intros Hroth eps Heps.
    destruct (Hroth eps Heps) as [C0 [HC Hbnd]].
    exists C0. split; [exact HC |].
    intros p q Hq Hne.
    apply (proj2 (roth_polyhedron_2_feasible_iff alpha p q C0 eps ltac:(lra))).
    pose proof (Hbnd p q Hq Hne) as Hle.
    set (d := Rabs (alpha - IZR p / INR q)) in *.
    assert (Hd_pos : 0 < d) by (unfold d; apply Rabs_pos_lt; intros H0; apply Hne; lra).
    set (E := exp ((2 + eps) * ln (INR q))).
    assert (HE : 0 < E) by (unfold E; apply exp_pos).
    unfold Rpower in Hle; fold E in Hle.
    assert (Hinv : / d * / E <= / C0).
    { pose proof (Rmult_le_compat_r (/ (C0 * d)) (C0 / E) d
                    ltac:(left; apply Rinv_0_lt_compat; nra) Hle) as Hm.
      replace (C0 / E * / (C0 * d)) with (/ d * / E) in Hm by (field; lra).
      replace (d * / (C0 * d)) with (/ C0) in Hm by (field; lra).
      exact Hm. }
    assert (Hln : ln (/ d * / E) <= ln (/ C0)).
    { assert (Hl_pos : 0 < / d * / E) by (apply Rmult_lt_0_compat; apply Rinv_0_lt_compat; assumption).
      destruct Hinv as [Hlt | ->]; [left; apply ln_increasing; assumption | right; reflexivity]. }
    rewrite ln_mult in Hln by (apply Rinv_0_lt_compat; assumption).
    rewrite (ln_Rinv E HE), (ln_Rinv C0 HC) in Hln.
    unfold E in Hln. rewrite ln_exp in Hln. lra.
Qed.

(** ========================================================================= *)
(** 3. MORDELL / SHAFAREVICH / ASYMPTOTIC FLT / ROTH n-TH ROOTS:              *)
(**    ZERO EXTRA POINTS BEYOND [abc_polyhedron_pinpoint]                     *)
(** ========================================================================= *)

Theorem abc_pinpoint_discharges_diophantine_stack :
  abc_polyhedron_pinpoint ->
  (* (a) Roth for every irrational n-th root *)
  (forall m n : nat, (2 <= m)%nat -> (2 <= n)%nat ->
     let alpha := Rpower (INR m) (/ INR n) in
     (forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q) ->
     roth_polyhedron_pinpoint alpha) /\
  (* (b) Effective Shafarevich (genus 1) *)
  (forall R0 : nat, (1 <= R0)%nat ->
     exists M : R, 0 < M /\
       forall A B : nat,
         (1 <= A)%nat -> (1 <= B)%nat ->
         Nat.gcd (4 * A ^ 3) (27 * B ^ 2) = 1%nat ->
         (rad A * rad B * rad (weierstrass_disc_core A B) <= R0)%nat ->
         INR A <= M /\ INR B <= M) /\
  (* (c) Asymptotic FLT & Fermat P03e polyhedron infeasibility *)
  (exists K N0, 0 < K /\
     forall x y z n : nat,
       (N0 <= n)%nat -> fermat_solution x y z n ->
       ~ (exists u, in_polyhedron (fermat_abc_polyhedron K z n) [u])).
Proof.
  intros Hpin.
  pose proof (proj1 abc_pinpoint_iff_abc_conjecture Hpin) as Habc.
  split; [| split].
  - intros m n Hm Hn alpha Hirr.
    apply (proj2 (roth_pinpoint_iff_roth_statement alpha)).
    exact (abc_implies_roth_nth_root m n Habc Hm Hn Hirr).
  - exact (abc_implies_shafarevich_g1_bounded Habc).
  - exact (mordell_fermat_polyhedron_infeasible Habc).
Qed.

(** ========================================================================= *)
(** 4. SHIMURA / RIBET PINPOINT (LEVEL-2 CUSP-FORM DESCENT)                   *)
(** ========================================================================= *)

Definition shimura_level2_pinpoint : Prop :=
  (forall a b c p : nat,
     Z.prime (Z.of_nat p) -> (5 <= p)%nat -> fermat_solution a b c p ->
     inhabited (Weight2CuspForm 2)) /\
  (Weight2CuspForm 2 -> False).

Theorem shimura_pinpoint_implies_flt_prime :
  shimura_level2_pinpoint ->
  forall a b c p : nat,
    Z.prime (Z.of_nat p) -> (5 <= p)%nat -> ~ fermat_solution a b c p.
Proof.
  intros [Hdesc Hdim2] a b c p Hp Hp5 Hsol.
  destruct (Hdesc a b c p Hp Hp5 Hsol) as [f].
  exact (Hdim2 f).
Qed.

(** ========================================================================= *)
(** 5. P113 DIOPHANTINE & FULL-EXPONENT FLT SUBSTITUTION BRIDGES              *)
(** ========================================================================= *)

(** Substituting [abc_polyhedron_pinpoint] also discharges Effective Thue,
    Hall / Mordell curve height bounds, and Fermat-Catalan finiteness
    (via [P113_DiophantineCorollaries]). *)
Theorem abc_pinpoint_discharges_thue_hall_fc :
  abc_polyhedron_pinpoint ->
  (* (a) Effective Thue *)
  (forall (m n : nat) (k : R),
     (2 <= m)%nat -> (3 <= n)%nat -> 0 < k ->
     let alpha := Rpower (INR m) (/ INR n) in
     (forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q) ->
     exists Qmax : R, 0 < Qmax /\
       forall (p q : nat), (1 <= q)%nat ->
         Rabs (INR p ^ n - INR m * INR q ^ n) <= k ->
         INR q <= Qmax) /\
  (* (b) Hall / Mordell curve y^2 = x^3 + k *)
  (exists K : R, 0 < K /\
     forall x y : nat,
       (1 <= x)%nat -> (1 <= y)%nat ->
       Nat.gcd x y = 1%nat -> (x ^ 3 <> y ^ 2)%nat ->
       let M := Nat.max (x ^ 3) (y ^ 2) in
       let k := if Nat.ltb (x ^ 3) (y ^ 2) then (y ^ 2 - x ^ 3)%nat else (x ^ 3 - y ^ 2)%nat in
       Rpower (INR M) (7 / 72) <= K * Rpower (INR k) (13 / 12)) /\
  (* (c) Fermat-Catalan *)
  (forall p q r : nat,
     (2 <= p)%nat -> (2 <= q)%nat -> (2 <= r)%nat ->
     / INR p + / INR q + / INR r < 1 ->
     exists K : R, 0 < K /\
       let delta := 1 - (/ INR p + / INR q + / INR r) in
       forall x y z : nat,
         (1 <= x)%nat -> (1 <= y)%nat -> (1 <= z)%nat ->
         Nat.gcd x y = 1%nat -> (x ^ p + y ^ q = z ^ r)%nat ->
         Rpower (INR (z ^ r)) (delta / 2) <= K).
Proof.
  intros Hpin.
  pose proof (proj1 abc_pinpoint_iff_abc_conjecture Hpin) as Habc.
  split; [| split].
  - intros m n k Hm Hn Hk alpha Hirr.
    exact (abc_implies_effective_thue m n k Habc Hm Hn Hk Hirr).
  - exact (abc_implies_mordell_hall_bound Habc).
  - exact (abc_implies_fermat_catalan_bounded Habc).
Qed.

(** Full-exponent FLT substitution: [shimura_level2_pinpoint] together with
    [n = 3] and [n = 4] discharges FLT for ALL exponents [n >= 3]. *)
Theorem shimura_pinpoint_and_34_implies_flt_all :
  (forall x y z, ~ fermat_solution x y z 3) ->
  (forall x y z, ~ fermat_solution x y z 4) ->
  shimura_level2_pinpoint ->
  forall x y z n, (3 <= n)%nat -> ~ fermat_solution x y z n.
Proof.
  intros H3 H4 Hshim.
  apply flt_3_4_and_primes_ge_5_implies_all_ge_3; [exact H3 | exact H4 |].
  exact (shimura_pinpoint_implies_flt_prime Hshim).
Qed.
