(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ac_VonMangoldtHetCF.v — Von Mangoldt & Heterodyne Ramanujan Continued
 *   Fraction Bridge with Non-Railing Denominator Guarantees
 *
 *  Connects [N15_VonMangoldtLine], [P85s_HeterodyneSum],
 *  [P85d_HeterodyneDifference], [P85n_PrimeRemainderAbel], and
 *  [P87t_RamanujanCFError] (zero higher-P imports, zero [vm_compute], zero
 *  [Admitted], zero custom [Axiom]):
 *    1. Prime-power Cayley coordinate [vm_cf_u p := (p - 1)/(p + 1)] satisfies
 *       [0 < vm_cf_u p < 1] (strictly off the [0] and [1] sentinels) for every
 *       prime [p >= 2], and feeds [P87t.ramanujan_ln_cf_monotone] on
 *       [von_mangoldt (p^k) = ln p].
 *    2. Heterodyne sum & difference Cayley coordinates [het_sum_u psi] and
 *       [het_diff_u psi] stay strictly inside [(0, 1)] for every [0 < psi].
 *    3. Non-railing denominator theorem [het_exp_cf_never_rails]: every
 *       denominator [gcf_q (ram_exp_a psi) ram_exp_b k] is strictly positive
 *       ([>= prod_{j=1}^k (4j+2) > 0]), so CF division never hits the [0]
 *       sentinel, with exact error bound via [P87t.ramanujan_exp_cf_error].
 *    4. Exact [P85d] gap-doubling heterodyne decomposition of
 *       [ln (prime_remainder d q X phi_q c_q)] when [prime_prog_sum > smooth > 0].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Znumtheory Reals Rseries Lra Lia.
From SBP Require Import N15_VonMangoldtLine P85s_HeterodyneSum
                        P85d_HeterodyneDifference P85n_PrimeRemainderAbel
                        P87t_RamanujanCFError.
From SBP Require Export N13b_RamanujanCFLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. VON MANGOLDT PRIME-POWER CAYLEY COORDINATE & RAMANUJAN ln CF           *)
(** ========================================================================= *)

Definition vm_cf_u (p : nat) : R :=
  (INR p - 1) / (INR p + 1).

Lemma vm_cf_u_range : forall p : nat,
  (2 <= p)%nat ->
  0 < vm_cf_u p /\ vm_cf_u p < 1.
Proof.
  intros p Hp. unfold vm_cf_u.
  assert (Hp2 : 2 <= INR p) by (replace 2 with (INR 2) by reflexivity; apply le_INR; exact Hp).
  split.
  - apply Rdiv_lt_0_compat; lra.
  - apply Rmult_lt_reg_r with (r := INR p + 1); [lra |].
    replace ((INR p - 1) / (INR p + 1) * (INR p + 1)) with (INR p - 1) by (field; lra).
    lra.
Qed.

Theorem von_mangoldt_cf_monotone : forall p k n,
  Z.prime (Z.of_nat p) -> (1 <= k)%nat ->
  0 < gcf_q (ram_ln_a (vm_cf_u p)) ram_ln_b n ->
  0 < gcf_q (ram_ln_a (vm_cf_u p)) ram_ln_b (S n) ->
  von_mangoldt (p ^ k)%nat = ln (INR p) /\
  0 < vm_cf_u p /\ vm_cf_u p < 1 /\
  gcf_p (ram_ln_a (vm_cf_u p)) ram_ln_b (S n) /
    gcf_q (ram_ln_a (vm_cf_u p)) ram_ln_b (S n) <=
  gcf_p (ram_ln_a (vm_cf_u p)) ram_ln_b n /
    gcf_q (ram_ln_a (vm_cf_u p)) ram_ln_b n.
Proof.
  intros p k n Hp Hk Hq0 Hq1.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2Z.
  assert (Hp2 : (2 <= p)%nat) by lia.
  destruct (vm_cf_u_range p Hp2) as [Hu0 Hu1].
  repeat split; [apply von_mangoldt_prime_pow; assumption | exact Hu0 | exact Hu1 |].
  apply ramanujan_ln_cf_monotone; [| exact Hq0 | exact Hq1].
  intros j Hj. unfold ram_ln_a.
  pose proof (Rle_0_sqr (INR j)); pose proof (Rle_0_sqr (vm_cf_u p)); unfold Rsqr in *; nra.
Qed.

(** ========================================================================= *)
(** 2. HETERODYNE CAYLEY COORDINATES & NON-RAILING EXP CF DENOMINATORS        *)
(** ========================================================================= *)

Definition het_sum_u (psi : R) : R :=
  exp (- psi) / (2 + exp (- psi)).

Definition het_diff_u (psi : R) : R :=
  exp (- psi) / (2 - exp (- psi)).

Lemma het_cayley_in_unit_open : forall psi,
  0 < psi ->
  0 < het_sum_u psi /\ het_sum_u psi < 1 / 3 /\
  0 < het_diff_u psi /\ het_diff_u psi < 1.
Proof.
  intros psi Hpsi.
  assert (He_pos : 0 < exp (- psi)) by apply exp_pos.
  assert (He_lt1 : exp (- psi) < 1).
  { rewrite <- exp_0. apply exp_increasing; lra. }
  unfold het_sum_u, het_diff_u. repeat split.
  - apply Rdiv_lt_0_compat; lra.
  - apply Rmult_lt_reg_r with (r := 2 + exp (- psi)); [lra |].
    replace (exp (- psi) / (2 + exp (- psi)) * (2 + exp (- psi)))
      with (exp (- psi)) by (field; lra). lra.
  - apply Rdiv_lt_0_compat; lra.
  - apply Rmult_lt_reg_r with (r := 2 - exp (- psi)); [lra |].
    replace (exp (- psi) / (2 - exp (- psi)) * (2 - exp (- psi)))
      with (exp (- psi)) by (field; lra). lra.
Qed.

(** Non-railing guarantee: for any [psi <> 0], every Ramanujan [exp] CF
    denominator [gcf_q] is strictly positive (never hits the [0] sentinel),
    and consecutive convergents satisfy the exact [P87t] error bound. *)
Theorem het_exp_cf_never_rails : forall psi k,
  psi <> 0 ->
  0 < Rprod_from1 ram_exp_b k /\
  Rprod_from1 ram_exp_b k <= gcf_q (ram_exp_a psi) ram_exp_b k /\
  gcf_q (ram_exp_a psi) ram_exp_b k <> 0 /\
  Rabs (gcf_p (ram_exp_a psi) ram_exp_b (S k) / gcf_q (ram_exp_a psi) ram_exp_b (S k) -
        gcf_p (ram_exp_a psi) ram_exp_b k / gcf_q (ram_exp_a psi) ram_exp_b k) <=
    Rprod_from1 (ram_exp_a psi) (S k) /
      (Rprod_from1 ram_exp_b k * Rprod_from1 ram_exp_b (S k)).
Proof.
  intros psi k Hpsi.
  assert (Ha : forall j, (1 <= j)%nat -> 0 < ram_exp_a psi j).
  { intros j _. unfold ram_exp_a.
    destruct (Rtotal_order psi 0) as [Hlt | [H0 | Hgt]]; [nra | contradiction | nra]. }
  assert (Hb : forall j, (1 <= j)%nat -> 0 < ram_exp_b j).
  { intros j Hj. unfold ram_exp_b. pose proof (pos_INR j). lra. }
  pose proof (Rprod_from1_pos ram_exp_b k Hb) as Hpb.
  pose proof (gcf_q_pos_lower (ram_exp_a psi) ram_exp_b k (fun j Hj => Rlt_le _ _ (Ha j Hj)) Hb)
    as [Hle Hpos].
  repeat split; [exact Hpb | exact Hle | lra | apply ramanujan_exp_cf_error; assumption].
Qed.

(** ========================================================================= *)
(** 3. EXACT P85d HETERODYNE PHASE DECOMPOSITION OF prime_remainder           *)
(** ========================================================================= *)

Theorem prime_remainder_heterodyne_phase_exact :
  forall d q X phi_q c_q,
  let x := prime_prog_sum d q X in
  let y := ln (INR X) / phi_q + c_q in
  0 < y -> y < x ->
  let psi := ln x - ln y in
  0 < psi /\
  ln (prime_remainder d q X phi_q c_q) = ln x + corr_diff psi /\
  0 < het_diff_u psi /\ het_diff_u psi < 1.
Proof.
  intros d q X phi_q c_q x y Hy Hxy psi.
  assert (Hx : 0 < x) by lra.
  assert (Hpsi : 0 < psi).
  { unfold psi. pose proof (ln_increasing y x Hy Hxy). lra. }
  destruct (het_cayley_in_unit_open psi Hpsi) as [_ [_ [Hu0 Hu1]]].
  repeat split; [exact Hpsi | | exact Hu0 | exact Hu1].
  unfold prime_remainder, corr_diff, psi.
  fold x.
  replace (x - ln (INR X) / phi_q - c_q) with (x - y) by (unfold y; ring).
  replace (x - y) with (x * (1 - exp (- (ln x - ln y)))).
  - rewrite ln_mult; [reflexivity | exact Hx |].
    assert (He : exp (- (ln x - ln y)) < 1) by (rewrite <- exp_0; apply exp_increasing; unfold psi in Hpsi; lra).
    lra.
  - replace (- (ln x - ln y)) with (ln y + - ln x) by ring.
    rewrite exp_plus, exp_Ropp, exp_ln, exp_ln by assumption.
    field; lra.
Qed.

(** ========================================================================= *)
(** 4. FULL Un_cv CONVERGENCE OF BOTH RAMANUJAN exp AND ln CONTINUED FRACTIONS *)
(** ========================================================================= *)

Theorem von_mangoldt_and_het_cf_converges_un_cv : forall (p : nat) (psi : R),
  (2 <= p)%nat ->
  Un_cv (ram_exp_mobius psi) (exp psi) /\
  (exists L : R, 0 <= L /\
    Un_cv (fun k => gcf_p (ram_ln_a (vm_cf_u p)) ram_ln_b k /
                    gcf_q (ram_ln_a (vm_cf_u p)) ram_ln_b k) L).
Proof.
  intros p psi Hp.
  split; [exact (ram_exp_mobius_cv_exp psi) |].
  destruct (vm_cf_u_range p Hp) as [Hu0 Hu1].
  apply (ramanujan_ln_cf_converges (vm_cf_u p)).
  rewrite Rabs_pos_eq by lra. lra.
Qed.
