(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P109_ABC.v — The ABC Conjecture on the SBP Cylinder Stack.
 *
 *  Pure composition reusing existing SBP proof modules with zero duplicated
 *  helpers:
 *    - N14_DivisorConvLine        (`gcd_divide_coprime`)
 *    - N15_VonMangoldtLine        (`ln_le_compat`)
 *    - P01_BaseVariantCylinder    (`bvcyl_rebase`)
 *    - P02b_PrimePositionCylinder (`pp_rho`, `pp_inv_rho_eq_ln`,
 *                                  `pp_ratio_base_invariant`, `pp_strictly_ordered`)
 *    - P85_LogNoExpAddSub, P85s_HeterodyneSum, P85d_HeterodyneDifference
 *                                 (`corr_sum`, `corr_diff`, `phase`,
 *                                  `sum_decomposition`, `sum_correction_range`,
 *                                  `diff_decomposition`, `diff_pole_bound`)
 *    - P00R1_StarHeightSandwich (`star_inequality_cyl`, `star_window_elim`)
 *    - P96d_CFChainSelect         (`ln_ratio_u`, `bucket_u`, `ln_linear`)
 *    - N16_RadicalLine            (`rad`, `rad_pos`, `rad_ge_2`, `rad_coprime_mul`,
 *                                  `rad_prime_pow`, `is_prime_spf_iff_Zprime`,
 *                                  `ln_rad_ge_ln2`)
 *
 *  Mathematical honesty:
 *    The ABC conjecture is an open problem. Like P108_Riemann.v, this file
 *    DOES NOT claim to prove [abc_conjecture]. Instead, it proves:
 *      1. Pairwise coprimality, radical cylinder splitting, and base-invariance
 *         of ABC quality [abc_quality lnB a b c].
 *      2. Exact heterodyne sum and difference decompositions of [a + b = c]
 *         on the cylinder (P85s / P85d), with the [ln 2 / lnB] sum ceiling and
 *         [- ln psi / lnB] difference pole.
 *      3. Mandatory two-site collapse localization via P87m [star_inequality_cyl]
 *         and [star_window_elim]: for any triple with [c >= 3] and quality
 *         [q >= 1], BOTH [c] AND [max(a, b)] must be non-squarefree, their
 *         combined collapse satisfies
 *           [rho(a) + (1 - 1/q) * rho(c) <= rad_collapse(a) + rad_collapse(c)],
 *         and [min(a, b)]'s collapse is approximated directly by the CF
 *         rational term [2 * u / lnB] ([u = (b - K*c)/(b + K*c)]) with exact
 *         error bound [<= (2 * U^2 / (1 - U^2) * |u|) / lnB] via P96d
 *         [ln_ratio_u], [bucket_u], and [ln_linear] (no [exp], no pole).
 *      4. Squarefree obstruction corollary ([abc_squarefree_quality_lt_1]).
 *      5. Exact equivalence [abc_conjecture <-> abc_cylinder_height_form lnB]
 *         for every [lnB > 0], plus base invariance.
 *      6. Verified concrete ABC hit [1 + 2^3 = 3^2] ([1 + 8 = 9]) with
 *         [rad(1*8*9) = 6] and [1 < abc_quality lnB 1 8 9] for all [lnB > 0].
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Rpower Lra Arith PeanoNat Lia List.
From SBP Require Import N14_DivisorConvLine N15_VonMangoldtLine
                        N16_RadicalLine P00R1_StarHeightSandwich
                        P01_BaseVariantCylinder P02b_PrimePositionCylinder
                        P03e_HalfSpacePolyhedron
                        P85_LogNoExpAddSub P85s_HeterodyneSum
                        P85d_HeterodyneDifference
                        P96d_CFChainSelect.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. ABC TRIPLES, PAIRWISE COPRIMALITY & RADICAL CYLINDER SPLIT             *)
(** ========================================================================= *)

Definition abc_triple (a b c : nat) : Prop :=
  (1 <= a)%nat /\ (1 <= b)%nat /\ (a + b = c)%nat /\ Nat.gcd a b = 1%nat.

Lemma abc_triple_sym : forall a b c : nat,
  abc_triple a b c -> abc_triple b a c.
Proof.
  intros a b c [Ha [Hb [Hsum Hcop]]].
  repeat split; [exact Hb | exact Ha | lia | rewrite Nat.gcd_comm; exact Hcop].
Qed.

Lemma gcd_add_r : forall a b : nat,
  Nat.gcd a (a + b) = Nat.gcd a b.
Proof.
  intros a b. apply Nat.divide_antisym.
  - apply Nat.gcd_greatest; [apply Nat.gcd_divide_l |].
    destruct (Nat.gcd_divide_l a (a + b)) as [k1 Hk1].
    destruct (Nat.gcd_divide_r a (a + b)) as [k2 Hk2].
    exists (k2 - k1)%nat. nia.
  - apply Nat.gcd_greatest; [apply Nat.gcd_divide_l |].
    apply Nat.divide_add_r; [apply Nat.gcd_divide_l | apply Nat.gcd_divide_r].
Qed.

Theorem abc_pairwise_coprime : forall a b c : nat,
  abc_triple a b c ->
  Nat.gcd a c = 1%nat /\ Nat.gcd b c = 1%nat /\ Nat.gcd (a * b) c = 1%nat.
Proof.
  intros a b c [Ha [Hb [Hsum Hcop]]].
  assert (Hac : Nat.gcd a c = 1%nat) by (rewrite <- Hsum, gcd_add_r; exact Hcop).
  assert (Hbc : Nat.gcd b c = 1%nat) by (rewrite <- Hsum, Nat.add_comm, gcd_add_r, Nat.gcd_comm; exact Hcop).
  repeat split; [exact Hac | exact Hbc |].
  apply Nat.divide_1_r.
  set (d := Nat.gcd (a * b) c).
  assert (Hda : Nat.gcd d a = 1%nat).
  { apply (gcd_divide_coprime c a d); [rewrite Nat.gcd_comm; exact Hac | apply Nat.gcd_divide_r]. }
  assert (Hdb : Nat.divide d b) by (apply (Nat.gauss d a b); [apply Nat.gcd_divide_l | exact Hda]).
  rewrite <- Hbc. apply Nat.gcd_greatest; [exact Hdb | apply Nat.gcd_divide_r].
Qed.

Theorem abc_rad_mul : forall a b c : nat,
  abc_triple a b c ->
  rad (a * b * c)%nat = (rad a * rad b * rad c)%nat.
Proof.
  intros a b c H.
  destruct (abc_pairwise_coprime a b c H) as [_ [_ Habc]].
  destruct H as [Ha [Hb [Hsum Hcop]]].
  rewrite (rad_coprime_mul (a * b) c ltac:(nia) ltac:(lia) Habc).
  rewrite (rad_coprime_mul a b Ha Hb Hcop). reflexivity.
Qed.

Theorem abc_rad_rho_split : forall lnB a b c,
  lnB <> 0 -> abc_triple a b c ->
  pp_rho lnB (rad (a * b * c)%nat) =
  pp_rho lnB (rad a) + pp_rho lnB (rad b) + pp_rho lnB (rad c).
Proof.
  intros lnB a b c HlnB H.
  rewrite (abc_rad_mul a b c H).
  rewrite (pp_mul_is_add lnB (rad a * rad b)%nat (rad c) HlnB
             ltac:(pose proof (rad_pos a); pose proof (rad_pos b); nia) (rad_pos c)).
  rewrite (pp_mul_is_add lnB (rad a) (rad b) HlnB (rad_pos a) (rad_pos b)).
  reflexivity.
Qed.

(** Cylinder collapse (radical defect) of [n] on the prime-position cylinder. *)
Definition rad_collapse (lnB : R) (n : nat) : R :=
  pp_rho lnB n - pp_rho lnB (rad n).

Lemma rad_rho_ge_ln2 : forall lnB n,
  0 < lnB -> (2 <= n)%nat ->
  ln 2 / lnB <= pp_rho lnB (rad n).
Proof.
  intros lnB n HlnB Hn.
  unfold pp_rho, pp_cyl; cbn [bv_rho].
  unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact HlnB |].
  apply ln_rad_ge_ln2; exact Hn.
Qed.

(** ========================================================================= *)
(** 2. ABC QUALITY AND BASE INVARIANCE (VIA P02b.pp_ratio_base_invariant)     *)
(** ========================================================================= *)

Definition abc_quality (a b c : nat) : R :=
  ln (INR c) / ln (INR (rad (a * b * c)%nat)).

Lemma abc_rad_ge_2 : forall a b c : nat,
  abc_triple a b c -> (2 <= rad (a * b * c)%nat)%nat.
Proof.
  intros a b c [Ha [Hb [Hsum _]]]. apply rad_ge_2.
  assert (Hab : (1 <= a * b)%nat) by nia. nia.
Qed.

Lemma abc_rad_rho_pos : forall lnB a b c,
  0 < lnB -> abc_triple a b c -> 0 < pp_rho lnB (rad (a * b * c)%nat).
Proof.
  intros lnB a b c HlnB H.
  pose proof (abc_rad_ge_2 a b c H) as Hr2.
  rewrite <- (pp_unit_at_mirror lnB ltac:(lra)).
  apply pp_strictly_ordered; [exact HlnB | lia | lia].
Qed.

Lemma pp_rho_nonneg_of_pos : forall lnB n,
  0 < lnB -> (1 <= n)%nat -> 0 <= pp_rho lnB n.
Proof.
  intros lnB n HlnB Hn.
  rewrite <- (pp_unit_at_mirror lnB ltac:(lra)).
  destruct (Nat.eq_dec n 1%nat) as [-> | Hne]; [right; reflexivity |].
  left. apply pp_strictly_ordered; [exact HlnB | lia | lia].
Qed.

Theorem abc_quality_base_invariant : forall lnB a b c,
  lnB <> 0 -> abc_triple a b c ->
  pp_rho lnB c / pp_rho lnB (rad (a * b * c)%nat) = abc_quality a b c.
Proof.
  intros lnB a b c HlnB Htr.
  unfold abc_quality, pp_rho, pp_cyl; cbn [bv_rho].
  assert (Hr2 : (2 <= rad (a * b * c)%nat)%nat) by (apply abc_rad_ge_2; exact Htr).
  assert (Hlnr_nz : ln (INR (rad (a * b * c)%nat)) <> 0).
  { assert (Hpos : 0 < ln (INR (rad (a * b * c)%nat))).
    { rewrite <- ln_1; apply ln_increasing; [lra | replace 1 with (INR 1) by reflexivity; apply lt_INR; lia]. }
    lra. }
  field; split; assumption.
Qed.

(** ========================================================================= *)
(** 3. HETERODYNE SUM & DIFFERENCE DECOMPOSITION OF a + b = c (P85s / P85d)   *)
(** ========================================================================= *)

Lemma exp_pp_rho_mul : forall lnB n,
  lnB <> 0 -> (1 <= n)%nat ->
  exp (pp_rho lnB n * lnB) = INR n.
Proof.
  intros lnB n HlnB Hn.
  replace (pp_rho lnB n * lnB) with (bvcyl_inv_rho (pp_cyl lnB n))
    by (unfold bvcyl_inv_rho, pp_rho, pp_cyl; cbn [bv_rho bv_lnB]; ring).
  rewrite (pp_inv_rho_eq_ln lnB n HlnB).
  apply exp_ln, lt_0_INR; lia.
Qed.

(** Exact heterodyne sum decomposition of [a + b = c] on the cylinder. *)
Theorem abc_heterodyne_sum_exact : forall lnB a b c,
  0 < lnB -> abc_triple a b c ->
  pp_rho lnB c =
  pp_rho lnB a + corr_sum (phase lnB lnB (pp_rho lnB a) (pp_rho lnB b)) / lnB.
Proof.
  intros lnB a b c HlnB [Ha [Hb [Hsum _]]].
  assert (Hnz : lnB <> 0) by lra.
  pose proof (sum_decomposition lnB lnB (pp_rho lnB a) (pp_rho lnB b)) as Hsd.
  rewrite (exp_pp_rho_mul lnB a Hnz Ha), (exp_pp_rho_mul lnB b Hnz Hb) in Hsd.
  rewrite <- plus_INR, Hsum in Hsd.
  unfold pp_rho at 1; unfold pp_cyl; cbn [bv_rho]. rewrite Hsd. field; exact Hnz.
Qed.

(** Sum cylinder ceiling: for [b <= a], [a + b = c] advances the cylinder
    position strictly above [rho(a)] and by at most [ln 2 / lnB]. *)
Theorem abc_sum_cylinder_bounds : forall lnB a b c,
  0 < lnB -> abc_triple a b c -> (b <= a)%nat ->
  pp_rho lnB a < pp_rho lnB c <= pp_rho lnB a + ln 2 / lnB.
Proof.
  intros lnB a b c HlnB H Hba.
  rewrite (abc_heterodyne_sum_exact lnB a b c HlnB H).
  destruct H as [Ha [Hb _]].
  assert (Hpsi : 0 <= phase lnB lnB (pp_rho lnB a) (pp_rho lnB b)).
  { rewrite phase_unfold.
    assert (Hle : pp_rho lnB b <= pp_rho lnB a).
    { destruct (Nat.eq_dec b a) as [-> | Hne]; [right; reflexivity |].
      left. apply pp_strictly_ordered; [exact HlnB | exact Hb | lia]. }
    nra. }
  pose proof (sum_correction_range _ Hpsi) as [Hlo Hhi].
  assert (Hinv : 0 < / lnB) by (apply Rinv_0_lt_compat; exact HlnB).
  unfold Rdiv. split; nra.
Qed.

(** Exact heterodyne difference decomposition of [c - b = a] on the cylinder. *)
Theorem abc_heterodyne_diff_exact : forall lnB a b c,
  0 < lnB -> abc_triple a b c ->
  pp_rho lnB a =
  pp_rho lnB c + corr_diff (phase lnB lnB (pp_rho lnB c) (pp_rho lnB b)) / lnB.
Proof.
  intros lnB a b c HlnB [Ha [Hb [Hsum _]]].
  assert (Hnz : lnB <> 0) by lra.
  assert (Hpsi : 0 < phase lnB lnB (pp_rho lnB c) (pp_rho lnB b)).
  { rewrite phase_unfold.
    pose proof (pp_strictly_ordered lnB b c HlnB Hb ltac:(lia)). nra. }
  pose proof (diff_decomposition lnB lnB (pp_rho lnB c) (pp_rho lnB b) Hpsi) as Hdd.
  rewrite (exp_pp_rho_mul lnB c Hnz ltac:(lia)), (exp_pp_rho_mul lnB b Hnz Hb) in Hdd.
  replace (INR c - INR b) with (INR a) in Hdd by (rewrite <- Hsum, plus_INR; ring).
  unfold pp_rho at 1; unfold pp_cyl; cbn [bv_rho]. rewrite Hdd. field; exact Hnz.
Qed.

(** Difference pole lower bound: when [b] is close to [c], [rho(c) - rho(a)]
    is forced at least [- ln psi / lnB] via P85d [diff_pole_bound]. *)
Theorem abc_diff_pole_gap_bound : forall lnB a b c,
  0 < lnB -> abc_triple a b c ->
  - ln (phase lnB lnB (pp_rho lnB c) (pp_rho lnB b)) / lnB <=
  pp_rho lnB c - pp_rho lnB a.
Proof.
  intros lnB a b c HlnB H.
  rewrite (abc_heterodyne_diff_exact lnB a b c HlnB H).
  destruct H as [Ha [Hb [Hsum _]]].
  assert (Hpsi : 0 < phase lnB lnB (pp_rho lnB c) (pp_rho lnB b)).
  { rewrite phase_unfold.
    pose proof (pp_strictly_ordered lnB b c HlnB Hb ltac:(lia)). nra. }
  pose proof (diff_pole_bound _ Hpsi) as [Hle _].
  assert (Hinv : 0 < / lnB) by (apply Rinv_0_lt_compat; exact HlnB).
  replace (pp_rho lnB c - (pp_rho lnB c + corr_diff (phase lnB lnB (pp_rho lnB c) (pp_rho lnB b)) / lnB))
    with (- corr_diff (phase lnB lnB (pp_rho lnB c) (pp_rho lnB b)) / lnB) by (field; lra).
  unfold Rdiv. nra.
Qed.

(** ========================================================================= *)
(** 4. MANDATORY TWO-SITE COLLAPSE & POLE SQUEEZING (VIA P87m)                *)
(** ========================================================================= *)

Lemma abc_rad_eq_div_quality : forall lnB a b c,
  0 < lnB -> abc_triple a b c ->
  pp_rho lnB (rad (a * b * c)%nat) = pp_rho lnB c / abc_quality a b c.
Proof.
  intros lnB a b c HlnB H.
  assert (Hrpos : 0 < pp_rho lnB (rad (a * b * c)%nat)) by (apply abc_rad_rho_pos; assumption).
  assert (Hcpos : 0 < pp_rho lnB c).
  { destruct H as [Ha [Hb [Hsum _]]].
    rewrite <- (pp_unit_at_mirror lnB ltac:(lra)).
    apply pp_strictly_ordered; [exact HlnB | lia | lia]. }
  rewrite <- (abc_quality_base_invariant lnB a b c ltac:(lra) H).
  field. split; lra.
Qed.

(** Quantitative collapse lower bound in [c], via [P87m.star_inequality_cyl]
    cancelling [h_main = pp_rho lnB (rad (a*b*c))] against [V = pp_rho lnB c]. *)
Theorem abc_collapse_c_lower : forall lnB a b c,
  0 < lnB -> abc_triple a b c ->
  pp_rho lnB (rad a) + pp_rho lnB (rad b)
    + (1 - / abc_quality a b c) * pp_rho lnB c
  <= rad_collapse lnB c.
Proof.
  intros lnB a b c HlnB H.
  pose proof (abc_rad_rho_split lnB a b c ltac:(lra) H) as Hsplit.
  pose proof (abc_rad_eq_div_quality lnB a b c HlnB H) as Hq.
  pose proof (star_inequality_cyl
                (pp_rho lnB (rad (a * b * c)%nat))
                (pp_rho lnB c) 0 1 1
                (pp_rho lnB (rad a) + pp_rho lnB (rad b) - rad_collapse lnB c)
                (- (1 - / abc_quality a b c) * pp_rho lnB c) 0
                ltac:(lra)) as Hstar.
  unfold rad_collapse, Rdiv in *.
  assert (H1 : pp_rho lnB (rad (a * b * c)%nat) <=
               (pp_rho lnB c + 2 * 0) * / 1 + - (1 - / abc_quality a b c) * pp_rho lnB c)
    by (rewrite Hq; lra).
  assert (H2 : (pp_rho lnB c + 2 * 0) * / 1 <=
               pp_rho lnB (rad (a * b * c)%nat) -
               1 * (pp_rho lnB (rad a) + pp_rho lnB (rad b) - (pp_rho lnB c - pp_rho lnB (rad c))) + 0)
    by (rewrite Hsplit; lra).
  specialize (Hstar H1 H2). lra.
Qed.

(** Mandatory collapse in [c]: for [c >= 3] and quality [q >= 1], [c] CANNOT
    be squarefree (regardless of how much [a] and [b] collapse). *)
Theorem abc_c_must_collapse : forall lnB a b c,
  0 < lnB -> abc_triple a b c -> (3 <= c)%nat ->
  1 <= abc_quality a b c ->
  0 < rad_collapse lnB c /\ rad c <> c.
Proof.
  intros lnB a b c HlnB H Hc3 Hq1.
  pose proof (abc_collapse_c_lower lnB a b c HlnB H) as Hlo.
  destruct H as [Ha [Hb [Hsum Hcop]]].
  assert (Hqinv : / abc_quality a b c <= 1).
  { rewrite <- Rinv_1. apply Rinv_le_contravar; lra. }
  assert (Hcpos : 0 <= pp_rho lnB c) by (apply pp_rho_nonneg_of_pos; [exact HlnB | lia]).
  assert (Hra : 0 <= pp_rho lnB (rad a)) by (apply pp_rho_nonneg_of_pos; [exact HlnB | apply rad_pos]).
  assert (Hrb : 0 <= pp_rho lnB (rad b)) by (apply pp_rho_nonneg_of_pos; [exact HlnB | apply rad_pos]).
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hsum_pos : 0 < pp_rho lnB (rad a) + pp_rho lnB (rad b)).
  { destruct (le_lt_dec 2 a) as [Ha2 | Ha1].
    - pose proof (rad_rho_ge_ln2 lnB a HlnB Ha2) as H2.
      assert (0 < ln 2 / lnB) by (apply Rdiv_lt_0_compat; lra). lra.
    - assert (Hb2 : (2 <= b)%nat) by lia.
      pose proof (rad_rho_ge_ln2 lnB b HlnB Hb2) as H2.
      assert (0 < ln 2 / lnB) by (apply Rdiv_lt_0_compat; lra). lra. }
  assert (Hpos : 0 < rad_collapse lnB c) by nra.
  split; [exact Hpos | intros Hsf; unfold rad_collapse in Hpos; rewrite Hsf in Hpos; lra].
Qed.

(** Quantitative collapse lower bound in [a], combining [P87m.star_inequality_cyl]
    with [abc_heterodyne_sum_exact]. *)
Theorem abc_collapse_max_summand_lower : forall lnB a b c,
  0 < lnB -> abc_triple a b c ->
  pp_rho lnB (rad b)
    + (pp_rho lnB (rad c) - corr_sum (phase lnB lnB (pp_rho lnB a) (pp_rho lnB b)) / lnB)
    + (1 - / abc_quality a b c) * pp_rho lnB c
  <= rad_collapse lnB a.
Proof.
  intros lnB a b c HlnB H.
  pose proof (abc_rad_rho_split lnB a b c ltac:(lra) H) as Hsplit.
  pose proof (abc_rad_eq_div_quality lnB a b c HlnB H) as Hq.
  pose proof (abc_heterodyne_sum_exact lnB a b c HlnB H) as Hsum.
  pose proof (star_inequality_cyl
                (pp_rho lnB (rad (a * b * c)%nat))
                (pp_rho lnB a) 0 1 1
                (pp_rho lnB (rad b) + pp_rho lnB (rad c) - rad_collapse lnB a)
                (corr_sum (phase lnB lnB (pp_rho lnB a) (pp_rho lnB b)) / lnB
                 - (1 - / abc_quality a b c) * pp_rho lnB c) 0
                ltac:(lra)) as Hstar.
  unfold rad_collapse, Rdiv in *.
  assert (H1 : pp_rho lnB (rad (a * b * c)%nat) <=
               (pp_rho lnB a + 2 * 0) * / 1 +
               (corr_sum (phase lnB lnB (pp_rho lnB a) (pp_rho lnB b)) * / lnB
                - (1 - / abc_quality a b c) * pp_rho lnB c))
    by (rewrite Hq, Hsum; lra).
  assert (H2 : (pp_rho lnB a + 2 * 0) * / 1 <=
               pp_rho lnB (rad (a * b * c)%nat) -
               1 * (pp_rho lnB (rad b) + pp_rho lnB (rad c) - (pp_rho lnB a - pp_rho lnB (rad a))) + 0)
    by (rewrite Hsplit; lra).
  specialize (Hstar H1 H2). lra.
Qed.

(** Mandatory collapse in [max(a, b)]: for [b <= a], [c >= 3], and quality
    [q >= 1], the larger summand [a] CANNOT be squarefree (even if [c] collapses
    maximally to [rad c = 2]). *)
Theorem abc_max_summand_must_collapse : forall lnB a b c,
  0 < lnB -> abc_triple a b c -> (b <= a)%nat -> (3 <= c)%nat ->
  1 <= abc_quality a b c ->
  0 < rad_collapse lnB a /\ rad a <> a.
Proof.
  intros lnB a b c HlnB H Hba Hc3 Hq1.
  pose proof (abc_collapse_max_summand_lower lnB a b c HlnB H) as Hlo.
  destruct H as [Ha [Hb [Hsum Hcop]]].
  assert (Hblta : (b < a)%nat).
  { destruct (Nat.eq_dec b a) as [Heq | Hne]; [| lia].
    subst b. rewrite Nat.gcd_diag in Hcop. lia. }
  assert (Hpsi : 0 < phase lnB lnB (pp_rho lnB a) (pp_rho lnB b)).
  { rewrite phase_unfold.
    pose proof (pp_strictly_ordered lnB b a HlnB Hb Hblta). nra. }
  assert (Hcorr_lt : corr_sum (phase lnB lnB (pp_rho lnB a) (pp_rho lnB b)) < ln 2).
  { unfold corr_sum. apply ln_increasing.
    - pose proof (exp_pos (- phase lnB lnB (pp_rho lnB a) (pp_rho lnB b))). lra.
    - pose proof (exp_neg_lt_1 _ Hpsi). lra. }
  pose proof (rad_rho_ge_ln2 lnB c HlnB ltac:(lia)) as Hrc2.
  assert (Hrb : 0 <= pp_rho lnB (rad b)) by (apply pp_rho_nonneg_of_pos; [exact HlnB | apply rad_pos]).
  assert (Hcpos : 0 <= pp_rho lnB c) by (apply pp_rho_nonneg_of_pos; [exact HlnB | lia]).
  assert (Hqinv : / abc_quality a b c <= 1) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra).
  assert (Hinv : 0 < / lnB) by (apply Rinv_0_lt_compat; exact HlnB).
  assert (Hdiff_pos : 0 < pp_rho lnB (rad c) - corr_sum (phase lnB lnB (pp_rho lnB a) (pp_rho lnB b)) / lnB).
  { unfold Rdiv in *. nra. }
  assert (Hpos : 0 < rad_collapse lnB a) by nra.
  split; [exact Hpos | intros Hsf; unfold rad_collapse in Hpos; rewrite Hsf in Hpos; lra].
Qed.

(** Combined two-site collapse budget on [(a, c)] via [P87m.star_window_elim]:
    even at [q = 1], [rad_collapse(a) + rad_collapse(c)] must absorb at least
    the entire cylinder height [pp_rho lnB a]. *)
Theorem abc_two_site_collapse_budget : forall lnB a b c,
  0 < lnB -> abc_triple a b c ->
  pp_rho lnB a + (1 - / abc_quality a b c) * pp_rho lnB c
  <= rad_collapse lnB a + rad_collapse lnB c.
Proof.
  intros lnB a b c HlnB H.
  pose proof (abc_rad_rho_split lnB a b c ltac:(lra) H) as Hsplit.
  pose proof (abc_rad_eq_div_quality lnB a b c HlnB H) as Hq.
  assert (Hrb : 0 <= pp_rho lnB (rad b)) by (apply pp_rho_nonneg_of_pos; [exact HlnB | apply rad_pos]).
  pose proof (star_window_elim
                (pp_rho lnB a - (rad_collapse lnB a + rad_collapse lnB c))
                (pp_rho lnB (rad (a * b * c)%nat))
                (pp_rho lnB (rad b)) 1
                (- pp_rho lnB c)
                (pp_rho lnB c / abc_quality a b c)) as Hwin.
  unfold rad_collapse, Rdiv in *.
  assert (H1 : pp_rho lnB a - (pp_rho lnB a - pp_rho lnB (rad a) + (pp_rho lnB c - pp_rho lnB (rad c)))
               - pp_rho lnB (rad (a * b * c)%nat) + 1 * pp_rho lnB (rad b) <= - pp_rho lnB c)
    by (rewrite Hsplit; lra).
  assert (H2 : pp_rho lnB (rad (a * b * c)%nat) - 1 * pp_rho lnB (rad b) <=
               pp_rho lnB c * / abc_quality a b c)
    by (rewrite Hq; lra).
  specialize (Hwin H1 H2). lra.
Qed.

(** CF-cross evaluation of [rad_collapse lnB b] via [P96d] ([ln_ratio_u],
    [bucket_u], [ln_linear]): for any rebase anchor [K > 0] and bucket half-width
    [0 <= d < 1] with [|b/c - K| <= d * K], [rad_collapse lnB b] is given by the
    rational CF term [2 * u / lnB] ([u = (b - K*c)/(b + K*c)]) within
    [(2 * U^2 / (1 - U^2) * |u|) / lnB], with zero [exp] and no pole. *)
Theorem abc_min_summand_cf_cross_bound : forall lnB K d a b c,
  0 < lnB -> 0 < K -> 0 <= d < 1 -> abc_triple a b c ->
  Rabs (INR b / INR c - K) <= d * K ->
  let u := (INR b - K * INR c) / (INR b + K * INR c) in
  let U := d / (2 - d) in
  Rabs (rad_collapse lnB b -
        (pp_rho lnB c + (ln K + 2 * u) / lnB - pp_rho lnB (rad b)))
  <= (2 * U ^ 2 / (1 - U ^ 2) * Rabs u) / lnB.
Proof.
  intros lnB K d a b c HlnB HK Hd H Hbuck u U.
  destruct H as [Ha [Hb [Hsum _]]].
  assert (Hb_pos : 0 < INR b) by (apply lt_0_INR; lia).
  assert (Hc_pos : 0 < INR c) by (apply lt_0_INR; lia).
  assert (Hbc_pos : 0 < INR b / INR c) by (apply Rdiv_lt_0_compat; lra).
  assert (Hu_eq : u = (INR b / INR c - K) / (INR b / INR c + K)).
  { unfold u. field. repeat split; nra. }
  assert (HU : 0 <= U < 1).
  { unfold U. split.
    - unfold Rdiv. apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra].
    - apply Rmult_lt_reg_r with (2 - d); [lra | unfold Rdiv; rewrite Rmult_assoc, Rinv_l by lra; lra]. }
  assert (Hu_le : Rabs u <= U).
  { rewrite Hu_eq. apply (bucket_u (INR b / INR c) K d HK ltac:(lra) Hbuck). }
  pose proof (ln_linear U u HU Hu_le) as Hlin.
  assert (Hbc_ln : ln (INR b) - ln (INR c) = ln K + (ln (1 + u) - ln (1 - u))).
  { replace (ln (INR b) - ln (INR c)) with (ln (INR b / INR c)).
    - replace (INR b / INR c) with (K * ((INR b / INR c) / K)) at 1 by (field; lra).
      rewrite ln_mult; [| exact HK | apply Rdiv_lt_0_compat; lra].
      rewrite (ln_ratio_u (INR b / INR c) K Hbc_pos HK), <- Hu_eq. reflexivity.
    - unfold Rdiv. rewrite ln_mult, ln_Rinv by (try apply Rinv_0_lt_compat; lra). ring. }
  assert (Hdiff_eq :
    rad_collapse lnB b - (pp_rho lnB c + (ln K + 2 * u) / lnB - pp_rho lnB (rad b))
    = lin_err u / lnB).
  { unfold rad_collapse, lin_err, pp_rho, pp_cyl; cbn [bv_rho].
    replace (ln (INR b) / lnB - ln (INR (rad b)) / lnB -
             (ln (INR c) / lnB + (ln K + 2 * u) / lnB - ln (INR (rad b)) / lnB))
      with ((ln (INR b) - ln (INR c) - ln K - 2 * u) / lnB) by (field; lra).
    rewrite Hbc_ln. field. lra. }
  rewrite Hdiff_eq.
  unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ lnB)) by (left; apply Rinv_0_lt_compat; exact HlnB).
  apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact HlnB | exact Hlin].
Qed.

(** Squarefree quality obstruction: immediate corollary of [abc_c_must_collapse]. *)
Theorem abc_squarefree_quality_lt_1 : forall lnB a b c,
  0 < lnB -> abc_triple a b c ->
  rad a = a -> rad b = b -> rad c = c ->
  (2 <= a * b)%nat ->
  pp_rho lnB c < pp_rho lnB (rad (a * b * c)%nat) /\
  abc_quality a b c < 1.
Proof.
  intros lnB a b c HlnB H Hra Hrb Hrc Hab2.
  assert (Hc3 : (3 <= c)%nat) by (destruct H as [Ha [Hb [Hsum _]]]; nia).
  assert (Hqlt : abc_quality a b c < 1).
  { destruct (Rlt_le_dec (abc_quality a b c) 1) as [Hlt | Hge]; [exact Hlt |].
    exfalso. destruct (abc_c_must_collapse lnB a b c HlnB H Hc3 Hge) as [_ Hne].
    exact (Hne Hrc). }
  pose proof (abc_rad_rho_pos lnB a b c HlnB H) as Hrpos.
  split; [| exact Hqlt].
  rewrite <- (abc_quality_base_invariant lnB a b c ltac:(lra) H) in Hqlt.
  unfold Rdiv in Hqlt.
  pose proof (Rmult_lt_compat_r _ _ _ Hrpos Hqlt) as Hqlt'.
  rewrite Rmult_assoc, Rinv_l in Hqlt' by lra. lra.
Qed.

(** ========================================================================= *)
(** 5. THE ABC CONJECTURE AND ITS EXACT CYLINDER HEIGHT EQUIVALENCE           *)
(** ========================================================================= *)

(** Standard multiplicative statement of the ABC conjecture (OPEN PROBLEM). *)
Definition abc_conjecture : Prop :=
  forall eps : R, 0 < eps ->
    exists K : R, 0 < K /\
      forall a b c : nat, abc_triple a b c ->
        INR c <= K * Rpower (INR (rad (a * b * c)%nat)) (1 + eps).

(** Additive SBP cylinder-height statement in arbitrary base [lnB > 0]. *)
Definition abc_cylinder_height_form (lnB : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C : R,
      forall a b c : nat, abc_triple a b c ->
        pp_rho lnB c <= (1 + eps) * pp_rho lnB (rad (a * b * c)%nat) + C.

(** Exact equivalence between standard ABC and the SBP cylinder height form,
    for every positive base logarithm [lnB > 0]. *)
Theorem abc_iff_cylinder_height_form : forall lnB,
  0 < lnB ->
  (abc_conjecture <-> abc_cylinder_height_form lnB).
Proof.
  intros lnB HlnB. split.
  - intros Habc eps Heps.
    destruct (Habc eps Heps) as [K [HK Hbound]].
    exists (ln K / lnB).
    intros a b c Htr.
    pose proof (Hbound a b c Htr) as Hc.
    destruct Htr as [Ha [Hb [Hsum _]]].
    assert (Hc_pos : 0 < INR c) by (apply lt_0_INR; lia).
    unfold Rpower in Hc.
    apply (ln_le_compat _ _ Hc_pos) in Hc.
    rewrite ln_mult in Hc; [| exact HK | apply exp_pos].
    rewrite ln_exp in Hc.
    unfold pp_rho, pp_cyl; cbn [bv_rho].
    assert (Hinv : 0 < / lnB) by (apply Rinv_0_lt_compat; exact HlnB).
    replace ((1 + eps) * (ln (INR (rad (a * b * c)%nat)) / lnB) + ln K / lnB)
      with ((ln K + (1 + eps) * ln (INR (rad (a * b * c)%nat))) * / lnB)
      by (field; lra).
    unfold Rdiv. nra.
  - intros Hcyl eps Heps.
    destruct (Hcyl eps Heps) as [C Hbound].
    exists (exp (C * lnB)). split; [apply exp_pos |].
    intros a b c Htr.
    pose proof (Hbound a b c Htr) as Hc.
    destruct Htr as [Ha [Hb [Hsum _]]].
    assert (Hc_pos : 0 < INR c) by (apply lt_0_INR; lia).
    assert (Hln : ln (INR c) <= C * lnB + (1 + eps) * ln (INR (rad (a * b * c)%nat))).
    { unfold pp_rho, pp_cyl in Hc; cbn [bv_rho] in Hc.
      pose proof (Rmult_le_compat_r lnB _ _ ltac:(lra) Hc) as Hc'.
      replace (ln (INR c) / lnB * lnB) with (ln (INR c)) in Hc' by (field; lra).
      replace (((1 + eps) * (ln (INR (rad (a * b * c)%nat)) / lnB) + C) * lnB)
        with (C * lnB + (1 + eps) * ln (INR (rad (a * b * c)%nat))) in Hc'
        by (field; lra).
      exact Hc'. }
    unfold Rpower. rewrite <- exp_plus, <- (exp_ln (INR c) Hc_pos).
    destruct (Rle_lt_or_eq_dec _ _ Hln) as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
Qed.

(** Base invariance of the cylinder height form of ABC. *)
Theorem abc_cylinder_base_invariant : forall lnB1 lnB2,
  0 < lnB1 -> 0 < lnB2 ->
  (abc_cylinder_height_form lnB1 <-> abc_cylinder_height_form lnB2).
Proof.
  intros lnB1 lnB2 H1 H2.
  rewrite <- (abc_iff_cylinder_height_form lnB1 H1).
  rewrite <- (abc_iff_cylinder_height_form lnB2 H2).
  reflexivity.
Qed.

(** ========================================================================= *)
(** 6. VERIFIED CONCRETE ABC HIT: 1 + 2^3 = 3^2 (ZERO vm_compute)             *)
(** ========================================================================= *)

Lemma abc_hit_1_8_9_triple : abc_triple 1 8 9.
Proof.
  unfold abc_triple. repeat split; try (lia || reflexivity).
Qed.

Lemma rad_1_8_9 : rad (1 * 8 * 9)%nat = 6%nat.
Proof.
  replace (1 * 8 * 9)%nat with (2 ^ 3 * 3 ^ 2)%nat by reflexivity.
  rewrite rad_coprime_mul; [| cbn; lia | cbn; lia | reflexivity].
  rewrite (rad_prime_pow 2 3); [| apply is_prime_spf_iff_Zprime; reflexivity | lia].
  rewrite (rad_prime_pow 3 2); [| apply is_prime_spf_iff_Zprime; reflexivity | lia].
  reflexivity.
Qed.

(** The classic ABC hit [1 + 8 = 9] has quality strictly greater than 1
    (base-free global invariant), proved universally without [vm_compute]. *)
Theorem abc_hit_1_8_9_quality_gt_1 :
  1 < abc_quality 1 8 9.
Proof.
  unfold abc_quality. rewrite rad_1_8_9.
  assert (H6pos : 0 < ln (INR 6)).
  { rewrite <- ln_1; apply ln_increasing; [lra | replace 1 with (INR 1) by reflexivity; apply lt_INR; lia]. }
  assert (Hlt : ln (INR 6) < ln (INR 9)).
  { apply ln_increasing; [apply lt_0_INR; lia | apply lt_INR; lia]. }
  apply Rmult_lt_reg_r with (ln (INR 6)); [exact H6pos |].
  unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra.
Qed.

(** ========================================================================= *)
(** 7. P01 UNIT-FRAME REBASE & P03e HALF-SPACE POLYHEDRON FOR ABC             *)
(** ========================================================================= *)

(** Rebasing to [lnB := ln (INR (rad (a * b * c)))] places [rad(abc)] at
    variant coordinate [1] and turns [c <= K * rad(abc)^(1 + eps)] into the
    exact unit-frame comparison [(ln c - ln K) / ln (rad(abc)) <= 1 + eps]. *)
Theorem abc_unit_frame_rebase_iff : forall a b c K eps,
  abc_triple a b c -> 0 < K ->
  let Rabc := INR (rad (a * b * c)%nat) in
  (INR c <= K * exp ((1 + eps) * ln Rabc) <->
   (ln (INR c) - ln K) / ln Rabc <= bv_rho (bvcyl_unit_frame Rabc (1 + eps))).
Proof.
  intros a b c K eps Htr HK Rabc.
  destruct Htr as [Ha [Hb [Hsum _]]].
  assert (Hc_pos : 0 < INR c) by (apply lt_0_INR; lia).
  assert (HR_gt1 : 1 < Rabc).
  { unfold Rabc.
    assert (Hc2 : (2 <= c)%nat) by lia.
    pose proof (rad_ge_2 (a * b * c)%nat ltac:(nia)) as H2.
    replace 1 with (INR 1) by reflexivity; apply lt_INR; lia. }
  apply (bvcyl_unit_frame_scale_le_iff Rabc K (INR c) (1 + eps) HR_gt1 HK Hc_pos).
Qed.

(** Exact 3-half-space ABC polyhedron in [[u_a; u_b]] ([u_a >= ln a],
    [u_b >= ln c - ln a], [u_a + u_b <= (1 + eps) * ln (rad(abc)) + ln K]):
    feasible IF AND ONLY IF [ln c <= (1 + eps) * ln (rad(abc)) + ln K]. *)
Definition abc_polyhedron_3 (K eps : R) (a b c : nat) : list HalfSpace :=
  [ mk_halfspace [1; 1] ((1 + eps) * ln (INR (rad (a * b * c)%nat)) + ln K);
    mk_halfspace [- 1; 0] (- ln (INR a));
    mk_halfspace [0; - 1] (- (ln (INR c) - ln (INR a))) ].

Theorem abc_polyhedron_3_feasible_iff : forall K eps a b c,
  (exists u_a u_b, in_polyhedron (abc_polyhedron_3 K eps a b c) [u_a; u_b]) <->
  ln (INR c) <= (1 + eps) * ln (INR (rad (a * b * c)%nat)) + ln K.
Proof.
  intros K eps a b c. split.
  - intros [u_a [u_b Hp]].
    unfold in_polyhedron, abc_polyhedron_3 in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 Hp2]; subst.
    inversion Hp2 as [| ? ? H3 _]; subst.
    unfold in_halfspace in H1, H2, H3; cbn [hs_normal hs_rhs rdot] in H1, H2, H3.
    lra.
  - intros Hle.
    exists (ln (INR a)), (ln (INR c) - ln (INR a)).
    unfold in_polyhedron, abc_polyhedron_3.
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor.
Qed.
