(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ar_PrimeCylinderSum.v — Prime-Position Cylinder Prime Sums,
 *   Chebyshev / Mertens Bounds, Abel Progression Step, and Bridge to
 *   [P87ap4c] / [P87ap].
 *
 *  Builds strictly on [N*] + [P00]-[P02b] + [P85*] + [P87*] (zero [P108+]
 *  imports, zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [vm_compute], zero [Classical]):
 *    1. Unconditional [P02b_PrimePositionCylinder] primality & von Mangoldt
 *       link ([has_divisor_from_true_spec], [is_prime_b_iff_Zprime],
 *       [pp_cyl_von_mangoldt_prime_pow]).
 *    2. Unconditional cylinder-native Chebyshev (theta) and Mertens prime sums
 *       ([pp_theta_rho], [pp_theta_cyl], [pp_mertens_cyl]), rebase invariance
 *       ([pp_theta_cyl_rebase_invariant]), and upper bounds
 *       ([pp_theta_cyl_le_psi_and_chebyshev], [pp_mertens_cyl_rebase_and_upper]).
 *    3. Unconditional cylinder-native prime-progression sum
 *       ([pp_prog_sum_cyl], [pp_prime_rem_cyl]), exact identity with
 *       [P85n1_PrimeAbelCancel.prime_prog_sum] / [prime_remainder], exact Abel
 *       step, non-negativity, and Mertens upper bound
 *       ([pp_prog_sum_cyl_exact_and_step]).
 *    4. Conditional closure bridge ([pp_sum_beta_cancel_rebase_and_Hdec],
 *       [pp_sum_sqrt_cancel_closes_half_plane]): a cross-prime cancellation
 *       bound on [pp_prime_rem_cyl] at exponent [beta - 1 + eps] is
 *       base-invariant and equivalent to [P87ap4c.Hdec_beta_prop]; at
 *       [beta = 1/2] it closes the right half-plane [Re(s) > 1/2] via
 *       [P87ap.landau_right_half_zero_free_unconditional].
 *    5. Unconditional extended Mertens laws:
 *       - 5a: [pp_mertens_cesaro_cyl] and [pp_mertens_cesaro_exact_and_two_sided]
 *         (rebase invariance, exact identity [mertens_sum X - chebyshev_psi X / X],
 *         two-sided O(1) sandwich around [bvcyl_inv_rho (pp_cyl lnB1 X)], and
 *         sharper [(5/3) * ln 2] upper bound for [X >= 2]).
 *       - 5b: [pp_res_cesaro_cyl] and [pp_mertens_cesaro_residue_partition_and_avg]
 *         (exact mod-[q] partition of [pp_mertens_cesaro_cyl], O(1/q) average
 *         deviation, and comparison with [pp_prog_sum_cyl]).
 *       - 5c: [pp_mertens_interval_and_dyadic] (interval and dyadic shell
 *         bounds around [ln 2]).
 *
 *  Scope note: Sections 1-3 and 5 are unconditional. Section 4 is conditional on
 *  [pp_sum_beta_cancel], which encodes the open cross-prime cancellation
 *  hypothesis in the weighted sum of primes up to [X].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine N12_QuadraticLine N15_VonMangoldtLine
                        N26_ComplexPrimitiveLine P00R_CylinderEquivalence
                        P01_BaseVariantCylinder P02b_PrimePositionCylinder
                        P85f_ComplexDirichlet P85n1_PrimeAbelCancel
                        P87k_DirichletCylinderL P87an1_ComplexPrimitiveCylCore
                        P87ap4c_BetaAbelCont
                        P87ap_LandauRightHalfZeroFree.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. PRIME-POSITION CYLINDER PRIMALITY & VON MANGOLDT LINK                  *)
(** ========================================================================= *)

Lemma has_divisor_from_true_spec :
  forall fuel d n : nat,
    (2 <= d)%nat ->
    has_divisor_from d fuel n = true ->
    exists k : nat, (d <= k /\ k * k <= n /\ n mod k = 0)%nat.
Proof.
  induction fuel as [| f IH]; intros d n Hd Htrue.
  - cbn [has_divisor_from] in Htrue; discriminate.
  - cbn [has_divisor_from] in Htrue.
    destruct (Nat.ltb_spec n (d * d)) as [Hlt | Hge]; [discriminate |].
    destruct (Nat.eqb_spec (n mod d) 0) as [Hmod | Hne].
    + exists d; repeat split; lia.
    + destruct (IH (S d) n ltac:(lia) Htrue) as [k [Hk1 [Hk2 Hk3]]].
      exists k; repeat split; lia.
Qed.

Theorem is_prime_b_iff_Zprime :
  forall p : nat, is_prime_b p = true <-> Z.prime (Z.of_nat p).
Proof.
  intro p; split.
  - intro Hp.
    destruct (is_prime_b_sound p Hp) as [Hp2 Hnd].
    constructor; [lia |].
    intros a [Ha1 Ha2] [k Hk].
    set (d := Z.to_nat a).
    set (q := Z.to_nat k).
    assert (Hk_pos : (0 < k)%Z) by nia.
    assert (Hpqd : (p = q * d)%nat) by (unfold d, q; nia).
    assert (Hd2 : (2 <= d)%nat) by (unfold d; lia).
    assert (Hq2 : (2 <= q)%nat) by (unfold q; nia).
    destruct (le_lt_dec d q) as [Hdq | Hqd].
    + apply (Hnd d Hd2 ltac:(nia)).
      rewrite Hpqd, Nat.Div0.mod_mul; reflexivity.
    + apply (Hnd q Hq2 ltac:(nia)).
      rewrite Hpqd, Nat.mul_comm, Nat.Div0.mod_mul; reflexivity.
  - intro Hp.
    pose proof (Z.prime_ge_2 (Z.of_nat p) Hp) as Hp2.
    unfold is_prime_b.
    assert (Hltb : Nat.ltb p 2 = false) by (apply Nat.ltb_ge; lia).
    rewrite Hltb; apply negb_true_iff.
    destruct (has_divisor_from 2 p p) eqn:Ef; [| reflexivity].
    destruct (has_divisor_from_true_spec p 2 p ltac:(lia) Ef) as [k [Hk1 [Hk2 Hk3]]].
    assert (Hkp : (k < p)%nat) by nia.
    assert (Hdiv : (Z.of_nat k | Z.of_nat p)%Z).
    { pose proof (Nat.div_mod p k ltac:(lia)) as Hdm.
      rewrite Hk3, Nat.add_0_r in Hdm.
      exists (Z.of_nat (p / k)); lia. }
    destruct Hp as [_ Hndiv].
    exfalso; exact (Hndiv (Z.of_nat k) ltac:(lia) Hdiv).
Qed.

Theorem pp_cyl_von_mangoldt_prime_pow :
  forall (lnB : R) (p k : nat),
    lnB <> 0 ->
    is_prime_b p = true ->
    (1 <= k)%nat ->
    von_mangoldt (p ^ k)%nat = bvcyl_inv_rho (pp_cyl lnB p) /\
    bvcyl_inv_rho (pp_cyl lnB (p ^ k)%nat) = INR k * von_mangoldt (p ^ k)%nat.
Proof.
  intros lnB p k HlnB Hp Hk.
  destruct (is_prime_b_sound p Hp) as [Hp2 _].
  pose proof (proj1 (is_prime_b_iff_Zprime p) Hp) as HZ.
  assert (Hvm : von_mangoldt (p ^ k)%nat = ln (INR p))
    by exact (von_mangoldt_prime_pow p k HZ Hk).
  rewrite Hvm, (pp_inv_rho_eq_ln lnB p HlnB).
  split; [reflexivity |].
  rewrite (pp_inv_rho_eq_ln lnB (p ^ k)%nat HlnB).
  pose proof (pp_prime_pow_is_scale lnB p k HlnB ltac:(lia)) as Hsc.
  unfold pp_rho, pp_cyl in Hsc; cbn [bv_rho] in Hsc.
  apply (Rmult_eq_reg_l (/ lnB)); [| apply Rinv_neq_0_compat; exact HlnB].
  replace (/ lnB * ln (INR (p ^ k)%nat)) with (ln (INR (p ^ k)%nat) / lnB) by (unfold Rdiv; ring).
  replace (/ lnB * (INR k * ln (INR p))) with (INR k * (ln (INR p) / lnB)) by (unfold Rdiv; ring).
  exact Hsc.
Qed.

(** ========================================================================= *)
(** 2. CYLINDER-NATIVE CHEBYSHEV (theta) & MERTENS PRIME SUMS (UNCONDITIONAL) *)
(** ========================================================================= *)

Definition pp_theta_rho (lnB : R) (X : nat) : R :=
  Rsum_l (map (pp_rho lnB) (primes_up_to X)).

Definition pp_theta_cyl (lnB : R) (X : nat) : R :=
  Rsum_l (map (fun p => bvcyl_inv_rho (pp_cyl lnB p)) (primes_up_to X)).

Definition pp_mertens_cyl (lnB : R) (X : nat) : R :=
  Rsum_l (map (fun p => bvcyl_inv_rho (pp_cyl lnB p) / INR p) (primes_up_to X)).

Lemma Rsum_l_map_nonneg :
  forall (A : Type) (f : A -> R) (l : list A),
    (forall x : A, In x l -> 0 <= f x) ->
    0 <= Rsum_l (map f l).
Proof.
  intros A f l; induction l as [| a rest IH]; intro Hnn; simpl; [lra |].
  assert (Ha : 0 <= f a) by (apply Hnn; left; reflexivity).
  assert (Hr : 0 <= Rsum_l (map f rest)) by (apply IH; intros x Hx; apply Hnn; right; exact Hx).
  lra.
Qed.

Lemma Rsum_l_map_filter_le :
  forall (A : Type) (f : A -> R) (pred : A -> bool) (l : list A),
    (forall x : A, In x l -> 0 <= f x) ->
    Rsum_l (map f (filter pred l)) <= Rsum_l (map f l).
Proof.
  intros A f pred l; induction l as [| a rest IH]; intro Hnn; simpl; [lra |].
  assert (Ha : 0 <= f a) by (apply Hnn; left; reflexivity).
  assert (Hr : Rsum_l (map f (filter pred rest)) <= Rsum_l (map f rest))
    by (apply IH; intros x Hx; apply Hnn; right; exact Hx).
  destruct (pred a); simpl; lra.
Qed.

Theorem pp_theta_cyl_rebase_invariant :
  forall (lnB1 lnB2 : R) (X : nat),
    lnB1 <> 0 ->
    lnB2 <> 0 ->
    lnB1 * pp_theta_rho lnB1 X = pp_theta_cyl lnB1 X /\
    pp_theta_cyl lnB2 X = pp_theta_cyl lnB1 X /\
    pp_theta_cyl lnB1 X = Rsum_l (map (fun p => ln (INR p)) (primes_up_to X)).
Proof.
  intros lnB1 lnB2 X H1 H2.
  assert (Hsc : lnB1 * pp_theta_rho lnB1 X = pp_theta_cyl lnB1 X).
  { unfold pp_theta_rho, pp_theta_cyl.
    rewrite <- Rsum_l_map_scale.
    apply Rsum_l_map_ext; intros p _.
    unfold bvcyl_inv_rho, pp_rho, pp_cyl; cbn [bv_rho bv_lnB]; field; exact H1. }
  assert (Heq1 : pp_theta_cyl lnB1 X = Rsum_l (map (fun p => ln (INR p)) (primes_up_to X))).
  { unfold pp_theta_cyl; apply Rsum_l_map_ext; intros p _.
    exact (pp_inv_rho_eq_ln lnB1 p H1). }
  assert (Heq2 : pp_theta_cyl lnB2 X = Rsum_l (map (fun p => ln (INR p)) (primes_up_to X))).
  { unfold pp_theta_cyl; apply Rsum_l_map_ext; intros p _.
    exact (pp_inv_rho_eq_ln lnB2 p H2). }
  repeat split; [exact Hsc | rewrite Heq2, Heq1; reflexivity | exact Heq1].
Qed.

Theorem pp_theta_cyl_le_psi_and_chebyshev :
  forall (lnB : R) (X : nat),
    lnB <> 0 ->
    0 <= pp_theta_cyl lnB X /\
    pp_theta_cyl lnB X <= chebyshev_psi X /\
    pp_theta_cyl lnB X <= (2 * ln 2) * INR X.
Proof.
  intros lnB X HlnB.
  assert (Heq_vm : pp_theta_cyl lnB X = Rsum_l (map von_mangoldt (primes_up_to X))).
  { unfold pp_theta_cyl; apply Rsum_l_map_ext; intros p Hp.
    destruct (primes_up_to_all_prime X p Hp) as [_ [Hpr _]].
    rewrite (pp_inv_rho_eq_ln lnB p HlnB).
    pose proof (von_mangoldt_prime_pow p 1 (proj1 (is_prime_b_iff_Zprime p) Hpr) ltac:(lia)) as Hvm.
    rewrite Nat.pow_1_r in Hvm; symmetry; exact Hvm. }
  rewrite Heq_vm.
  assert (Hnn : 0 <= Rsum_l (map von_mangoldt (primes_up_to X)))
    by (apply Rsum_l_map_nonneg; intros p _; apply von_mangoldt_nonneg).
  assert (Hle_psi : Rsum_l (map von_mangoldt (primes_up_to X)) <= chebyshev_psi X).
  { destruct X as [| [| X']].
    - unfold primes_up_to, chebyshev_psi; simpl; lra.
    - unfold primes_up_to, chebyshev_psi; simpl; rewrite von_mangoldt_1; lra.
    - unfold primes_up_to, chebyshev_psi.
      change (seq 1 (S (S X'))) with (1%nat :: seq 2 (S X')).
      change (S (S X') - 1)%nat with (S X').
      cbn [map Rsum_l]; rewrite von_mangoldt_1, Rplus_0_l.
      apply Rsum_l_map_filter_le; intros p _; apply von_mangoldt_nonneg. }
  split; [exact Hnn | split; [exact Hle_psi |]].
  exact (Rle_trans _ _ _ Hle_psi (chebyshev_psi_upper X)).
Qed.

Theorem pp_mertens_cyl_rebase_and_upper :
  forall (lnB1 lnB2 : R) (X : nat),
    lnB1 <> 0 ->
    lnB2 <> 0 ->
    (1 <= X)%nat ->
    pp_mertens_cyl lnB2 X = pp_mertens_cyl lnB1 X /\
    0 <= pp_mertens_cyl lnB1 X /\
    pp_mertens_cyl lnB1 X <= mertens_sum X /\
    pp_mertens_cyl lnB1 X <= bvcyl_inv_rho (pp_cyl lnB1 X) + 2 * ln 2.
Proof.
  intros lnB1 lnB2 X H1 H2 HX.
  assert (Hreb : pp_mertens_cyl lnB2 X = pp_mertens_cyl lnB1 X).
  { unfold pp_mertens_cyl; apply Rsum_l_map_ext; intros p _.
    rewrite (pp_inv_rho_eq_ln lnB2 p H2), (pp_inv_rho_eq_ln lnB1 p H1); reflexivity. }
  assert (Heq_vm : pp_mertens_cyl lnB1 X =
                   Rsum_l (map (fun p => von_mangoldt p / INR p) (primes_up_to X))).
  { unfold pp_mertens_cyl; apply Rsum_l_map_ext; intros p Hp.
    destruct (primes_up_to_all_prime X p Hp) as [_ [Hpr _]].
    rewrite (pp_inv_rho_eq_ln lnB1 p H1).
    pose proof (von_mangoldt_prime_pow p 1 (proj1 (is_prime_b_iff_Zprime p) Hpr) ltac:(lia)) as Hvm.
    rewrite Nat.pow_1_r in Hvm; rewrite Hvm; reflexivity. }
  assert (Hterm_nn : forall n : nat, 0 <= von_mangoldt n / INR n).
  { intro n; destruct (Nat.eq_dec n 0) as [-> | Hne].
    - rewrite von_mangoldt_0; unfold Rdiv; lra.
    - unfold Rdiv; apply Rmult_le_pos;
        [apply von_mangoldt_nonneg | left; apply Rinv_0_lt_compat, lt_0_INR; lia]. }
  assert (Hnn : 0 <= pp_mertens_cyl lnB1 X).
  { rewrite Heq_vm; apply Rsum_l_map_nonneg; intros p _; exact (Hterm_nn p). }
  assert (Hle_m : pp_mertens_cyl lnB1 X <= mertens_sum X).
  { rewrite Heq_vm.
    destruct X as [| [| X']]; [lia | |].
    - unfold primes_up_to, mertens_sum; simpl; rewrite von_mangoldt_1; unfold Rdiv; lra.
    - unfold primes_up_to, mertens_sum.
      change (seq 1 (S (S X'))) with (1%nat :: seq 2 (S X')).
      change (S (S X') - 1)%nat with (S X').
      cbn [map Rsum_l]; rewrite von_mangoldt_1; replace (0 / INR 1) with 0 by (cbn [INR]; field); rewrite Rplus_0_l.
      apply Rsum_l_map_filter_le; intros p _; exact (Hterm_nn p). }
  split; [exact Hreb | split; [exact Hnn | split; [exact Hle_m |]]].
  rewrite (pp_inv_rho_eq_ln lnB1 X H1).
  exact (Rle_trans _ _ _ Hle_m (proj2 (mertens_first_theorem X HX))).
Qed.

(** ========================================================================= *)
(** 3. PRIME-CYLINDER PROGRESSION SUM & EXACT REMAINDER / ABEL STEP           *)
(** ========================================================================= *)

Definition pp_vm_cyl (lnB : R) (n : nat) : R :=
  if Nat.ltb n 2 then 0
  else if Nat.eqb (strip_factor (spf n) n n) 1 then bvcyl_inv_rho (pp_cyl lnB (spf n))
  else 0.

Definition pp_prog_coeff_cyl (lnB : R) (d : Z) (q n : nat) : R :=
  if Nat.eqb (n mod q) 1%nat
  then pp_vm_cyl lnB n * (1 - IZR (qleg d (Z.of_nat n)))
  else 0.

Definition pp_prog_cum_cyl (lnB : R) (d : Z) (q X : nat) : R :=
  Rsum_l (map (pp_prog_coeff_cyl lnB d q) (seq 1 X)).

Definition pp_prog_sum_cyl (lnB : R) (d : Z) (q X : nat) : R :=
  Rsum_l (map (fun n => pp_prog_coeff_cyl lnB d q n * (/ INR n - / INR X)) (seq 1 X)).

Definition pp_prime_rem_cyl (lnB : R) (d : Z) (q X : nat) (phi_q c_q : R) : R :=
  pp_prog_sum_cyl lnB d q X - bvcyl_inv_rho (pp_cyl lnB X) / phi_q - c_q.

Lemma pp_vm_cyl_eq :
  forall (lnB : R) (n : nat), lnB <> 0 -> pp_vm_cyl lnB n = von_mangoldt n.
Proof.
  intros lnB n HlnB; unfold pp_vm_cyl, von_mangoldt.
  destruct (Nat.ltb n 2); [reflexivity |].
  destruct (Nat.eqb (strip_factor (spf n) n n) 1); [| reflexivity].
  exact (pp_inv_rho_eq_ln lnB (spf n) HlnB).
Qed.

Theorem pp_prog_sum_cyl_exact_and_step :
  forall (lnB1 lnB2 : R) (d : Z) (q X : nat) (phi_q c_q : R),
    lnB1 <> 0 ->
    lnB2 <> 0 ->
    pp_prog_sum_cyl lnB2 d q X = pp_prog_sum_cyl lnB1 d q X /\
    pp_prog_sum_cyl lnB1 d q X = prime_prog_sum d q X /\
    pp_prime_rem_cyl lnB1 d q X phi_q c_q = prime_remainder d q X phi_q c_q /\
    pp_prog_sum_cyl lnB1 d q (S X) - pp_prog_sum_cyl lnB1 d q X =
      (/ INR X - / INR (S X)) * pp_prog_cum_cyl lnB1 d q X /\
    0 <= pp_prog_sum_cyl lnB1 d q X /\
    ((1 <= X)%nat ->
       pp_prog_sum_cyl lnB1 d q X <= 2 * mertens_sum X /\
       pp_prog_sum_cyl lnB1 d q X <= 2 * bvcyl_inv_rho (pp_cyl lnB1 X) + 4 * ln 2).
Proof.
  intros lnB1 lnB2 d q X phi_q c_q H1 H2.
  assert (Hcoeff : forall lnB n, lnB <> 0 -> pp_prog_coeff_cyl lnB d q n = prime_prog_coeff d q n).
  { intros lnB n HlnB; unfold pp_prog_coeff_cyl, prime_prog_coeff.
    rewrite (pp_vm_cyl_eq lnB n HlnB); reflexivity. }
  assert (Hsum_eq : forall lnB Y, lnB <> 0 -> pp_prog_sum_cyl lnB d q Y = prime_prog_sum d q Y).
  { intros lnB Y HlnB; unfold pp_prog_sum_cyl, prime_prog_sum.
    apply Rsum_l_map_ext; intros n _.
    rewrite (Hcoeff lnB n HlnB), prime_prog_term_eq; reflexivity. }
  assert (Hcum_eq : pp_prog_cum_cyl lnB1 d q X = prime_prog_cum d q X).
  { unfold pp_prog_cum_cyl, prime_prog_cum; apply Rsum_l_map_ext; intros n _.
    exact (Hcoeff lnB1 n H1). }
  assert (Hrem_eq : pp_prime_rem_cyl lnB1 d q X phi_q c_q = prime_remainder d q X phi_q c_q).
  { unfold pp_prime_rem_cyl, prime_remainder.
    rewrite (Hsum_eq lnB1 X H1), (pp_inv_rho_eq_ln lnB1 X H1); reflexivity. }
  split; [rewrite (Hsum_eq lnB2 X H2), (Hsum_eq lnB1 X H1); reflexivity |].
  split; [exact (Hsum_eq lnB1 X H1) |].
  split; [exact Hrem_eq |].
  split.
  - rewrite (Hsum_eq lnB1 (S X) H1), (Hsum_eq lnB1 X H1), Hcum_eq.
    exact (prime_prog_sum_step d q X).
  - split; [rewrite (Hsum_eq lnB1 X H1); exact (prime_prog_sum_nonneg d q X) |].
    intro HX.
    assert (Hle_m : pp_prog_sum_cyl lnB1 d q X <= 2 * mertens_sum X).
    { rewrite (Hsum_eq lnB1 X H1); unfold prime_prog_sum, mertens_sum.
      rewrite <- Rsum_l_map_scale.
      apply Rsum_l_map_le; intros n Hn.
      apply in_seq in Hn.
      rewrite prime_prog_term_eq.
      assert (HinvX : 0 < / INR X) by (apply Rinv_0_lt_compat, lt_0_INR; lia).
      assert (Hinvn : 0 < / INR n) by (apply Rinv_0_lt_compat, lt_0_INR; lia).
      assert (Hcn : 0 <= prime_prog_coeff d q n) by apply prime_prog_coeff_nonneg.
      assert (Hc2 : prime_prog_coeff d q n <= 2 * von_mangoldt n) by apply prime_prog_coeff_le_2_vm.
      assert (Hvm : 0 <= von_mangoldt n) by apply von_mangoldt_nonneg.
      unfold Rdiv.
      apply Rle_trans with (prime_prog_coeff d q n * / INR n); [nra | nra]. }
    split; [exact Hle_m |].
    rewrite (pp_inv_rho_eq_ln lnB1 X H1).
    pose proof (proj2 (mertens_first_theorem X HX)) as Hm.
    lra.
Qed.

(** ========================================================================= *)
(** 4. BRIDGE TO P87ap4c & P87ap (CONDITIONAL ON CROSS-PRIME CANCELLATION)    *)
(** ========================================================================= *)

Definition pp_sum_beta_cancel (lnB : R) (q_n : nat) (phi_q c_q beta : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C0 : R, 0 <= C0 /\
      forall X : nat, (1 <= X)%nat ->
        Rabs (pp_prime_rem_cyl lnB 1%Z q_n X phi_q c_q) <=
          C0 * exp ((beta - 1 + eps) * bvcyl_inv_rho (pp_cyl lnB X)).

Theorem pp_sum_beta_cancel_rebase_and_Hdec :
  forall (lnB1 lnB2 : R) (q_n : nat) (phi_q c_q beta : R),
    lnB1 <> 0 ->
    lnB2 <> 0 ->
    0 < phi_q ->
    0 < beta < 1 ->
    (pp_sum_beta_cancel lnB1 q_n phi_q c_q beta <->
     pp_sum_beta_cancel lnB2 q_n phi_q c_q beta) /\
    (pp_sum_beta_cancel lnB1 q_n phi_q c_q beta <->
     Hdec_beta_prop q_n phi_q c_q beta).
Proof.
  intros lnB1 lnB2 q_n phi_q c_q beta H1 H2 Hphi [Hb0 Hb1].
  assert (Hrew : forall lnB X, lnB <> 0 ->
    pp_prime_rem_cyl lnB 1%Z q_n X phi_q c_q = prime_remainder 1%Z q_n X phi_q c_q /\
    bvcyl_inv_rho (pp_cyl lnB X) = ln (INR X)).
  { intros lnB X HlnB; split.
    - exact (proj1 (proj2 (proj2 (pp_prog_sum_cyl_exact_and_step lnB lnB 1%Z q_n X phi_q c_q HlnB HlnB)))).
    - exact (pp_inv_rho_eq_ln lnB X HlnB). }
  split.
  - split; intros H eps Heps; destruct (H eps Heps) as [C0 [HC0 Hbd]];
      exists C0; split; [exact HC0 | | exact HC0 |]; intros X HX;
      pose proof (Hbd X HX) as Hx;
      destruct (Hrew lnB1 X H1) as [Hr1 Hl1];
      destruct (Hrew lnB2 X H2) as [Hr2 Hl2];
      rewrite Hr1, Hl1 in *; rewrite Hr2, Hl2 in *; exact Hx.
  - unfold Hdec_beta_prop; split.
    + intro H; repeat split; try assumption.
      intros eps Heps; destruct (H eps Heps) as [C0 [HC0 Hbd]].
      exists C0; split; [exact HC0 |].
      intros X HX; pose proof (Hbd X HX) as Hx.
      destruct (Hrew lnB1 X H1) as [Hr1 Hl1].
      rewrite Hr1, Hl1 in Hx; exact Hx.
    + intros [_ [_ [_ H]]] eps Heps; destruct (H eps Heps) as [C0 [HC0 Hbd]].
      exists C0; split; [exact HC0 |].
      intros X HX; pose proof (Hbd X HX) as Hx.
      destruct (Hrew lnB1 X H1) as [Hr1 Hl1].
      rewrite Hr1, Hl1; exact Hx.
Qed.

Theorem pp_sum_sqrt_cancel_closes_half_plane :
  forall (lnB : R) (q : Z) (phi : Z -> R) (c_q : R),
    lnB <> 0 ->
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    pp_sum_beta_cancel lnB (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q (1 / 2) ->
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall sg t, 1 / 2 < sg < 1 -> ~ eta_zero_cyl (sg, t)).
Proof.
  intros lnB q phi c_q HlnB Hq Hprim Hcancel.
  apply (landau_right_half_zero_free_unconditional q phi c_q Hq Hprim).
  intros eps Heps; destruct (Hcancel eps Heps) as [C0 [HC0 Hbd]].
  exists C0; split; [exact HC0 |].
  intros X HX; pose proof (Hbd X HX) as Hx.
  pose proof (proj1 (proj2 (proj2 (pp_prog_sum_cyl_exact_and_step
                lnB lnB 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q HlnB HlnB)))) as Hr.
  rewrite Hr, (pp_inv_rho_eq_ln lnB X HlnB) in Hx.
  replace (1 / 2 - 1 + eps) with (eps - 1 / 2) in Hx by field.
  exact Hx.
Qed.

(** ========================================================================= *)
(** 5. EXTENDED MERTENS: CESARO O(1), RESIDUE PARTITION & DYADIC SHELLS       *)
(** ========================================================================= *)

(** 5a. Cylinder-native Mertens Cesaro sum & unconditional O(1) two-sided bound *)
Definition pp_mertens_cesaro_cyl (lnB : R) (X : nat) : R :=
  Rsum_l (map (fun n => pp_vm_cyl lnB n * (/ INR n - / INR X)) (seq 1 X)).

Theorem pp_mertens_cesaro_exact_and_two_sided :
  forall (lnB1 lnB2 : R) (X : nat),
    lnB1 <> 0 ->
    lnB2 <> 0 ->
    (1 <= X)%nat ->
    pp_mertens_cesaro_cyl lnB2 X = pp_mertens_cesaro_cyl lnB1 X /\
    pp_mertens_cesaro_cyl lnB1 X = mertens_sum X - chebyshev_psi X / INR X /\
    (bvcyl_inv_rho (pp_cyl lnB1 X) - 1 - 2 * ln 2 <= pp_mertens_cesaro_cyl lnB1 X /\
     pp_mertens_cesaro_cyl lnB1 X <= bvcyl_inv_rho (pp_cyl lnB1 X) + 2 * ln 2) /\
    Rabs (pp_mertens_cesaro_cyl lnB1 X - bvcyl_inv_rho (pp_cyl lnB1 X)) <= 1 + 2 * ln 2 /\
    ((2 <= X)%nat ->
       pp_mertens_cesaro_cyl lnB1 X <= bvcyl_inv_rho (pp_cyl lnB1 X) + (5 / 3) * ln 2).
Proof.
  intros lnB1 lnB2 X H1 H2 HX.
  assert (HX_pos : 0 < INR X) by (apply lt_0_INR; lia).
  assert (Hln2_pos : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hreb : pp_mertens_cesaro_cyl lnB2 X = pp_mertens_cesaro_cyl lnB1 X).
  { unfold pp_mertens_cesaro_cyl; apply Rsum_l_map_ext; intros n _.
    rewrite (pp_vm_cyl_eq lnB2 n H2), (pp_vm_cyl_eq lnB1 n H1); reflexivity. }
  assert (Hid : pp_mertens_cesaro_cyl lnB1 X = mertens_sum X - chebyshev_psi X / INR X).
  { unfold pp_mertens_cesaro_cyl, mertens_sum, chebyshev_psi.
    transitivity (Rsum_l (map (fun n => von_mangoldt n / INR n - / INR X * von_mangoldt n) (seq 1 X))).
    - apply Rsum_l_map_ext; intros n _.
      rewrite (pp_vm_cyl_eq lnB1 n H1); unfold Rdiv; ring.
    - rewrite Rsum_l_map_sub, Rsum_l_map_scale; unfold Rdiv; ring. }
  destruct (mertens_first_theorem X HX) as [Hm_lo Hm_hi].
  pose proof (chebyshev_psi_upper X) as Hpsi_hi.
  assert (Hpsi_nn : 0 <= chebyshev_psi X)
    by (unfold chebyshev_psi; apply Rsum_l_map_nonneg; intros n _; apply von_mangoldt_nonneg).
  assert (Hpsi_div_nn : 0 <= chebyshev_psi X / INR X)
    by (unfold Rdiv; apply Rmult_le_pos; [exact Hpsi_nn | left; apply Rinv_0_lt_compat; exact HX_pos]).
  assert (Hpsi_div_hi : chebyshev_psi X / INR X <= 2 * ln 2).
  { apply (Rmult_le_reg_r (INR X)); [exact HX_pos |].
    replace (chebyshev_psi X / INR X * INR X) with (chebyshev_psi X) by (field; lra).
    exact Hpsi_hi. }
  assert (Hlo : bvcyl_inv_rho (pp_cyl lnB1 X) - 1 - 2 * ln 2 <= pp_mertens_cesaro_cyl lnB1 X)
    by (rewrite Hid, (pp_inv_rho_eq_ln lnB1 X H1); lra).
  assert (Hhi : pp_mertens_cesaro_cyl lnB1 X <= bvcyl_inv_rho (pp_cyl lnB1 X) + 2 * ln 2)
    by (rewrite Hid, (pp_inv_rho_eq_ln lnB1 X H1); lra).
  assert (Habs : Rabs (pp_mertens_cesaro_cyl lnB1 X - bvcyl_inv_rho (pp_cyl lnB1 X)) <= 1 + 2 * ln 2)
    by (unfold Rabs; destruct (Rcase_abs (pp_mertens_cesaro_cyl lnB1 X - bvcyl_inv_rho (pp_cyl lnB1 X))); lra).
  split; [exact Hreb | split; [exact Hid | split; [exact (conj Hlo Hhi) | split; [exact Habs |]]]].
  intro HX2.
  pose proof (chebyshev_psi_lower X HX2) as Hpsi_lo.
  assert (Hpsi_div_lo : ln 2 / 3 <= chebyshev_psi X / INR X).
  { apply (Rmult_le_reg_r (INR X)); [exact HX_pos |].
    replace (chebyshev_psi X / INR X * INR X) with (chebyshev_psi X) by (field; lra).
    exact Hpsi_lo. }
  rewrite Hid, (pp_inv_rho_eq_ln lnB1 X H1); lra.
Qed.

(** 5b. Exact residue-class partition of [pp_mertens_cesaro_cyl] (mod q) & O(1/q) average *)
Lemma Rsum_l_seq_hit_0 :
  forall (start len target : nat) (val : R),
    (target < start \/ start + len <= target)%nat ->
    Rsum_l (map (fun a => if Nat.eqb target a then val else 0) (seq start len)) = 0.
Proof.
  intros start len; revert start; induction len as [| l IH]; intros start target val Hout; simpl.
  - reflexivity.
  - assert (Hne : Nat.eqb target start = false) by (apply Nat.eqb_neq; lia).
    rewrite Hne, Rplus_0_l.
    apply IH; lia.
Qed.

Lemma Rsum_l_seq_hit :
  forall (start len target : nat) (val : R),
    (start <= target < start + len)%nat ->
    Rsum_l (map (fun a => if Nat.eqb target a then val else 0) (seq start len)) = val.
Proof.
  intros start len; revert start; induction len as [| l IH]; intros start target val Hin; [lia |].
  simpl.
  destruct (Nat.eqb_spec target start) as [-> | Hne].
  - rewrite (Rsum_l_seq_hit_0 (S start) l start val ltac:(lia)); ring.
  - rewrite Rplus_0_l; apply IH; lia.
Qed.

Lemma Rsum_l_indicator_partition :
  forall (q : nat) (f : nat -> R) (l : list nat),
    (1 <= q)%nat ->
    Rsum_l (map (fun a => Rsum_l (map (fun n => if Nat.eqb (n mod q) a then f n else 0) l))
                (seq 0 q)) = Rsum_l (map f l).
Proof.
  intros q f l Hq; induction l as [| x rest IH]; simpl.
  - assert (H0 : forall start len : nat,
      Rsum_l (map (fun _ : nat => 0) (seq start len)) = 0).
    { intros start len; revert start; induction len as [| k IHk]; intros start; simpl; [ring | rewrite IHk; ring]. }
    exact (H0 0%nat q).
  - rewrite Rsum_l_map_add, IH.
    pose proof (Nat.mod_upper_bound x q ltac:(lia)) as Hmod.
    rewrite (Rsum_l_seq_hit 0%nat q (x mod q) (f x) ltac:(lia)); ring.
Qed.

Definition pp_res_cesaro_cyl (lnB : R) (q a X : nat) : R :=
  Rsum_l (map (fun n => if Nat.eqb (n mod q) a
                        then pp_vm_cyl lnB n * (/ INR n - / INR X)
                        else 0)
              (seq 1 X)).

Theorem pp_mertens_cesaro_residue_partition_and_avg :
  forall (lnB : R) (d : Z) (q X : nat),
    lnB <> 0 ->
    (1 <= q)%nat ->
    (1 <= X)%nat ->
    Rsum_l (map (fun a => pp_res_cesaro_cyl lnB q a X) (seq 0 q)) =
      pp_mertens_cesaro_cyl lnB X /\
    Rabs (Rsum_l (map (fun a => pp_res_cesaro_cyl lnB q a X) (seq 0 q)) / INR q -
          bvcyl_inv_rho (pp_cyl lnB X) / INR q) <= (1 + 2 * ln 2) / INR q /\
    pp_prog_sum_cyl lnB d q X <= 2 * pp_res_cesaro_cyl lnB q 1%nat X /\
    pp_res_cesaro_cyl lnB q 1%nat X <= pp_mertens_cesaro_cyl lnB X.
Proof.
  intros lnB d q X HlnB Hq HX.
  assert (Hq_pos : 0 < INR q) by (apply lt_0_INR; lia).
  assert (Hpart : Rsum_l (map (fun a => pp_res_cesaro_cyl lnB q a X) (seq 0 q)) =
                  pp_mertens_cesaro_cyl lnB X).
  { unfold pp_res_cesaro_cyl, pp_mertens_cesaro_cyl.
    exact (Rsum_l_indicator_partition q (fun n => pp_vm_cyl lnB n * (/ INR n - / INR X)) (seq 1 X) Hq). }
  destruct (pp_mertens_cesaro_exact_and_two_sided lnB lnB X HlnB HlnB HX)
    as [_ [_ [_ [Habs _]]]].
  assert (Havg : Rabs (Rsum_l (map (fun a => pp_res_cesaro_cyl lnB q a X) (seq 0 q)) / INR q -
                       bvcyl_inv_rho (pp_cyl lnB X) / INR q) <= (1 + 2 * ln 2) / INR q).
  { rewrite Hpart.
    replace (pp_mertens_cesaro_cyl lnB X / INR q - bvcyl_inv_rho (pp_cyl lnB X) / INR q)
      with ((pp_mertens_cesaro_cyl lnB X - bvcyl_inv_rho (pp_cyl lnB X)) * / INR q)
      by (unfold Rdiv; ring).
    rewrite Rabs_mult, (Rabs_pos_eq (/ INR q) ltac:(left; apply Rinv_0_lt_compat; exact Hq_pos)).
    unfold Rdiv; apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hq_pos | exact Habs]. }
  assert (Hterm_nn : forall n : nat, (1 <= n <= X)%nat ->
    0 <= pp_vm_cyl lnB n * (/ INR n - / INR X)).
  { intros n [Hn1 HnX].
    rewrite (pp_vm_cyl_eq lnB n HlnB).
    apply Rmult_le_pos; [apply von_mangoldt_nonneg |].
    pose proof (Rinv_le_contravar (INR n) (INR X) (lt_0_INR n ltac:(lia)) (le_INR n X HnX)); lra. }
  assert (Hprog_le : pp_prog_sum_cyl lnB d q X <= 2 * pp_res_cesaro_cyl lnB q 1%nat X).
  { unfold pp_prog_sum_cyl, pp_res_cesaro_cyl.
    rewrite <- Rsum_l_map_scale.
    apply Rsum_l_map_le; intros n Hn; apply in_seq in Hn.
    pose proof (Hterm_nn n ltac:(lia)) as Htnn.
    unfold pp_prog_coeff_cyl.
    destruct (Nat.eqb (n mod q) 1%nat); [| lra].
    assert (Hvm_nn : 0 <= pp_vm_cyl lnB n) by (rewrite (pp_vm_cyl_eq lnB n HlnB); apply von_mangoldt_nonneg).
    assert (Hdiff_nn : 0 <= / INR n - / INR X).
    { pose proof (Rinv_le_contravar (INR n) (INR X) (lt_0_INR n ltac:(lia)) (le_INR n X ltac:(lia))); lra. }
    assert (Hq_le : 1 - IZR (qleg d (Z.of_nat n)) <= 2).
    { destruct (qleg_range d (Z.of_nat n)) as [Hr | [Hr | Hr]]; rewrite Hr; cbn [IZR]; lra. }
    nra. }
  assert (Hres_le : pp_res_cesaro_cyl lnB q 1%nat X <= pp_mertens_cesaro_cyl lnB X).
  { unfold pp_res_cesaro_cyl, pp_mertens_cesaro_cyl.
    apply Rsum_l_map_le; intros n Hn; apply in_seq in Hn.
    pose proof (Hterm_nn n ltac:(lia)) as Htnn.
    destruct (Nat.eqb (n mod q) 1%nat); lra. }
  exact (conj Hpart (conj Havg (conj Hprog_le Hres_le))).
Qed.

(** 5c. Unconditional Mertens interval & dyadic shell bounds *)
Theorem pp_mertens_interval_and_dyadic :
  forall (lnB : R) (Y X : nat),
    lnB <> 0 ->
    (1 <= Y)%nat ->
    (Y <= X)%nat ->
    Rabs ((mertens_sum X - mertens_sum Y) -
          (bvcyl_inv_rho (pp_cyl lnB X) - bvcyl_inv_rho (pp_cyl lnB Y))) <= 4 * ln 2 /\
    Rabs ((pp_mertens_cesaro_cyl lnB X - pp_mertens_cesaro_cyl lnB Y) -
          (bvcyl_inv_rho (pp_cyl lnB X) - bvcyl_inv_rho (pp_cyl lnB Y))) <= 2 + 4 * ln 2 /\
    0 <= mertens_sum (2 * Y) - mertens_sum Y /\
    mertens_sum (2 * Y) - mertens_sum Y <= 5 * ln 2 /\
    Rabs (mertens_sum (2 * Y) - mertens_sum Y - ln 2) <= 4 * ln 2.
Proof.
  intros lnB Y X HlnB HY HYX.
  assert (HX : (1 <= X)%nat) by lia.
  assert (HlnX := pp_inv_rho_eq_ln lnB X HlnB).
  assert (HlnY := pp_inv_rho_eq_ln lnB Y HlnB).
  assert (Habs_m : forall Z0 : nat, (1 <= Z0)%nat ->
    Rabs ((mertens_sum Z0 - mertens_sum Y) -
          (bvcyl_inv_rho (pp_cyl lnB Z0) - bvcyl_inv_rho (pp_cyl lnB Y))) <= 4 * ln 2).
  { intros Z0 HZ0.
    rewrite (pp_inv_rho_eq_ln lnB Z0 HlnB), HlnY.
    replace ((mertens_sum Z0 - mertens_sum Y) - (ln (INR Z0) - ln (INR Y)))
      with ((mertens_sum Z0 - ln (INR Z0)) + - (mertens_sum Y - ln (INR Y))) by ring.
    eapply Rle_trans; [apply Rabs_triang |].
    rewrite Rabs_Ropp.
    pose proof (mertens_first_abs_bound Z0 HZ0).
    pose proof (mertens_first_abs_bound Y HY).
    lra. }
  assert (Hces_int :
    Rabs ((pp_mertens_cesaro_cyl lnB X - pp_mertens_cesaro_cyl lnB Y) -
          (bvcyl_inv_rho (pp_cyl lnB X) - bvcyl_inv_rho (pp_cyl lnB Y))) <= 2 + 4 * ln 2).
  { replace ((pp_mertens_cesaro_cyl lnB X - pp_mertens_cesaro_cyl lnB Y) -
             (bvcyl_inv_rho (pp_cyl lnB X) - bvcyl_inv_rho (pp_cyl lnB Y)))
      with ((pp_mertens_cesaro_cyl lnB X - bvcyl_inv_rho (pp_cyl lnB X)) +
            - (pp_mertens_cesaro_cyl lnB Y - bvcyl_inv_rho (pp_cyl lnB Y))) by ring.
    eapply Rle_trans; [apply Rabs_triang |].
    rewrite Rabs_Ropp.
    pose proof (proj1 (proj2 (proj2 (proj2 (pp_mertens_cesaro_exact_and_two_sided lnB lnB X HlnB HlnB HX))))).
    pose proof (proj1 (proj2 (proj2 (proj2 (pp_mertens_cesaro_exact_and_two_sided lnB lnB Y HlnB HlnB HY))))).
    lra. }
  assert (Hdy_nn : 0 <= mertens_sum (2 * Y) - mertens_sum Y).
  { unfold mertens_sum.
    replace (2 * Y)%nat with (Y + Y)%nat by lia.
    rewrite seq_app, map_app, Rsum_l_app.
    replace (Rsum_l (map (fun n => von_mangoldt n / INR n) (seq 1 Y)) +
             Rsum_l (map (fun n => von_mangoldt n / INR n) (seq (1 + Y) Y)) -
             Rsum_l (map (fun n => von_mangoldt n / INR n) (seq 1 Y)))
      with (Rsum_l (map (fun n => von_mangoldt n / INR n) (seq (1 + Y) Y))) by ring.
    apply Rsum_l_map_nonneg; intros n Hn; apply in_seq in Hn.
    unfold Rdiv; apply Rmult_le_pos;
      [apply von_mangoldt_nonneg | left; apply Rinv_0_lt_compat, lt_0_INR; lia]. }
  assert (Hdy_abs : Rabs (mertens_sum (2 * Y) - mertens_sum Y - ln 2) <= 4 * ln 2).
  { pose proof (Habs_m (2 * Y)%nat ltac:(lia)) as H2Y.
    rewrite (pp_inv_rho_eq_ln lnB (2 * Y)%nat HlnB), HlnY in H2Y.
    rewrite mult_INR, ln_mult in H2Y by (try (cbn [INR]; lra); apply lt_0_INR; lia).
    replace (INR 2) with 2 in H2Y by (cbn [INR]; lra).
    replace (ln 2 + ln (INR Y) - ln (INR Y)) with (ln 2) in H2Y by ring.
    exact H2Y. }
  assert (Hdy_hi : mertens_sum (2 * Y) - mertens_sum Y <= 5 * ln 2).
  { unfold Rabs in Hdy_abs; destruct (Rcase_abs (mertens_sum (2 * Y) - mertens_sum Y - ln 2)); lra. }
  exact (conj (Habs_m X HX) (conj Hces_int (conj Hdy_nn (conj Hdy_hi Hdy_abs)))).
Qed.
