(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125b_DiophantineStabilityClosures.v -- Diophantine & Valuation
 *   Stability Closures on Concrete SBP Carriers.
 *
 *  Part 2 of [P125_DiscretizationStabilityClosures]:
 *    - Card #15 (Effective Ridout -> special-case):
 *        [cyl_sqrt2_bounded_exp_closes_ridout].
 *    - Card #18 (Effective Subspace -> special-case):
 *        [cyl_int_lattice_closes_subspace].
 *    - Card #27 (Polynomial Values -> special-case):
 *        [cyl_bounded_exp_seq_closes_poly_values],
 *        [cyl_euclid_prime_closes_poly_values].
 *    - Stable-valuation & sieve results for open classical conditionals
 *      (Cards #02, #13, #17, #43, #44):
 *        [stable_valuation_abc_beal_fermat_shafarevich],
 *        [stable_twin_prime_witnesses].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Rpower Lra Lia.
Import ListNotations.
From SBP Require Import N15_VonMangoldtLine N16_RadicalLine N18_LiouvilleLine
                        P03d_PrimeKuttakaCF
                        P109_ABC P110a_ABCRothBridge P111_MordellShafarevich
                        P113c_BealConjecture
                        P115a_ArithmeticPinpoints P115c_VariantPinpoints
                        P116b_ClassicNTFrameworks
                        P120_UniversalSolverWitness
                        P120a_UniversalWitness_AbcAndArtin
                        P120c_UniversalWitness_BombieriLangToMordell
                        P125a_ThreeRegimeStabilityLaw.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CARD #15: EFFECTIVE RIDOUT ON S-SMOOTH BOUNDED-EXPONENT CARRIER        *)
(** ========================================================================= *)

Definition s_smooth_bounded_exp (R_S e_max q : nat) : Prop :=
  (rad q <= R_S)%nat /\ (q <= (rad q) ^ e_max)%nat.

Theorem cyl_sqrt2_bounded_exp_closes_ridout :
  forall (R_S e_max : nat),
    (1 <= R_S)%nat ->
    let M := Rabs (IZR 1) * (2 * Rabs (sqrt 2) + 1) + Rabs (IZR 0) + 1 in
    let C_liouv := Rmin 1 (/ M) in
    let C0 := C_liouv / INR (R_S ^ e_max) in
    ridout_pinpoint (sqrt 2) (s_smooth_bounded_exp R_S e_max) (fun _ => C0).
Proof.
  intros R_S e_max HR M C_liouv C0.
  assert (Hroot : IZR 1 * sqrt 2 * sqrt 2 + IZR 0 * sqrt 2 + IZR (-2) = 0).
  { rewrite Rmult_1_l, sqrt_sqrt by lra; cbn [IZR]; lra. }
  destruct (effective_liouville_quadratic 1 0 (-2) (sqrt 2) Hroot sqrt2_irrational_Z) as [HCl Hbd].
  fold M C_liouv in HCl, Hbd.
  assert (HRe_pos : (1 <= R_S ^ e_max)%nat).
  { clear -HR; induction e_max as [| e IH]; simpl; [lia | nia]. }
  assert (HReR : 0 < INR (R_S ^ e_max)) by (apply lt_0_INR; lia).
  assert (HC0_pos : 0 < C0) by (unfold C0; apply Rdiv_lt_0_compat; assumption).
  apply usb_witness_closes_ridout.
  intros eps Heps.
  split; [exact HC0_pos |].
  apply usb_stable_or_metastable_builds_daw.
  intros [p q] [Hq [[Hrad_le Hq_exp] Hne]].
  assert (Hq_le : (q <= R_S ^ e_max)%nat)
    by (eapply Nat.le_trans; [exact Hq_exp | apply Nat.pow_le_mono_l; exact Hrad_le]).
  assert (Hq_leR : INR q <= INR (R_S ^ e_max)) by (apply le_INR; exact Hq_le).
  assert (HqR_pos : 0 < INR q) by (apply lt_0_INR; lia).
  assert (HqR_ge1 : 1 <= INR q) by (replace 1 with (INR 1%nat) by reflexivity; apply le_INR; lia).
  assert (Hd_pos : 0 < Rabs (sqrt 2 - IZR p / INR q)) by (apply Rabs_pos_lt; intro H0; apply Hne; lra).
  assert (Hliouv : C_liouv / (INR q * INR q) <= Rabs (sqrt 2 - IZR p / INR q)) by exact (Hbd p q Hq).
  assert (Hpow_ge : INR q <= Rpower (INR q) (1 + eps)).
  { rewrite <- (Rpower_1 (INR q) HqR_pos) at 1.
    apply rpower_le_mono_exp; [exact HqR_ge1 | lra]. }
  assert (Hineq : C0 <= Rabs (sqrt 2 - IZR p / INR q) * Rpower (INR q) (1 + eps)).
  { assert (H1 : C_liouv <= Rabs (sqrt 2 - IZR p / INR q) * (INR q * INR q)).
    { apply (Rmult_le_reg_r (/ (INR q * INR q))); [apply Rinv_0_lt_compat; nra |].
      replace (Rabs (sqrt 2 - IZR p / INR q) * (INR q * INR q) * / (INR q * INR q))
        with (Rabs (sqrt 2 - IZR p / INR q)) by (field; lra).
      exact Hliouv. }
    assert (H2 : C0 * INR q <= Rabs (sqrt 2 - IZR p / INR q) * (INR q * INR q)).
    { unfold C0.
      assert (Hstep : C_liouv / INR (R_S ^ e_max) * INR q <= C_liouv).
      { apply (Rmult_le_reg_r (INR (R_S ^ e_max))); [exact HReR |].
        replace (C_liouv / INR (R_S ^ e_max) * INR q * INR (R_S ^ e_max))
          with (C_liouv * INR q) by (field; lra).
        nra. }
      lra. }
    assert (H3 : C0 <= Rabs (sqrt 2 - IZR p / INR q) * INR q).
    { apply (Rmult_le_reg_r (INR q)); [exact HqR_pos |].
      replace (Rabs (sqrt 2 - IZR p / INR q) * INR q * INR q)
        with (Rabs (sqrt 2 - IZR p / INR q) * (INR q * INR q)) by ring.
      exact H2. }
    apply Rle_trans with (Rabs (sqrt 2 - IZR p / INR q) * INR q); [exact H3 |].
    apply Rmult_le_compat_l; [lra | exact Hpow_ge]. }
  assert (HQ_eq : usb_Q_den (ridout_usb (sqrt 2) C0 eps) (p, q) =
                  Rabs (sqrt 2 - IZR p / INR q) * Rpower (INR q) (1 + eps)).
  { cbn [usb_Q_den ridout_usb mk_std_usb].
    apply pos_guard_eq; apply Rmult_lt_0_compat; [exact Hd_pos | unfold Rpower; apply exp_pos]. }
  assert (HQ_pos : 0 < usb_Q_den (ridout_usb (sqrt 2) C0 eps) (p, q)).
  { rewrite HQ_eq; apply Rmult_lt_0_compat; [exact Hd_pos | unfold Rpower; apply exp_pos]. }
  split; [exact HQ_pos |].
  unfold usb_stability_regime.
  cbn [usb_P ridout_usb mk_std_usb].
  rewrite HQ_eq, (Rabs_pos_eq C0 ltac:(lra)).
  destruct (Rle_lt_dec C0 ((2 / 3) * (Rabs (sqrt 2 - IZR p / INR q) * Rpower (INR q) (1 + eps))));
    [discriminate |].
  destruct (Rle_lt_dec C0 (Rabs (sqrt 2 - IZR p / INR q) * Rpower (INR q) (1 + eps)));
    [discriminate | lra].
Qed.

(** ========================================================================= *)
(** 2. CARD #18: EFFECTIVE SUBSPACE ON Z^2 WITH 2 COORDINATE AXES             *)
(** ========================================================================= *)

Theorem cyl_int_lattice_closes_subspace :
  let is_nz := fun v : Z * Z => v <> (0%Z, 0%Z) in
  let is_proper := fun W : (Z * Z) -> Prop => W (0%Z, 0%Z) /\ exists v : Z * Z, ~ W v in
  let prod_L := fun '(x, y) => Rabs (IZR x * IZR y) in
  let norm_v := fun '(x, y) => Rmax 1 (Rabs (IZR x) + Rabs (IZR y)) in
  subspace_pinpoint is_nz is_proper prod_L norm_v (fun _ => 1) (fun _ => 2%nat).
Proof.
  intros is_nz is_proper prod_L norm_v.
  apply usb_witness_closes_subspace.
  intros eps Heps.
  split; [lra |].
  set (subs := [fun p : Z * Z => fst p = 0%Z; fun p : Z * Z => snd p = 0%Z]).
  exists subs; split; [| split].
  - unfold subs.
    constructor; [split; [reflexivity | exists (1%Z, 0%Z); cbn; discriminate] |].
    constructor; [split; [reflexivity | exists (0%Z, 1%Z); cbn; discriminate] |].
    constructor.
  - cbn [subs length]; lia.
  - apply usb_stable_or_metastable_builds_daw.
    intros [x y] [_ [Hprod [Hnorm Hnot]]].
    assert (Hpx : x <> 0%Z) by (intro H0; apply Hnot; apply Exists_exists; exists (fun p : Z * Z => fst p = 0%Z); split; [left; reflexivity | exact H0]).
    assert (Hpy : y <> 0%Z) by (intro H0; apply Hnot; apply Exists_exists; exists (fun p : Z * Z => snd p = 0%Z); split; [right; left; reflexivity | exact H0]).
    assert (Hx1 : 1 <= Rabs (IZR x)).
    { replace 1 with (IZR 1%Z) by reflexivity.
      rewrite <- abs_IZR; apply IZR_le; lia. }
    assert (Hy1 : 1 <= Rabs (IZR y)).
    { replace 1 with (IZR 1%Z) by reflexivity.
      rewrite <- abs_IZR; apply IZR_le; lia. }
    assert (Hprod1 : 1 <= prod_L (x, y)).
    { unfold prod_L; rewrite Rabs_mult; nra. }
    assert (Hpow1 : 1 <= Rpower (norm_v (x, y)) eps).
    { rewrite <- (Rpower_O (norm_v (x, y)) ltac:(lra)).
      apply rpower_le_mono_exp; [exact Hnorm | lra]. }
    assert (HQ_eq : usb_Q_den (subspace_usb prod_L norm_v 1 eps) (x, y) =
                    prod_L (x, y) * Rpower (norm_v (x, y)) eps).
    { cbn [usb_Q_den subspace_usb mk_std_usb].
      apply pos_guard_eq; nra. }
    assert (HQ_ge1 : 1 <= usb_Q_den (subspace_usb prod_L norm_v 1 eps) (x, y)) by (rewrite HQ_eq; nra).
    split; [lra |].
    unfold usb_stability_regime; cbn [usb_P subspace_usb mk_std_usb].
    rewrite Rabs_R1.
    destruct (Rle_lt_dec 1 ((2 / 3) * usb_Q_den (subspace_usb prod_L norm_v 1 eps) (x, y)));
      [discriminate |].
    destruct (Rle_lt_dec 1 (usb_Q_den (subspace_usb prod_L norm_v 1 eps) (x, y)));
      [discriminate | lra].
Qed.

(** ========================================================================= *)
(** 3. CARD #27: POLYNOMIAL VALUES / EUCLID PRIMES RADICAL GROWTH             *)
(** ========================================================================= *)

Theorem cyl_bounded_exp_seq_closes_poly_values :
  forall (f : nat -> nat) (e_max : nat),
    (1 <= e_max)%nat ->
    (forall n : nat, (2 <= n)%nat -> (n <= f n)%nat /\ (f n <= (rad (f n)) ^ e_max)%nat) ->
    polynomial_values_rad_pinpoint f (1 / INR e_max).
Proof.
  intros f e_max He Hbd eps Heps.
  exists 1; split; [lra |].
  intros n Hn.
  destruct (Hbd n Hn) as [Hnf Hfexp].
  assert (HnR : 1 <= INR n) by (replace 1 with (INR 1%nat) by reflexivity; apply le_INR; lia).
  assert (Hn_pos : 0 < INR n) by lra.
  assert (Hr_pos : 0 < INR (rad (f n))) by (apply lt_0_INR, rad_pos).
  assert (HeR : 0 < INR e_max) by (apply lt_0_INR; lia).
  assert (Hstep1 : INR n <= Rpower (INR (rad (f n))) (INR e_max)).
  { rewrite Rpower_pow_INR by exact Hr_pos.
    rewrite <- pow_INR.
    apply le_INR; lia. }
  assert (Hstep2 : Rpower (INR n) (1 / INR e_max) <= INR (rad (f n))).
  { rewrite <- (Rpower_1 (INR (rad (f n))) Hr_pos).
    replace (Rpower (INR (rad (f n))) 1)
      with (Rpower (INR (rad (f n))) (INR e_max * (1 / INR e_max)))
      by (f_equal; field; lra).
    rewrite <- Rpower_mult.
    apply Rpower_le_mono_base; [exact Hn_pos | exact Hstep1 | left; apply Rdiv_lt_0_compat; lra]. }
  rewrite Rmult_1_l.
  apply Rle_trans with (Rpower (INR n) (1 / INR e_max)); [| exact Hstep2].
  apply rpower_le_mono_exp; [exact HnR | lra].
Qed.

Definition euclid_prime (n : nat) : nat := spf (fact n + 1)%nat.

Theorem euclid_prime_spec : forall n : nat,
  Z.prime (Z.of_nat (euclid_prime n)) /\
  (n < euclid_prime n)%nat /\
  rad (euclid_prime n) = euclid_prime n.
Proof.
  intro n.
  assert (Hf1 : (2 <= fact n + 1)%nat).
  { pose proof (lt_O_fact n); lia. }
  destruct (spf_spec (fact n + 1)%nat Hf1) as [[Hp2 _] [Hpr [Hdiv _]]].
  assert (Hgt : (n < euclid_prime n)%nat).
  { unfold euclid_prime.
    destruct (Nat.lt_ge_cases n (spf (fact n + 1)%nat)) as [Hlt | Hge]; [exact Hlt |].
    exfalso.
    assert (Hdf : Nat.divide (spf (fact n + 1)%nat) (fact n))
      by (apply k_divides_fact; lia).
    assert (Hd1 : Nat.divide (spf (fact n + 1)%nat) 1%nat).
    { destruct Hdiv as [a Ha]; destruct Hdf as [b Hb].
      exists (a - b)%nat; nia. }
    apply Nat.divide_1_r in Hd1; lia. }
  assert (Hrad : rad (euclid_prime n) = euclid_prime n).
  { replace (euclid_prime n) with (euclid_prime n ^ 1)%nat at 1 by (cbn; lia).
    apply (rad_prime_pow (euclid_prime n) 1%nat Hpr ltac:(lia)). }
  exact (conj Hpr (conj Hgt Hrad)).
Qed.

Corollary cyl_euclid_prime_closes_poly_values :
  polynomial_values_rad_pinpoint euclid_prime 1.
Proof.
  replace 1 with (1 / INR 1%nat) by (cbn [INR]; field).
  apply (cyl_bounded_exp_seq_closes_poly_values euclid_prime 1%nat ltac:(lia)).
  intros n _.
  destruct (euclid_prime_spec n) as [_ [Hgt Hrad]].
  rewrite Hrad; cbn [Nat.pow]; lia.
Qed.

(** ========================================================================= *)
(** 4. STABLE-VALUATION & TWIN-PRIME RESULTS FOR OPEN CLASSICAL CONDITIONALS  *)
(**    (Cards #02, #13, #17, #43, #44)                                        *)
(** ========================================================================= *)

Theorem stable_valuation_abc_beal_fermat_shafarevich :
  (* (a) Card #02: Stable-regime triples (c <= rad(abc)) satisfy abc_rationals_usb with K = 1 *)
  (forall eps : R, 0 < eps ->
     DomainAffineWitness (abc_rationals_usb 1 eps)
       (fun '(a, b, c) => abc_triple a b c /\ (c <= rad (a * b * c)%nat)%nat)) /\
  (* (b) Card #43: Zero non-cubic coprime Beal solutions exist in the strictly stable regime q < 12/11 *)
  (forall (lnB : R) (A B C x y z : nat),
     0 < lnB ->
     beal_coprime_solution A B C x y z ->
     ((4 <= x)%nat \/ (4 <= y)%nat \/ (4 <= z)%nat) ->
     ~ (abc_quality lnB (A ^ x)%nat (B ^ y)%nat (C ^ z)%nat < 12 / 11)) /\
  (* (c) Card #13: Zero coprime Fermat solutions (n >= 4) satisfy the stable radical bound c <= rad(abc) *)
  (forall (x y z n : nat),
     (4 <= n)%nat ->
     fermat_solution x y z n ->
     ~ ((z ^ n <= rad (x ^ n * y ^ n * z ^ n))%nat)) /\
  (* (d) Card #17: Bounded-valuation genus-1 Weierstrass pairs satisfy explicit ceiling R0^e_max *)
  (forall (R0 e_max A B : nat),
     (1 <= A)%nat -> (1 <= B)%nat ->
     (rad A * rad B * rad (weierstrass_disc_core A B) <= R0)%nat ->
     (A <= (rad A) ^ e_max)%nat ->
     (B <= (rad B) ^ e_max)%nat ->
     INR A <= INR (R0 ^ e_max) /\ INR B <= INR (R0 ^ e_max)).
Proof.
  split; [| split; [| split]].
  - intros eps Heps.
    apply usb_stable_or_metastable_builds_daw.
    intros [[a b] c] [[Ha [Hb [Hsum _]]] Hst].
    assert (Hr_pos : 0 < INR (rad (a * b * c)%nat)) by (apply lt_0_INR, rad_pos).
    assert (Hr_ge1 : 1 <= INR (rad (a * b * c)%nat)) by (replace 1 with (INR 1%nat) by reflexivity; apply le_INR, rad_pos).
    assert (Hpow_ge : INR (rad (a * b * c)%nat) <= Rpower (INR (rad (a * b * c)%nat)) (1 + eps)).
    { rewrite <- (Rpower_1 (INR (rad (a * b * c)%nat)) Hr_pos) at 1.
      apply rpower_le_mono_exp; [exact Hr_ge1 | lra]. }
    assert (Hc_le : INR c <= 1 * Rpower (INR (rad (a * b * c)%nat)) (1 + eps)).
    { rewrite Rmult_1_l; apply Rle_trans with (INR (rad (a * b * c)%nat)); [apply le_INR; exact Hst | exact Hpow_ge]. }
    assert (HQ_eq : usb_Q_den (abc_rationals_usb 1 eps) (a, b, c) =
                    1 * Rpower (INR (rad (a * b * c)%nat)) (1 + eps)).
    { cbn [usb_Q_den abc_rationals_usb mk_std_usb].
      apply pos_guard_eq; rewrite Rmult_1_l; unfold Rpower; apply exp_pos. }
    assert (HQ_pos : 0 < usb_Q_den (abc_rationals_usb 1 eps) (a, b, c)).
    { rewrite HQ_eq, Rmult_1_l; unfold Rpower; apply exp_pos. }
    split; [exact HQ_pos |].
    unfold usb_stability_regime; cbn [usb_P abc_rationals_usb mk_std_usb].
    rewrite HQ_eq, (Rabs_pos_eq (INR c) (pos_INR c)).
    destruct (Rle_lt_dec (INR c) ((2 / 3) * (1 * Rpower (INR (rad (a * b * c)%nat)) (1 + eps))));
      [discriminate |].
    destruct (Rle_lt_dec (INR c) (1 * Rpower (INR (rad (a * b * c)%nat)) (1 + eps)));
      [discriminate | lra].
  - intros lnB A B C x y z HlnB Hcop H4 Hlt.
    pose proof (beal_quality_lower_bound lnB A B C x y z HlnB Hcop H4) as Hge.
    lra.
  - intros x y z n Hn Hsol Hle.
    destruct (fermat_solution_bounds x y z n Hsol ltac:(lia)) as [Hxz [Hyz Hz2]].
    destruct Hsol as [Hx [Hy [Hz [Hcop Heq]]]].
    assert (Hxn : (1 <= x ^ n)%nat) by (pose proof (Nat.pow_nonzero x n ltac:(lia)); lia).
    assert (Hyn : (1 <= y ^ n)%nat) by (pose proof (Nat.pow_nonzero y n ltac:(lia)); lia).
    assert (Hzn : (1 <= z ^ n)%nat) by (pose proof (Nat.pow_nonzero z n ltac:(lia)); lia).
    assert (Hrad_z3 : (rad (x ^ n * y ^ n * z ^ n) <= z ^ 3)%nat).
    { apply Nat.le_trans with (rad (x ^ n * y ^ n) * rad (z ^ n))%nat;
        [apply rad_mul_le; [nia | exact Hzn] |].
      apply Nat.le_trans with ((rad (x ^ n) * rad (y ^ n)) * rad (z ^ n))%nat;
        [apply Nat.mul_le_mono_r, rad_mul_le; assumption |].
      apply Nat.le_trans with ((x * y) * z)%nat.
      - apply Nat.mul_le_mono;
          [apply Nat.mul_le_mono; apply rad_pow_le; lia | apply rad_pow_le; lia].
      - replace (z ^ 3)%nat with (z * z * z)%nat by (cbn [Nat.pow]; ring).
        apply Nat.mul_le_mono_r, Nat.mul_le_mono; lia. }
    assert (Hz3_lt : (z ^ 3 < z ^ n)%nat).
    { apply Nat.pow_lt_mono_r; lia. }
    lia.
  - intros R0 e_max A B HA HB Hrad HAexp HBexp.
    pose proof (rad_pos A); pose proof (rad_pos B); pose proof (rad_pos (weierstrass_disc_core A B)).
    assert (HrA : (rad A <= R0)%nat).
    { apply Nat.le_trans with (rad A * (rad B * rad (weierstrass_disc_core A B)))%nat.
      - assert (1 <= rad B * rad (weierstrass_disc_core A B))%nat by nia; nia.
      - replace (rad A * (rad B * rad (weierstrass_disc_core A B)))%nat
          with (rad A * rad B * rad (weierstrass_disc_core A B))%nat by ring.
        exact Hrad. }
    assert (HrB : (rad B <= R0)%nat).
    { apply Nat.le_trans with (rad B * (rad A * rad (weierstrass_disc_core A B)))%nat.
      - assert (1 <= rad A * rad (weierstrass_disc_core A B))%nat by nia; nia.
      - replace (rad B * (rad A * rad (weierstrass_disc_core A B)))%nat
          with (rad A * rad B * rad (weierstrass_disc_core A B))%nat by ring.
        exact Hrad. }
    split; apply le_INR;
      [eapply Nat.le_trans; [exact HAexp | apply Nat.pow_le_mono_l; exact HrA]
      |eapply Nat.le_trans; [exact HBexp | apply Nat.pow_le_mono_l; exact HrB]].
Qed.

Theorem stable_twin_prime_witnesses :
  admissible_tuple [0%Z; 2%Z] /\
  (Z.prime 3%Z /\ Z.prime 5%Z) /\
  (Z.prime 5%Z /\ Z.prime 7%Z) /\
  (Z.prime 11%Z /\ Z.prime 13%Z) /\
  (Z.prime 17%Z /\ Z.prime 19%Z) /\
  (Z.prime 29%Z /\ Z.prime 31%Z).
Proof.
  pose proof (is_prime_b_Zprime 3%nat eq_refl) as Hp3.
  pose proof (is_prime_b_Zprime 5%nat eq_refl) as Hp5.
  pose proof (is_prime_b_Zprime 7%nat eq_refl) as Hp7.
  pose proof (is_prime_b_Zprime 11%nat eq_refl) as Hp11.
  pose proof (is_prime_b_Zprime 13%nat eq_refl) as Hp13.
  pose proof (is_prime_b_Zprime 17%nat eq_refl) as Hp17.
  pose proof (is_prime_b_Zprime 19%nat eq_refl) as Hp19.
  pose proof (is_prime_b_Zprime 29%nat eq_refl) as Hp29.
  pose proof (is_prime_b_Zprime 31%nat eq_refl) as Hp31.
  exact (conj twin_tuple_admissible
           (conj (conj Hp3 Hp5)
             (conj (conj Hp5 Hp7)
               (conj (conj Hp11 Hp13)
                 (conj (conj Hp17 Hp19)
                   (conj Hp29 Hp31)))))).
Qed.
