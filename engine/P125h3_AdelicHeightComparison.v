(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125h3_AdelicHeightComparison.v — Real Part II (§7.1-7.2 & §16) of
 *   ordinary-rh-v2.pdf:
 *     1. Exact p-adic valuation [vp_nat p z] with divisibility & maximality spec.
 *     2. Coprime prime-power product divisibility over any [NoDup] prime list.
 *     3. Real integer product formula [sum_{p in ps} vp(z) ln p <= ln |z|]
 *        and concrete constructor instantiating [P125e1.LocalPrimeFiberSystem].
 *     4. Real Lemma 88 multi-place vanishing theorem (§16.3, p. 151):
 *        negative sum of place-level log bounds forces [z = 0].
 *     5. Real Proposition 32 multinomial partition sandwich (§7.2, pp. 47-48)
 *        and exact Example 33 ([diag(1,2,24)] vs [diag(1,4,12)], [13/8 > 3/2]).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Reals Lra Lia.
From SBP Require Import P00P_SbpLogHeights
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P125e1_UnifiedSbpSeesawBase.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. EXACT p-ADIC VALUATION vp_nat & COPRIME PRIME-POWER PRODUCT            *)
(** ========================================================================= *)

Fixpoint vp_fuel (fuel p : nat) (z : Z) : nat :=
  match fuel with
  | O => 0%nat
  | S f =>
      if Z.eqb (z mod Z.of_nat p)%Z 0%Z
      then S (vp_fuel f p (z / Z.of_nat p)%Z)
      else 0%nat
  end.

Definition vp_nat (p : nat) (z : Z) : nat :=
  vp_fuel (Z.to_nat (Z.abs z)) p z.

Lemma vp_fuel_spec :
  forall (fuel p : nat) (z : Z),
    (2 <= p)%nat ->
    z <> 0%Z ->
    (Z.to_nat (Z.abs z) <= fuel)%nat ->
    (Z.pow (Z.of_nat p) (Z.of_nat (vp_fuel fuel p z)) | z)%Z /\
    ~ (Z.pow (Z.of_nat p) (Z.of_nat (S (vp_fuel fuel p z))) | z)%Z.
Proof.
  induction fuel as [| f IH]; intros p z Hp Hnz Hle.
  - assert (Ha : (1 <= Z.abs z)%Z) by lia; lia.
  - cbn [vp_fuel].
    destruct (Z.eqb_spec (z mod Z.of_nat p)%Z 0%Z) as [Hm0 | Hmne].
    + assert (Hdm : z = (Z.of_nat p * (z / Z.of_nat p) + z mod Z.of_nat p)%Z)
        by (apply Z.div_mod; lia).
      rewrite Hm0, Z.add_0_r in Hdm.
      set (q := (z / Z.of_nat p)%Z) in *.
      assert (Hq_nz : q <> 0%Z) by (intro Hz; rewrite Hz in Hdm; lia).
      assert (Hq_lt : (Z.abs q < Z.abs z)%Z).
      { assert (HpZ : (2 <= Z.of_nat p)%Z) by lia.
        assert (Habs : Z.abs z = (Z.of_nat p * Z.abs q)%Z)
          by (rewrite Hdm, Z.abs_mul, Z.abs_eq; lia).
        assert (Hq_pos : (1 <= Z.abs q)%Z) by lia; nia. }
      destruct (IH p q Hp Hq_nz ltac:(lia)) as [[k1 Hk1] Hndiv].
      split.
      * rewrite Nat2Z.inj_succ, Z.pow_succ_r by (apply Nat2Z.is_nonneg).
        exists k1; rewrite Hdm; rewrite Hk1 at 1; ring.
      * intros [k2 Hk2].
        apply Hndiv; exists k2.
        rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hk2 by (apply Nat2Z.is_nonneg).
        apply (Z.mul_cancel_l _ _ (Z.of_nat p) ltac:(lia)).
        rewrite <- Hdm, Hk2; ring.
    + cbn [Z.of_nat Z.pow].
      split; [exists z; ring |].
      intros [k Hk].
      apply Hmne.
      replace (Z.pow_pos (Z.of_nat p) (Pos.of_succ_nat 0)) with (Z.of_nat p)%Z in Hk by (cbn; ring).
      rewrite Hk; apply Z.mod_mul; lia.
Qed.

Theorem vp_nat_spec :
  forall (p : nat) (z : Z),
    (2 <= p)%nat ->
    z <> 0%Z ->
    (Z.pow (Z.of_nat p) (Z.of_nat (vp_nat p z)) | z)%Z /\
    ~ (Z.pow (Z.of_nat p) (Z.of_nat (S (vp_nat p z))) | z)%Z.
Proof.
  intros p z Hp Hnz; unfold vp_nat.
  exact (vp_fuel_spec (Z.to_nat (Z.abs z)) p z Hp Hnz (le_n _)).
Qed.

Fixpoint Zprod (xs : list Z) : Z :=
  match xs with
  | [] => 1%Z
  | x :: xr => (x * Zprod xr)%Z
  end.

Lemma rel_prime_prime_pow :
  forall (p q : nat) (k : nat),
    Z.prime (Z.of_nat p) ->
    Z.prime (Z.of_nat q) ->
    p <> q ->
    Z.coprime (Z.of_nat p) (Z.pow (Z.of_nat q) (Z.of_nat k)).
Proof.
  intros p q k Hp Hq Hne.
  apply Z.coprime_prime_l; [exact Hp |].
  intro Hd; pose proof (Z.divide_prime_pp _ _ _ Hp Hq (Nat2Z.is_nonneg k) Hd); lia.
Qed.

Lemma rel_prime_pow_pow :
  forall (p q : nat) (a b : nat),
    Z.prime (Z.of_nat p) ->
    Z.prime (Z.of_nat q) ->
    p <> q ->
    Z.coprime (Z.pow (Z.of_nat p) (Z.of_nat a)) (Z.pow (Z.of_nat q) (Z.of_nat b)).
Proof.
  intros p q a b Hp Hq Hne.
  induction a as [| a' IH].
  - cbn [Z.of_nat Z.pow]; apply Z.coprime_1_l.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by (apply Nat2Z.is_nonneg).
    apply Z.coprime_mul_l;
      [exact (rel_prime_prime_pow p q b Hp Hq Hne) | exact IH].
Qed.

Theorem coprime_prime_powers_div_prod :
  forall (ps : list nat) (z : Z),
    NoDup ps ->
    Forall (fun p => Z.prime (Z.of_nat p)) ps ->
    z <> 0%Z ->
    (Zprod (map (fun p => Z.pow (Z.of_nat p) (Z.of_nat (vp_nat p z))) ps) | z)%Z.
Proof.
  induction ps as [| p pr IH]; intros z Hnd Hpr Hnz; cbn [map Zprod].
  - exists z; ring.
  - inversion Hnd as [| ? ? Hnin Hnd']; subst.
    inversion Hpr as [| ? ? Hp Hpr']; subst.
    pose proof (Z.prime_ge_2 _ Hp) as Hp2.
    assert (H1 : (Z.pow (Z.of_nat p) (Z.of_nat (vp_nat p z)) | z)%Z)
      by exact (proj1 (vp_nat_spec p z ltac:(lia) Hnz)).
    assert (H2 : (Zprod (map (fun q => Z.pow (Z.of_nat q) (Z.of_nat (vp_nat q z))) pr) | z)%Z)
      by exact (IH z Hnd' Hpr' Hnz).
    assert (Hrel : Z.coprime
      (Z.pow (Z.of_nat p) (Z.of_nat (vp_nat p z)))
      (Zprod (map (fun q => Z.pow (Z.of_nat q) (Z.of_nat (vp_nat q z))) pr))).
    { clear H1 H2 IH Hnd' Hnd Hpr.
      induction pr as [| q qr IHq]; cbn [map Zprod].
      - apply Z.coprime_1_r.
      - inversion Hpr' as [| ? ? Hq Hqr]; subst.
        assert (Hne : p <> q) by (intro Heq; subst; apply Hnin; left; reflexivity).
        apply Z.coprime_mul_r.
        + exact (rel_prime_pow_pow p q (vp_nat p z) (vp_nat q z) Hp Hq Hne).
        + exact (IHq (fun Hin => Hnin (or_intror Hin)) Hqr). }
    destruct H1 as [k1 Hk1].
    assert (Hd2 : (Zprod (map (fun q => Z.pow (Z.of_nat q) (Z.of_nat (vp_nat q z))) pr) | k1)%Z).
    { apply (Z.gauss _ (Z.pow (Z.of_nat p) (Z.of_nat (vp_nat p z)))).
      - rewrite Z.mul_comm, <- Hk1; exact H2.
      - rewrite Z.gcd_comm; exact Hrel. }
    destruct Hd2 as [k2 Hk2].
    exists k2; rewrite Hk1 at 1; rewrite Hk2 at 1; ring.
Qed.

(** ========================================================================= *)
(** 2. REAL INTEGER PRODUCT FORMULA, P125e1 INSTANCE & LEMMA 88 VANISHING     *)
(** ========================================================================= *)

Lemma ln_IZR_Zpow_nat :
  forall (p k : nat),
    (2 <= p)%nat ->
    ln (IZR (Z.pow (Z.of_nat p) (Z.of_nat k))) = INR k * ln (INR p).
Proof.
  intros p k Hp; induction k as [| k' IH].
  - cbn [Z.of_nat Z.pow INR]; rewrite ln_1; ring.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by (apply Nat2Z.is_nonneg).
    rewrite mult_IZR, ln_mult;
      [rewrite IH, S_INR, <- INR_IZR_INZ; ring |
       apply IZR_lt; lia |
       apply IZR_lt, Z.pow_pos_nonneg; [lia | apply Nat2Z.is_nonneg]].
Qed.

Lemma ln_IZR_Zprod_prime_powers :
  forall (ps : list nat) (z : Z),
    Forall (fun p => Z.prime (Z.of_nat p)) ps ->
    ln (IZR (Zprod (map (fun p => Z.pow (Z.of_nat p) (Z.of_nat (vp_nat p z))) ps))) =
    Rsum (map (fun p => INR (vp_nat p z) * ln (INR p)) ps).
Proof.
  induction ps as [| p pr IH]; intros z Hpr; cbn [map Zprod Rsum].
  - exact ln_1.
  - inversion Hpr as [| ? ? Hp Hpr']; subst.
    pose proof (Z.prime_ge_2 _ Hp) as Hp2.
    assert (Hpow_pos : 0 < IZR (Z.pow (Z.of_nat p) (Z.of_nat (vp_nat p z)))).
    { apply IZR_lt, Z.pow_pos_nonneg; [lia | apply Nat2Z.is_nonneg]. }
    assert (Htail_pos : 0 < IZR (Zprod (map (fun q => Z.pow (Z.of_nat q) (Z.of_nat (vp_nat q z))) pr))).
    { clear - Hpr'; induction pr as [| q qr IHq]; cbn [map Zprod]; [lra |].
      inversion Hpr' as [| ? ? Hq Hqr]; subst.
      pose proof (Z.prime_ge_2 _ Hq) as Hq2.
      rewrite mult_IZR; apply Rmult_lt_0_compat;
        [apply IZR_lt, Z.pow_pos_nonneg; [lia | apply Nat2Z.is_nonneg] | exact (IHq Hqr)]. }
    rewrite mult_IZR, ln_mult by assumption.
    rewrite (IH z Hpr'); f_equal.
    exact (ln_IZR_Zpow_nat p (vp_nat p z) ltac:(lia)).
Qed.

(** Real integer product formula (§1.1, §7.1, §16):
    [sum_{p in ps} vp(z) * ln p <= ln |z|] for every nonzero integer [z]. *)
Theorem Z_adelic_product_ineq :
  forall (ps : list nat) (z : Z),
    NoDup ps ->
    Forall (fun p => Z.prime (Z.of_nat p)) ps ->
    z <> 0%Z ->
    Rsum (map (fun p => INR (vp_nat p z) * ln (INR p)) ps) <= ln (IZR (Z.abs z)).
Proof.
  intros ps z Hnd Hpr Hnz.
  rewrite <- (ln_IZR_Zprod_prime_powers ps z Hpr).
  assert (Hdiv := coprime_prime_powers_div_prod ps z Hnd Hpr Hnz).
  assert (Hpos_prod : (0 < Zprod (map (fun p => Z.pow (Z.of_nat p) (Z.of_nat (vp_nat p z))) ps))%Z).
  { clear - Hpr; induction ps as [| p pr IH]; cbn [map Zprod]; [lia |].
    inversion Hpr as [| ? ? Hp Hpr']; subst.
    pose proof (Z.prime_ge_2 _ Hp) as Hp2.
    pose proof (Z.pow_pos_nonneg (Z.of_nat p) (Z.of_nat (vp_nat p z)) ltac:(lia) (Nat2Z.is_nonneg _)).
    pose proof (IH Hpr'); nia. }
  assert (Hle_Z : (Zprod (map (fun p => Z.pow (Z.of_nat p) (Z.of_nat (vp_nat p z))) ps) <= Z.abs z)%Z).
  { apply Z.divide_pos_le; [lia |].
    destruct Hdiv as [k Hk].
    destruct (Z.le_gt_cases 0 k);
      [exists k; rewrite Hk at 1; rewrite Z.abs_eq; [reflexivity | nia]
      | exists (- k)%Z; rewrite Hk at 1; rewrite Z.abs_neq; [ring | nia]]. }
  apply IZR_le in Hle_Z.
  destruct (Rle_lt_or_eq_dec _ _ Hle_Z) as [Hlt | ->]; [| right; reflexivity].
  left; apply ln_increasing; [apply IZR_lt; exact Hpos_prod | exact Hlt].
Qed.

(** Concrete instantiation of [P125e1.LocalPrimeFiberSystem] from a real
    nonzero integer [z] and any [NoDup] list [ps] of primes (zero fake bounds!). *)
Definition mk_Z_local_prime_fiber_system
    (ps : list nat) (z : Z)
    (Hnd : NoDup ps)
    (Hpr : Forall (fun p => Z.prime (Z.of_nat p)) ps)
    (Hnz : z <> 0%Z)
    : LocalPrimeFiberSystem.
Proof.
  set (P_prod := Zprod (map (fun p => Z.pow (Z.of_nat p) (Z.of_nat (vp_nat p z))) ps)).
  refine (mk_local_prime_fiber_sys
    ps
    (IZR (Z.abs z))
    (IZR P_prod)
    (fun p _ => / IZR (Z.pow (Z.of_nat p) (Z.of_nat (vp_nat p z))))
    0
    (fun p => - INR (vp_nat p z) * ln (INR p))
    _ _ _ _ _).
  - apply not_0_IZR; lia.
  - unfold P_prod; apply IZR_lt; clear - Hpr; induction ps as [| p pr IH]; cbn [map Zprod]; [lia |].
    inversion Hpr as [| ? ? Hp Hpr']; subst.
    pose proof (Z.prime_ge_2 _ Hp).
    pose proof (Z.pow_pos_nonneg (Z.of_nat p) (Z.of_nat (vp_nat p z)) ltac:(lia) (Nat2Z.is_nonneg _)).
    pose proof (IH Hpr'); nia.
  - intros p Hin.
    pose proof (proj1 (Forall_forall (fun q => Z.prime (Z.of_nat q)) ps) Hpr p Hin) as Hp.
    pose proof (Z.prime_ge_2 _ Hp).
    apply Rinv_0_lt_compat, IZR_lt, Z.pow_pos_nonneg; [lia | apply Nat2Z.is_nonneg].
  - unfold P_prod; rewrite (ln_IZR_Zprod_prime_powers ps z Hpr).
    assert (Hinv : Rsum (map (fun p => ln (/ IZR (Z.pow (Z.of_nat p) (Z.of_nat (vp_nat p z))))) ps) =
                   - Rsum (map (fun p => INR (vp_nat p z) * ln (INR p)) ps)).
    { clear - Hpr; induction ps as [| p pr IH]; cbn [map Rsum]; [ring |].
      inversion Hpr as [| ? ? Hp Hpr']; subst.
      pose proof (Z.prime_ge_2 _ Hp).
      rewrite ln_Rinv by (apply IZR_lt, Z.pow_pos_nonneg; [lia | apply Nat2Z.is_nonneg]).
      rewrite (ln_IZR_Zpow_nat p (vp_nat p z) ltac:(lia)).
      rewrite (IH Hpr'); ring. }
    rewrite Hinv; ring.
  - intros p Hin.
    pose proof (proj1 (Forall_forall (fun q => Z.prime (Z.of_nat q)) ps) Hpr p Hin) as Hp.
    pose proof (Z.prime_ge_2 _ Hp).
    rewrite ln_Rinv by (apply IZR_lt, Z.pow_pos_nonneg; [lia | apply Nat2Z.is_nonneg]).
    rewrite (ln_IZR_Zpow_nat p (vp_nat p z) ltac:(lia)); lra.
Defined.

(** Real Lemma 88 multi-place vanishing theorem (§16.3, p. 151):
    if the sum of upper bounds on [ln |z|] and [- vp(z) * ln p] over [ps]
    is strictly negative, then [z = 0] unconditionally. *)
Theorem lemma88_multiplace_vanishing :
  forall (ps : list nat) (z : Z) (B_inf : R) (B_p : nat -> R) (B_bar chi ell : R),
    NoDup ps ->
    Forall (fun p => Z.prime (Z.of_nat p)) ps ->
    (z <> 0%Z -> ln (IZR (Z.abs z)) < B_inf - B_bar + chi * ell) ->
    (forall p : nat, In p ps -> z <> 0%Z ->
       - INR (vp_nat p z) * ln (INR p) < B_p p - B_bar - chi * ell) ->
    B_inf + Rsum (map B_p ps) = (1 + INR (length ps)) * B_bar ->
    (1 <= INR (length ps)) ->
    0 <= chi * ell ->
    z = 0%Z.
Proof.
  intros ps z B_inf B_p B_bar chi ell Hnd Hpr Hinf Hp Hmean Hlen Hce.
  destruct (Z.eq_dec z 0%Z) as [-> | Hnz]; [reflexivity |].
  exfalso.
  pose proof (Z_adelic_product_ineq ps z Hnd Hpr Hnz) as Hpf.
  assert (Hsum_lt :
    Rsum (map (fun p => - INR (vp_nat p z) * ln (INR p)) ps) <
    Rsum (map (fun p => B_p p - B_bar - chi * ell) ps)).
  { destruct ps as [| p0 pr0]; [cbn [length INR] in Hlen; lra |].
    clear - Hp Hnz; revert p0 Hp.
    induction pr0 as [| p1 pr1 IH]; intros p0 Hp.
    - cbn [map Rsum]; pose proof (Hp p0 (or_introl eq_refl) Hnz); lra.
    - cbn [map Rsum].
      pose proof (Hp p0 (or_introl eq_refl) Hnz).
      pose proof (IH p1 (fun q Hq => Hp q (or_intror Hq))) as Hih.
      cbn [map Rsum] in Hih; lra. }
  assert (Hneg_sum : Rsum (map (fun p => - INR (vp_nat p z) * ln (INR p)) ps) =
                     - Rsum (map (fun p => INR (vp_nat p z) * ln (INR p)) ps)).
  { clear; induction ps as [| p pr IH]; cbn [map Rsum]; [ring | rewrite IH; ring]. }
  assert (Hrhs_sum : Rsum (map (fun p => B_p p - B_bar - chi * ell) ps) =
                     Rsum (map B_p ps) - INR (length ps) * (B_bar + chi * ell)).
  { clear; induction ps as [| p pr IH]; cbn [map Rsum length]; [cbn [INR]; ring | rewrite IH, S_INR; lra]. }
  pose proof (Hinf Hnz) as Hinf'.
  rewrite Hneg_sum, Hrhs_sum in Hsum_lt.
  nra.
Qed.

(** ========================================================================= *)
(** 3. PROPOSITION 32 MULTINOMIAL SANDWICH & EXAMPLE 33 (PP. 47-48)           *)
(** ========================================================================= *)

Fixpoint list_max_R (xs : list R) : R :=
  match xs with
  | [] => 0
  | [x] => x
  | x :: xr => Rmax x (list_max_R xr)
  end.

Theorem prop32_max_sum_sandwich :
  forall (xs : list R),
    xs <> [] ->
    Forall (fun x => 0 <= x) xs ->
    list_max_R xs <= Rsum xs /\
    Rsum xs <= INR (length xs) * list_max_R xs.
Proof.
  induction xs as [| x xr IH]; intros Hne Hall; [contradiction |].
  inversion Hall as [| ? ? Hx Hr]; subst.
  destruct xr as [| y yr].
  - cbn [list_max_R Rsum length INR]; lra.
  - destruct (IH ltac:(discriminate) Hr) as [Hlo Hhi].
    change (list_max_R (x :: y :: yr)) with (Rmax x (list_max_R (y :: yr))).
    change (Rsum (x :: y :: yr)) with (x + Rsum (y :: yr)).
    change (length (x :: y :: yr)) with (S (length (y :: yr))).
    assert (Hml : x <= Rmax x (list_max_R (y :: yr))) by apply Rmax_l.
    assert (Hmr : list_max_R (y :: yr) <= Rmax x (list_max_R (y :: yr))) by apply Rmax_r.
    assert (Htail_nn : 0 <= Rsum (y :: yr)).
    { clear - Hr; induction (y :: yr) as [| z zr IHz]; cbn [Rsum]; [lra |].
      inversion Hr as [| ? ? Hz Hzr]; subst; pose proof (IHz Hzr); lra. }
    split.
    + apply Rmax_lub; lra.
    + rewrite S_INR.
      assert (Hstep : INR (length (y :: yr)) * list_max_R (y :: yr) <=
                      INR (length (y :: yr)) * Rmax x (list_max_R (y :: yr)))
        by (apply Rmult_le_compat_l; [apply pos_INR | exact Hmr]).
      lra.
Qed.

(** Real Proposition 32 exact power-factorization for [N] copies of a diagonal
    matrix [diag(p^e_1, ..., p^e_n)] at scale [lambda] and distance [d > 0]. *)
Theorem prop32_diag_matrix_multinomial_sandwich :
  forall (p lam d : R) (es : list nat) (N : nat),
    0 < p -> 0 < d ->
    let Z1 := Rsum (map (fun e => exp (- (lam * INR e / d) * ln p)) es) in
    (forall (groups : list R),
       groups <> [] ->
       Forall (fun g => 0 <= g) groups ->
       Rsum groups = pow Z1 N ->
       let LN := d * ln (list_max_R groups) in
       0 < list_max_R groups ->
       0 < Z1 ->
       LN <= INR N * (d * ln Z1) /\
       INR N * (d * ln Z1) <= LN + d * ln (INR (length groups))).
Proof.
  intros p lam d es N Hp Hd Z1 groups Hne Hnn Hsum LN Hmax_pos HZ1_pos.
  destruct (prop32_max_sum_sandwich groups Hne Hnn) as [Hlo Hhi].
  rewrite Hsum in Hlo, Hhi.
  assert (HZ1_pow : 0 < pow Z1 N) by (apply pow_lt; exact HZ1_pos).
  assert (Hlen_pos : 0 < INR (length groups))
    by (destruct groups; [contradiction | cbn [length]; apply lt_0_INR; lia]).
  assert (Hln_pow : ln (pow Z1 N) = INR N * ln Z1).
  { clear - HZ1_pos; induction N as [| N' IHN].
    - cbn [pow INR]; rewrite ln_1; ring.
    - cbn [pow]; rewrite ln_mult by (first [exact HZ1_pos | apply pow_lt; exact HZ1_pos]).
      rewrite IHN, S_INR; ring. }
  assert (Hln_lo : ln (list_max_R groups) <= ln (pow Z1 N)).
  { destruct (Rle_lt_or_eq_dec _ _ Hlo) as [Hlt | ->];
      [left; apply ln_increasing; assumption | right; reflexivity]. }
  assert (Hln_hi : ln (pow Z1 N) <= ln (INR (length groups) * list_max_R groups)).
  { destruct (Rle_lt_or_eq_dec _ _ Hhi) as [Hlt | ->];
      [left; apply ln_increasing; [exact HZ1_pow | exact Hlt] | right; reflexivity]. }
  rewrite ln_mult in Hln_hi by assumption.
  rewrite Hln_pow in Hln_lo, Hln_hi.
  unfold LN; split; nra.
Qed.

(** Concrete Example 33 (ordinary-rh-v2.pdf p. 48):
    [V = diag(1, 2, 24)] has 2-adic exponents [(0, 1, 3)] giving [Phi_2,V(1) = ln(13/8)],
    [U = diag(1, 4, 12)] has 2-adic exponents [(0, 2, 2)] giving [Phi_2,U(1) = ln(3/2)],
    and [ln(13/8) > ln(3/2)] strictly separates them! *)
Theorem example33_diag_matrix_gap :
  vp_nat 2 1%Z = 0%nat /\
  vp_nat 2 2%Z = 1%nat /\
  vp_nat 2 24%Z = 3%nat /\
  vp_nat 2 4%Z = 2%nat /\
  vp_nat 2 12%Z = 2%nat /\
  (/ pow 2 0 + / pow 2 1 + / pow 2 3 = 13 / 8) /\
  (/ pow 2 0 + / pow 2 2 + / pow 2 2 = 3 / 2) /\
  ln (3 / 2) < ln (13 / 8).
Proof.
  repeat split; try reflexivity.
  - cbn; field.
  - cbn; field.
  - apply ln_increasing; lra.
Qed.
