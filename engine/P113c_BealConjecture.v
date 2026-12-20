(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P113c_BealConjecture.v — Beal's Conjecture, ABC Quality Threshold 12/11,
 *   SBP Half-Space Polyhedron, Uniform Height Bound, and Cubic Closure Bridge.
 *
 *  Composes:
 *    - N14_DivisorConvLine        (`exists_prime_factor`, `nat_prime_divide_mul`)
 *    - N16_RadicalLine            (`rad`, `rad_pos`, `rad_ge_2`, `rad_le`,
 *                                  `rad_mul_le`, `rad_pow_le_rad`)
 *    - P02b_PrimePositionCylinder (`pp_rho`, `pp_cyl`)
 *    - P03e_HalfSpacePolyhedron   (`HalfSpace`, `mk_halfspace`, `in_polyhedron`)
 *    - P109_ABC                   (`abc_triple`, `abc_pairwise_coprime`,
 *                                  `abc_quality`, `abc_conjecture`, `abc_rad_ge_2`)
 *    - P110a_ABCRothBridge        (`Rpower_pow_INR`, `Rpower_le_mono_base`)
 *    - P111_MordellShafarevich    (`fermat_solution`)
 *    - P113_DiophantineCorollaries (`kuttaka_gcd_pow_pq`)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Rpower Lra.
From SBP Require Import N14_DivisorConvLine N16_RadicalLine
                        P01_BaseVariantCylinder P02b_PrimePositionCylinder
                        P03e_HalfSpacePolyhedron P109_ABC P110a_ABCRothBridge
                        P111_MordellShafarevich P113_DiophantineCorollaries.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 1. BEAL SOLUTIONS, COPRIMALITY REDUCTION & FERMAT'S LAST THEOREM          *)
(** ========================================================================= *)

Definition beal_solution (A B C x y z : nat) : Prop :=
  (1 <= A)%nat /\ (1 <= B)%nat /\ (1 <= C)%nat /\
  (3 <= x)%nat /\ (3 <= y)%nat /\ (3 <= z)%nat /\
  (A ^ x + B ^ y = C ^ z)%nat.

Definition beal_coprime_solution (A B C x y z : nat) : Prop :=
  beal_solution A B C x y z /\ Nat.gcd (Nat.gcd A B) C = 1%nat.

Definition beal_conjecture : Prop :=
  forall A B C x y z : nat,
    beal_solution A B C x y z -> (2 <= Nat.gcd (Nat.gcd A B) C)%nat.

Lemma nat_prime_divide_pow_base : forall p c k : nat,
  Z.prime (Z.of_nat p) -> Nat.divide p (c ^ k)%nat -> Nat.divide p c.
Proof.
  intros p c k Hp Hdiv.
  induction k as [| k' IH].
  - cbn [Nat.pow] in Hdiv. apply Nat.divide_1_r in Hdiv.
    pose proof (Z.prime_ge_2 _ Hp). lia.
  - cbn [Nat.pow] in Hdiv.
    destruct (nat_prime_divide_mul p c (c ^ k')%nat Hp Hdiv) as [Hc | Hck];
      [exact Hc | exact (IH Hck)].
Qed.

Theorem beal_gcd_eq_1_iff : forall A B C x y z : nat,
  beal_solution A B C x y z ->
  (Nat.gcd (Nat.gcd A B) C = 1%nat <-> Nat.gcd A B = 1%nat).
Proof.
  intros A B C x y z [HA [HB [HC [Hx [Hy [Hz Heq]]]]]].
  split.
  - intros Hgcd.
    set (g := Nat.gcd A B).
    assert (Hg_pos : (1 <= g)%nat).
    { destruct (Nat.eq_dec g 0) as [Hg0 | Hne]; [| lia].
      pose proof (Nat.gcd_divide_l A B) as HdivA. fold g in HdivA.
      rewrite Hg0 in HdivA. destruct HdivA as [k Hk]. lia. }
    destruct (Nat.eq_dec g 1) as [-> | Hg_ne1]; [reflexivity |].
    exfalso.
    destruct (exists_prime_factor g ltac:(lia)) as [p [Hp Hpg]].
    assert (HpA : Nat.divide p A) by (apply (Nat.divide_trans p g A Hpg), Nat.gcd_divide_l).
    assert (HpB : Nat.divide p B) by (apply (Nat.divide_trans p g B Hpg), Nat.gcd_divide_r).
    assert (HpAx : Nat.divide p (A ^ x)%nat).
    { destruct x as [| x']; [lia |]. cbn [Nat.pow]. apply Nat.divide_mul_l; exact HpA. }
    assert (HpBy : Nat.divide p (B ^ y)%nat).
    { destruct y as [| y']; [lia |]. cbn [Nat.pow]. apply Nat.divide_mul_l; exact HpB. }
    assert (HpCz : Nat.divide p (C ^ z)%nat).
    { rewrite <- Heq. apply Nat.divide_add_r; assumption. }
    assert (HpC : Nat.divide p C) by (apply (nat_prime_divide_pow_base p C z Hp HpCz)).
    assert (Hp_all : Nat.divide p (Nat.gcd g C)) by (apply Nat.gcd_greatest; assumption).
    unfold g in Hp_all. rewrite Hgcd in Hp_all.
    apply Nat.divide_1_r in Hp_all.
    pose proof (Z.prime_ge_2 _ Hp). lia.
  - intros Hab. rewrite Hab.
    apply Nat.divide_1_r. apply Nat.gcd_divide_l.
Qed.

Theorem beal_coprime_implies_abc_triple : forall A B C x y z : nat,
  beal_coprime_solution A B C x y z ->
  abc_triple (A ^ x)%nat (B ^ y)%nat (C ^ z)%nat.
Proof.
  intros A B C x y z [Hsol Hgcd].
  pose proof Hsol as [HA [HB [HC [Hx [Hy [Hz Heq]]]]]].
  assert (Hab : Nat.gcd A B = 1%nat) by (apply (proj1 (beal_gcd_eq_1_iff A B C x y z Hsol) Hgcd)).
  unfold abc_triple. repeat split.
  - pose proof (Nat.pow_nonzero A x ltac:(lia)); lia.
  - pose proof (Nat.pow_nonzero B y ltac:(lia)); lia.
  - exact Heq.
  - apply kuttaka_gcd_pow_pq; exact Hab.
Qed.

Theorem beal_pairwise_coprime : forall A B C x y z : nat,
  beal_coprime_solution A B C x y z ->
  Nat.gcd A B = 1%nat /\ Nat.gcd A C = 1%nat /\ Nat.gcd B C = 1%nat.
Proof.
  intros A B C x y z Hcop.
  pose proof Hcop as [[HA [HB [HC [Hx [Hy [Hz Heq]]]]]] Hgcd].
  assert (Hab : Nat.gcd A B = 1%nat)
    by (apply (proj1 (beal_gcd_eq_1_iff A B C x y z (conj HA (conj HB (conj HC (conj Hx (conj Hy (conj Hz Heq))))))) Hgcd)).
  destruct (abc_pairwise_coprime _ _ _ (beal_coprime_implies_abc_triple _ _ _ _ _ _ Hcop)) as [Hac [Hbc _]].
  assert (Hpair : forall u v eu ev,
    (1 <= u)%nat -> (1 <= v)%nat -> (1 <= eu)%nat -> (1 <= ev)%nat ->
    Nat.gcd (u ^ eu) (v ^ ev) = 1%nat -> Nat.gcd u v = 1%nat).
  { intros u v eu ev Hu Hv Heu Hev Huv.
    set (g := Nat.gcd u v).
    assert (Hgpos : (1 <= g)%nat).
    { destruct (Nat.eq_dec g 0) as [Hg0 |]; [| lia].
      pose proof (Nat.gcd_divide_l u v) as Hdu. fold g in Hdu. rewrite Hg0 in Hdu. destruct Hdu; lia. }
    destruct (Nat.eq_dec g 1) as [-> | Hne1]; [reflexivity |].
    exfalso. destruct (exists_prime_factor g ltac:(lia)) as [p [Hp Hpg]].
    assert (Hpu : Nat.divide p u) by (apply (Nat.divide_trans p g u Hpg), Nat.gcd_divide_l).
    assert (Hpv : Nat.divide p v) by (apply (Nat.divide_trans p g v Hpg), Nat.gcd_divide_r).
    assert (Hpue : Nat.divide p (u ^ eu)%nat)
      by (destruct eu as [| eu']; [lia | cbn [Nat.pow]; apply Nat.divide_mul_l; exact Hpu]).
    assert (Hpve : Nat.divide p (v ^ ev)%nat)
      by (destruct ev as [| ev']; [lia | cbn [Nat.pow]; apply Nat.divide_mul_l; exact Hpv]).
    assert (Hp1 : Nat.divide p (Nat.gcd (u ^ eu) (v ^ ev))) by (apply Nat.gcd_greatest; assumption).
    rewrite Huv in Hp1. apply Nat.divide_1_r in Hp1.
    pose proof (Z.prime_ge_2 _ Hp). lia. }
  repeat split;
    [exact Hab
    | apply (Hpair A C x z HA HC ltac:(lia) ltac:(lia) Hac)
    | apply (Hpair B C y z HB HC ltac:(lia) ltac:(lia) Hbc)].
Qed.

Theorem beal_conjecture_iff_no_coprime :
  beal_conjecture <-> (forall A B C x y z : nat, ~ beal_coprime_solution A B C x y z).
Proof.
  split.
  - intros Hbeal A B C x y z [Hsol Hgcd].
    pose proof (Hbeal A B C x y z Hsol) as Hge2. lia.
  - intros Hno A B C x y z Hsol.
    pose proof Hsol as [_ [_ [HC _]]].
    set (g := Nat.gcd (Nat.gcd A B) C).
    assert (Hgpos : (1 <= g)%nat).
    { destruct (Nat.eq_dec g 0) as [Hg0 |]; [| lia].
      pose proof (Nat.gcd_divide_r (Nat.gcd A B) C) as HdC.
      unfold g in Hg0. rewrite Hg0 in HdC. destruct HdC; lia. }
    destruct (Nat.eq_dec g 1) as [Hg1 | Hne1].
    + exfalso. exact (Hno A B C x y z (conj Hsol Hg1)).
    + lia.
Qed.

Theorem beal_coprime_C_ge_2 : forall A B C x y z : nat,
  beal_coprime_solution A B C x y z ->
  (2 <= C)%nat /\ (A ^ x < C ^ z)%nat /\ (B ^ y < C ^ z)%nat.
Proof.
  intros A B C x y z [[HA [HB [HC [Hx [Hy [Hz Heq]]]]]] _].
  assert (HAx : (1 <= A ^ x)%nat) by (pose proof (Nat.pow_nonzero A x ltac:(lia)); lia).
  assert (HBy : (1 <= B ^ y)%nat) by (pose proof (Nat.pow_nonzero B y ltac:(lia)); lia).
  assert (HC2 : (2 <= C)%nat).
  { destruct (Nat.le_gt_cases 2 C) as [HC2 | HC1]; [exact HC2 |].
    assert (C = 1%nat) by lia. subst C. rewrite Nat.pow_1_l in Heq. lia. }
  repeat split; [exact HC2 | lia | lia].
Qed.

Theorem beal_rad_le_prod : forall A B C x y z : nat,
  beal_coprime_solution A B C x y z ->
  (rad (A ^ x * B ^ y * C ^ z)%nat <= A * B * C)%nat.
Proof.
  intros A B C x y z [[HA [HB [HC [Hx [Hy [Hz Heq]]]]]] _].
  assert (HAx : (1 <= A ^ x)%nat) by (pose proof (Nat.pow_nonzero A x ltac:(lia)); lia).
  assert (HBy : (1 <= B ^ y)%nat) by (pose proof (Nat.pow_nonzero B y ltac:(lia)); lia).
  assert (HCz : (1 <= C ^ z)%nat) by (pose proof (Nat.pow_nonzero C z ltac:(lia)); lia).
  apply Nat.le_trans with (rad (A ^ x * B ^ y)%nat * rad (C ^ z)%nat)%nat;
    [apply rad_mul_le; [nia | exact HCz] |].
  apply Nat.le_trans with ((rad (A ^ x)%nat * rad (B ^ y)%nat) * rad (C ^ z)%nat)%nat;
    [apply Nat.mul_le_mono_r, rad_mul_le; assumption |].
  apply Nat.le_trans with ((rad A * rad B) * rad C)%nat.
  - apply Nat.mul_le_mono;
      [apply Nat.mul_le_mono; apply rad_pow_le_rad; lia | apply rad_pow_le_rad; lia].
  - apply Nat.mul_le_mono;
      [apply Nat.mul_le_mono; apply rad_le; lia | apply rad_le; lia].
Qed.

Theorem beal_implies_flt :
  beal_conjecture ->
  forall x y z n : nat, (3 <= n)%nat -> ~ fermat_solution x y z n.
Proof.
  intros Hbeal x y z n Hn [Hx [Hy [Hz [Hcop Heq]]]].
  assert (Hsol : beal_solution x y z n n n) by (unfold beal_solution; repeat split; assumption).
  pose proof (Hbeal x y z n n n Hsol) as Hge2.
  rewrite Hcop in Hge2.
  replace (Nat.gcd 1 z) with 1%nat in Hge2 by (symmetry; apply Nat.divide_1_r, Nat.gcd_divide_l).
  lia.
Qed.

Theorem beal_concrete_noncoprime_witnesses :
  (beal_solution 2 2 2 3 3 4 /\ Nat.gcd (Nat.gcd 2 2) 2 = 2%nat) /\
  (beal_solution 3 6 3 3 3 5 /\ Nat.gcd (Nat.gcd 3 6) 3 = 3%nat) /\
  (beal_solution 7 7 14 3 4 3 /\ Nat.gcd (Nat.gcd 7 7) 14 = 7%nat).
Proof.
  unfold beal_solution. repeat split; try lia; reflexivity.
Qed.

(** ========================================================================= *)
(** 2. RECIPROCAL EXPONENT BOUND 11/12 & ABC QUALITY THRESHOLD 12/11          *)
(** ========================================================================= *)

Lemma beal_not_all_3_reciprocal_le : forall x y z : nat,
  (3 <= x)%nat -> (3 <= y)%nat -> (3 <= z)%nat ->
  ((4 <= x)%nat \/ (4 <= y)%nat \/ (4 <= z)%nat) ->
  / INR x + / INR y + / INR z <= 11 / 12.
Proof.
  intros x y z Hx Hy Hz H4.
  assert (H3x : / INR x <= / 3)
    by (replace 3 with (INR 3) by (cbn [INR]; lra); apply Rinv_le_contravar; [apply lt_0_INR; lia | apply le_INR; exact Hx]).
  assert (H3y : / INR y <= / 3)
    by (replace 3 with (INR 3) by (cbn [INR]; lra); apply Rinv_le_contravar; [apply lt_0_INR; lia | apply le_INR; exact Hy]).
  assert (H3z : / INR z <= / 3)
    by (replace 3 with (INR 3) by (cbn [INR]; lra); apply Rinv_le_contravar; [apply lt_0_INR; lia | apply le_INR; exact Hz]).
  destruct H4 as [H4x | [H4y | H4z]].
  - assert (H4x' : / INR x <= / 4)
      by (replace 4 with (INR 4) by (cbn [INR]; lra); apply Rinv_le_contravar; [apply lt_0_INR; lia | apply le_INR; exact H4x]).
    lra.
  - assert (H4y' : / INR y <= / 4)
      by (replace 4 with (INR 4) by (cbn [INR]; lra); apply Rinv_le_contravar; [apply lt_0_INR; lia | apply le_INR; exact H4y]).
    lra.
  - assert (H4z' : / INR z <= / 4)
      by (replace 4 with (INR 4) by (cbn [INR]; lra); apply Rinv_le_contravar; [apply lt_0_INR; lia | apply le_INR; exact H4z]).
    lra.
Qed.

Lemma ln_le_mono_pos : forall x y : R, 0 < x -> x <= y -> ln x <= ln y.
Proof.
  intros x y Hx [Hlt | ->]; [left; apply ln_increasing; assumption | right; reflexivity].
Qed.

Lemma beal_abc_rad_power_lower : forall A B C x y z : nat,
  beal_coprime_solution A B C x y z ->
  ((4 <= x)%nat \/ (4 <= y)%nat \/ (4 <= z)%nat) ->
  Rpower (INR (rad (A ^ x * B ^ y * C ^ z)%nat)) (12 / 11) <= INR (C ^ z)%nat.
Proof.
  intros A B C x y z Hcop H4.
  pose proof Hcop as [[HA [HB [HC [Hx [Hy [Hz Heq]]]]]] _].
  pose proof (beal_rad_le_prod A B C x y z Hcop) as Hrad.
  assert (HA_pos : 0 < INR A) by (apply lt_0_INR; lia).
  assert (HB_pos : 0 < INR B) by (apply lt_0_INR; lia).
  assert (HC_pos : 0 < INR C) by (apply lt_0_INR; lia).
  assert (HCz_pos : 0 < INR (C ^ z)%nat) by (apply lt_0_INR; pose proof (Nat.pow_nonzero C z ltac:(lia)); lia).
  assert (HCz_ge1 : 1 <= INR (C ^ z)%nat)
    by (replace 1 with (INR 1) by reflexivity; apply le_INR; pose proof (Nat.pow_nonzero C z ltac:(lia)); lia).
  assert (Hx_pos : 0 < INR x) by (apply lt_0_INR; lia).
  assert (Hy_pos : 0 < INR y) by (apply lt_0_INR; lia).
  assert (Hz_pos : 0 < INR z) by (apply lt_0_INR; lia).
  assert (HA_le : INR A <= Rpower (INR (C ^ z)%nat) (/ INR x)).
  { rewrite <- (Rpower_1 (INR A) HA_pos). replace 1 with (INR x * / INR x) by (field; lra).
    rewrite <- Rpower_mult, Rpower_pow_INR by exact HA_pos.
    apply Rpower_le_mono_base; [apply pow_lt; exact HA_pos | rewrite <- pow_INR; apply le_INR; lia | left; apply Rinv_0_lt_compat; exact Hx_pos]. }
  assert (HB_le : INR B <= Rpower (INR (C ^ z)%nat) (/ INR y)).
  { rewrite <- (Rpower_1 (INR B) HB_pos). replace 1 with (INR y * / INR y) by (field; lra).
    rewrite <- Rpower_mult, Rpower_pow_INR by exact HB_pos.
    apply Rpower_le_mono_base; [apply pow_lt; exact HB_pos | rewrite <- pow_INR; apply le_INR; lia | left; apply Rinv_0_lt_compat; exact Hy_pos]. }
  assert (HC_le : INR C <= Rpower (INR (C ^ z)%nat) (/ INR z)).
  { rewrite <- (Rpower_1 (INR C) HC_pos). replace 1 with (INR z * / INR z) by (field; lra).
    rewrite <- Rpower_mult, Rpower_pow_INR by exact HC_pos.
    rewrite <- pow_INR. right; reflexivity. }
  assert (Hsum_le : / INR x + / INR y + / INR z <= 11 / 12)
    by (apply beal_not_all_3_reciprocal_le; assumption).
  assert (Hrad_le_11_12 : INR (rad (A ^ x * B ^ y * C ^ z)%nat) <= Rpower (INR (C ^ z)%nat) (11 / 12)).
  { apply Rle_trans with (INR (A * B * C)%nat); [apply le_INR; exact Hrad |].
    apply Rle_trans with (Rpower (INR (C ^ z)%nat) (/ INR x + / INR y + / INR z)).
    - rewrite !mult_INR, !Rpower_plus.
      apply Rmult_le_compat; [nra | lra | apply Rmult_le_compat; lra | exact HC_le].
    - unfold Rpower.
      assert (Hln : 0 <= ln (INR (C ^ z)%nat)) by (rewrite <- ln_1; apply ln_le_mono_pos; lra).
      assert (Hm : (/ INR x + / INR y + / INR z) * ln (INR (C ^ z)%nat) <= (11 / 12) * ln (INR (C ^ z)%nat)) by nra.
      destruct (Rle_lt_or_eq_dec _ _ Hm) as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  apply Rle_trans with (Rpower (Rpower (INR (C ^ z)%nat) (11 / 12)) (12 / 11)).
  - apply Rpower_le_mono_base;
      [apply lt_0_INR; pose proof (rad_pos (A ^ x * B ^ y * C ^ z)%nat); lia | exact Hrad_le_11_12 | lra].
  - rewrite Rpower_mult. replace ((11 / 12) * (12 / 11)) with 1 by field.
    rewrite Rpower_1 by exact HCz_pos. right; reflexivity.
Qed.

Theorem beal_quality_lower_bound : forall (lnB : R) (A B C x y z : nat),
  0 < lnB ->
  beal_coprime_solution A B C x y z ->
  ((4 <= x)%nat \/ (4 <= y)%nat \/ (4 <= z)%nat) ->
  12 / 11 <= abc_quality lnB (A ^ x)%nat (B ^ y)%nat (C ^ z)%nat.
Proof.
  intros lnB A B C x y z HlnB Hcop H4.
  pose proof (beal_abc_rad_power_lower A B C x y z Hcop H4) as Hpow.
  pose proof (beal_coprime_implies_abc_triple A B C x y z Hcop) as Htr.
  pose proof (abc_rad_ge_2 _ _ _ Htr) as Hrad2.
  set (R0 := rad (A ^ x * B ^ y * C ^ z)%nat) in *.
  assert (HR0_pos : 0 < INR R0) by (apply lt_0_INR; lia).
  assert (HlnR0_pos : 0 < ln (INR R0)).
  { rewrite <- ln_1. apply ln_increasing; [lra | replace 1 with (INR 1) by reflexivity; apply lt_INR; exact Hrad2]. }
  assert (HCz_pos : 0 < INR (C ^ z)%nat).
  { destruct Htr as [HAx [HBy [Heq _]]]. apply lt_0_INR; lia. }
  assert (Hln_pow : (12 / 11) * ln (INR R0) <= ln (INR (C ^ z)%nat)).
  { unfold Rpower in Hpow.
    rewrite <- (ln_exp ((12 / 11) * ln (INR R0))).
    apply ln_le_mono_pos; [apply exp_pos | exact Hpow]. }
  unfold abc_quality, pp_rho, pp_cyl. cbn [bv_rho]. fold R0.
  apply Rmult_le_reg_r with (ln (INR R0)); [exact HlnR0_pos |].
  replace (((ln (INR (C ^ z)%nat) / lnB) / (ln (INR R0) / lnB)) * ln (INR R0))
    with (ln (INR (C ^ z)%nat)) by (field; split; lra).
  exact Hln_pow.
Qed.

(** ========================================================================= *)
(** 3. SBP HALF-SPACE POLYHEDRON, UNIFORM ABC BOUND & CUBIC CLOSURE           *)
(** ========================================================================= *)

Definition beal_quality_polyhedron (hC hr q_cap : R) : list HalfSpace :=
  [ mk_halfspace [-1; 0] (- hC);
    mk_halfspace [1; 0] hC;
    mk_halfspace [0; -1] (- hr);
    mk_halfspace [0; 1] hr;
    mk_halfspace [-1; 12 / 11] 0;
    mk_halfspace [1; - q_cap] 0 ].

Theorem beal_quality_polyhedron_feasible_iff : forall hC hr q_cap : R,
  (exists uC ur : R, in_polyhedron (beal_quality_polyhedron hC hr q_cap) [uC; ur]) <->
  ((12 / 11) * hr <= hC /\ hC <= q_cap * hr).
Proof.
  intros hC hr q_cap. unfold beal_quality_polyhedron, in_polyhedron. split.
  - intros [uC [ur Hp]].
    repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
    unfold in_halfspace in *. cbn [hs_normal hs_rhs rdot] in *.
    assert (HuC : uC = hC) by lra.
    assert (Hur : ur = hr) by lra.
    subst uC ur. split; lra.
  - intros [Hlo Hhi]. exists hC, hr.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
    apply Forall_nil.
Qed.

Theorem abc_implies_beal_uniform_bound :
  abc_conjecture ->
  exists K : R, 0 < K /\
    forall A B C x y z : nat,
      beal_coprime_solution A B C x y z ->
      ((4 <= x)%nat \/ (4 <= y)%nat \/ (4 <= z)%nat) ->
      Rpower (INR (C ^ z)%nat) (13 / 288) <= K.
Proof.
  intros Habc.
  destruct (Habc (1 / 24) ltac:(lra)) as [K [HK Hbound]].
  exists K. split; [exact HK |].
  intros A B C x y z Hcop H4.
  pose proof (beal_coprime_implies_abc_triple A B C x y z Hcop) as Htr.
  pose proof (Hbound _ _ _ Htr) as Hbnd.
  pose proof (beal_abc_rad_power_lower A B C x y z Hcop H4) as Hrad_pow.
  set (R0 := rad (A ^ x * B ^ y * C ^ z)%nat) in *.
  assert (HR0_pos : 0 < INR R0) by (apply lt_0_INR; pose proof (rad_pos (A ^ x * B ^ y * C ^ z)%nat); lia).
  assert (HCz_pos : 0 < INR (C ^ z)%nat) by (destruct Htr as [HAx [HBy [Heq _]]]; apply lt_0_INR; lia).
  assert (HCz_ge1 : 1 <= INR (C ^ z)%nat)
    by (replace 1 with (INR 1) by reflexivity; apply le_INR; destruct Htr as [HAx [HBy [Heq _]]]; lia).
  assert (HR0_le : INR R0 <= Rpower (INR (C ^ z)%nat) (11 / 12)).
  { rewrite <- (Rpower_1 (INR R0) HR0_pos).
    replace 1 with ((12 / 11) * (11 / 12)) by field.
    rewrite <- Rpower_mult.
    apply Rpower_le_mono_base; [unfold Rpower; apply exp_pos | exact Hrad_pow | lra]. }
  assert (HR0_pow_le : Rpower (INR R0) (1 + 1 / 24) <= Rpower (INR (C ^ z)%nat) (275 / 288)).
  { apply Rle_trans with (Rpower (Rpower (INR (C ^ z)%nat) (11 / 12)) (1 + 1 / 24)).
    - apply Rpower_le_mono_base; [exact HR0_pos | exact HR0_le | lra].
    - rewrite Rpower_mult. replace ((11 / 12) * (1 + 1 / 24)) with (275 / 288) by field.
      right; reflexivity. }
  assert (Hdiv : 0 < Rpower (INR (C ^ z)%nat) (275 / 288)) by (unfold Rpower; apply exp_pos).
  apply Rmult_le_reg_r with (Rpower (INR (C ^ z)%nat) (275 / 288)); [exact Hdiv |].
  rewrite <- Rpower_plus. replace (13 / 288 + 275 / 288) with 1 by field.
  rewrite Rpower_1 by exact HCz_pos.
  apply Rle_trans with (K * Rpower (INR R0) (1 + 1 / 24));
    [exact Hbnd | apply Rmult_le_compat_l; [lra | exact HR0_pow_le]].
Qed.

Theorem quality_cap_refutes_beal_non_cubic : forall (lnB q : R),
  0 < lnB ->
  q < 12 / 11 ->
  (forall a b c : nat, abc_triple a b c -> abc_quality lnB a b c <= q) ->
  forall A B C x y z : nat,
    beal_coprime_solution A B C x y z ->
    ((4 <= x)%nat \/ (4 <= y)%nat \/ (4 <= z)%nat) ->
    False.
Proof.
  intros lnB q HlnB Hq Hcap A B C x y z Hcop H4.
  pose proof (beal_quality_lower_bound lnB A B C x y z HlnB Hcop H4) as Hlo.
  pose proof (Hcap _ _ _ (beal_coprime_implies_abc_triple _ _ _ _ _ _ Hcop)) as Hhi.
  lra.
Qed.

Theorem quality_cap_and_cubic_close_beal :
  (exists lnB q : R,
     0 < lnB /\ q < 12 / 11 /\
     forall a b c : nat, abc_triple a b c -> abc_quality lnB a b c <= q) ->
  (forall A B C : nat, ~ beal_coprime_solution A B C 3%nat 3%nat 3%nat) ->
  beal_conjecture.
Proof.
  intros [lnB [q [HlnB [Hq Hcap]]]] Hcubic.
  apply (proj2 beal_conjecture_iff_no_coprime).
  intros A B C x y z Hcop.
  pose proof Hcop as [[_ [_ [_ [Hx [Hy [Hz _]]]]]] _].
  destruct (Nat.eq_dec x 3) as [-> | Hx4];
    [destruct (Nat.eq_dec y 3) as [-> | Hy4];
      [destruct (Nat.eq_dec z 3) as [-> | Hz4] | ] | ].
  - exact (Hcubic A B C Hcop).
  - eapply (quality_cap_refutes_beal_non_cubic lnB q HlnB Hq Hcap A B C 3 3 z Hcop); lia.
  - eapply (quality_cap_refutes_beal_non_cubic lnB q HlnB Hq Hcap A B C 3 y z Hcop); lia.
  - eapply (quality_cap_refutes_beal_non_cubic lnB q HlnB Hq Hcap A B C x y z Hcop); lia.
Qed.
