(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108v1_QuadraticDedekindCore.v — Odd-Prime Quadratic Character Primitivity,
 *   Nonresidue Witness & Quadratic Dedekind Zeta Factorization on Re(s) > 1
 *
 *  Extends [P108u1_EisensteinChi3Core] from [p = 3] to EVERY odd prime [p > 2]:
 *    1. Pure 1D finite-difference polynomial nonvanishing lemma ([Zdiff_poly_lt_and_eq])
 *       proving unconditionally that every odd prime [p > 2] admits a quadratic
 *       nonresidue [1 <= u < p] with [qleg p u = -1] ([qleg_exists_nonresidue]).
 *    2. Exact primitivity & coprime-support proof for [qleg_cyl p]:
 *       [qleg_cyl_is_primitive_mod] and [qphase_is_primitive_and_eq], linking
 *       [qleg_cyl p] directly into [P108s]/[P108t] finite-conductor & [P87an1]
 *       functional mirror, plus conjugate invariance [qphase_conj_eq_qleg].
 *    3. General odd-prime quadratic Dedekind zeta [quad_dedekind_partial p s N]
 *       (= sum_{n=1}^N (1 * qleg p)(n) n^{-s}) hyperbola decomposition and
 *       Euler product convergence & nonvanishing [zeta(s) * L(s, qleg_cyl p)]
 *       for [Re(s) > 1].
 *
 *  Zero Admitted, zero custom Axiom, zero Parameter, zero vm_compute.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith Znumtheory List Lia Reals Lra Classical.
From SBP Require Import N05_ContinuousLine N07_ComplexLine N09_RadialDecayLine N12_QuadraticLine
                        N14_DivisorConvLine N19_ResidueModLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet P87k_DirichletCylinderL
                        P87o_QuadraticDirichletCylinder P87an1_ComplexPrimitiveCylCore
                        P87ao2a_TwistedThetaCore P87am2_DirichletEuler341 P108a_RiemannStripEta
                        P108s_FiniteConductorIdealChar P108t_PrimitiveConductorGrhDescent
                        P108u1_EisensteinChi3Core.
Import ListNotations.
Open Scope R_scope.

(* Section 1: Pure 1D Quadratic Nonresidue Witness for Every Odd Prime p > 2 *)

Lemma Zprime_gcd_lt_1 : forall p a : Z,
  Z.prime p -> (1 <= a < p)%Z -> Z.gcd a p = 1%Z.
Proof.
  intros p a [_ Hrel] Ha.
  pose proof (Z.gcd_nonneg a p) as Hg0.
  pose proof (Z.gcd_divide_l a p) as Hda.
  pose proof (Z.gcd_divide_r a p) as Hdp.
  assert (Hle : (Z.gcd a p <= a)%Z) by (apply Z.divide_pos_le; lia || exact Hda).
  destruct (Z.eq_dec (Z.gcd a p) 0) as [Hz | Hnz]; [rewrite Hz in Hda; destruct Hda; lia |].
  destruct (Z.eq_dec (Z.gcd a p) 1) as [H1 | Hne1]; [exact H1 |].
  exfalso. apply (Hrel (Z.gcd a p) ltac:(lia)); exact Hdp.
Qed.

Lemma Zprime_odd_mod2 : forall p : Z,
  Z.prime p -> (2 < p)%Z -> (p mod 2 = 1)%Z.
Proof.
  intros p [_ Hrel] Hp2.
  destruct (Z.mod_pos_bound p 2 ltac:(lia)) as [H0 H2].
  destruct (Z.eq_dec (p mod 2) 0) as [Hz | Hnz]; [| lia].
  apply Z.mod_divide in Hz; [| lia].
  exfalso. apply (Hrel 2%Z ltac:(lia)); exact Hz.
Qed.

Fixpoint Zdiff (d : nat) (f : Z -> Z) (x : Z) : Z :=
  match d with
  | O => f x
  | S d' => Zdiff d' (fun y => f (y + 1) - f y)%Z x
  end.

Lemma Zdiff_ext : forall d (f g : Z -> Z) x,
  (forall y, f y = g y) -> Zdiff d f x = Zdiff d g x.
Proof.
  induction d as [| d' IH]; intros f g x Hfg; cbn [Zdiff]; [exact (Hfg x) | apply IH; intro y; rewrite !Hfg; reflexivity].
Qed.
Lemma Zdiff_linear_sum : forall d N (c : nat -> Z) (f : nat -> Z -> Z) x,
  Zdiff d (fun y => Zsum_nat (fun k => c k * f k y)%Z N) x =
  Zsum_nat (fun k => c k * Zdiff d (f k) x)%Z N.
Proof.
  induction d as [| d' IH]; intros N c f x; cbn [Zdiff]; [reflexivity |].
  assert (Hstep : forall y,
    (Zsum_nat (fun k => c k * f k (y + 1)) N - Zsum_nat (fun k => c k * f k y) N)%Z =
    Zsum_nat (fun k => c k * (f k (y + 1) - f k y))%Z N)
    by (intro y; induction N as [| k IHk]; cbn [Zsum_nat]; [reflexivity | rewrite <- IHk; ring]).
  rewrite (Zdiff_ext d' _ _ x Hstep); exact (IH N c (fun k y => (f k (y + 1) - f k y)%Z) x).
Qed.
Lemma Zbinom_succ_diag : forall d : nat, Zbinom (S d) d = Z.of_nat (S d).
Proof.
  intro d; pose proof (Zbinom_fact (S d) d ltac:(lia)) as H; replace (S d - d)%nat with 1%nat in H by lia.
  change (Zfact 1) with 1%Z in H; change (Zfact (S d)) with (Z.of_nat (S d) * Zfact d)%Z in H.
  assert (Hf_pos : (1 <= Zfact d)%Z) by (clear H; induction d as [| k IH]; cbn [Zfact]; [lia | pose proof (Nat2Z.is_nonneg k); nia]).
  nia.
Qed.

Lemma Zpow_diff_binom : forall y : Z, forall n : nat,
  ((y + 1) ^ Z.of_nat (S n) - y ^ Z.of_nat (S n))%Z =
  Zsum_nat (fun j => Zbinom (S n) j * y ^ Z.of_nat j)%Z (S n).
Proof.
  intros y n.
  pose proof (Zbinom_expansion y 1%Z (S n)) as Hb.
  assert (Hb1 : ((y + 1) ^ Z.of_nat (S n))%Z =
    Zsum_nat (fun j => Zbinom (S n) j * y ^ Z.of_nat j)%Z (S (S n))).
  { rewrite Hb.
    assert (Hterm : forall k,
      (Zbinom (S n) k * (y ^ Z.of_nat k * 1 ^ Z.of_nat (S n - k)))%Z =
      (Zbinom (S n) k * y ^ Z.of_nat k)%Z) by (intro k; rewrite Z.pow_1_l by lia; ring).
    clear Hb; induction (S (S n)) as [| m IHm]; cbn [Zsum_nat]; [reflexivity | rewrite IHm, Hterm; reflexivity]. }
  rewrite Hb1; cbn [Zsum_nat]; rewrite Zbinom_diag; ring.
Qed.

Lemma Zdiff_zero : forall d x, Zdiff d (fun _ => 0%Z) x = 0%Z.
Proof.
  induction d as [| d' IH]; intro x; cbn [Zdiff];
    [reflexivity | rewrite (Zdiff_ext d' _ (fun _ => 0%Z) x) by (intro; lia); apply IH].
Qed.

Lemma Zdiff_poly_lt_and_eq : forall d : nat,
  (forall k x, (k < d)%nat -> Zdiff d (fun y => (y ^ Z.of_nat k)%Z) x = 0%Z) /\
  (forall x, Zdiff d (fun y => (y ^ Z.of_nat d)%Z) x = Zfact d).
Proof.
  induction d as [| d' [IHlt IHeq]].
  - split; [intros k x Hk; lia | intro x; reflexivity].
  - split.
    + intros [| k'] x Hk.
      * cbn [Zdiff]. rewrite (Zdiff_ext d' _ (fun _ => 0%Z) x) by (intro y; change (Z.of_nat 0) with 0%Z; rewrite !Z.pow_0_r; reflexivity). apply Zdiff_zero.
      * cbn [Zdiff]. rewrite (Zdiff_ext d' _ _ x (fun y => Zpow_diff_binom y k')), Zdiff_linear_sum.
        assert (Hz : forall N, (N <= S k')%nat ->
          Zsum_nat (fun j => Zbinom (S k') j * Zdiff d' (fun y => (y ^ Z.of_nat j)%Z) x)%Z N = 0%Z)
          by (induction N as [| m IHm]; intro Hm; cbn [Zsum_nat]; [reflexivity | rewrite IHm, (IHlt m x) by lia; ring]).
        apply Hz; lia.
    + intro x. cbn [Zdiff]. rewrite (Zdiff_ext d' _ _ x (fun y => Zpow_diff_binom y d')), Zdiff_linear_sum; cbn [Zsum_nat].
      assert (Hp : forall N, (N <= d')%nat ->
        Zsum_nat (fun j => Zbinom (S d') j * Zdiff d' (fun y => (y ^ Z.of_nat j)%Z) x)%Z N = 0%Z)
        by (induction N as [| m IHm]; intro Hm; cbn [Zsum_nat]; [reflexivity | rewrite IHm, (IHlt m x) by lia; ring]).
      rewrite (Hp d' (le_n d')), IHeq, Zbinom_succ_diag; cbn [Zfact]; ring.
Qed.

Lemma Zdiff_mod_p_zero : forall d p f x,
  (0 < p)%Z ->
  (forall j : nat, (j <= d)%nat -> (f (x + Z.of_nat j) mod p = 0)%Z) ->
  (Zdiff d f x mod p = 0)%Z.
Proof.
  induction d as [| d' IH]; intros p f x Hp Hf; cbn [Zdiff].
  - replace x with (x + Z.of_nat 0)%Z by ring; exact (Hf 0%nat ltac:(lia)).
  - apply IH; [exact Hp |]. intros j Hj. rewrite Zminus_mod.
    replace (x + Z.of_nat j + 1)%Z with (x + Z.of_nat (S j))%Z by lia.
    rewrite (Hf (S j) ltac:(lia)), (Hf j ltac:(lia)), Z.sub_diag, Z.mod_0_l by lia; reflexivity.
Qed.

Theorem qleg_exists_nonresidue : forall p : Z,
  Z.prime p -> (2 < p)%Z ->
  exists u : Z, (1 <= u < p)%Z /\ qleg p u = (-1)%Z.
Proof.
  intros p Hp Hp2.
  destruct (classic (exists u : Z, (1 <= u < p)%Z /\ qleg p u = (-1)%Z)) as [Hex | Hnex];
    [exact Hex | exfalso].
  pose proof (Zprime_odd_mod2 p Hp Hp2) as Hodd. set (m := Z.to_nat ((p - 1) / 2)).
  assert (Hm_mod : ((p - 1) mod 2 = 0)%Z) by (rewrite Zminus_mod, Hodd; reflexivity).
  pose proof (Z.div_mod (p - 1) 2 ltac:(lia)) as Hdm.
  assert (Hm_pos : (1 <= m)%nat) by (unfold m; lia).
  assert (Hm_eq : (2 * Z.of_nat m = p - 1)%Z) by (unfold m; rewrite Z2Nat.id by (apply Z.div_pos; lia); lia).
  assert (Hmod1 : forall j : nat, (j <= m)%nat -> (((1 + Z.of_nat j) ^ Z.of_nat m) mod p = 1)%Z).
  { intros j Hj; set (u := (1 + Z.of_nat j)%Z).
    assert (Hu_nz : (u mod p <> 0)%Z) by (rewrite Z.mod_small by (unfold u; lia); unfold u; lia).
    destruct (euler_dichotomy p u Hp Hp2 Hu_nz) as [Heq1 | Heqm1];
      [rewrite Zpow_mod_eq_pow in Heq1 by lia; exact Heq1 |].
    exfalso; apply Hnex; exists u; split; [unfold u; lia |].
    unfold qleg; rewrite Heqm1; destruct (Z.eqb_spec (u mod p) 0); [contradiction |].
    destruct (Z.eqb_spec (p - 1) 1); [lia | rewrite Z.eqb_refl; reflexivity]. }
  assert (Hd1 : forall j : nat, (j <= m - 1)%nat ->
    (((fun y => (y + 1) ^ Z.of_nat m - y ^ Z.of_nat m) (1 + Z.of_nat j)) mod p = 0)%Z)
    by (intros j Hj; rewrite Zminus_mod; replace (1 + Z.of_nat j + 1)%Z with (1 + Z.of_nat (S j))%Z by lia;
        rewrite (Hmod1 (S j) ltac:(lia)), (Hmod1 j ltac:(lia)), Z.sub_diag, Z.mod_0_l by lia; reflexivity).
  pose proof (Zdiff_mod_p_zero (m - 1)%nat p (fun y => ((y + 1) ^ Z.of_nat m - y ^ Z.of_nat m)%Z) 1%Z ltac:(lia) Hd1) as Hdiv0.
  replace (Zdiff (m - 1)%nat (fun y => ((y + 1) ^ Z.of_nat m - y ^ Z.of_nat m)%Z) 1%Z)
    with (Zdiff m (fun y => (y ^ Z.of_nat m)%Z) 1%Z) in Hdiv0
    by (destruct m as [| m']; [lia | replace (S m' - 1)%nat with m' by lia; reflexivity]).
  rewrite (proj2 (Zdiff_poly_lt_and_eq m) 1%Z) in Hdiv0; apply Z.mod_divide in Hdiv0; [| lia].
  exact (Zprime_not_divide_fact p m Hp ltac:(lia) Hdiv0).
Qed.

(* ============================================================================
 * Section 2: Exact Primitivity & Coprime-Support Bridge for Every [qleg_cyl p]
 * ============================================================================ *)

Lemma qleg_cyl_gcd_ne1_zero : forall p n,
  Z.prime p -> (2 < p)%Z ->
  Nat.gcd n (Z.to_nat p) <> 1%nat ->
  qleg_cyl p n = cyl_zero.
Proof.
  intros p n Hp Hp2 Hng.
  assert (Hzg : Z.gcd (Z.of_nat n) p <> 1%Z)
    by (intro H1; apply Hng, (proj2 (nat_gcd_1_iff_Z n (Z.to_nat p))); rewrite Z2Nat.id by lia; exact H1).
  assert (Hmod0 : (Z.of_nat n mod p = 0)%Z).
  { destruct (Z.eq_dec (Z.of_nat n mod p) 0) as [Hz | Hnz]; [exact Hz | exfalso].
    destruct (Z.mod_pos_bound (Z.of_nat n) p ltac:(lia)) as [Hlo Hhi].
    pose proof (Zprime_gcd_lt_1 p (Z.of_nat n mod p) Hp ltac:(lia)) as Hg_mod.
    rewrite Z_gcd_mod_l in Hg_mod by lia; contradiction. }
  unfold qleg_cyl, qleg; rewrite Hmod0; reflexivity.
Qed.

Theorem qleg_cyl_coprime_supported : forall p : Z,
  Z.prime p -> (2 < p)%Z -> coprime_supported (Z.to_nat p) (qleg_cyl p).
Proof.
  intros p Hp Hp2; split; [exact (qleg_cyl_is_dirichlet p Hp Hp2) | intros n; exact (qleg_cyl_gcd_ne1_zero p n Hp Hp2)].
Qed.

Theorem qleg_cyl_is_primitive_mod : forall p : Z,
  Z.prime p -> (2 < p)%Z -> is_primitive_mod (Z.to_nat p) (qleg_cyl p).
Proof.
  intros p Hp Hp2; split; [exact (qleg_cyl_coprime_supported p Hp Hp2) |].
  intros d [Hd1 [Hd_div Hfac]].
  destruct (classic (Z.to_nat p <= d)%nat) as [Hok | Hlt];
    [assert (Hle : (d <= Z.to_nat p)%nat) by (apply Nat.divide_pos_le; [lia | exact Hd_div]); lia | exfalso].
  assert (Hd_1 : d = 1%nat).
  { destruct (Nat.eq_dec d 1%nat) as [-> | Hd_gt1]; [reflexivity | exfalso].
    apply (proj1 (nat_divide_iff_Zdivide d (Z.to_nat p))) in Hd_div; rewrite Z2Nat.id in Hd_div by lia.
    destruct Hp as [_ Hrel]; exact (Hrel (Z.of_nat d) ltac:(lia) Hd_div). }
  subst d. destruct (qleg_exists_nonresidue p Hp Hp2) as [u [[Hu1 Hup] Hqm1]].
  set (un := Z.to_nat u).
  assert (Hun_g : Nat.gcd un (Z.to_nat p) = 1%nat)
    by (apply (proj2 (nat_gcd_1_iff_Z un (Z.to_nat p))); unfold un; rewrite !Z2Nat.id by lia; exact (Zprime_gcd_lt_1 p u Hp ltac:(lia))).
  pose proof (proj1 (cyl_equiv_iff_decode_eq _ _) (Hfac un Hun_g ltac:(rewrite !Nat.mod_1_r; reflexivity))) as Heqv.
  unfold qleg_cyl, un in Heqv; rewrite Z2Nat.id in Heqv by lia.
  rewrite (quad_val_to_cyl_decode _ (qleg_range p u)), Hqm1 in Heqv.
  assert (Hone : cyl_decode (cyl_finite 0 0) = (1, 0))
    by (unfold cyl_decode; destruct (ccx_0_1_eval 0 0) as [Hr Hi]; rewrite Hr, Hi, exp_0, cos_0, sin_0; f_equal; ring).
  rewrite Hone in Heqv; apply (f_equal fst) in Heqv; cbn [fst] in Heqv; lra.
Qed.

Definition qphase (p : Z) : Z -> R := cyl_to_phase (Z.to_nat p) (qleg_cyl p).

Theorem qphase_is_primitive_and_eq : forall p : Z,
  Z.prime p -> (2 < p)%Z ->
  is_primitive_phase_char p (qphase p) /\
  (forall n : nat, cyl_decode (phase_char_cyl p (qphase p) n) = cyl_decode (qleg_cyl p n)) /\
  (forall s N, dirichlet_L_partial (phase_char_cyl p (qphase p)) s N = dirichlet_L_partial (qleg_cyl p) s N).
Proof.
  intros p Hp Hp2.
  destruct (is_primitive_mod_implies_primitive_phase_char (Z.to_nat p) (qleg_cyl p)
              ltac:(lia) (qleg_cyl_is_primitive_mod p Hp Hp2)) as [Hprim [Hdec Hpart]].
  rewrite Z2Nat.id in Hprim, Hdec, Hpart by lia; exact (conj Hprim (conj Hdec Hpart)).
Qed.

Theorem qphase_conj_eq_qleg : forall p : Z,
  Z.prime p -> (2 < p)%Z ->
  (forall n : nat, cyl_decode (phase_char_cyl p (fun z => - qphase p z) n) = cyl_decode (qleg_cyl p n)) /\
  (forall s N, dirichlet_L_partial (phase_char_cyl p (fun z => - qphase p z)) s N =
               dirichlet_L_partial (qleg_cyl p) s N).
Proof.
  intros p Hp Hp2.
  assert (Hdec : forall n : nat,
    cyl_decode (phase_char_cyl p (fun z => - qphase p z) n) = cyl_decode (qleg_cyl p n)).
  { intro n; destruct (qphase_is_primitive_and_eq p Hp Hp2) as [_ [Hdec_q _]]; rewrite <- (Hdec_q n).
    unfold phase_char_cyl, cyl_decode; destruct (Z.eqb_spec (Z.gcd (Z.of_nat n) p) 1%Z); [| reflexivity].
    destruct (ccx_0_1_eval 0 (- qphase p (Z.of_nat n))) as [Hr1 Hi1], (ccx_0_1_eval 0 (qphase p (Z.of_nat n))) as [Hr2 Hi2].
    rewrite Hr1, Hi1, Hr2, Hi2, cos_neg, sin_neg.
    unfold qphase, cyl_to_phase, qleg_cyl, quad_val_to_cyl; rewrite (Z2Nat.id p ltac:(lia)).
    destruct (qleg_range p (Z.of_nat (Z.to_nat (Z.of_nat n mod p)))) as [Hq | [Hq | Hq]];
      rewrite Hq; simpl; rewrite ?sin_0, ?sin_PI; f_equal; ring. }
  split; [exact Hdec | intros s N; apply dirichlet_L_partial_cyl_decode_ext; exact Hdec].
Qed.

(* ============================================================================
 * Section 3: General Odd-Prime Quadratic Dedekind Zeta & Euler Factorization
 * ============================================================================ *)

Definition quad_dedekind_partial (p : Z) (s : C) (N : nat) : C :=
  dirichlet_partial (fun n => (IZR (div_conv_qleg p n), 0)) s N.

Lemma quad_c_sum_split : forall (f : nat -> C) (a b : nat),
  c_sum f (a + b) = c_add (c_sum f a) (c_sum (fun k => f (a + k)%nat) b).
Proof.
  intros f a b; induction b as [| k IH]; [rewrite Nat.add_0_r; cbn [c_sum]; unfold c_add, c_zero; apply injective_projections; cbn [fst snd]; ring |].
  replace (a + S k)%nat with (S (a + k)) by lia; cbn [c_sum]; rewrite IH.
  unfold c_add; apply injective_projections; cbn [fst snd]; ring.
Qed.

Lemma quad_c_sum_from1_filter_scale : forall K (P : nat -> bool) (a : nat -> Z) (z : C),
  c_sum_from1 (fun d => if P d then c_scale (IZR (a d)) z else c_zero) K =
  c_scale (IZR (Zsum_l (map a (filter P (seq 1 K))))) z.
Proof.
  intros K P a z; induction K as [| k IH].
  - cbn [c_sum_from1 c_sum seq filter map Zsum_l IZR]; unfold c_scale, c_zero; apply injective_projections; cbn [fst snd]; ring.
  - unfold c_sum_from1 in *; cbn [c_sum]; rewrite IH.
    replace (S k) with (1 + k)%nat at 2 by lia; rewrite seq_S, filter_app, map_app, Zsum_l_app, plus_IZR.
    replace (1 + k)%nat with (S k) by lia; cbn [filter map Zsum_l]; destruct (P (S k)); cbn [map Zsum_l IZR]; rewrite ?Z.add_0_r;
      unfold c_add, c_scale, c_zero; apply injective_projections; cbn [fst snd]; ring.
Qed.

Lemma quad_c_sum_from1_pair_swap : forall (N : nat) (g : nat -> nat -> C),
  c_sum_from1 (fun n => c_sum_from1 (fun d => if Nat.eqb (n mod d) 0 then g d (n / d)%nat else c_zero) n) N =
  c_sum_from1 (fun d => c_sum_from1 (fun k => g d k) (Nat.div N d)) N.
Proof.
  intros N g; unfold c_sum_from1; induction N as [| M IH]; [reflexivity |].
  change (c_sum (fun k => c_sum (fun k0 => if (S k mod S k0 =? 0)%nat then g (S k0) (S k / S k0)%nat else c_zero) (S k)) (S M))
    with (c_add (c_sum (fun k => c_sum (fun k0 => if (S k mod S k0 =? 0)%nat then g (S k0) (S k / S k0)%nat else c_zero) (S k)) M)
                (c_sum (fun k0 => if (S M mod S k0 =? 0)%nat then g (S k0) (S M / S k0)%nat else c_zero) (S M))).
  change (c_sum (fun k => c_sum (fun k0 => g (S k) (S k0)) (S M / S k)) (S M))
    with (c_add (c_sum (fun k => c_sum (fun k0 => g (S k) (S k0)) (S M / S k)) M)
                (c_sum (fun k0 => g (S M) (S k0)) (S M / S M))).
  rewrite IH.
  assert (Hdiv_step : forall d, (1 <= d)%nat ->
    c_sum (fun k => g d (S k)) (S M / d)%nat =
    c_add (c_sum (fun k => g d (S k)) (M / d)%nat) (if Nat.eqb (S M mod d) 0 then g d (S M / d)%nat else c_zero)).
  { intros d Hd; destruct (Nat.eqb_spec (S M mod d) 0) as [Hm0 | Hmn].
    - destruct (nat_mod_0_iff_divide (S M) d Hd) as [Hdiv_fwd _].
      apply Hdiv_fwd in Hm0 as [[| q'] Hq]; [lia |].
      assert (HSq : (S M / d = S q')%nat) by (rewrite Hq, Nat.div_mul by lia; reflexivity).
      assert (HMq : (M / d = q')%nat) by (symmetry; apply Nat.div_unique with (r := (d - 1)%nat); [lia | lia]).
      rewrite HSq, HMq; cbn [c_sum]; rewrite <- HSq; reflexivity.
    - assert (HS_eq : (S M / d = M / d)%nat).
      { pose proof (Nat.div_mod M d ltac:(lia)) as HM; pose proof (Nat.mod_upper_bound M d ltac:(lia)) as Hub.
        assert (Hr_lt : (M mod d + 1 < d)%nat)
          by (destruct (Nat.eq_dec (M mod d + 1) d); [exfalso; apply Hmn; replace (S M) with ((M / d + 1) * d)%nat by lia; apply Nat.Div0.mod_mul | lia]).
        symmetry; apply Nat.div_unique with (r := (M mod d + 1)%nat); [exact Hr_lt | lia]. }
      rewrite HS_eq; unfold c_add, c_zero; apply injective_projections; cbn [fst snd]; ring. }
  assert (Hind : forall K,
    c_sum (fun d => c_sum (fun k => g (S d) (S k)) (S M / S d)%nat) K =
    c_add (c_sum (fun d => c_sum (fun k => g (S d) (S k)) (M / S d)%nat) K)
          (c_sum (fun d => if Nat.eqb (S M mod S d) 0 then g (S d) (S M / S d)%nat else c_zero) K)).
  { induction K as [| k' IHk]; cbn [c_sum]; [unfold c_add, c_zero; apply injective_projections; cbn [fst snd]; ring |].
    rewrite IHk, (Hdiv_step (S k') ltac:(lia)); unfold c_add; apply injective_projections; cbn [fst snd]; ring. }
  rewrite Hind, (Nat.div_same (S M) ltac:(lia)).
  change (c_sum (fun k0 => if (S M mod S k0 =? 0)%nat then g (S k0) (S M / S k0)%nat else c_zero) (S M))
    with (c_add (c_sum (fun k0 => if (S M mod S k0 =? 0)%nat then g (S k0) (S M / S k0)%nat else c_zero) M)
                (if (S M mod S M =? 0)%nat then g (S M) (S M / S M)%nat else c_zero)).
  rewrite (Nat.div_same (S M) ltac:(lia)), (Nat.Div0.mod_same (S M)); cbn [Nat.eqb c_sum].
  unfold c_add, c_zero; apply injective_projections; cbn [fst snd]; ring.
Qed.

Lemma quad_c_sum_from1_ext : forall (f1 f2 : nat -> C) N,
  (forall k, (1 <= k <= N)%nat -> f1 k = f2 k) -> c_sum_from1 f1 N = c_sum_from1 f2 N.
Proof.
  intros f1 f2 N H; unfold c_sum_from1; induction N as [| k IH]; cbn [c_sum];
    [reflexivity | rewrite IH by (intros; apply H; lia); rewrite H by lia; reflexivity].
Qed.

Theorem quad_dedekind_partial_eq_hyperbola_sum : forall p s N,
  quad_dedekind_partial p s N =
  c_sum_from1 (fun d => c_mul (c_scale (IZR (qleg p (Z.of_nat d))) (nat_cpow_neg d s))
                              (zeta_partial s (Nat.div N d))) N.
Proof.
  intros p s N; set (g := fun d k => c_mul (c_scale (IZR (qleg p (Z.of_nat d))) (nat_cpow_neg d s)) (nat_cpow_neg k s)).
  assert (Hinner : forall n,
    c_mul (IZR (div_conv_qleg p n), 0) (nat_cpow_neg n s) =
    c_sum_from1 (fun d => if Nat.eqb (n mod d) 0 then g d (n / d)%nat else c_zero) n).
  { intro n; replace (c_mul (IZR (div_conv_qleg p n), 0) (nat_cpow_neg n s))
      with (c_scale (IZR (div_conv_qleg p n)) (nat_cpow_neg n s))
      by (unfold c_mul, c_scale; apply injective_projections; cbn [fst snd]; ring).
    unfold div_conv_qleg, divisors.
    rewrite <- (quad_c_sum_from1_filter_scale n (fun d => Nat.eqb (n mod d) 0)
                  (fun d => qleg p (Z.of_nat d)) (nat_cpow_neg n s)).
    apply quad_c_sum_from1_ext; intros d Hd.
    destruct (Nat.eqb_spec (n mod d) 0) as [Hm0 | _]; [| reflexivity].
    apply nat_mod_0_iff_divide in Hm0 as [q Hq]; [| lia].
    assert (Hq1 : (1 <= q)%nat) by nia.
    rewrite Hq, Nat.div_mul by lia; unfold g; rewrite (nat_cpow_neg_mul q d s Hq1 ltac:(lia)).
    unfold c_mul, c_scale; apply injective_projections; cbn [fst snd]; ring. }
  unfold quad_dedekind_partial, dirichlet_partial.
  rewrite (quad_c_sum_from1_ext _ _ N (fun n _ => Hinner n)), quad_c_sum_from1_pair_swap.
  apply quad_c_sum_from1_ext; intros d _.
  unfold zeta_partial, c_sum_from1, g; induction (N / d)%nat as [| k IH]; cbn [c_sum];
    [unfold c_mul, c_zero; apply injective_projections; cbn [fst snd]; ring |].
  rewrite IH; unfold c_add, c_mul; apply injective_projections; cbn [fst snd]; ring.
Qed.

Theorem quad_dedekind_converges_and_factors_re_gt_1 : forall p s Z_val Lp_val,
  Z.prime p -> (2 < p)%Z -> 1 < fst s ->
  c_lim (zeta_partial s) Z_val ->
  c_lim (dirichlet_L_partial (qleg_cyl p) s) Lp_val ->
  c_lim (quad_dedekind_partial p s) (c_mul Z_val Lp_val) /\ ~ c_is_zero (c_mul Z_val Lp_val).
Proof.
  intros p s Z_val Lp_val Hp Hp2 Hsg HZ HLp. split.
  - set (v := fun n => c_scale (IZR (qleg p (Z.of_nat n))) (nat_cpow_neg n s)).
    set (w := fun N => c_sub (quad_dedekind_partial p s N) (c_mul (c_sum_from1 v N) Z_val)).
    assert (Hw_eq : forall N : nat,
      w N = c_sum_from1 (fun d => c_mul (v d) (c_sub (zeta_partial s (Nat.div N d)) Z_val)) N).
    { intro N; unfold w; rewrite quad_dedekind_partial_eq_hyperbola_sum; fold v.
      assert (Hlin : forall K f1,
        c_sub (c_sum_from1 (fun d => c_mul (v d) (f1 d)) K) (c_mul (c_sum_from1 v K) Z_val) =
        c_sum_from1 (fun d => c_mul (v d) (c_sub (f1 d) Z_val)) K).
      { intros K f1; unfold c_sum_from1; induction K as [| k IH]; cbn [c_sum];
          [unfold c_sub, c_mul, c_zero; apply injective_projections; cbn [fst snd]; ring |
           rewrite <- IH; unfold c_add, c_sub, c_mul; apply injective_projections; cbn [fst snd]; ring]. }
      apply Hlin. }
    assert (Hv_bd : forall d : nat, (1 <= d)%nat -> c_abs (v d) <= radial_decay (fst s) (d - 1)).
    { intros [| d'] Hd; [lia | unfold v; replace (S d' - 1)%nat with d' by lia].
      replace (c_scale (IZR (qleg p (Z.of_nat (S d')))) (nat_cpow_neg (S d') s))
        with (c_mul (IZR (qleg p (Z.of_nat (S d'))), 0) (nat_cpow_neg (S d') s))
        by (unfold c_mul, c_scale; apply injective_projections; cbn [fst snd]; ring).
      rewrite c_abs_mul, nat_cpow_neg_abs; cbn [fst].
      replace (c_abs (IZR (qleg p (Z.of_nat (S d'))), 0)) with (Rabs (IZR (qleg p (Z.of_nat (S d'))))).
      - assert (Hq : Rabs (IZR (qleg p (Z.of_nat (S d')))) <= 1)
          by (destruct (qleg_range p (Z.of_nat (S d'))) as [-> | [-> | ->]]; simpl; unfold Rabs; destruct Rcase_abs; lra).
        pose proof (radial_decay_nonneg (fst s) d'); unfold radial_decay in *; nra.
      - unfold c_abs, c_norm2; cbn [fst snd];
          replace (IZR (qleg p (Z.of_nat (S d'))) * IZR (qleg p (Z.of_nat (S d'))) + 0 * 0)
            with (Rsqr (IZR (qleg p (Z.of_nat (S d'))))) by (unfold Rsqr; ring);
          rewrite sqrt_Rsqr_abs; reflexivity. }
    destruct (pseries_converges_gt_1 (fst s) Hsg) as [La HLa].
    set (B_z := Rmax 1 La); assert (HBz_pos : 0 < B_z) by (unfold B_z; pose proof (Rmax_l 1 La); lra).
    assert (Habs_comp : forall z : C, Rabs (fst z) <= c_abs z /\ Rabs (snd z) <= c_abs z /\ c_abs z <= Rabs (fst z) + Rabs (snd z)).
    { intros [a b]; unfold c_abs, c_norm2; cbn [fst snd].
      assert (H0 : Rsqr a <= a * a + b * b) by (unfold Rsqr; nra).
      assert (H1 : Rsqr b <= a * a + b * b) by (unfold Rsqr; nra).
      assert (H2 : a * a + b * b <= Rsqr (Rabs a + Rabs b))
        by (unfold Rsqr, Rabs; repeat destruct Rcase_abs; nra).
      split; [rewrite <- sqrt_Rsqr_abs; apply sqrt_le_1_alt; exact H0 |].
      split; [rewrite <- sqrt_Rsqr_abs; apply sqrt_le_1_alt; exact H1 |].
      rewrite <- (sqrt_Rsqr (Rabs a + Rabs b)) by (pose proof (Rabs_pos a); pose proof (Rabs_pos b); lra);
        apply sqrt_le_1_alt; exact H2. }
    assert (Hzeta_bd : exists B : R, 0 < B /\ forall M : nat, c_abs (c_sub (zeta_partial s M) Z_val) <= B).
    { exists (B_z + c_abs Z_val); split; [pose proof (c_abs_nonneg Z_val); lra | intro M].
      replace (c_sub (zeta_partial s M) Z_val) with (c_add (zeta_partial s M) (- fst Z_val, - snd Z_val))
        by (unfold c_add, c_sub; apply injective_projections; cbn [fst snd]; ring).
      eapply Rle_trans; [apply c_abs_triang |].
      replace (c_abs (- fst Z_val, - snd Z_val)) with (c_abs Z_val)
        by (unfold c_abs, c_norm2; cbn [fst snd]; f_equal; ring).
      assert (Hzm : c_abs (zeta_partial s M) <= Rsum_nat (radial_decay (fst s)) M)
        by (unfold zeta_partial, c_sum_from1; eapply Rle_trans; [apply c_sum_triangle |];
            induction M as [| k IH]; cbn [Rsum_nat]; [lra | rewrite nat_cpow_neg_abs; unfold radial_decay in *; lra]).
      pose proof (Rsum_nat_le_limit_nonneg (radial_decay (fst s)) La M (radial_decay_nonneg (fst s)) HLa).
      unfold B_z in *; pose proof (Rmax_r 1 La); lra. }
    destruct Hzeta_bd as [B [HB_pos Hzeta_bd]].
    assert (Hw_cv : c_lim w c_zero).
    { assert (Hw_abs : forall eps : R, 0 < eps -> exists N0 : nat, forall N, (N0 <= N)%nat -> c_abs (w N) < eps).
      { intros eps Heps.
        destruct HZ as [HZr HZi].
        destruct (HZr (eps / (8 * B_z)) ltac:(apply Rdiv_lt_0_compat; lra)) as [Nr HNr].
        destruct (HZi (eps / (8 * B_z)) ltac:(apply Rdiv_lt_0_compat; lra)) as [Ni HNi].
        destruct (HLa (eps / (4 * B)) ltac:(apply Rdiv_lt_0_compat; lra)) as [D0 HD0].
        set (N_z := Nat.max Nr Ni); set (D := Nat.max (S D0) 1%nat).
        exists (Nat.max D (D * N_z)%nat); intros N HN.
        assert (HN_D : (D <= N)%nat) by lia.
        assert (Hdiv_big : forall d, (1 <= d <= D)%nat -> (N_z <= N / d)%nat) by (intros d []; apply Nat.div_le_lower_bound; nia).
        assert (HNz : forall m, (N_z <= m)%nat -> c_abs (c_sub (zeta_partial s m) Z_val) <= eps / (4 * B_z)).
        { intros m Hm; pose proof (HNr m ltac:(unfold N_z in *; lia)) as Hr1; pose proof (HNi m ltac:(unfold N_z in *; lia)) as Hi1;
            pose proof (proj2 (proj2 (Habs_comp (c_sub (zeta_partial s m) Z_val)))) as Hcm;
            destruct (zeta_partial s m), Z_val; unfold R_dist, c_sub in *; cbn [fst snd] in *;
            assert (Hsum8 : eps / (8 * B_z) + eps / (8 * B_z) = eps / (4 * B_z)) by (field; lra); lra. }
        rewrite Hw_eq; unfold c_sum_from1; replace N with (D + (N - D))%nat at 1 by lia; rewrite quad_c_sum_split.
        eapply Rle_lt_trans; [apply c_abs_triang |].
        assert (Hhead : c_abs (c_sum (fun k => c_mul (v (S k)) (c_sub (zeta_partial s (N / S k)) Z_val)) D) < eps / 2).
        { apply Rle_lt_trans with (Rsum_nat (fun k => radial_decay (fst s) k * (eps / (4 * B_z))) D).
          - eapply Rle_trans; [apply c_sum_triangle |].
            assert (Hbd_K : forall K, (K <= D)%nat ->
              Rsum_nat (fun k => c_abs (c_mul (v (S k)) (c_sub (zeta_partial s (N / S k)) Z_val))) K <=
              Rsum_nat (fun k => radial_decay (fst s) k * (eps / (4 * B_z))) K).
            { induction K as [| k IHk]; intro Hk; cbn [Rsum_nat]; [lra |].
              apply Rplus_le_compat; [apply IHk; lia | rewrite c_abs_mul].
              pose proof (Hv_bd (S k) ltac:(lia)) as Hv1; replace (S k - 1)%nat with k in Hv1 by lia.
              pose proof (HNz (N / S k)%nat (Hdiv_big (S k) ltac:(lia))) as Hz1.
              pose proof (radial_decay_nonneg (fst s) k); pose proof (c_abs_nonneg (c_sub (zeta_partial s (N / S k)) Z_val)); nra. }
            exact (Hbd_K D (le_n D)).
          - assert (Hsc : forall f0 c0 M, Rsum_nat (fun k => f0 k * c0) M = c0 * Rsum_nat f0 M)
              by (intros f0 c0 M; induction M as [| m IHm]; cbn [Rsum_nat]; [ring | rewrite IHm; ring]).
            rewrite Hsc.
            pose proof (Rsum_nat_le_limit_nonneg (radial_decay (fst s)) La D (radial_decay_nonneg (fst s)) HLa) as Hle_La.
            assert (HLa_le : La <= B_z) by (unfold B_z; apply Rmax_r).
            assert (Hc0_nn : 0 <= eps / (4 * B_z)) by (unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]).
            assert (Hle1 : (eps / (4 * B_z)) * Rsum_nat (radial_decay (fst s)) D <= (eps / (4 * B_z)) * B_z) by (apply Rmult_le_compat_l; [exact Hc0_nn | lra]).
            replace ((eps / (4 * B_z)) * B_z) with (eps / 4) in Hle1 by (field; lra); lra. }
        assert (Htail : c_abs (c_sum (fun k => c_mul (v (S (D + k))) (c_sub (zeta_partial s (N / S (D + k))) Z_val)) (N - D)%nat) < eps / 2).
        { apply Rle_lt_trans with (B * Rsum_nat (fun k => radial_decay (fst s) (D + k)%nat) (N - D)%nat).
          - eapply Rle_trans; [apply c_sum_triangle |]; clear - Hv_bd Hzeta_bd HB_pos.
            induction (N - D)%nat as [| m IHm]; cbn [Rsum_nat]; [lra |].
            replace (B * (Rsum_nat (fun k => radial_decay (fst s) (D + k)%nat) m + radial_decay (fst s) (D + m)%nat))
              with (B * Rsum_nat (fun k => radial_decay (fst s) (D + k)%nat) m + B * radial_decay (fst s) (D + m)%nat) by ring.
            apply Rplus_le_compat; [exact IHm | rewrite c_abs_mul].
            pose proof (Hv_bd (S (D + m)) ltac:(lia)) as Hvm; replace (S (D + m) - 1)%nat with (D + m)%nat in Hvm by lia.
            pose proof (Hzeta_bd (N / S (D + m))%nat); pose proof (c_abs_nonneg (v (S (D + m))));
              pose proof (c_abs_nonneg (c_sub (zeta_partial s (N / S (D + m))) Z_val)); nra.
          - replace (Rsum_nat (fun k => radial_decay (fst s) (D + k)%nat) (N - D)%nat)
              with (Rsum_nat (radial_decay (fst s)) N - Rsum_nat (radial_decay (fst s)) D)
              by (replace N with (D + (N - D))%nat at 1 by (unfold D in *; lia); rewrite Rsum_nat_add_split; ring).
            pose proof (HD0 N ltac:(unfold D in *; lia)) as HND; pose proof (HD0 D ltac:(unfold D; lia)) as HDD.
            assert (Hdiff_le : Rsum_nat (radial_decay (fst s)) N - Rsum_nat (radial_decay (fst s)) D < eps / (2 * B)).
            { apply Rle_lt_trans with (Rabs (Rsum_nat (radial_decay (fst s)) N - La) + Rabs (Rsum_nat (radial_decay (fst s)) D - La));
                [eapply Rle_trans; [apply Rle_abs |]; replace (Rsum_nat (radial_decay (fst s)) N - Rsum_nat (radial_decay (fst s)) D)
                   with ((Rsum_nat (radial_decay (fst s)) N - La) - (Rsum_nat (radial_decay (fst s)) D - La)) by ring;
                 eapply Rle_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra]
                | unfold R_dist in HND, HDD; replace (eps / (2 * B)) with (eps / (4 * B) + eps / (4 * B)) by (field; lra); lra]. }
            replace (eps / 2) with (B * (eps / (2 * B))) by (field; lra); apply Rmult_lt_compat_l; assumption. }
        lra. }
      split; intros eps Heps; destruct (Hw_abs eps Heps) as [N0 HN0]; exists N0; intros n Hn;
        unfold R_dist; rewrite Rminus_0_r; destruct (Habs_comp (w n)) as [Hc1 [Hc2 _]]; pose proof (HN0 n Hn); lra. }
    assert (Hv_eq_Lp : forall N : nat, c_sum_from1 v N = dirichlet_L_partial (qleg_cyl p) s N).
    { intro N; unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1; induction N as [| k IH]; cbn [c_sum]; [reflexivity | rewrite IH; f_equal].
      unfold v, qleg_cyl; rewrite (quad_val_to_cyl_decode _ (qleg_range p (Z.of_nat (S k)))).
      unfold c_mul, c_scale; apply injective_projections; cbn [fst snd]; ring. }
    assert (Hprod_cv : c_lim (fun N => c_mul (c_sum_from1 v N) Z_val) (c_mul Z_val Lp_val)).
    { eapply c_lim_ext; [| exact (c_lim_mul_l _ Z_val Lp_val HLp)].
      intro N; rewrite Hv_eq_Lp; unfold c_mul; apply injective_projections; cbn [fst snd]; ring. }
    replace (c_mul Z_val Lp_val) with (c_add c_zero (c_mul Z_val Lp_val))
      by (unfold c_add, c_zero; apply injective_projections; cbn [fst snd]; ring).
    eapply c_lim_ext; [| exact (c_lim_add _ _ _ _ Hw_cv Hprod_cv)].
    intro N; unfold w; unfold c_add, c_sub, c_zero; apply injective_projections; cbn [fst snd]; ring.
  - intro Hz; apply P87d_EtaZeroMirror.c_mul_zero_iff in Hz as [H0 | H0];
      [exact (zeta_nonzero_re_gt_1 s Z_val Hsg HZ H0) | exact (qleg_L_nonzero_re_gt_1 p s Lp_val Hp Hp2 Hsg HLp H0)].
Qed.
