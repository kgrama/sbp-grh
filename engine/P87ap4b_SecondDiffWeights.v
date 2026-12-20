(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap4b_SecondDiffWeights.v — Second Differences of [n^(1 - s)] and their
    Weighted Quadratic Box Bounds, via the factorisation
    [d2w_weight s (S n) = (s - 1) * (abel_step n - zeta_reg_term n + zeta_reg_term (S n))].

    Zero [Axiom], zero [Parameter], zero [vm_compute], zero P108* imports. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp MVT
                           Ranalysis1.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        N12_QuadraticLine N15_VonMangoldtLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet P85n1_PrimeAbelCancel
                        P87ao2a_TwistedThetaCore
                        P87ap1_FiniteCharDualGroup
                        P87ap2_HolomorphicBoxIdentity
                        P87ap3_ZetaRegAndDirichletHol.
From SBP Require Export P87ap4a_EulerGammaAbelSum.
Import ListNotations.

Open Scope R_scope.

Ltac c_ring_p4 :=
  unfold c_add, c_sub, c_mul, c_scale, c_zero, c_one; cbn [fst snd]; f_equal; ring.

(** ========================================================================= *)
(** 1. SECOND DIFFERENCES OF n^(1 - s)                                        *)
(** ========================================================================= *)

Definition w_weight' (s : C) (n : nat) : C :=
  c_scale (- INR n * ln (INR n)) (nat_cpow_neg n s).

Definition dw_weight' (s : C) (n : nat) : C :=
  c_sub (w_weight' s n) (w_weight' s (S n)).

Definition d2w_weight' (s : C) (n : nat) : C :=
  c_sub (dw_weight' s n) (dw_weight' s (S n)).

Lemma real_second_diff_bound : forall (f f' f'' : R -> R) a M,
  0 <= M ->
  (forall x, a <= x <= a + 2 -> derivable_pt_lim f x (f' x)) ->
  (forall x, a <= x <= a + 2 -> derivable_pt_lim f' x (f'' x)) ->
  (forall x, a <= x <= a + 2 -> Rabs (f'' x) <= M) ->
  Rabs (f (a + 2) - 2 * f (a + 1) + f a) <= M.
Proof.
  intros f f' f'' a M HM Hf Hf' Hbd.
  set (g := fun x => f (1 + x) - f x).
  set (g' := fun x => f' (1 + x) - f' x).
  assert (Hg : forall x, a <= x <= a + 1 -> derivable_pt_lim g x (g' x)).
  { intros x Hx. unfold g, g'. apply derivable_pt_lim_minus.
    - apply (derivable_pt_lim_shift 1 f x). apply Hf; lra.
    - apply Hf; lra. }
  destruct (MVT_cor2 g g' a (a + 1) ltac:(lra) Hg) as [c1 [Hc1 Hc1r]].
  destruct (MVT_cor2 f' f'' c1 (1 + c1) ltac:(lra) ltac:(intros x Hx; apply Hf'; lra))
    as [c2 [Hc2 Hc2r]].
  assert (E : f (a + 2) - 2 * f (a + 1) + f a = f'' c2).
  { unfold g, g' in Hc1.
    replace (1 + (a + 1)) with (a + 2) in Hc1 by ring.
    replace (1 + a) with (a + 1) in Hc1 by ring. lra. }
  rewrite E; apply Hbd; lra.
Qed.

(** ========================================================================= *)
(** 2. WEIGHTED BOX BOUNDS [wbox]                                             *)
(** ========================================================================= *)

(** The four box bounds of a holomorphic pair with one constant [Q]. *)
Definition wbox (a b c d Q : R) (F F' : C -> C) : Prop :=
  forall z h, in_box a b c d z -> in_box a b c d (c_add z h) ->
    c_abs (F z) <= Q /\
    c_abs (F' z) <= Q /\
    c_abs (c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h)) <= Q * (c_abs h * c_abs h) /\
    c_abs (c_sub (F' (c_add z h)) (F' z)) <= Q * c_abs h.

Lemma in_box_add_zero : forall a b c d z, in_box a b c d z -> in_box a b c d (c_add z c_zero).
Proof.
  intros a b c d z Hz; destruct z; unfold c_add, c_zero, in_box in *; cbn [fst snd] in *; lra.
Qed.

Lemma wbox_pt : forall a b c d Q F F', wbox a b c d Q F F' ->
  forall z, in_box a b c d z -> c_abs (F z) <= Q /\ c_abs (F' z) <= Q.
Proof.
  intros a b c d Q F F' Hw z Hz.
  destruct (Hw z c_zero Hz (in_box_add_zero _ _ _ _ _ Hz)) as [B1 [B2 _]]; split; assumption.
Qed.

Lemma wbox_hol_box : forall a b c d Q F F',
  0 <= Q -> wbox a b c d Q F F' -> is_hol_box F F' a b c d.
Proof.
  intros a b c d Q F F' HQ Hw; exists Q; split; [exact HQ | split].
  - exact (wbox_pt _ _ _ _ _ _ _ Hw).
  - intros z h Hz Hzh; destruct (Hw z h Hz Hzh) as [_ [_ [B3 B4]]]; split; assumption.
Qed.

Lemma wbox_weaken : forall a b c d Q Q' F F',
  Q <= Q' -> wbox a b c d Q F F' -> wbox a b c d Q' F F'.
Proof.
  intros a b c d Q Q' F F' HQ Hw z h Hz Hzh.
  destruct (Hw z h Hz Hzh) as [B1 [B2 [B3 B4]]].
  pose proof (c_abs_nonneg' h) as Hh.
  assert (Hhh : 0 <= c_abs h * c_abs h) by (apply Rmult_le_pos; exact Hh).
  repeat split; try lra.
  - eapply Rle_trans; [exact B3 | apply Rmult_le_compat_r; assumption].
  - eapply Rle_trans; [exact B4 | apply Rmult_le_compat_r; assumption].
Qed.

Lemma wbox_ext : forall a b c d Q F F' G G',
  (forall z, in_box a b c d z -> F z = G z /\ F' z = G' z) ->
  wbox a b c d Q F F' -> wbox a b c d Q G G'.
Proof.
  intros a b c d Q F F' G G' Hext Hw z h Hz Hzh.
  destruct (Hext z Hz) as [E1 E2], (Hext (c_add z h) Hzh) as [E3 E4].
  rewrite <- E1, <- E2, <- E3, <- E4; exact (Hw z h Hz Hzh).
Qed.

Lemma wbox_add : forall a b c d Q1 Q2 F F' G G',
  wbox a b c d Q1 F F' -> wbox a b c d Q2 G G' ->
  wbox a b c d (Q1 + Q2) (fun z => c_add (F z) (G z)) (fun z => c_add (F' z) (G' z)).
Proof.
  intros a b c d Q1 Q2 F F' G G' HF HG z h Hz Hzh.
  destruct (HF z h Hz Hzh) as [A1 [A2 [A3 A4]]], (HG z h Hz Hzh) as [B1 [B2 [B3 B4]]].
  repeat split.
  - eapply Rle_trans; [apply c_abs_triang | lra].
  - eapply Rle_trans; [apply c_abs_triang | lra].
  - replace (c_sub (c_sub (c_add (F (c_add z h)) (G (c_add z h))) (c_add (F z) (G z)))
                   (c_mul (c_add (F' z) (G' z)) h))
      with (c_add (c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h))
                  (c_sub (c_sub (G (c_add z h)) (G z)) (c_mul (G' z) h))) by c_ring_p4.
    eapply Rle_trans; [apply c_abs_triang | lra].
  - replace (c_sub (c_add (F' (c_add z h)) (G' (c_add z h))) (c_add (F' z) (G' z)))
      with (c_add (c_sub (F' (c_add z h)) (F' z)) (c_sub (G' (c_add z h)) (G' z))) by c_ring_p4.
    eapply Rle_trans; [apply c_abs_triang | lra].
Qed.

Lemma wbox_neg : forall a b c d Q F F',
  wbox a b c d Q F F' ->
  wbox a b c d Q (fun z => c_sub c_zero (F z)) (fun z => c_sub c_zero (F' z)).
Proof.
  intros a b c d Q F F' HF z h Hz Hzh.
  destruct (HF z h Hz Hzh) as [A1 [A2 [A3 A4]]].
  repeat split.
  - rewrite c_abs_opp; exact A1.
  - rewrite c_abs_opp; exact A2.
  - replace (c_sub (c_sub (c_sub c_zero (F (c_add z h))) (c_sub c_zero (F z)))
                   (c_mul (c_sub c_zero (F' z)) h))
      with (c_sub c_zero (c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h))) by c_ring_p4.
    rewrite c_abs_opp; exact A3.
  - replace (c_sub (c_sub c_zero (F' (c_add z h))) (c_sub c_zero (F' z)))
      with (c_sub c_zero (c_sub (F' (c_add z h)) (F' z))) by c_ring_p4.
    rewrite c_abs_opp; exact A4.
Qed.

(** Product with the affine factor [z - 1], bounded by [B] on the box. *)
Lemma wbox_shift_mul : forall a b c d Q B F F',
  0 <= Q ->
  (forall z, in_box a b c d z -> c_abs (c_sub z c_one) <= B) ->
  wbox a b c d Q F F' ->
  wbox a b c d ((B + 3) * Q)
       (fun z => c_mul (c_sub z c_one) (F z))
       (fun z => c_add (F z) (c_mul (c_sub z c_one) (F' z))).
Proof.
  intros a b c d Q B F F' HQ HB Hw z h Hz Hzh.
  destruct (Hw z h Hz Hzh) as [A1 [A2 [A3 A4]]].
  destruct (wbox_pt _ _ _ _ _ _ _ Hw (c_add z h) Hzh) as [_ A2h].
  pose proof (hol_box_diff_lip F F' a b c d Q HQ (wbox_pt _ _ _ _ _ _ _ Hw)
                (fun z0 h0 H0 H1 => proj2 (proj2 (Hw z0 h0 H0 H1))) z h Hz Hzh) as Alip.
  pose proof (HB z Hz) as Hp.
  set (p := c_sub z c_one) in *.
  pose proof (c_abs_nonneg' p) as Hp0; pose proof (c_abs_nonneg' h) as Hh0.
  pose proof (c_abs_nonneg' (F z)) as HF0; pose proof (c_abs_nonneg' (F' z)) as HF0'.
  set (qd := c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h)) in *.
  set (dF := c_sub (F (c_add z h)) (F z)) in *.
  set (dF' := c_sub (F' (c_add z h)) (F' z)) in *.
  pose proof (c_abs_nonneg' qd) as Hqd0; pose proof (c_abs_nonneg' dF) as HdF0.
  pose proof (c_abs_nonneg' dF') as HdF0'; pose proof (c_abs_nonneg' (F' (c_add z h))) as HFh0.
  assert (Hhh : 0 <= c_abs h * c_abs h) by (apply Rmult_le_pos; exact Hh0).
  assert (HQhh : 0 <= Q * (c_abs h * c_abs h)) by (apply Rmult_le_pos; assumption).
  assert (HQh : 0 <= Q * c_abs h) by (apply Rmult_le_pos; assumption).
  repeat split.
  - rewrite c_abs_mul.
    assert (c_abs p * c_abs (F z) <= B * Q) by (apply Rmult_le_compat; assumption).
    lra.
  - eapply Rle_trans; [apply c_abs_triang | rewrite c_abs_mul].
    assert (c_abs p * c_abs (F' z) <= B * Q) by (apply Rmult_le_compat; assumption).
    lra.
  - replace (c_sub (c_sub (c_mul (c_sub (c_add z h) c_one) (F (c_add z h))) (c_mul p (F z)))
                   (c_mul (c_add (F z) (c_mul p (F' z))) h))
      with (c_add (c_mul p qd) (c_mul h dF)) by (unfold p, qd, dF; c_ring_p4).
    eapply Rle_trans; [apply c_abs_triang | rewrite !c_abs_mul].
    assert (c_abs p * c_abs qd <= B * (Q * (c_abs h * c_abs h)))
      by (apply Rmult_le_compat; assumption).
    assert (c_abs h * c_abs dF <= c_abs h * (2 * Q * c_abs h))
      by (apply Rmult_le_compat_l; assumption).
    lra.
  - replace (c_sub (c_add (F (c_add z h)) (c_mul (c_sub (c_add z h) c_one) (F' (c_add z h))))
                   (c_add (F z) (c_mul p (F' z))))
      with (c_add (c_add dF (c_mul p dF')) (c_mul h (F' (c_add z h))))
      by (unfold p, dF, dF'; c_ring_p4).
    eapply Rle_trans; [apply c_abs_triang |].
    eapply Rle_trans; [apply Rplus_le_compat_r; apply c_abs_triang | rewrite !c_abs_mul].
    assert (c_abs p * c_abs dF' <= B * (Q * c_abs h))
      by (apply Rmult_le_compat; assumption).
    assert (c_abs h * c_abs (F' (c_add z h)) <= c_abs h * Q)
      by (apply Rmult_le_compat_l; assumption).
    lra.
Qed.

(** ========================================================================= *)
(** 3. THE LOG-POWER WEIGHT AND THE CORE FACTOR                               *)
(** ========================================================================= *)

Definition lnw (a : R) (n : nat) : R :=
  (ln (INR (S (S n))) * ln (INR (S (S n))) + 1) * exp (- (a + 1) * ln (INR (S n))).

Lemma lnw_nonneg : forall a n, 0 <= lnw a n.
Proof.
  intros a n; unfold lnw; apply Rmult_le_pos; [nra | left; apply exp_pos].
Qed.

Lemma lnw_succ_le : forall a n, 0 < a -> lnw a (S n) <= 4 * lnw a n.
Proof.
  intros a n Ha. unfold lnw.
  assert (H1 : 1 <= INR (S n)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (H2 : INR (S (S n)) = INR (S n) + 1) by apply S_INR.
  assert (H3 : INR (S (S (S n))) = INR (S n) + 2) by (rewrite !S_INR; ring).
  set (x := INR (S n)) in *.
  set (x2 := INR (S (S n))) in *. set (x3 := INR (S (S (S n)))) in *.
  assert (Hl0 : 0 <= ln x2) by (rewrite <- ln_1; apply ln_le_compat; lra).
  assert (Hl3' : 0 <= ln x3) by (rewrite <- ln_1; apply ln_le_compat; lra).
  assert (Hl3 : ln x3 <= 2 * ln x2).
  { replace (2 * ln x2) with (ln (x2 * x2)) by (rewrite ln_mult by lra; ring).
    apply ln_le_compat; [lra | nra]. }
  assert (Hsq : ln x3 * ln x3 <= (2 * ln x2) * (2 * ln x2))
    by (apply Rmult_le_compat; assumption).
  assert (He : exp (- (a + 1) * ln x2) <= exp (- (a + 1) * ln x)).
  { assert (Hlx : ln x <= ln x2) by (apply ln_le_compat; lra).
    destruct (Rle_lt_or_eq_dec (- (a + 1) * ln x2) (- (a + 1) * ln x) ltac:(nra)) as [Hlt | Heq];
      [left; apply exp_increasing; exact Hlt | rewrite Heq; lra]. }
  pose proof (exp_pos (- (a + 1) * ln x2)) as Hp1.
  apply Rle_trans with ((4 * (ln x2 * ln x2 + 1)) * exp (- (a + 1) * ln x2)).
  - apply Rmult_le_compat_r; lra.
  - rewrite Rmult_assoc. apply Rmult_le_compat_l; [lra |].
    apply Rmult_le_compat_l; [nra | exact He].
Qed.

Definition d2w_core (n : nat) (s : C) : C :=
  c_add (c_add (abel_step_weight n s) (c_sub c_zero (zeta_reg_term n s)))
        (zeta_reg_term (S n) s).

Definition d2w_core' (n : nat) (s : C) : C :=
  c_add (c_add (abel_step_weight' n s) (c_sub c_zero (zeta_reg_term' n s)))
        (zeta_reg_term' (S n) s).

Lemma w_weight_eq_cpow : forall s n,
  w_weight s (S n) = cpow_neg_R (INR (S n)) (c_sub s c_one).
Proof.
  intros s n. assert (Hn : 0 < INR (S n)) by (apply lt_0_INR; lia).
  unfold w_weight, cpow_neg_R, nat_cpow_neg. rewrite !c_exp_cyl_eval.
  unfold c_scale, c_sub, c_one; cbn [fst snd].
  replace (- (fst s - 1) * ln (INR (S n))) with (ln (INR (S n)) + - fst s * ln (INR (S n)))
    by ring.
  rewrite exp_plus, exp_ln by exact Hn.
  replace (- (snd s - 0) * ln (INR (S n))) with (- snd s * ln (INR (S n))) by ring.
  f_equal; ring.
Qed.

Lemma d2w_weight_factor : forall s n,
  d2w_weight s (S n) = c_mul (c_sub s c_one) (d2w_core n s).
Proof.
  intros s n.
  pose proof (zeta_reg_term_antideriv s n) as H1.
  pose proof (zeta_reg_term_antideriv s (S n)) as H2.
  unfold d2w_weight, dw_weight. rewrite !w_weight_eq_cpow.
  unfold d2w_core, abel_step_weight.
  set (P1 := cpow_neg_R (INR (S n)) (c_sub s c_one)) in *.
  set (P2 := cpow_neg_R (INR (S (S n))) (c_sub s c_one)) in *.
  set (P3 := cpow_neg_R (INR (S (S (S n)))) (c_sub s c_one)) in *.
  set (Z1 := zeta_reg_term n s) in *. set (Z2 := zeta_reg_term (S n) s) in *.
  set (N1 := nat_cpow_neg (S n) s) in *. set (N2 := nat_cpow_neg (S (S n)) s) in *.
  set (u := c_sub s c_one) in *.
  apply injective_projections;
    [pose proof (f_equal fst H1) as E1; pose proof (f_equal fst H2) as E2
    | pose proof (f_equal snd H1) as E1; pose proof (f_equal snd H2) as E2];
    unfold c_mul, c_sub, c_add, c_zero in E1, E2 |- *; cbn [fst snd] in E1, E2 |- *; lra.
Qed.

Lemma d2w_core_wbox : forall a b c d,
  0 < a -> a <= b -> c <= d ->
  exists K : R, 0 <= K /\
    forall n, wbox a b c d (K * lnw a n) (d2w_core n) (d2w_core' n).
Proof.
  intros a b c d Ha Hab Hcd.
  destruct (abel_step_weight_box_bound a b c d Ha Hab Hcd) as [K1 [HK1 Hb1]].
  destruct (zeta_reg_term_box_bound a b c d Ha Hab Hcd) as [K2 [HK2 Hb2]].
  exists (K1 + 5 * K2); split; [lra |].
  intro n.
  assert (W1 : wbox a b c d (K1 * lnw a n) (abel_step_weight n) (abel_step_weight' n))
    by (intros z h Hz Hzh; exact (Hb1 n z h Hz Hzh)).
  assert (W2 : wbox a b c d (K2 * lnw a n) (zeta_reg_term n) (zeta_reg_term' n))
    by (intros z h Hz Hzh; exact (Hb2 n z h Hz Hzh)).
  assert (W3 : wbox a b c d (K2 * lnw a (S n)) (zeta_reg_term (S n)) (zeta_reg_term' (S n)))
    by (intros z h Hz Hzh; exact (Hb2 (S n) z h Hz Hzh)).
  pose proof (lnw_succ_le a n Ha) as Hs. pose proof (lnw_nonneg a n) as Hn0.
  apply (wbox_weaken a b c d (K1 * lnw a n + K2 * lnw a n + K2 * lnw a (S n))); [nra |].
  exact (wbox_add _ _ _ _ _ _ _ _ _ _
           (wbox_add _ _ _ _ _ _ _ _ _ _ W1 (wbox_neg _ _ _ _ _ _ _ W2)) W3).
Qed.

(** ========================================================================= *)
(** 4. THE DERIVATIVE IDENTITY BY UNIQUENESS OF THE COMPLEX DERIVATIVE        *)
(** ========================================================================= *)

Lemma hol_halfplane_ext_p4 : forall sig0 (F F' G G' : C -> C),
  (forall z, F z = G z) -> (forall z, F' z = G' z) ->
  is_hol_halfplane sig0 F F' -> is_hol_halfplane sig0 G G'.
Proof.
  intros sig0 F F' G G' E E' H a b c d Ha Hab Hcd.
  destruct (H a b c d Ha Hab Hcd) as [K [HK [H1 H2]]].
  exists K; split; [exact HK | split].
  - intros z Hz; rewrite <- E, <- E'; exact (H1 z Hz).
  - intros z h Hz Hzh; rewrite <- !E, <- !E'; exact (H2 z h Hz Hzh).
Qed.

Lemma hol_halfplane_deriv_unique : forall sig0 (F F1 F2 : C -> C),
  is_hol_halfplane sig0 F F1 -> is_hol_halfplane sig0 F F2 ->
  forall z, sig0 < fst z -> F1 z = F2 z.
Proof.
  intros sig0 F F1 F2 H1 H2 [sg t] Hz; cbn [fst] in Hz.
  destruct (hol_halfplane_horiz_deriv sig0 F F1 sg (sg + 1) t Hz ltac:(lra) H1) as [D1 _].
  destruct (hol_halfplane_horiz_deriv sig0 F F2 sg (sg + 1) t Hz ltac:(lra) H2) as [D2 _].
  destruct (D1 sg ltac:(lra)) as [A1 B1], (D2 sg ltac:(lra)) as [A2 B2].
  apply injective_projections;
    [exact (uniqueness_limite _ _ _ _ A1 A2) | exact (uniqueness_limite _ _ _ _ B1 B2)].
Qed.

Lemma w_weight_hol : forall sig0 m, (1 <= m)%nat ->
  is_hol_halfplane sig0 (fun s => w_weight s m) (fun s => w_weight' s m).
Proof.
  intros sig0 m Hm.
  apply (hol_halfplane_ext_p4 sig0
           (fun z => c_scale (INR m) (nat_cpow_neg m z))
           (fun z => c_scale (INR m) (c_scale (- ln (INR m)) (nat_cpow_neg m z)))).
  - intro z; reflexivity.
  - intro z; unfold w_weight'; c_ring_p4.
  - exact (hol_halfplane_scale sig0 (INR m) _ _ (hol_halfplane_nat_cpow_neg sig0 m Hm)).
Qed.

Lemma d2w_weight_hol : forall sig0 m, (1 <= m)%nat ->
  is_hol_halfplane sig0 (fun s => d2w_weight s m) (fun s => d2w_weight' s m).
Proof.
  intros sig0 m Hm.
  exact (hol_halfplane_sub sig0 _ _ _ _
           (hol_halfplane_sub sig0 _ _ _ _ (w_weight_hol sig0 m Hm)
              (w_weight_hol sig0 (S m) ltac:(lia)))
           (hol_halfplane_sub sig0 _ _ _ _ (w_weight_hol sig0 (S m) ltac:(lia))
              (w_weight_hol sig0 (S (S m)) ltac:(lia)))).
Qed.

Lemma d2w_core_hol : forall n, is_hol_halfplane 0 (d2w_core n) (d2w_core' n).
Proof.
  intros n a b c d Ha Hab Hcd.
  destruct (d2w_core_wbox a b c d Ha Hab Hcd) as [K [HK Hw]].
  apply (wbox_hol_box a b c d (K * lnw a n));
    [apply Rmult_le_pos; [exact HK | apply lnw_nonneg] | exact (Hw n)].
Qed.

Lemma d2w_weight'_factor : forall n z, 0 < fst z ->
  d2w_weight' z (S n) = c_add (d2w_core n z) (c_mul (c_sub z c_one) (d2w_core' n z)).
Proof.
  intros n z Hz.
  apply (hol_halfplane_deriv_unique 0 (fun s => d2w_weight s (S n))
           (fun s => d2w_weight' s (S n))
           (fun s => c_add (d2w_core n s) (c_mul (c_sub s c_one) (d2w_core' n s))));
    [exact (d2w_weight_hol 0 (S n) ltac:(lia)) | | exact Hz].
  apply (hol_halfplane_ext_p4 0
           (fun s => c_mul (c_sub s c_one) (d2w_core n s))
           (fun s => c_add (c_mul (c_sub c_one c_zero) (d2w_core n s))
                           (c_mul (c_sub s c_one) (d2w_core' n s)))).
  - intro s; symmetry; apply d2w_weight_factor.
  - intro s; c_ring_p4.
  - exact (hol_halfplane_mul 0 (fun s => c_sub s c_one) (fun _ => c_sub c_one c_zero)
             (d2w_core n) (d2w_core' n)
             (hol_halfplane_sub 0 (fun s => s) (fun _ => c_one) (fun _ => c_one)
                (fun _ => c_zero) (hol_halfplane_id 0) (hol_halfplane_const 0 c_one))
             (d2w_core_hol n)).
Qed.

(** ========================================================================= *)
(** 5. QUADRATIC BOX BOUNDS FOR THE SECOND DIFFERENCES                        *)
(** ========================================================================= *)

Lemma d2w_weight_wbox : forall a b c d,
  0 < a -> a <= b -> c <= d ->
  exists K : R, 0 <= K /\
    forall n, wbox a b c d (K * lnw a n)
                (fun u => d2w_weight u (S n)) (fun u => d2w_weight' u (S n)).
Proof.
  intros a b c d Ha Hab Hcd.
  destruct (d2w_core_wbox a b c d Ha Hab Hcd) as [K0 [HK0 Hw]].
  destruct (in_box_c_abs_bound a b c d Hab Hcd) as [HB1 HB].
  set (B := Rmax (Rabs a) (Rabs b) + Rmax (Rabs c) (Rabs d) + 1) in *.
  exists ((B + 1 + 3) * K0); split; [nra |].
  intro n. pose proof (lnw_nonneg a n) as Hn0.
  apply (wbox_weaken a b c d ((B + 1 + 3) * (K0 * lnw a n))); [right; ring |].
  apply (wbox_ext a b c d _
           (fun z => c_mul (c_sub z c_one) (d2w_core n z))
           (fun z => c_add (d2w_core n z) (c_mul (c_sub z c_one) (d2w_core' n z)))).
  - intros z [[Hza _] _]; split;
      [symmetry; apply d2w_weight_factor | symmetry; apply d2w_weight'_factor; lra].
  - apply wbox_shift_mul; [apply Rmult_le_pos; assumption | | exact (Hw n)].
    intros z Hz. eapply Rle_trans; [apply c_abs_sub_triang |].
    rewrite c_abs_one. pose proof (HB z Hz). lra.
Qed.

Lemma d2w_weight_box_bound : forall a b c d,
  1 / 2 < a -> a <= b -> c <= d ->
  exists K : R, 0 <= K /\
  forall n z h, (1 <= n)%nat -> in_box a b c d z -> in_box a b c d (c_add z h) ->
    let term := fun u => d2w_weight u (S n) in
    let term' := fun u => d2w_weight' u (S n) in
    let w := (ln (INR (S (S n))) * ln (INR (S (S n))) + 1) *
             exp (- (a + 1) * ln (INR (S n))) in
    c_abs (term z) <= K * w /\
    c_abs (term' z) <= K * w /\
    c_abs (c_sub (c_sub (term (c_add z h)) (term z)) (c_mul (term' z) h)) <=
      K * w * (c_abs h * c_abs h) /\
    c_abs (c_sub (term' (c_add z h)) (term' z)) <= K * w * c_abs h.
Proof.
  intros a b c d Ha Hab Hcd.
  destruct (d2w_weight_wbox a b c d ltac:(lra) Hab Hcd) as [K [HK Hw]].
  exists K; split; [exact HK |].
  intros n z h _ Hz Hzh; exact (Hw n z h Hz Hzh).
Qed.
