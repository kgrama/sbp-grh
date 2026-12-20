(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap3_ZetaRegAndDirichletHol.v — Eta Value [eta_val] on [Re(s) > 0],
    its Analyticity, and the Global Right-Half Relation
    [eta_factor(s) * Z_star(s) = (s - 1) * eta_val(s)].

    Section 1 (pole-free [zeta_reg], [Z_star]) is in [P87ap3a2_ZetaRegCore].

    Zero [Axiom], zero [Parameter], zero [vm_compute], zero P108* imports. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp
                           Ranalysis1 RiemannInt.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet P87c_PsiEtaModular
                        P87d_EtaZeroMirror P87j_BoundaryNonVanishing
                        P87w_EulerLogDeriv P87ao2a_TwistedThetaCore
                        P87ap2_HolomorphicBoxIdentity.
From SBP Require Export P87ap3a2_ZetaRegCore.
Import ListNotations.

Open Scope R_scope.

Ltac c_ring_p3 :=
  unfold c_add, c_sub, c_mul, c_scale, c_zero, c_one; cbn [fst snd]; f_equal; ring.

(** ========================================================================= *)
(** 2a. EVEN-GATED SERIES: REINDEXING [k = 2 j]                               *)
(** ========================================================================= *)

Definition even_gate (k : nat) : R := if Nat.even k then 1 else 0.

Lemma even_gate_even : forall m, even_gate (2 * m) = 1.
Proof. intro m; unfold even_gate; rewrite Nat.even_even; reflexivity. Qed.

Lemma even_gate_odd : forall m, even_gate (S (2 * m)) = 0.
Proof.
  intro m; unfold even_gate; replace (S (2 * m)) with (2 * m + 1)%nat by lia.
  rewrite Nat.even_odd; reflexivity.
Qed.

Lemma gated_sum_even : forall (g : nat -> C) m,
  c_sum (fun k => c_scale (even_gate k) (g k)) (2 * m) = c_sum (fun j => g (2 * j)%nat) m.
Proof.
  intros g m; induction m as [| m IH]; [reflexivity |].
  replace (2 * S m)%nat with (S (S (2 * m))) by lia.
  cbn [c_sum]; rewrite IH, even_gate_even, even_gate_odd; c_ring_p3.
Qed.

Lemma gated_sum_odd : forall (g : nat -> C) m,
  c_sum (fun k => c_scale (even_gate k) (g k)) (S (2 * m)) = c_sum (fun j => g (2 * j)%nat) (S m).
Proof.
  intros g m; cbn [c_sum]; rewrite gated_sum_even, even_gate_even; c_ring_p3.
Qed.

Lemma gated_sum_cases : forall (g : nat -> C) N,
  exists m, (N <= 2 * m)%nat /\
    c_sum (fun k => c_scale (even_gate k) (g k)) N = c_sum (fun j => g (2 * j)%nat) m.
Proof.
  intros g N; destruct (Nat.Even_or_Odd N) as [[m ->] | [m ->]].
  - exists m; split; [lia | apply gated_sum_even].
  - exists (S m); split; [lia |].
    replace (2 * m + 1)%nat with (S (2 * m)) by lia; apply gated_sum_odd.
Qed.

Lemma gated_sum_lim : forall (g : nat -> C) L,
  c_lim (fun m => c_sum (fun j => g (2 * j)%nat) m) L ->
  c_lim (fun N => c_sum (fun k => c_scale (even_gate k) (g k)) N) L.
Proof.
  intros g L [Hr Hi]; split; intros eps Heps;
    [destruct (Hr eps Heps) as [N0 H0] | destruct (Hi eps Heps) as [N0 H0]];
    exists (2 * N0)%nat; intros n Hn;
    destruct (gated_sum_cases g n) as [m [Hle ->]]; apply H0; lia.
Qed.

Lemma Un_cv_double : forall (u : nat -> R) L,
  Un_cv u L -> Un_cv (fun m => u (2 * m)%nat) L.
Proof.
  intros u L Hu eps Heps; destruct (Hu eps Heps) as [N0 H0].
  exists N0; intros n Hn; apply H0; lia.
Qed.

Lemma gated_abs_le : forall k z, c_abs (c_scale (even_gate k) z) <= c_abs z.
Proof.
  intros k z; rewrite c_abs_scale; pose proof (c_abs_nonneg' z) as Hz.
  unfold even_gate; destruct (Nat.even k);
    [rewrite Rabs_R1 | rewrite Rabs_R0]; lra.
Qed.

(** ========================================================================= *)
(** 2b. ETA AS THE EVEN-GATED ABEL SERIES                                     *)
(** ========================================================================= *)

Lemma eta_partial_even : forall s m,
  eta_partial s (2 * m) = c_sum (fun j => abel_step_weight (2 * j) s) m.
Proof.
  intros s m; induction m as [| m IH]; [reflexivity |].
  replace (2 * S m)%nat with (S (S (2 * m))) by lia.
  cbn [c_sum]; rewrite <- IH.
  unfold eta_partial, c_sum_from1; cbn [c_sum].
  replace (S (2 * m) - 1)%nat with (2 * m)%nat by lia.
  replace (S (S (2 * m)) - 1)%nat with (S (2 * m)) by lia.
  rewrite pow_1_even, pow_1_odd; unfold abel_step_weight; c_ring_p3.
Qed.

Lemma eta_gated_box_bound : forall a b c d,
  0 < a -> a <= b -> c <= d ->
  exists K : R, 0 <= K /\
  forall n z h, in_box a b c d z -> in_box a b c d (c_add z h) ->
    let w := (ln (INR (S (S n))) * ln (INR (S (S n))) + 1) *
             exp (- (a + 1) * ln (INR (S n))) in
    let fn := fun k u => c_scale (even_gate k) (abel_step_weight k u) in
    let fn' := fun k u => c_scale (even_gate k) (abel_step_weight' k u) in
    c_abs (fn n z) <= K * w /\
    c_abs (fn' n z) <= K * w /\
    c_abs (c_sub (c_sub (fn n (c_add z h)) (fn n z)) (c_mul (fn' n z) h)) <=
      K * w * (c_abs h * c_abs h) /\
    c_abs (c_sub (fn' n (c_add z h)) (fn' n z)) <= K * w * c_abs h.
Proof.
  intros a b c d Ha Hab Hcd.
  destruct (abel_step_weight_box_bound a b c d Ha Hab Hcd) as [K [HK Hbd]].
  exists K; split; [exact HK |].
  intros n z h Hz Hzh w fn fn'.
  destruct (Hbd n z h Hz Hzh) as [B1 [B2 [B3 B4]]].
  repeat split.
  - eapply Rle_trans; [apply gated_abs_le | exact B1].
  - eapply Rle_trans; [apply gated_abs_le | exact B2].
  - replace (c_sub (c_sub (fn n (c_add z h)) (fn n z)) (c_mul (fn' n z) h))
      with (c_scale (even_gate n)
              (c_sub (c_sub (abel_step_weight n (c_add z h)) (abel_step_weight n z))
                     (c_mul (abel_step_weight' n z) h)))
      by (unfold fn, fn'; c_ring_p3).
    eapply Rle_trans; [apply gated_abs_le | exact B3].
  - replace (c_sub (fn' n (c_add z h)) (fn' n z))
      with (c_scale (even_gate n)
              (c_sub (abel_step_weight' n (c_add z h)) (abel_step_weight' n z)))
      by (unfold fn'; c_ring_p3).
    eapply Rle_trans; [apply gated_abs_le | exact B4].
Qed.

Lemma eta_val_re_cauchy : forall s,
  0 < fst s -> Cauchy_crit (fun N => fst (eta_partial s N)).
Proof.
  intros s Hs; destruct (eta_converges_re_pos s Hs) as [E [Hr _]].
  exact (un_cv_implies_cauchy _ _ Hr).
Qed.

Lemma eta_val_im_cauchy : forall s,
  0 < fst s -> Cauchy_crit (fun N => snd (eta_partial s N)).
Proof.
  intros s Hs; destruct (eta_converges_re_pos s Hs) as [E [_ Hi]].
  exact (un_cv_implies_cauchy _ _ Hi).
Qed.

Lemma eta_val'_cauchy_all : forall s,
  0 < fst s ->
  Cauchy_crit (Rsum_nat (fun j => fst (abel_step_weight' (2 * j)%nat s))) /\
  Cauchy_crit (Rsum_nat (fun j => snd (abel_step_weight' (2 * j)%nat s))).
Proof.
  intros [sg t] Hsg; cbn [fst] in Hsg.
  destruct (eta_gated_box_bound (sg / 2) sg t t ltac:(lra) ltac:(lra) ltac:(lra)) as [K [HK Hbox]].
  destruct (ln_pow2_pseries_converges (sg / 2) ltac:(lra)) as [_ [_ Hlog]].
  destruct (Hlog 1 Rlt_0_1) as [Cm [HCm Hlog_bd]].
  assert (Hs_in : in_box (sg / 2) sg t t (sg, t)) by (unfold in_box; cbn [fst snd]; lra).
  set (g' := fun k => c_scale (even_gate k) (abel_step_weight' k (sg, t))).
  assert (Hbd : forall n, c_abs (g' n) <= K * Cm * radial_decay (1 + sg / 2 / 2) n).
  { intro n.
    destruct (Hbox n (sg, t) c_zero Hs_in
                ltac:(unfold c_add, c_zero, in_box; cbn [fst snd]; lra)) as [_ [B2 _]].
    pose proof (Hlog_bd n) as Hlb; rewrite Rmult_assoc.
    eapply Rle_trans; [exact B2 | apply Rmult_le_compat_l; assumption]. }
  assert (HKCm : 0 <= K * Cm) by (apply Rmult_le_pos; assumption).
  assert (Hre : forall m, Rsum_nat (fun j => fst (abel_step_weight' (2 * j)%nat (sg, t))) m =
                          Rsum_nat (fun k => fst (g' k)) (2 * m)).
  { intro m. rewrite <- (proj1 (c_sum_components g' (2 * m))).
    unfold g'; rewrite (gated_sum_even (fun k => abel_step_weight' k (sg, t)) m).
    rewrite (proj1 (c_sum_components _ m)); reflexivity. }
  assert (Him : forall m, Rsum_nat (fun j => snd (abel_step_weight' (2 * j)%nat (sg, t))) m =
                          Rsum_nat (fun k => snd (g' k)) (2 * m)).
  { intro m. rewrite <- (proj2 (c_sum_components g' (2 * m))).
    unfold g'; rewrite (gated_sum_even (fun k => abel_step_weight' k (sg, t)) m).
    rewrite (proj2 (c_sum_components _ m)); reflexivity. }
  split.
  - destruct (Rsum_nat_converges_of_pseries_dom _ (K * Cm) (1 + sg / 2 / 2) HKCm ltac:(lra)
                (fun n => Rle_trans _ _ _ (proj1 (c_abs_components _)) (Hbd n))) as [L HL].
    apply (un_cv_implies_cauchy _ L).
    intros eps Heps; destruct (Un_cv_double _ L HL eps Heps) as [N0 H0].
    exists N0; intros n Hn; rewrite Hre; exact (H0 n Hn).
  - destruct (Rsum_nat_converges_of_pseries_dom _ (K * Cm) (1 + sg / 2 / 2) HKCm ltac:(lra)
                (fun n => Rle_trans _ _ _ (proj1 (proj2 (c_abs_components _))) (Hbd n))) as [L HL].
    apply (un_cv_implies_cauchy _ L).
    intros eps Heps; destruct (Un_cv_double _ L HL eps Heps) as [N0 H0].
    exists N0; intros n Hn; rewrite Him; exact (H0 n Hn).
Qed.

Lemma eta_val'_re_cauchy : forall s,
  0 < fst s -> Cauchy_crit (Rsum_nat (fun j => fst (abel_step_weight' (2 * j)%nat s))).
Proof. intros s Hs; exact (proj1 (eta_val'_cauchy_all s Hs)). Qed.

Lemma eta_val'_im_cauchy : forall s,
  0 < fst s -> Cauchy_crit (Rsum_nat (fun j => snd (abel_step_weight' (2 * j)%nat s))).
Proof. intros s Hs; exact (proj2 (eta_val'_cauchy_all s Hs)). Qed.

Definition eta_val (s : C) : C :=
  match Rlt_le_dec 0 (fst s) with
  | left Hpos =>
      (proj1_sig (R_complete _ (eta_val_re_cauchy s Hpos)),
       proj1_sig (R_complete _ (eta_val_im_cauchy s Hpos)))
  | right _ => c_zero
  end.

Definition eta_val' (s : C) : C :=
  match Rlt_le_dec 0 (fst s) with
  | left Hpos =>
      (proj1_sig (R_complete _ (eta_val'_re_cauchy s Hpos)),
       proj1_sig (R_complete _ (eta_val'_im_cauchy s Hpos)))
  | right _ => c_zero
  end.

Theorem eta_val_spec : forall s,
  0 < fst s -> c_lim (eta_partial s) (eta_val s).
Proof.
  intros s Hs; unfold eta_val.
  destruct (Rlt_le_dec 0 (fst s)) as [Hp |]; [| exfalso; lra].
  destruct (R_complete _ (eta_val_re_cauchy s Hp)) as [Er HEr],
           (R_complete _ (eta_val_im_cauchy s Hp)) as [Ei HEi]; cbn [proj1_sig].
  split; cbn [fst snd]; assumption.
Qed.

Lemma eta_val'_spec : forall s,
  0 < fst s ->
  c_lim (fun m => c_sum (fun j => abel_step_weight' (2 * j)%nat s) m) (eta_val' s).
Proof.
  intros s Hs; unfold eta_val'.
  destruct (Rlt_le_dec 0 (fst s)) as [Hp |]; [| exfalso; lra].
  destruct (R_complete _ (eta_val'_re_cauchy s Hp)) as [Er HEr],
           (R_complete _ (eta_val'_im_cauchy s Hp)) as [Ei HEi]; cbn [proj1_sig].
  split; cbn [fst snd]; intros eps Heps;
    [destruct (HEr eps Heps) as [N HN] | destruct (HEi eps Heps) as [N HN]];
    exists N; intros n Hn;
    [rewrite (proj1 (c_sum_components _ n)) | rewrite (proj2 (c_sum_components _ n))];
    exact (HN n Hn).
Qed.

Theorem eta_val_hol_re_pos : is_hol_halfplane 0 eta_val eta_val'.
Proof.
  intros a b c d Ha Hab Hcd.
  destruct (eta_gated_box_bound a b c d Ha Hab Hcd) as [K [HK Hbox]].
  destruct (ln_pow2_pseries_converges a Ha) as [S_lim [HS_lim _]].
  set (w := fun k => (ln (INR (S (S k))) * ln (INR (S (S k))) + 1) *
                     exp (- (a + 1) * ln (INR (S k)))).
  set (M := fun k => K * w k).
  apply (hol_box_series_limit
           (fun k u => c_scale (even_gate k) (abel_step_weight k u))
           (fun k u => c_scale (even_gate k) (abel_step_weight' k u))
           eta_val eta_val' M (K * S_lim) a b c d).
  - intro k; unfold M, w; apply Rmult_le_pos; [exact HK |].
    apply Rmult_le_pos; [nra | left; apply exp_pos].
  - assert (Hsc : forall N, Rsum_nat M N = K * Rsum_nat w N)
      by (clear; induction N as [| k IH]; cbn [Rsum_nat]; [ring | rewrite IH; unfold M; ring]).
    assert (Hcv : Un_cv (fun N => K * Rsum_nat w N) (K * S_lim))
      by (apply (CV_mult (fun _ => K) (Rsum_nat w) K S_lim);
          [intros eps Heps; exists O; intros n _; unfold R_dist;
           rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; exact Heps
          | exact HS_lim]).
    intros eps Heps; destruct (Hcv eps Heps) as [N HN]; exists N; intros n Hn.
    rewrite Hsc; exact (HN n Hn).
  - intros k z Hz.
    destruct (Hbox k z c_zero Hz
                ltac:(destruct z; unfold c_add, c_zero, in_box in *; cbn [fst snd] in *; lra))
      as [B1 [B2 _]].
    split; assumption.
  - intros k z h Hz Hzh.
    destruct (Hbox k z h Hz Hzh) as [_ [_ [B3 B4]]].
    split; assumption.
  - intros z [[Hza _] _]. assert (Hzpos : 0 < fst z) by lra.
    split.
    + apply (gated_sum_lim (fun k => abel_step_weight k z)).
      apply (c_lim_ext (fun m => eta_partial z (2 * m))); [intro m; apply eta_partial_even |].
      destruct (eta_val_spec z Hzpos) as [Hr Hi]; split;
        [exact (Un_cv_double _ _ Hr) | exact (Un_cv_double _ _ Hi)].
    + apply (gated_sum_lim (fun k => abel_step_weight' k z)).
      exact (eta_val'_spec z Hzpos).
Qed.

(** ========================================================================= *)
(** 2c. ANALYTIC CONTINUATION IDENTITY ON Re(s) > 0                           *)
(** ========================================================================= *)

Lemma eta_factor_hol : forall sig0,
  is_hol_halfplane sig0 eta_factor
    (fun s => c_sub c_zero (c_scale 2 (c_scale (- ln (INR 2)) (nat_cpow_neg 2 s)))).
Proof.
  intro sig0.
  exact (hol_halfplane_sub sig0 (fun _ => c_one) (fun _ => c_zero)
           (fun s => c_scale 2 (nat_cpow_neg 2 s))
           (fun s => c_scale 2 (c_scale (- ln (INR 2)) (nat_cpow_neg 2 s)))
           (hol_halfplane_const sig0 c_one)
           (hol_halfplane_scale sig0 2 _ _ (hol_halfplane_nat_cpow_neg sig0 2 ltac:(lia)))).
Qed.

Theorem Z_star_eta_relation : forall s,
  0 < fst s ->
  c_mul (eta_factor s) (Z_star s) = c_mul (c_sub s c_one) (eta_val s).
Proof.
  pose proof (hol_halfplane_sub 0 _ _ _ _
                (hol_halfplane_mul 0 _ _ _ _ (eta_factor_hol 0) Z_star_hol_re_pos)
                (hol_halfplane_mul 0 _ _ _ _
                   (hol_halfplane_sub 0 (fun z => z) (fun _ => c_one) (fun _ => c_one)
                      (fun _ => c_zero) (hol_halfplane_id 0) (hol_halfplane_const 0 c_one))
                   eta_val_hol_re_pos)) as Hhol.
  pose proof (holomorphic_identity_halfplane 0 1 _ _ Rlt_0_1 Hhol) as Hid.
  cbn beta in Hid.
  assert (Hgt1 : forall z : R * R, 1 < fst z ->
    c_sub (c_mul (eta_factor z) (Z_star z)) (c_mul (c_sub z c_one) (eta_val z)) = c_zero).
  { intros z Hz.
    destruct (zeta_converges_re_gt_1 z Hz) as [Zv HZ].
    rewrite (Z_star_eq_re_gt_1 z Zv Hz HZ).
    rewrite (eta_zeta_lim_gt_1 z Zv (eta_val z) HZ (eta_val_spec z ltac:(lra))).
    c_ring_p3. }
  intros s Hs. pose proof (Hid Hgt1 s Hs) as H0.
  set (X := c_mul (eta_factor s) (Z_star s)) in *.
  set (Y := c_mul (c_sub s c_one) (eta_val s)) in *.
  apply injective_projections;
    [pose proof (f_equal fst H0) as E | pose proof (f_equal snd H0) as E];
    unfold c_sub, c_zero in E; cbn [fst snd] in E; lra.
Qed.
