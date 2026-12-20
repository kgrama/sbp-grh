(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N10_PhaseOscillationLine.v — The 1D Mirrored Phase Oscillation Line.
    Composes the 1D mirrored radial decay line (`N09_RadialDecayLine`),
    the 1D phase circle (`N03_PhaseCircleLine`), and the 1D sign-mirror
    alternation `(-1)^k` (`N01_SignMirrorLine`) on the continuous mirrored
    number line (`N05_ContinuousLine.u_not_sign`):

      1. Phase-Mirror Symmetries (`t |-> -t`):
         - `phase_osc_cos_even_mirror`: `phase_osc_cos sg (-t) u = phase_osc_cos sg t u`
         - `phase_osc_sin_odd_mirror`:  `phase_osc_sin sg (-t) u = - phase_osc_sin sg t u`

      2. Mean Value Theorem Pairwise Difference Bound:
         - `phase_osc_pair_diff_bound`:
             `|f(a) - f(a + 1)| <= (sg + |t|) * exp (- (sg + 1) * ln a)`
             lifting convergence from `0 < sg` to `sg + 1 > 1` via `N09.radial_decay_step_bound`.

      3. Universal Alternating Pairwise Convergence (`0 < sg`, ANY `t : R`):
         - `alternating_pair_converges`: general 1D alternating convergence
           from pairwise p-series dominance (`N09.Rsum_nat_converges_of_pseries_dom`)
           and tail vanishing (`N09.radial_decay_cv_0`).
         - `alternating_phase_cos_converges` & `alternating_phase_sin_converges`
         - `alternating_phase_strip_mirror_converges`:
             for `0 < sg < 1`, both `sg` AND its mirror `u_not_sign sg = 1 - sg`
             converge on both `cos` and `sin` channels for ALL `t : R`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Reals Lra Lia Rseries SeqProp MVT.
From SBP Require Import N01_SignMirrorLine N03_PhaseCircleLine
                        N05_ContinuousLine N09_RadialDecayLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. PHASE-OSCILLATION CHANNELS & PHASE-MIRROR SYMMETRIES                   *)
(** ========================================================================= *)

Definition phase_osc_cos (sg t u : R) : R :=
  exp (- sg * ln u) * cos (- t * ln u).

Definition phase_osc_sin (sg t u : R) : R :=
  exp (- sg * ln u) * sin (- t * ln u).

Theorem phase_osc_cos_even_mirror : forall sg t u,
  phase_osc_cos sg (- t) u = phase_osc_cos sg t u.
Proof.
  intros sg t u. unfold phase_osc_cos.
  replace (- - t * ln u) with (- (- t * ln u)) by ring.
  rewrite cos_neg. reflexivity.
Qed.

Theorem phase_osc_sin_odd_mirror : forall sg t u,
  phase_osc_sin sg (- t) u = - phase_osc_sin sg t u.
Proof.
  intros sg t u. unfold phase_osc_sin.
  replace (- - t * ln u) with (- (- t * ln u)) by ring.
  rewrite sin_neg. ring.
Qed.

Lemma phase_osc_cos_bound : forall sg t k,
  Rabs (phase_osc_cos sg t (INR (S k))) <= radial_decay sg k.
Proof.
  intros sg t k. unfold phase_osc_cos, radial_decay.
  rewrite Rabs_mult, (Rabs_pos_eq (exp _)) by (left; apply exp_pos).
  pose proof (COS_bound (- t * ln (INR (S k)))).
  assert (Hc : Rabs (cos (- t * ln (INR (S k)))) <= 1) by (apply Rabs_le; lra).
  pose proof (exp_pos (- sg * ln (INR (S k)))). nra.
Qed.

Lemma phase_osc_sin_bound : forall sg t k,
  Rabs (phase_osc_sin sg t (INR (S k))) <= radial_decay sg k.
Proof.
  intros sg t k. unfold phase_osc_sin, radial_decay.
  rewrite Rabs_mult, (Rabs_pos_eq (exp _)) by (left; apply exp_pos).
  pose proof (SIN_bound (- t * ln (INR (S k)))).
  assert (Hs : Rabs (sin (- t * ln (INR (S k)))) <= 1) by (apply Rabs_le; lra).
  pose proof (exp_pos (- sg * ln (INR (S k)))). nra.
Qed.

(** ========================================================================= *)
(** 2. MVT PAIRWISE DIFFERENCE BOUND (LIFTING `sg` TO `sg + 1 > 1`)           *)
(** ========================================================================= *)

Lemma phase_osc_pair_diff_bound : forall sg t a,
  0 < sg -> 1 <= a ->
  Rabs (phase_osc_cos sg t a - phase_osc_cos sg t (a + 1)) <=
    (sg + Rabs t) * exp (- (sg + 1) * ln a) /\
  Rabs (phase_osc_sin sg t a - phase_osc_sin sg t (a + 1)) <=
    (sg + Rabs t) * exp (- (sg + 1) * ln a).
Proof.
  intros sg t a Hsg Ha.
  set (re_f := phase_osc_cos sg t).
  set (im_f := phase_osc_sin sg t).
  set (re_d := fun u => exp (- sg * ln u) * (- sg / u * cos (- t * ln u) + t / u * sin (- t * ln u))).
  set (im_d := fun u => exp (- sg * ln u) * (- sg / u * sin (- t * ln u) - t / u * cos (- t * ln u))).
  assert (Hre_deriv : forall c, a <= c <= a + 1 -> derivable_pt_lim re_f c (re_d c)).
  { intros c [Hc1 Hc2].
    assert (Hc : 0 < c) by lra.
    unfold re_f, phase_osc_cos, re_d.
    assert (Hln : derivable_pt_lim ln c (/ c)) by (apply derivable_pt_lim_ln; exact Hc).
    assert (H1 : derivable_pt_lim (fun u => - sg * ln u) c (- sg * / c))
      by (apply derivable_pt_lim_scal; exact Hln).
    assert (H2 : derivable_pt_lim (fun u => exp (- sg * ln u)) c (exp (- sg * ln c) * (- sg * / c))).
    { apply (derivable_pt_lim_comp (fun u => - sg * ln u) exp c (- sg * / c) (exp (- sg * ln c)));
        [exact H1 | apply derivable_pt_lim_exp]. }
    assert (H3 : derivable_pt_lim (fun u => - t * ln u) c (- t * / c))
      by (apply derivable_pt_lim_scal; exact Hln).
    assert (H4 : derivable_pt_lim (fun u => cos (- t * ln u)) c (- sin (- t * ln c) * (- t * / c))).
    { apply (derivable_pt_lim_comp (fun u => - t * ln u) cos c (- t * / c) (- sin (- t * ln c)));
        [exact H3 | apply derivable_pt_lim_cos]. }
    replace (exp (- sg * ln c) * (- sg / c * cos (- t * ln c) + t / c * sin (- t * ln c)))
      with (exp (- sg * ln c) * (- sg * / c) * cos (- t * ln c) +
            exp (- sg * ln c) * (- sin (- t * ln c) * (- t * / c))) by (field; lra).
    exact (derivable_pt_lim_mult (fun u => exp (- sg * ln u)) (fun u => cos (- t * ln u)) c _ _ H2 H4). }
  assert (Him_deriv : forall c, a <= c <= a + 1 -> derivable_pt_lim im_f c (im_d c)).
  { intros c [Hc1 Hc2].
    assert (Hc : 0 < c) by lra.
    unfold im_f, phase_osc_sin, im_d.
    assert (Hln : derivable_pt_lim ln c (/ c)) by (apply derivable_pt_lim_ln; exact Hc).
    assert (H1 : derivable_pt_lim (fun u => - sg * ln u) c (- sg * / c))
      by (apply derivable_pt_lim_scal; exact Hln).
    assert (H2 : derivable_pt_lim (fun u => exp (- sg * ln u)) c (exp (- sg * ln c) * (- sg * / c))).
    { apply (derivable_pt_lim_comp (fun u => - sg * ln u) exp c (- sg * / c) (exp (- sg * ln c)));
        [exact H1 | apply derivable_pt_lim_exp]. }
    assert (H3 : derivable_pt_lim (fun u => - t * ln u) c (- t * / c))
      by (apply derivable_pt_lim_scal; exact Hln).
    assert (H4 : derivable_pt_lim (fun u => sin (- t * ln u)) c (cos (- t * ln c) * (- t * / c))).
    { apply (derivable_pt_lim_comp (fun u => - t * ln u) sin c (- t * / c) (cos (- t * ln c)));
        [exact H3 | apply derivable_pt_lim_sin]. }
    replace (exp (- sg * ln c) * (- sg / c * sin (- t * ln c) - t / c * cos (- t * ln c)))
      with (exp (- sg * ln c) * (- sg * / c) * sin (- t * ln c) +
            exp (- sg * ln c) * (cos (- t * ln c) * (- t * / c))) by (field; lra).
    exact (derivable_pt_lim_mult (fun u => exp (- sg * ln u)) (fun u => sin (- t * ln u)) c _ _ H2 H4). }
  split.
  - destruct (MVT_cor2 re_f re_d a (a + 1) ltac:(lra) Hre_deriv) as [c [Hmv [Hc1 Hc2]]].
    change (Rabs (re_f a - re_f (a + 1)) <= (sg + Rabs t) * exp (- (sg + 1) * ln a)).
    rewrite Rabs_minus_sym, Hmv.
    replace (a + 1 - a) with 1 by ring. rewrite Rmult_1_r.
    unfold re_d. rewrite Rabs_mult, (Rabs_pos_eq (exp _)) by (left; apply exp_pos).
    apply Rle_trans with (exp (- sg * ln c) * ((sg + Rabs t) / c)).
    + apply Rmult_le_compat_l; [left; apply exp_pos |].
      apply Rle_trans with (Rabs (- sg / c * cos (- t * ln c)) + Rabs (t / c * sin (- t * ln c)));
        [apply Rabs_triang |].
      rewrite !Rabs_mult. unfold Rdiv. rewrite !Rabs_mult, Rabs_Ropp, !Rabs_inv,
        (Rabs_pos_eq sg), (Rabs_pos_eq c) by lra.
      pose proof (COS_bound (- t * ln c)) as Hcb.
      pose proof (SIN_bound (- t * ln c)) as Hsb.
      assert (Hca : Rabs (cos (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Hsa : Rabs (sin (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Hic : 0 < / c) by (apply Rinv_0_lt_compat; lra).
      pose proof (Rabs_pos t).
      assert (Hsgc : 0 <= sg * / c) by nra.
      assert (Htc : 0 <= Rabs t * / c) by nra.
      nra.
    + replace (exp (- sg * ln c) * ((sg + Rabs t) / c))
        with ((sg + Rabs t) * (exp (- sg * ln c) / c)) by (field; lra).
      apply Rmult_le_compat_l; [pose proof (Rabs_pos t); lra | apply radial_decay_step_bound; lra].
  - destruct (MVT_cor2 im_f im_d a (a + 1) ltac:(lra) Him_deriv) as [c [Hmv [Hc1 Hc2]]].
    change (Rabs (im_f a - im_f (a + 1)) <= (sg + Rabs t) * exp (- (sg + 1) * ln a)).
    rewrite Rabs_minus_sym, Hmv.
    replace (a + 1 - a) with 1 by ring. rewrite Rmult_1_r.
    unfold im_d. rewrite Rabs_mult, (Rabs_pos_eq (exp _)) by (left; apply exp_pos).
    apply Rle_trans with (exp (- sg * ln c) * ((sg + Rabs t) / c)).
    + apply Rmult_le_compat_l; [left; apply exp_pos |].
      unfold Rminus.
      apply Rle_trans with (Rabs (- sg / c * sin (- t * ln c)) + Rabs (- (t / c * cos (- t * ln c))));
        [apply Rabs_triang |].
      rewrite Rabs_Ropp, !Rabs_mult. unfold Rdiv. rewrite !Rabs_mult, Rabs_Ropp, !Rabs_inv,
        (Rabs_pos_eq sg), (Rabs_pos_eq c) by lra.
      pose proof (COS_bound (- t * ln c)) as Hcb.
      pose proof (SIN_bound (- t * ln c)) as Hsb.
      assert (Hca : Rabs (cos (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Hsa : Rabs (sin (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Hic : 0 < / c) by (apply Rinv_0_lt_compat; lra).
      pose proof (Rabs_pos t).
      assert (Hsgc : 0 <= sg * / c) by nra.
      assert (Htc : 0 <= Rabs t * / c) by nra.
      nra.
    + replace (exp (- sg * ln c) * ((sg + Rabs t) / c))
        with ((sg + Rabs t) * (exp (- sg * ln c) / c)) by (field; lra).
      apply Rmult_le_compat_l; [pose proof (Rabs_pos t); lra | apply radial_decay_step_bound; lra].
Qed.

(** ========================================================================= *)
(** 3. ALTERNATING PAIRWISE CONVERGENCE ON `0 < sg` & MIRRORED STRIP          *)
(** ========================================================================= *)

Lemma pow_neg1_even : forall m : nat, pow (-1) (2 * m)%nat = 1.
Proof.
  induction m as [| k IH].
  - reflexivity.
  - replace (2 * S k)%nat with (S (S (2 * k))) by lia.
    cbn [pow]. rewrite IH. ring.
Qed.

Lemma pow_neg1_odd : forall m : nat, pow (-1) (S (2 * m))%nat = -1.
Proof.
  intros m. cbn [pow]. rewrite pow_neg1_even. ring.
Qed.

(** General 1D alternating convergence via pairwise grouping:
    even partial sums collapse to a p-series-dominated sum of pairs,
    and odd partial sums differ by one vanishing tail term. *)
Theorem alternating_pair_converges : forall (f : nat -> R) B sg,
  0 <= B -> 0 < sg ->
  (forall k, Rabs (f k) <= radial_decay sg k) ->
  (forall m, Rabs (f (2 * m)%nat - f (S (2 * m))) <= B * radial_decay (sg + 1) m) ->
  exists L : R, Un_cv (Rsum_nat (fun k => pow (-1) k * f k)) L.
Proof.
  intros f B sg HB Hsg Hterm Hpair.
  set (alt := fun k => pow (-1) k * f k).
  set (pr  := fun m => f (2 * m)%nat - f (S (2 * m))).
  assert (Heven : forall M, Rsum_nat alt (2 * M)%nat = Rsum_nat pr M).
  { induction M as [| m IH].
    - reflexivity.
    - replace (2 * S m)%nat with (S (S (2 * m))) by lia.
      cbn [Rsum_nat]. rewrite IH. unfold alt, pr.
      rewrite pow_neg1_even, pow_neg1_odd. ring. }
  destruct (Rsum_nat_converges_of_pseries_dom pr B (sg + 1) HB ltac:(lra) Hpair) as [L HL].
  pose proof (radial_decay_cv_0 sg Hsg) as H0.
  exists L. intros eps Heps.
  destruct (HL (eps / 2) ltac:(lra)) as [N1 HN1].
  destruct (H0 (eps / 2) ltac:(lra)) as [N2 HN2].
  exists (Nat.max (2 * N1) (N2 + 1)). intros n Hn.
  destruct (Nat.even n) eqn:Hev.
  - destruct (proj1 (Nat.even_spec n) Hev) as [m Hm]. subst n.
    rewrite Heven.
    assert (Hm1 : (N1 <= m)%nat) by lia.
    pose proof (HN1 m Hm1) as H1. unfold R_dist in *. lra.
  - assert (Hodd : Nat.odd n = true) by (rewrite <- Nat.negb_even, Hev; reflexivity).
    destruct (proj1 (Nat.odd_spec n) Hodd) as [m Hm]. subst n.
    replace (2 * m + 1)%nat with (S (2 * m)) by lia.
    cbn [Rsum_nat]. rewrite Heven.
    assert (Hm1 : (N1 <= m)%nat) by lia.
    assert (Hm2 : (N2 <= 2 * m)%nat) by lia.
    pose proof (HN1 m Hm1) as H1.
    pose proof (HN2 (2 * m)%nat Hm2) as H2.
    unfold R_dist in *.
    rewrite Rminus_0_r, (Rabs_pos_eq (radial_decay sg (2 * m)%nat)) in H2
      by apply radial_decay_nonneg.
    unfold alt. rewrite pow_neg1_even, Rmult_1_l.
    replace (Rsum_nat pr m + f (2 * m)%nat - L)
      with ((Rsum_nat pr m - L) + f (2 * m)%nat) by ring.
    apply Rle_lt_trans with (Rabs (Rsum_nat pr m - L) + Rabs (f (2 * m)%nat));
      [apply Rabs_triang |].
    pose proof (Hterm (2 * m)%nat). lra.
Qed.

Lemma radial_decay_2m_le : forall sg m,
  0 < sg -> radial_decay (sg + 1) (2 * m)%nat <= radial_decay (sg + 1) m.
Proof.
  intros sg m Hsg. unfold radial_decay.
  assert (Hge : INR (S m) <= INR (S (2 * m))) by (apply le_INR; lia).
  assert (Hpos : 0 < INR (S m)) by (apply lt_0_INR; lia).
  assert (Hln : ln (INR (S m)) <= ln (INR (S (2 * m)))).
  { destruct Hge as [Hlt | ->]; [left; apply ln_increasing; assumption | right; reflexivity]. }
  assert (He : - (sg + 1) * ln (INR (S (2 * m))) <= - (sg + 1) * ln (INR (S m))) by nra.
  destruct He as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
Qed.

(** Full 1D cosine-channel alternating convergence for ALL `0 < sg` and ALL `t : R`. *)
Theorem alternating_phase_cos_converges : forall sg t,
  0 < sg ->
  exists L : R, Un_cv (Rsum_nat (fun k => pow (-1) k * phase_osc_cos sg t (INR (S k)))) L.
Proof.
  intros sg t Hsg.
  apply alternating_pair_converges with (sg + Rabs t) sg;
    [pose proof (Rabs_pos t); lra | exact Hsg | apply phase_osc_cos_bound |].
  intros m.
  assert (H1 : 1 <= INR (S (2 * m))) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  pose proof (proj1 (phase_osc_pair_diff_bound sg t (INR (S (2 * m))) Hsg H1)) as Hbd.
  replace (INR (S (2 * m)) + 1) with (INR (S (S (2 * m)))) in Hbd by (rewrite S_INR; ring).
  apply Rle_trans with ((sg + Rabs t) * radial_decay (sg + 1) (2 * m)%nat); [exact Hbd |].
  apply Rmult_le_compat_l; [pose proof (Rabs_pos t); lra | apply radial_decay_2m_le; exact Hsg].
Qed.

(** Full 1D sine-channel alternating convergence for ALL `0 < sg` and ALL `t : R`. *)
Theorem alternating_phase_sin_converges : forall sg t,
  0 < sg ->
  exists L : R, Un_cv (Rsum_nat (fun k => pow (-1) k * phase_osc_sin sg t (INR (S k)))) L.
Proof.
  intros sg t Hsg.
  apply alternating_pair_converges with (sg + Rabs t) sg;
    [pose proof (Rabs_pos t); lra | exact Hsg | apply phase_osc_sin_bound |].
  intros m.
  assert (H1 : 1 <= INR (S (2 * m))) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  pose proof (proj2 (phase_osc_pair_diff_bound sg t (INR (S (2 * m))) Hsg H1)) as Hbd.
  replace (INR (S (2 * m)) + 1) with (INR (S (S (2 * m)))) in Hbd by (rewrite S_INR; ring).
  apply Rle_trans with ((sg + Rabs t) * radial_decay (sg + 1) (2 * m)%nat); [exact Hbd |].
  apply Rmult_le_compat_l; [pose proof (Rabs_pos t); lra | apply radial_decay_2m_le; exact Hsg].
Qed.

(** Throughout the mirrored strip `0 < sg < 1`, BOTH `sg` and its mirror
    `u_not_sign sg = 1 - sg` converge on both `cos` and `sin` channels for ALL `t : R`. *)
Corollary alternating_phase_strip_mirror_converges : forall sg t,
  0 < sg < 1 ->
  (exists L1, Un_cv (Rsum_nat (fun k => pow (-1) k * phase_osc_cos sg t (INR (S k)))) L1) /\
  (exists L2, Un_cv (Rsum_nat (fun k => pow (-1) k * phase_osc_sin sg t (INR (S k)))) L2) /\
  (exists L3, Un_cv (Rsum_nat (fun k => pow (-1) k * phase_osc_cos (u_not_sign sg) t (INR (S k)))) L3) /\
  (exists L4, Un_cv (Rsum_nat (fun k => pow (-1) k * phase_osc_sin (u_not_sign sg) t (INR (S k)))) L4).
Proof.
  intros sg t Hstrip.
  pose proof (proj1 (mirrored_strip_invariance sg) Hstrip) as Hmir.
  repeat split;
    [apply alternating_phase_cos_converges | apply alternating_phase_sin_converges
    | apply alternating_phase_cos_converges | apply alternating_phase_sin_converges]; lra.
Qed.
