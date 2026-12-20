(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85l2b_GammaNonzeroBridge.v — Convergence euler_gamma_val (S n) s -> Gamma(s)
    and Non-Vanishing of Complex Gamma(s) for Re(s) > 0.

    Continuation of [P85l2a_GammaStripBounds] (Section 4 of P85l2_GammaNonzero).
    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp MVT RiemannInt.
From SBP Require Import N09_RadialDecayLine P85f_ComplexDirichlet
                        P85g1_RiemannCalculus P85g3_ImproperPosIntegral
                        P85l1_GammaIntegral P85l2a_GammaStripBounds.

Open Scope R_scope.

(** ========================================================================= *)
(** 4. CONVERGENCE euler_gamma_val (S n) s -> Gamma(s) & NON-VANISHING        *)
(** ========================================================================= *)

Lemma ln_1_minus_lower : forall u,
  0 <= u <= 1 / 2 -> - u - u * u <= ln (1 - u).
Proof.
  intros u [Hu0 Hu1].
  destruct Hu0 as [Hlt | <-]; [| rewrite Rminus_0_r, ln_1; lra].
  set (h := fun t => ln (1 - t) + t + t * t).
  assert (Hdh : forall t, 0 <= t <= u -> derivable_pt_lim h t (- / (1 - t) + 1 + 2 * t)).
  { intros t Ht.
    assert (H1 : derivable_pt_lim (fun y => 1 - y) t (- 1)).
    { intros eps Heps; exists (mkposreal 1 ltac:(lra)); intros d Hd _.
      replace ((1 - (t + d) - (1 - t)) / d - - 1) with 0 by (field; exact Hd); rewrite Rabs_R0; exact Heps. }
    assert (Hln : derivable_pt_lim (fun y => ln (1 - y)) t (/ (1 - t) * (- 1)))
      by (apply (derivable_pt_lim_comp (fun y => 1 - y) ln t (- 1) (/ (1 - t)) H1 (derivable_pt_lim_ln (1 - t) ltac:(lra)))).
    assert (Hsq : derivable_pt_lim (fun y => y * y) t (1 * t + t * 1))
      by (apply derivable_pt_lim_mult; apply derivable_pt_lim_id).
    replace (- / (1 - t) + 1 + 2 * t) with ((/ (1 - t) * (- 1) + 1) + (1 * t + t * 1)) by ring.
    apply derivable_pt_lim_plus; [apply derivable_pt_lim_plus; [exact Hln | apply derivable_pt_lim_id] | exact Hsq]. }
  destruct (MVT_cor2 h (fun t => - / (1 - t) + 1 + 2 * t) 0 u Hlt Hdh) as [c [Hmv [Hc0 Hc1]]].
  assert (Hd_nn : 0 <= - / (1 - c) + 1 + 2 * c).
  { replace (- / (1 - c) + 1 + 2 * c) with ((c * (1 - 2 * c)) / (1 - c)) by (field; lra).
    unfold Rdiv. assert (Hi : 0 < / (1 - c)) by (apply Rinv_0_lt_compat; lra).
    assert (Hnum : 0 <= c * (1 - 2 * c)) by nra. nra. }
  unfold h in Hmv. rewrite Rminus_0_r, ln_1 in Hmv. nra.
Qed.

Lemma pow_1_minus_bounds : forall n t,
  (1 <= n)%nat -> 0 <= t <= INR n ->
  0 <= pow (1 - t / INR n) n <= exp (- t).
Proof.
  intros n t Hn [Ht0 Htn].
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  assert (H1m : 0 <= 1 - t / INR n).
  { apply Rmult_le_reg_r with (INR n); [exact HnR |].
    replace ((1 - t / INR n) * INR n) with (INR n - t) by (field; lra). lra. }
  split; [apply pow_le; exact H1m |].
  assert (Hbase : 1 - t / INR n <= exp (- (t / INR n))).
  { destruct (Req_dec (t / INR n) 0) as [Heq | Hne];
      [rewrite Heq, Ropp_0, exp_0; lra | pose proof (exp_ineq1 (- (t / INR n)) ltac:(lra)); lra]. }
  assert (Hpow_exp : forall k u, 0 <= u -> u <= exp (- (t / INR n)) ->
    pow u k <= exp (- INR k * (t / INR n))).
  { intros k u Hu0 Hub. induction k as [| j IH]; cbn [pow].
    - cbn [INR]. rewrite Ropp_0, Rmult_0_l, exp_0. lra.
    - rewrite S_INR.
      replace (- (INR j + 1) * (t / INR n)) with (- (t / INR n) + - INR j * (t / INR n)) by ring.
      rewrite exp_plus.
      assert (Hp : 0 <= pow u j) by (apply pow_le; exact Hu0).
      pose proof (exp_pos (- (t / INR n))).
      apply Rle_trans with (u * exp (- INR j * (t / INR n))); [nra | nra]. }
  pose proof (Hpow_exp n (1 - t / INR n) H1m Hbase) as Hpe.
  replace (- INR n * (t / INR n)) with (- t) in Hpe by (field; lra).
  exact Hpe.
Qed.

Lemma exp_minus_pow_bound_half : forall n t,
  (1 <= n)%nat -> 0 <= t <= INR n / 2 ->
  0 <= exp (- t) - pow (1 - t / INR n) n <= (t * t / INR n) * exp (- t).
Proof.
  intros n t Hn [Ht0 Htn].
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  assert (Htn' : t <= INR n) by lra.
  pose proof (pow_1_minus_bounds n t Hn (conj Ht0 Htn')) as [_ Hup].
  split; [lra |].
  assert (Hu : 0 <= t / INR n <= 1 / 2).
  { split; [unfold Rdiv; pose proof (Rinv_0_lt_compat _ HnR); nra |].
    apply Rmult_le_reg_r with (INR n); [exact HnR |].
    replace (t / INR n * INR n) with t by (field; lra). lra. }
  pose proof (ln_1_minus_lower (t / INR n) Hu) as Hln.
  assert (H1m_pos : 0 < 1 - t / INR n) by lra.
  assert (Hpow_eq : pow (1 - t / INR n) n = exp (INR n * ln (1 - t / INR n))).
  { induction n as [| k IH]; [lia |].
    destruct k as [| k'].
    - cbn [pow INR]. rewrite Rmult_1_r, Rmult_1_l, exp_ln by exact H1m_pos. reflexivity.
    - clear Htn Hup Hu Hln.
      assert (Hpow_gen : forall m y, 0 < y -> pow y m = exp (INR m * ln y)).
      { intros m y Hy. induction m as [| j IHj]; cbn [pow].
        - rewrite Rmult_0_l, exp_0. reflexivity.
        - rewrite S_INR, IHj, Rmult_plus_distr_r, Rmult_1_l, exp_plus, exp_ln by exact Hy. ring. }
      apply Hpow_gen; exact H1m_pos. }
  rewrite Hpow_eq.
  assert (Hexp_lo : exp (- t) * exp (- (t * t / INR n)) <= exp (INR n * ln (1 - t / INR n))).
  { rewrite <- exp_plus.
    assert (Harg : - t + - (t * t / INR n) <= INR n * ln (1 - t / INR n)).
    { replace (- t + - (t * t / INR n)) with (INR n * (- (t / INR n) - (t / INR n) * (t / INR n))) by (field; lra).
      nra. }
    destruct Harg as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  assert (He_lo : 1 - t * t / INR n <= exp (- (t * t / INR n))).
  { destruct (Req_dec (t * t / INR n) 0) as [Heq | Hne];
      [rewrite Heq, Ropp_0, exp_0; lra | pose proof (exp_ineq1 (- (t * t / INR n)) ltac:(lra)); lra]. }
  pose proof (exp_pos (- t)).
  assert (Hmul : exp (- t) * (1 - t * t / INR n) <= exp (- t) * exp (- (t * t / INR n))) by nra.
  lra.
Qed.

(** Main convergence: `euler_gamma_val (S n) s -> Gamma(s)` for all `0 < Re(s)`. *)
Theorem gamma_nonzero : forall s G,
  0 < fst s ->
  c_improper_int_pos (gamma_integrand s) G ->
  G <> c_zero.
Proof.
  intros [x y] [Gr Gi] Hx [HGre HGim]; cbn [fst snd] in Hx, HGre, HGim.
  (* Positive real Gamma integrals for domination: Gamma(x) and Gamma(x + 2) *)
  destruct (gamma_val_sig (x, 0) Hx) as [[Gx Gxi] [HGx _]].
  destruct (gamma_val_sig (x + 2, 0) ltac:(simpl; lra)) as [[Gx2 Gx2i] [HGx2 _]].
  simpl in HGx, HGx2.
  assert (HGx_eq : improper_int_pos (fun t => exp (- t) * exp ((x - 1) * ln t)) Gx).
  { apply (improper_int_pos_ext (fun t => fst (gamma_integrand (x, 0) t)) _ Gx); [| | | exact HGx].
    - intros t Ht. unfold gamma_integrand, c_scale; rewrite r_cpow_cartesian; cbn [fst snd].
      rewrite Rmult_0_l, cos_0, Rmult_1_r.
      replace ((x - 1) * ln t) with (x * ln t + - ln t) by ring.
      rewrite exp_plus, (exp_Ropp (ln t)), exp_ln by exact Ht. field; lra.
    - intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; apply continuity_pt_mult;
        [apply (continuity_pt_comp Ropp exp t); [apply derivable_continuous_pt; exists (- 1); intros eps Heps; exists (mkposreal 1 ltac:(lra)); intros h Hh _; replace ((- (t + h) - - t) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps | apply derivable_continuous_pt; exists (exp (- t)); apply derivable_pt_lim_exp]
        | apply (continuity_pt_comp (fun u => (x - 1) * ln u) exp t); [apply continuity_pt_scal; apply continuity_pt_ln_pos; lra | apply derivable_continuous_pt; exists (exp ((x - 1) * ln t)); apply derivable_pt_lim_exp]]].
    - intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros t Ht; apply continuity_pt_mult;
        [apply (continuity_pt_comp Ropp exp t); [apply derivable_continuous_pt; exists (- 1); intros eps Heps; exists (mkposreal 1 ltac:(lra)); intros h Hh _; replace ((- (t + h) - - t) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps | apply derivable_continuous_pt; exists (exp (- t)); apply derivable_pt_lim_exp]
        | apply (continuity_pt_comp (fun u => (x - 1) * ln u) exp t); [apply continuity_pt_scal; apply continuity_pt_ln_pos; lra | apply derivable_continuous_pt; exists (exp ((x - 1) * ln t)); apply derivable_pt_lim_exp]]]. }
  assert (HGx2_eq : improper_int_pos (fun t => exp (- t) * exp ((x + 1) * ln t)) Gx2).
  { apply (improper_int_pos_ext (fun t => fst (gamma_integrand (x + 2, 0) t)) _ Gx2); [| | | exact HGx2].
    - intros t Ht. unfold gamma_integrand, c_scale; rewrite r_cpow_cartesian; cbn [fst snd].
      rewrite Rmult_0_l, cos_0, Rmult_1_r.
      replace ((x + 1) * ln t) with ((x + 2) * ln t + - ln t) by ring.
      rewrite exp_plus, (exp_Ropp (ln t)), exp_ln by exact Ht. field; lra.
    - intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; apply continuity_pt_mult;
        [apply (continuity_pt_comp Ropp exp t); [apply derivable_continuous_pt; exists (- 1); intros eps Heps; exists (mkposreal 1 ltac:(lra)); intros h Hh _; replace ((- (t + h) - - t) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps | apply derivable_continuous_pt; exists (exp (- t)); apply derivable_pt_lim_exp]
        | apply (continuity_pt_comp (fun u => (x + 1) * ln u) exp t); [apply continuity_pt_scal; apply continuity_pt_ln_pos; lra | apply derivable_continuous_pt; exists (exp ((x + 1) * ln t)); apply derivable_pt_lim_exp]]].
    - intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros t Ht; apply continuity_pt_mult;
        [apply (continuity_pt_comp Ropp exp t); [apply derivable_continuous_pt; exists (- 1); intros eps Heps; exists (mkposreal 1 ltac:(lra)); intros h Hh _; replace ((- (t + h) - - t) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps | apply derivable_continuous_pt; exists (exp (- t)); apply derivable_pt_lim_exp]
        | apply (continuity_pt_comp (fun u => (x + 1) * ln u) exp t); [apply continuity_pt_scal; apply continuity_pt_ln_pos; lra | apply derivable_continuous_pt; exists (exp ((x + 1) * ln t)); apply derivable_pt_lim_exp]]]. }
  assert (HGx2_nn : 0 <= Gx2).
  { assert (H0 : improper_int_pos (fct_cte 0) 0).
    { exists 0, 0. split; [split | split; [split | ring]].
      - intros a0 Ha0; constructor; apply (RiemannInt_P14 a0 1 0).
      - intros eps Heps; exists 1; split; [lra | intros a0 pr Ha0].
        rewrite (RiemannInt_P5 pr (RiemannInt_P14 a0 1 0)), RiemannInt_P15.
        replace (0 * (1 - a0) - 0) with 0 by ring; rewrite Rabs_R0; exact Heps.
      - intros B0 HB0; constructor; apply (RiemannInt_P14 1 B0 0).
      - intros eps Heps; exists 1; split; [lra | intros B0 pr HB0].
        rewrite (RiemannInt_P5 pr (RiemannInt_P14 1 B0 0)), RiemannInt_P15.
        replace (0 * (B0 - 1) - 0) with 0 by ring; rewrite Rabs_R0; exact Heps. }
    pose proof (improper_int_pos_bound (fct_cte 0) (fun t => exp (- t) * exp ((x + 1) * ln t)) 0 Gx2) as Hbd.
    assert (Hdom0 : forall t, 0 < t -> Rabs (fct_cte 0 t) <= exp (- t) * exp ((x + 1) * ln t))
      by (intros t _; unfold fct_cte; rewrite Rabs_R0; left; apply Rmult_lt_0_compat; apply exp_pos).
    specialize (Hbd Hdom0 H0 HGx2_eq). rewrite Rabs_R0 in Hbd; exact Hbd. }
  (* Show that euler_gamma_val n (x, y) -> (Gr, Gi) as n -> infty! *)
  (* Specifically, for any eps > 0, there exists n >= 2 such that
     |Gr - fst (euler_gamma_val n (x, y))| < eps /\ |Gi - snd (euler_gamma_val n (x, y))| < eps. *)
  assert (Happrox : forall eps, 0 < eps ->
    exists n : nat, (2 <= n)%nat /\
      Rabs (Gr - fst (euler_gamma_val n (x, y))) < eps /\
      Rabs (Gi - snd (euler_gamma_val n (x, y))) < eps).
  { intros eps Heps.
    destruct HGx_eq as [Gx0 [Gx1 [[Hri_gx0 Hcv_gx0] [[Hri_gx1 Hcv_gx1] HGx_sum]]]].
    destruct HGx2_eq as [Gx2_0 [Gx2_1 [[Hri_gx20 Hcv_gx20] [[Hri_gx21 Hcv_gx21] HGx2_sum]]]].
    destruct HGre as [Gr0 [Gr1 [[Hri_r0 Hcv_r0] [[Hri_r1 Hcv_r1] HGr_sum]]]].
    destruct HGim as [Gi0 [Gi1 [[Hri_i0 Hcv_i0] [[Hri_i1 Hcv_i1] HGi_sum]]]].
    destruct (Hcv_gx1 (eps / 8) ltac:(lra)) as [B1 [HB1 Hgx1_tail]].
    destruct (Hcv_r1 (eps / 8) ltac:(lra)) as [B2 [HB2 Hr1_tail]].
    destruct (Hcv_i1 (eps / 8) ltac:(lra)) as [B3 [HB3 Hi1_tail]].
    set (B_need := Rmax 4 (Rmax (2 * Rmax B1 (Rmax B2 B3)) ((Gx2 + 1) / (eps / 4) + 2))).
    destruct (archimed B_need) as [Harch _].
    set (n := Nat.max 2 (Z.to_nat (up B_need))).
    assert (Hn2 : (2 <= n)%nat) by (unfold n; lia).
    assert (HnR : B_need <= INR n).
    { assert (Hu : (0 <= up B_need)%Z) by (apply le_IZR; simpl; assert (Hb4 : 4 <= B_need) by (unfold B_need; apply Rmax_l); lra).
      rewrite <- (Z2Nat.id (up B_need)) in Harch by exact Hu.
      rewrite <- INR_IZR_INZ in Harch.
      assert (Hle : INR (Z.to_nat (up B_need)) <= INR n) by (apply le_INR; unfold n; lia). lra. }
    assert (Hn_pos : 0 < INR n) by (apply lt_0_INR; lia).
    assert (Hn_half_ge : Rmax B1 (Rmax B2 B3) <= INR n / 2).
    { unfold B_need in HnR.
      pose proof (Rmax_r 4 (Rmax (2 * Rmax B1 (Rmax B2 B3)) ((Gx2 + 1) / (eps / 4) + 2))).
      pose proof (Rmax_l (2 * Rmax B1 (Rmax B2 B3)) ((Gx2 + 1) / (eps / 4) + 2)). lra. }
    assert (Hn_half_ge1 : 1 <= INR n / 2) by (pose proof (Rmax_l B1 (Rmax B2 B3)); lra).
    assert (Hn_ge_Gx2 : (Gx2 + 1) / INR n < eps / 4).
    { assert (Hnb : (Gx2 + 1) / (eps / 4) + 2 <= INR n).
      { unfold B_need in HnR.
        pose proof (Rmax_r 4 (Rmax (2 * Rmax B1 (Rmax B2 B3)) ((Gx2 + 1) / (eps / 4) + 2))).
        pose proof (Rmax_r (2 * Rmax B1 (Rmax B2 B3)) ((Gx2 + 1) / (eps / 4) + 2)). lra. }
      apply Rmult_lt_reg_r with (INR n); [exact Hn_pos |].
      replace ((Gx2 + 1) / INR n * INR n) with (Gx2 + 1) by (field; lra).
      assert (H1 : (eps / 4) * ((Gx2 + 1) / (eps / 4) + 2) <= (eps / 4) * INR n) by nra.
      replace ((eps / 4) * ((Gx2 + 1) / (eps / 4) + 2)) with ((Gx2 + 1) + eps / 2) in H1 by (field; lra).
      lra. }
    exists n. split; [exact Hn2 |].
    (* Express euler_gamma_val n (x, y) as lim_{a->0^+} int_a^n (1 - t/n)^n * t^(s-1) dt *)
    destruct (beta_integral_eval n (x, y) Hx) as [[Hbr_ri Hbr_cv] [Hbi_ri Hbi_cv]].
    set (w := r_cpow (INR n) (x, y)).
    set (Mw := Rabs (fst w) + Rabs (snd w) + 1).
    assert (HMw : 0 < Mw) by (unfold Mw; pose proof (Rabs_pos (fst w)); pose proof (Rabs_pos (snd w)); lra).
    destruct (Hbr_cv (eps / (16 * Mw)) ltac:(apply Rdiv_lt_0_compat; lra)) as [u1 [Hu1 Hbr_e]].
    destruct (Hbi_cv (eps / (16 * Mw)) ltac:(apply Rdiv_lt_0_compat; lra)) as [u2 [Hu2 Hbi_e]].
    destruct (Hcv_r0 (eps / 8) ltac:(lra)) as [a1 [Ha1 Hr0_e]].
    destruct (Hcv_i0 (eps / 8) ltac:(lra)) as [a2 [Ha2 Hi0_e]].
    destruct (Hcv_gx20 (1 / 2) ltac:(lra)) as [a3 [Ha3 Hgx20_e]].
    destruct (Hcv_gx21 (1 / 2) ltac:(lra)) as [B4 [HB4 Hgx21_e]].
    set (a := Rmin (Rmin a1 (Rmin a2 a3)) (Rmin (u1 * INR n) (u2 * INR n))).
    assert (Ha_pos : 0 < a).
    { unfold a. apply Rmin_glb_lt; [apply Rmin_glb_lt; [lra | apply Rmin_glb_lt; lra] | apply Rmin_glb_lt; nra]. }
    assert (Ha_le1 : a <= 1)
      by (unfold a; pose proof (Rmin_l (Rmin a1 (Rmin a2 a3)) (Rmin (u1 * INR n) (u2 * INR n))); pose proof (Rmin_l a1 (Rmin a2 a3)); lra).
    assert (Ha_a1 : 0 < a <= a1) by (split; [exact Ha_pos | unfold a; pose proof (Rmin_l (Rmin a1 (Rmin a2 a3)) (Rmin (u1 * INR n) (u2 * INR n))); pose proof (Rmin_l a1 (Rmin a2 a3)); lra]).
    assert (Ha_a2 : 0 < a <= a2) by (split; [exact Ha_pos | unfold a; pose proof (Rmin_l (Rmin a1 (Rmin a2 a3)) (Rmin (u1 * INR n) (u2 * INR n))); pose proof (Rmin_r a1 (Rmin a2 a3)); pose proof (Rmin_l a2 a3); lra]).
    assert (Ha_a3 : 0 < a <= a3) by (split; [exact Ha_pos | unfold a; pose proof (Rmin_l (Rmin a1 (Rmin a2 a3)) (Rmin (u1 * INR n) (u2 * INR n))); pose proof (Rmin_r a1 (Rmin a2 a3)); pose proof (Rmin_r a2 a3); lra]).
    assert (Ha_u1 : 0 < a / INR n <= u1).
    { split; [apply Rdiv_lt_0_compat; assumption |].
      apply Rmult_le_reg_r with (INR n); [exact Hn_pos |].
      replace (a / INR n * INR n) with a by (field; lra).
      unfold a; pose proof (Rmin_r (Rmin a1 (Rmin a2 a3)) (Rmin (u1 * INR n) (u2 * INR n))); pose proof (Rmin_l (u1 * INR n) (u2 * INR n)); lra. }
    assert (Ha_u2 : 0 < a / INR n <= u2).
    { split; [apply Rdiv_lt_0_compat; assumption |].
      apply Rmult_le_reg_r with (INR n); [exact Hn_pos |].
      replace (a / INR n * INR n) with a by (field; lra).
      unfold a; pose proof (Rmin_r (Rmin a1 (Rmin a2 a3)) (Rmin (u1 * INR n) (u2 * INR n))); pose proof (Rmin_r (u1 * INR n) (u2 * INR n)); lra. }
    (* Bound int_a^{n/2} (t^2 / n) * exp(-t) * t^(x-1) dt <= (Gx2 + 1) / n < eps / 4 *)
    assert (Hdom_half : forall B_hi, INR n / 2 <= B_hi ->
      forall pr_d : Riemann_integrable (fun t => (t * t / INR n) * exp (- t) * exp ((x - 1) * ln t)) a (INR n / 2),
      RiemannInt pr_d < eps / 4).
    { intros B_hi HBh pr_d.
      destruct (Hri_gx20 a (conj Ha_pos Ha_le1)) as [pr_gx2_a].
      destruct (Hri_gx21 (Rmax B4 (INR n / 2)) ltac:(pose proof (Rmax_r B4 (INR n / 2)); lra)) as [pr_gx2_b].
      destruct (Hri_gx21 (INR n / 2) Hn_half_ge1) as [pr_gx2_nh].
      assert (pr_gx2_an : Riemann_integrable (fun t => exp (- t) * exp ((x + 1) * ln t)) a (INR n / 2))
        by (apply RiemannInt_P24 with 1; [exact pr_gx2_a | exact pr_gx2_nh]).
      pose proof (RiemannInt_P26 pr_gx2_a pr_gx2_nh pr_gx2_an) as Hch_an.
      assert (Hnh_le_B4 : RiemannInt pr_gx2_nh <= RiemannInt pr_gx2_b).
      { assert (pr_tail : Riemann_integrable (fun t => exp (- t) * exp ((x + 1) * ln t)) (INR n / 2) (Rmax B4 (INR n / 2)))
          by (apply RiemannInt_P23 with 1; [exact pr_gx2_b | split; [exact Hn_half_ge1 | apply Rmax_r]]).
        pose proof (RiemannInt_P26 pr_gx2_nh pr_tail pr_gx2_b) as Hch_t.
        assert (Hnn : 0 <= RiemannInt pr_tail).
        { rewrite <- (Rmult_0_l (Rmax B4 (INR n / 2) - INR n / 2)).
          rewrite <- (RiemannInt_P15 (RiemannInt_P14 (INR n / 2) (Rmax B4 (INR n / 2)) 0)).
          apply RiemannInt_P19; [apply Rmax_r | intros t _; unfold fct_cte; left; apply Rmult_lt_0_compat; apply exp_pos]. }
        lra. }
      pose proof (Hgx20_e a pr_gx2_a Ha_a3) as H20.
      pose proof (Hgx21_e (Rmax B4 (INR n / 2)) pr_gx2_b (Rmax_l B4 (INR n / 2))) as H21.
      assert (Han_bd : RiemannInt pr_gx2_an < Gx2 + 1)
        by (destruct (Rabs_def2 _ _ H20); destruct (Rabs_def2 _ _ H21); lra).
      assert (Hscale_eq : RiemannInt pr_d = (/ INR n) * RiemannInt pr_gx2_an).
      { assert (Hpr0 : Riemann_integrable (fct_cte 0) a (INR n / 2)) by apply RiemannInt_P14.
        assert (Hlin : Riemann_integrable (fun t => fct_cte 0 t + (/ INR n) * (exp (- t) * exp ((x + 1) * ln t))) a (INR n / 2))
          by (apply RiemannInt_P10; [exact Hpr0 | exact pr_gx2_an]).
        assert (Heq_i : RiemannInt pr_d = RiemannInt Hlin).
        { apply RiemannInt_P18; [lra | intros t Ht]. unfold fct_cte.
          replace ((x + 1) * ln t) with ((x - 1) * ln t + (ln t + ln t)) by ring.
          rewrite !exp_plus, exp_ln by lra. field; lra. }
        rewrite Heq_i, (RiemannInt_P13 Hpr0 pr_gx2_an Hlin), RiemannInt_P15. ring. }
      rewrite Hscale_eq.
      apply Rlt_trans with ((Gx2 + 1) / INR n); [| exact Hn_ge_Gx2].
      unfold Rdiv. pose proof (Rinv_0_lt_compat _ Hn_pos). nra. }
    (* Bound int_{n/2}^n exp(-t) * t^(x-1) dt < eps / 4 *)
    assert (Hdom_tail : forall pr_t : Riemann_integrable (fun t => exp (- t) * exp ((x - 1) * ln t)) (INR n / 2) (INR n),
      RiemannInt pr_t < eps / 4).
    { intros pr_t.
      destruct (Hri_gx1 (INR n / 2) Hn_half_ge1) as [pr_nh].
      destruct (Hri_gx1 (INR n) ltac:(lra)) as [pr_n].
      pose proof (RiemannInt_P26 pr_nh pr_t pr_n) as Hch.
      pose proof (Hgx1_tail (INR n / 2) pr_nh ltac:(pose proof (Rmax_l B1 (Rmax B2 B3)); lra)) as H1.
      pose proof (Hgx1_tail (INR n) pr_n ltac:(pose proof (Rmax_l B1 (Rmax B2 B3)); lra)) as H2.
      destruct (Rabs_def2 _ _ H1); destruct (Rabs_def2 _ _ H2); lra. }
    (* Relate int_a^n (1 - t/n)^n * t^(s-1) dt to c_mul w (int_{a/n}^1 (1 - u)^n * u^(s-1) du) *)
    destruct (Hbr_ri (a / INR n) ltac:(lra)) as [Hpr_br].
    destruct (Hbi_ri (a / INR n) ltac:(lra)) as [Hpr_bi].
    assert (Hpr_ar : Riemann_integrable (fun t => pow (1 - t / INR n) n * (fst (r_cpow t (x, y)) / t)) a (INR n)).
    { apply continuity_implies_RiemannInt; [lra | intros t Ht].
      apply continuity_pt_mult.
      - apply (continuity_pt_comp (fun y0 => y0 / INR n) (fun u => pow (1 - u) n) t);
          [unfold Rdiv; apply continuity_pt_mult; [apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply continuity_pt_const; intros u v; reflexivity]
          | apply continuity_pt_pow_1_minus].
      - unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_re_cont | apply continuity_pt_inv_pos]; lra. }
    assert (Hpr_ai : Riemann_integrable (fun t => pow (1 - t / INR n) n * (snd (r_cpow t (x, y)) / t)) a (INR n)).
    { apply continuity_implies_RiemannInt; [lra | intros t Ht].
      apply continuity_pt_mult.
      - apply (continuity_pt_comp (fun y0 => y0 / INR n) (fun u => pow (1 - u) n) t);
          [unfold Rdiv; apply continuity_pt_mult; [apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply continuity_pt_const; intros u v; reflexivity]
          | apply continuity_pt_pow_1_minus].
      - unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_im_cont | apply continuity_pt_inv_pos]; lra. }
    (* Build Hscale_re and Hscale_im cleanly via continuity_implies_RiemannInt *)
    assert (Hscale_both :
      RiemannInt Hpr_ar = fst (c_mul w (RiemannInt Hpr_br, RiemannInt Hpr_bi)) /\
      RiemannInt Hpr_ai = snd (c_mul w (RiemannInt Hpr_br, RiemannInt Hpr_bi))).
    { assert (Hcont_f1 : forall t, INR n * (a / INR n) <= t <= INR n * 1 ->
        continuity_pt (fun y0 => pow (1 - y0 / INR n) n * fst (r_cpow y0 (x, y))) t).
      { intros t Ht. assert (Ht0 : 0 < t) by (replace (INR n * (a / INR n)) with a in Ht by (field; lra); lra).
        apply continuity_pt_mult; [apply (continuity_pt_comp (fun y0 => y0 / INR n) (fun u => pow (1 - u) n) t);
          [unfold Rdiv; apply continuity_pt_mult; [apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply continuity_pt_const; intros u v; reflexivity]
          | apply continuity_pt_pow_1_minus] | apply r_cpow_re_cont; exact Ht0]. }
      assert (Hcont_f2 : forall t, INR n * (a / INR n) <= t <= INR n * 1 ->
        continuity_pt (fun y0 => pow (1 - y0 / INR n) n * snd (r_cpow y0 (x, y))) t).
      { intros t Ht. assert (Ht0 : 0 < t) by (replace (INR n * (a / INR n)) with a in Ht by (field; lra); lra).
        apply continuity_pt_mult; [apply (continuity_pt_comp (fun y0 => y0 / INR n) (fun u => pow (1 - u) n) t);
          [unfold Rdiv; apply continuity_pt_mult; [apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply continuity_pt_const; intros u v; reflexivity]
          | apply continuity_pt_pow_1_minus] | apply r_cpow_im_cont; exact Ht0]. }
      assert (Hpr_s1 : Riemann_integrable (fun u => (pow (1 - (INR n * u) / INR n) n * fst (r_cpow (INR n * u) (x, y))) / u) (a / INR n) 1).
      { apply continuity_implies_RiemannInt; [lra | intros u Hu].
        unfold Rdiv; apply continuity_pt_mult; [| apply continuity_pt_inv_pos; lra].
        apply (continuity_pt_comp (fun y0 => INR n * y0) (fun y0 => pow (1 - y0 / INR n) n * fst (r_cpow y0 (x, y))) u);
          [apply continuity_pt_scal; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply Hcont_f1; nra]. }
      assert (Hpr_s2 : Riemann_integrable (fun u => (pow (1 - (INR n * u) / INR n) n * snd (r_cpow (INR n * u) (x, y))) / u) (a / INR n) 1).
      { apply continuity_implies_RiemannInt; [lra | intros u Hu].
        unfold Rdiv; apply continuity_pt_mult; [| apply continuity_pt_inv_pos; lra].
        apply (continuity_pt_comp (fun y0 => INR n * y0) (fun y0 => pow (1 - y0 / INR n) n * snd (r_cpow y0 (x, y))) u);
          [apply continuity_pt_scal; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply Hcont_f2; nra]. }
      assert (Hpr_t1 : Riemann_integrable (fun t => (pow (1 - t / INR n) n * fst (r_cpow t (x, y))) / t) (INR n * (a / INR n)) (INR n * 1)).
      { apply continuity_implies_RiemannInt; [nra | intros t Ht; unfold Rdiv; apply continuity_pt_mult; [apply Hcont_f1; exact Ht | apply continuity_pt_inv_pos; replace (INR n * (a / INR n)) with a in Ht by (field; lra); lra]]. }
      assert (Hpr_t2 : Riemann_integrable (fun t => (pow (1 - t / INR n) n * snd (r_cpow t (x, y))) / t) (INR n * (a / INR n)) (INR n * 1)).
      { apply continuity_implies_RiemannInt; [nra | intros t Ht; unfold Rdiv; apply continuity_pt_mult; [apply Hcont_f2; exact Ht | apply continuity_pt_inv_pos; replace (INR n * (a / INR n)) with a in Ht by (field; lra); lra]]. }
      pose proof (RiemannInt_scale_haar (fun y0 => pow (1 - y0 / INR n) n * fst (r_cpow y0 (x, y))) (INR n) (a / INR n) 1 Hpr_s1 Hpr_t1 Hn_pos (proj1 Ha_u1) ltac:(lra) Hcont_f1) as Hsc1.
      pose proof (RiemannInt_scale_haar (fun y0 => pow (1 - y0 / INR n) n * snd (r_cpow y0 (x, y))) (INR n) (a / INR n) 1 Hpr_s2 Hpr_t2 Hn_pos (proj1 Ha_u1) ltac:(lra) Hcont_f2) as Hsc2.
      assert (Hpr0 : Riemann_integrable (fct_cte 0) (a / INR n) 1) by apply RiemannInt_P14.
      split.
      - assert (Ht1_eq : RiemannInt Hpr_ar = RiemannInt Hpr_t1).
        { generalize Hpr_t1. rewrite Rmult_1_r. replace (INR n * (a / INR n)) with a by (field; lra).
          intros p. apply RiemannInt_P18; [lra | intros t Ht; field; lra]. }
        rewrite Ht1_eq, <- Hsc1.
        assert (H1a : Riemann_integrable (fun u => fct_cte 0 u + fst w * (pow (1 - u) n * (fst (r_cpow u (x, y)) / u))) (a / INR n) 1)
          by (apply RiemannInt_P10; [exact Hpr0 | exact Hpr_br]).
        assert (H2a : Riemann_integrable (fun u => fct_cte 0 u + (- snd w) * (pow (1 - u) n * (snd (r_cpow u (x, y)) / u))) (a / INR n) 1)
          by (apply RiemannInt_P10; [exact Hpr0 | exact Hpr_bi]).
        assert (H12 : Riemann_integrable (fun u => (fct_cte 0 u + fst w * (pow (1 - u) n * (fst (r_cpow u (x, y)) / u))) +
                                                   1 * (fct_cte 0 u + (- snd w) * (pow (1 - u) n * (snd (r_cpow u (x, y)) / u)))) (a / INR n) 1)
          by (apply RiemannInt_P10; [exact H1a | exact H2a]).
        assert (Hs1_eq : RiemannInt Hpr_s1 = RiemannInt H12).
        { apply RiemannInt_P18; [lra | intros u Hu].
          unfold fct_cte. replace ((INR n * u) / INR n) with u by (field; lra).
          rewrite r_cpow_mul_base by lra. fold w. unfold c_mul; simpl. field; lra. }
        rewrite Hs1_eq, (RiemannInt_P13 H1a H2a H12), (RiemannInt_P13 Hpr0 Hpr_br H1a), (RiemannInt_P13 Hpr0 Hpr_bi H2a), RiemannInt_P15.
        unfold c_mul; simpl; ring.
      - assert (Ht2_eq : RiemannInt Hpr_ai = RiemannInt Hpr_t2).
        { generalize Hpr_t2. rewrite Rmult_1_r. replace (INR n * (a / INR n)) with a by (field; lra).
          intros p. apply RiemannInt_P18; [lra | intros t Ht; field; lra]. }
        rewrite Ht2_eq, <- Hsc2.
        assert (H1a : Riemann_integrable (fun u => fct_cte 0 u + fst w * (pow (1 - u) n * (snd (r_cpow u (x, y)) / u))) (a / INR n) 1)
          by (apply RiemannInt_P10; [exact Hpr0 | exact Hpr_bi]).
        assert (H2a : Riemann_integrable (fun u => fct_cte 0 u + snd w * (pow (1 - u) n * (fst (r_cpow u (x, y)) / u))) (a / INR n) 1)
          by (apply RiemannInt_P10; [exact Hpr0 | exact Hpr_br]).
        assert (H12 : Riemann_integrable (fun u => (fct_cte 0 u + fst w * (pow (1 - u) n * (snd (r_cpow u (x, y)) / u))) +
                                                   1 * (fct_cte 0 u + snd w * (pow (1 - u) n * (fst (r_cpow u (x, y)) / u)))) (a / INR n) 1)
          by (apply RiemannInt_P10; [exact H1a | exact H2a]).
        assert (Hs2_eq : RiemannInt Hpr_s2 = RiemannInt H12).
        { apply RiemannInt_P18; [lra | intros u Hu].
          unfold fct_cte. replace ((INR n * u) / INR n) with u by (field; lra).
          rewrite r_cpow_mul_base by lra. fold w. unfold c_mul; simpl. field; lra. }
        rewrite Hs2_eq, (RiemannInt_P13 H1a H2a H12), (RiemannInt_P13 Hpr0 Hpr_bi H1a), (RiemannInt_P13 Hpr0 Hpr_br H2a), RiemannInt_P15.
        unfold c_mul; simpl; ring. }
    (* Now bound |RiemannInt Hpr_ar - fst (euler_gamma_val n (x, y))| < eps / 8 and same for im *)
    destruct Hscale_both as [Hsc_re Hsc_im].
    pose proof (Hbr_e (a / INR n) Hpr_br Ha_u1) as Hbr_d.
    pose proof (Hbi_e (a / INR n) Hpr_bi Ha_u2) as Hbi_d.
    assert (Hval_re : Rabs (RiemannInt Hpr_ar - fst (euler_gamma_val n (x, y))) < eps / 8).
    { rewrite Hsc_re. unfold euler_gamma_val. fold w. unfold c_mul; cbn [fst snd].
      replace (fst w * RiemannInt Hpr_br - snd w * RiemannInt Hpr_bi -
               (fst w * fst (c_inv (euler_inv_prod n (x, y))) - snd w * snd (c_inv (euler_inv_prod n (x, y)))))
        with (fst w * (RiemannInt Hpr_br - fst (c_inv (euler_inv_prod n (x, y)))) +
              - (snd w * (RiemannInt Hpr_bi - snd (c_inv (euler_inv_prod n (x, y)))))) by ring.
      apply Rle_lt_trans with (Rabs (fst w * (RiemannInt Hpr_br - fst (c_inv (euler_inv_prod n (x, y))))) +
                               Rabs (- (snd w * (RiemannInt Hpr_bi - snd (c_inv (euler_inv_prod n (x, y)))))));
        [apply Rabs_triang |].
      rewrite Rabs_Ropp, !Rabs_mult.
      assert (He16 : 0 < eps / (16 * Mw)) by (apply Rdiv_lt_0_compat; lra).
      pose proof (Rabs_pos (fst w)). pose proof (Rabs_pos (snd w)).
      pose proof (Rabs_pos (RiemannInt Hpr_br - fst (c_inv (euler_inv_prod n (x, y))))).
      pose proof (Rabs_pos (RiemannInt Hpr_bi - snd (c_inv (euler_inv_prod n (x, y))))).
      assert (Hb : Rabs (fst w) * Rabs (RiemannInt Hpr_br - fst (c_inv (euler_inv_prod n (x, y)))) +
                   Rabs (snd w) * Rabs (RiemannInt Hpr_bi - snd (c_inv (euler_inv_prod n (x, y)))) <
                   Mw * (eps / (16 * Mw)) + Mw * (eps / (16 * Mw))) by (unfold Mw in *; nra).
      replace (Mw * (eps / (16 * Mw)) + Mw * (eps / (16 * Mw))) with (eps / 8) in Hb by (field; lra). exact Hb. }
    assert (Hval_im : Rabs (RiemannInt Hpr_ai - snd (euler_gamma_val n (x, y))) < eps / 8).
    { rewrite Hsc_im. unfold euler_gamma_val. fold w. unfold c_mul; cbn [fst snd].
      replace (fst w * RiemannInt Hpr_bi + snd w * RiemannInt Hpr_br -
               (fst w * snd (c_inv (euler_inv_prod n (x, y))) + snd w * fst (c_inv (euler_inv_prod n (x, y)))))
        with (fst w * (RiemannInt Hpr_bi - snd (c_inv (euler_inv_prod n (x, y)))) +
              snd w * (RiemannInt Hpr_br - fst (c_inv (euler_inv_prod n (x, y))))) by ring.
      apply Rle_lt_trans with (Rabs (fst w * (RiemannInt Hpr_bi - snd (c_inv (euler_inv_prod n (x, y))))) +
                               Rabs (snd w * (RiemannInt Hpr_br - fst (c_inv (euler_inv_prod n (x, y))))));
        [apply Rabs_triang |].
      rewrite !Rabs_mult.
      assert (He16 : 0 < eps / (16 * Mw)) by (apply Rdiv_lt_0_compat; lra).
      pose proof (Rabs_pos (fst w)). pose proof (Rabs_pos (snd w)).
      pose proof (Rabs_pos (RiemannInt Hpr_br - fst (c_inv (euler_inv_prod n (x, y))))).
      pose proof (Rabs_pos (RiemannInt Hpr_bi - snd (c_inv (euler_inv_prod n (x, y))))).
      assert (Hb : Rabs (fst w) * Rabs (RiemannInt Hpr_bi - snd (c_inv (euler_inv_prod n (x, y)))) +
                   Rabs (snd w) * Rabs (RiemannInt Hpr_br - fst (c_inv (euler_inv_prod n (x, y)))) <
                   Mw * (eps / (16 * Mw)) + Mw * (eps / (16 * Mw))) by (unfold Mw in *; nra).
      replace (Mw * (eps / (16 * Mw)) + Mw * (eps / (16 * Mw))) with (eps / 8) in Hb by (field; lra). exact Hb. }
    (* Bound |int_a^n (exp(-t) - (1-t/n)^n) * Re/Im(t^s)/t dt| < eps / 2 *)
    assert (Hpr_d_half : Riemann_integrable (fun t => (t * t / INR n) * exp (- t) * exp ((x - 1) * ln t)) a (INR n / 2)).
    { apply continuity_implies_RiemannInt; [lra | intros t Ht].
      apply continuity_pt_mult; [apply continuity_pt_mult; [unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply continuity_pt_const; intros u v; reflexivity]
        | apply (continuity_pt_comp Ropp exp t); [apply derivable_continuous_pt; exists (- 1); intros e He; exists (mkposreal 1 ltac:(lra)); intros h Hh _; replace ((- (t + h) - - t) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact He | apply derivable_continuous_pt; exists (exp (- t)); apply derivable_pt_lim_exp]]
        | apply (continuity_pt_comp (fun u => (x - 1) * ln u) exp t); [apply continuity_pt_scal; apply continuity_pt_ln_pos; lra | apply derivable_continuous_pt; exists (exp ((x - 1) * ln t)); apply derivable_pt_lim_exp]]. }
    assert (Hpr_d_tail : Riemann_integrable (fun t => exp (- t) * exp ((x - 1) * ln t)) (INR n / 2) (INR n)).
    { apply continuity_implies_RiemannInt; [lra | intros t Ht].
      apply continuity_pt_mult;
        [apply (continuity_pt_comp Ropp exp t); [apply derivable_continuous_pt; exists (- 1); intros e He; exists (mkposreal 1 ltac:(lra)); intros h Hh _; replace ((- (t + h) - - t) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact He | apply derivable_continuous_pt; exists (exp (- t)); apply derivable_pt_lim_exp]
        | apply (continuity_pt_comp (fun u => (x - 1) * ln u) exp t); [apply continuity_pt_scal; apply continuity_pt_ln_pos; lra | apply derivable_continuous_pt; exists (exp ((x - 1) * ln t)); apply derivable_pt_lim_exp]]. }
    pose proof (Hdom_half (INR n / 2) (Rle_refl _) Hpr_d_half) as Hd_half.
    pose proof (Hdom_tail Hpr_d_tail) as Hd_tail.
    split.
    - destruct (Hri_r0 a (conj Ha_pos Ha_le1)) as [pr_r0].
      destruct (Hri_r1 (INR n) ltac:(lra)) as [pr_r1].
      assert (pr_ran : Riemann_integrable (fun t => fst (gamma_integrand (x, y) t)) a (INR n))
        by (apply RiemannInt_P24 with 1; [exact pr_r0 | exact pr_r1]).
      pose proof (RiemannInt_P26 pr_r0 pr_r1 pr_ran) as Hch_ran.
      pose proof (Hr0_e a pr_r0 Ha_a1) as Hrr0.
      pose proof (Hr1_tail (INR n) pr_r1 ltac:(pose proof (Rmax_r B1 (Rmax B2 B3)); pose proof (Rmax_l B2 B3); lra)) as Hrr1.
      assert (Hdiff_pr : Riemann_integrable (fun t => fst (gamma_integrand (x, y) t) + (- 1) * (pow (1 - t / INR n) n * (fst (r_cpow t (x, y)) / t))) a (INR n))
        by (apply RiemannInt_P10; [exact pr_ran | exact Hpr_ar]).
      pose proof (RiemannInt_P13 pr_ran Hpr_ar Hdiff_pr) as Hlin_d.
      assert (Hdiff_1 : Riemann_integrable (fun t => fst (gamma_integrand (x, y) t) + (- 1) * (pow (1 - t / INR n) n * (fst (r_cpow t (x, y)) / t))) a (INR n / 2))
        by (apply RiemannInt_P22 with (INR n); [exact Hdiff_pr | lra]).
      assert (Hdiff_2 : Riemann_integrable (fun t => fst (gamma_integrand (x, y) t) + (- 1) * (pow (1 - t / INR n) n * (fst (r_cpow t (x, y)) / t))) (INR n / 2) (INR n))
        by (apply RiemannInt_P23 with a; [exact Hdiff_pr | lra]).
      pose proof (RiemannInt_P26 Hdiff_1 Hdiff_2 Hdiff_pr) as Hch_d.
      assert (Hbd1 : Rabs (RiemannInt Hdiff_1) <= RiemannInt Hpr_d_half).
      { assert (Ha1_ri : Riemann_integrable (fun t => Rabs (fst (gamma_integrand (x, y) t) + (- 1) * (pow (1 - t / INR n) n * (fst (r_cpow t (x, y)) / t)))) a (INR n / 2))
          by (apply RiemannInt_P16; exact Hdiff_1).
        apply Rle_trans with (RiemannInt Ha1_ri); [apply RiemannInt_P17; lra |].
        apply RiemannInt_P19; [lra | intros t Ht].
        unfold gamma_integrand, c_scale; rewrite !r_cpow_cartesian; cbn [fst snd].
        replace ((exp (- t) / t) * (exp (x * ln t) * cos (y * ln t)) + - 1 * (pow (1 - t / INR n) n * (exp (x * ln t) * cos (y * ln t) / t)))
          with ((exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t) * cos (y * ln t))
          by (replace ((x - 1) * ln t) with (x * ln t + - ln t) by ring; rewrite exp_plus, (exp_Ropp (ln t)), exp_ln by lra; field; lra).
        pose proof (exp_minus_pow_bound_half n t ltac:(lia) ltac:(lra)) as [H0 H1].
        rewrite !Rabs_mult, (Rabs_pos_eq (exp (- t) - pow (1 - t / INR n) n)) by exact H0.
        rewrite (Rabs_pos_eq (exp ((x - 1) * ln t))) by (left; apply exp_pos).
        pose proof (COS_bound (y * ln t)) as [Hc1 Hc2]; assert (Hca : Rabs (cos (y * ln t)) <= 1) by (apply Rabs_le; lra).
        pose proof (exp_pos ((x - 1) * ln t)); pose proof (Rabs_pos (cos (y * ln t))).
        assert (Hp : 0 <= (exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t)) by nra.
        assert (Hp2 : (exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t) * Rabs (cos (y * ln t)) <=
                      (exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t) * 1) by nra.
        nra. }
      assert (Hbd2 : Rabs (RiemannInt Hdiff_2) <= RiemannInt Hpr_d_tail).
      { assert (Ha2_ri : Riemann_integrable (fun t => Rabs (fst (gamma_integrand (x, y) t) + (- 1) * (pow (1 - t / INR n) n * (fst (r_cpow t (x, y)) / t)))) (INR n / 2) (INR n))
          by (apply RiemannInt_P16; exact Hdiff_2).
        apply Rle_trans with (RiemannInt Ha2_ri); [apply RiemannInt_P17; lra |].
        apply RiemannInt_P19; [lra | intros t Ht].
        unfold gamma_integrand, c_scale; rewrite !r_cpow_cartesian; cbn [fst snd].
        replace ((exp (- t) / t) * (exp (x * ln t) * cos (y * ln t)) + - 1 * (pow (1 - t / INR n) n * (exp (x * ln t) * cos (y * ln t) / t)))
          with ((exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t) * cos (y * ln t))
          by (replace ((x - 1) * ln t) with (x * ln t + - ln t) by ring; rewrite exp_plus, (exp_Ropp (ln t)), exp_ln by lra; field; lra).
        pose proof (pow_1_minus_bounds n t ltac:(lia) ltac:(lra)) as [Hp0 Hp1].
        rewrite !Rabs_mult, (Rabs_pos_eq (exp (- t) - pow (1 - t / INR n) n)) by lra.
        rewrite (Rabs_pos_eq (exp ((x - 1) * ln t))) by (left; apply exp_pos).
        pose proof (COS_bound (y * ln t)) as [Hc1 Hc2]; assert (Hca : Rabs (cos (y * ln t)) <= 1) by (apply Rabs_le; lra).
        pose proof (exp_pos ((x - 1) * ln t)); pose proof (Rabs_pos (cos (y * ln t))).
        assert (Hp : 0 <= (exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t)) by nra.
        assert (Hp2 : (exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t) * Rabs (cos (y * ln t)) <=
                      (exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t) * 1) by nra.
        nra. }
      replace (Gr - fst (euler_gamma_val n (x, y)))
        with ((Gr0 - RiemannInt pr_r0) + (Gr1 - RiemannInt pr_r1) +
              (RiemannInt Hdiff_1 + RiemannInt Hdiff_2) +
              (RiemannInt Hpr_ar - fst (euler_gamma_val n (x, y))))
        by (rewrite Hch_d, Hlin_d, <- Hch_ran, HGr_sum; ring).
      pose proof (Rabs_triang ((Gr0 - RiemannInt pr_r0) + (Gr1 - RiemannInt pr_r1) + (RiemannInt Hdiff_1 + RiemannInt Hdiff_2))
                              (RiemannInt Hpr_ar - fst (euler_gamma_val n (x, y)))).
      pose proof (Rabs_triang ((Gr0 - RiemannInt pr_r0) + (Gr1 - RiemannInt pr_r1))
                              (RiemannInt Hdiff_1 + RiemannInt Hdiff_2)).
      pose proof (Rabs_triang (Gr0 - RiemannInt pr_r0) (Gr1 - RiemannInt pr_r1)).
      pose proof (Rabs_triang (RiemannInt Hdiff_1) (RiemannInt Hdiff_2)).
      rewrite (Rabs_minus_sym Gr0), (Rabs_minus_sym Gr1) in *.
      lra.
    - destruct (Hri_i0 a (conj Ha_pos Ha_le1)) as [pr_i0].
      destruct (Hri_i1 (INR n) ltac:(lra)) as [pr_i1].
      assert (pr_ian : Riemann_integrable (fun t => snd (gamma_integrand (x, y) t)) a (INR n))
        by (apply RiemannInt_P24 with 1; [exact pr_i0 | exact pr_i1]).
      pose proof (RiemannInt_P26 pr_i0 pr_i1 pr_ian) as Hch_ian.
      pose proof (Hi0_e a pr_i0 Ha_a2) as Hii0.
      pose proof (Hi1_tail (INR n) pr_i1 ltac:(pose proof (Rmax_r B1 (Rmax B2 B3)); pose proof (Rmax_r B2 B3); lra)) as Hii1.
      assert (Hdiff_pr : Riemann_integrable (fun t => snd (gamma_integrand (x, y) t) + (- 1) * (pow (1 - t / INR n) n * (snd (r_cpow t (x, y)) / t))) a (INR n))
        by (apply RiemannInt_P10; [exact pr_ian | exact Hpr_ai]).
      pose proof (RiemannInt_P13 pr_ian Hpr_ai Hdiff_pr) as Hlin_d.
      assert (Hdiff_1 : Riemann_integrable (fun t => snd (gamma_integrand (x, y) t) + (- 1) * (pow (1 - t / INR n) n * (snd (r_cpow t (x, y)) / t))) a (INR n / 2))
        by (apply RiemannInt_P22 with (INR n); [exact Hdiff_pr | lra]).
      assert (Hdiff_2 : Riemann_integrable (fun t => snd (gamma_integrand (x, y) t) + (- 1) * (pow (1 - t / INR n) n * (snd (r_cpow t (x, y)) / t))) (INR n / 2) (INR n))
        by (apply RiemannInt_P23 with a; [exact Hdiff_pr | lra]).
      pose proof (RiemannInt_P26 Hdiff_1 Hdiff_2 Hdiff_pr) as Hch_d.
      assert (Hbd1 : Rabs (RiemannInt Hdiff_1) <= RiemannInt Hpr_d_half).
      { assert (Ha1_ri : Riemann_integrable (fun t => Rabs (snd (gamma_integrand (x, y) t) + (- 1) * (pow (1 - t / INR n) n * (snd (r_cpow t (x, y)) / t)))) a (INR n / 2))
          by (apply RiemannInt_P16; exact Hdiff_1).
        apply Rle_trans with (RiemannInt Ha1_ri); [apply RiemannInt_P17; lra |].
        apply RiemannInt_P19; [lra | intros t Ht].
        unfold gamma_integrand, c_scale; rewrite !r_cpow_cartesian; cbn [fst snd].
        replace ((exp (- t) / t) * (exp (x * ln t) * sin (y * ln t)) + - 1 * (pow (1 - t / INR n) n * (exp (x * ln t) * sin (y * ln t) / t)))
          with ((exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t) * sin (y * ln t))
          by (replace ((x - 1) * ln t) with (x * ln t + - ln t) by ring; rewrite exp_plus, (exp_Ropp (ln t)), exp_ln by lra; field; lra).
        pose proof (exp_minus_pow_bound_half n t ltac:(lia) ltac:(lra)) as [H0 H1].
        rewrite !Rabs_mult, (Rabs_pos_eq (exp (- t) - pow (1 - t / INR n) n)) by exact H0.
        rewrite (Rabs_pos_eq (exp ((x - 1) * ln t))) by (left; apply exp_pos).
        pose proof (SIN_bound (y * ln t)) as [Hs1 Hs2]; assert (Hsa : Rabs (sin (y * ln t)) <= 1) by (apply Rabs_le; lra).
        pose proof (exp_pos ((x - 1) * ln t)); pose proof (Rabs_pos (sin (y * ln t))).
        assert (Hp : 0 <= (exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t)) by nra.
        assert (Hp2 : (exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t) * Rabs (sin (y * ln t)) <=
                      (exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t) * 1) by nra.
        nra. }
      assert (Hbd2 : Rabs (RiemannInt Hdiff_2) <= RiemannInt Hpr_d_tail).
      { assert (Ha2_ri : Riemann_integrable (fun t => Rabs (snd (gamma_integrand (x, y) t) + (- 1) * (pow (1 - t / INR n) n * (snd (r_cpow t (x, y)) / t)))) (INR n / 2) (INR n))
          by (apply RiemannInt_P16; exact Hdiff_2).
        apply Rle_trans with (RiemannInt Ha2_ri); [apply RiemannInt_P17; lra |].
        apply RiemannInt_P19; [lra | intros t Ht].
        unfold gamma_integrand, c_scale; rewrite !r_cpow_cartesian; cbn [fst snd].
        replace ((exp (- t) / t) * (exp (x * ln t) * sin (y * ln t)) + - 1 * (pow (1 - t / INR n) n * (exp (x * ln t) * sin (y * ln t) / t)))
          with ((exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t) * sin (y * ln t))
          by (replace ((x - 1) * ln t) with (x * ln t + - ln t) by ring; rewrite exp_plus, (exp_Ropp (ln t)), exp_ln by lra; field; lra).
        pose proof (pow_1_minus_bounds n t ltac:(lia) ltac:(lra)) as [Hp0 Hp1].
        rewrite !Rabs_mult, (Rabs_pos_eq (exp (- t) - pow (1 - t / INR n) n)) by lra.
        rewrite (Rabs_pos_eq (exp ((x - 1) * ln t))) by (left; apply exp_pos).
        pose proof (SIN_bound (y * ln t)) as [Hs1 Hs2]; assert (Hsa : Rabs (sin (y * ln t)) <= 1) by (apply Rabs_le; lra).
        pose proof (exp_pos ((x - 1) * ln t)); pose proof (Rabs_pos (sin (y * ln t))).
        assert (Hp : 0 <= (exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t)) by nra.
        assert (Hp2 : (exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t) * Rabs (sin (y * ln t)) <=
                      (exp (- t) - pow (1 - t / INR n) n) * exp ((x - 1) * ln t) * 1) by nra.
        nra. }
      replace (Gi - snd (euler_gamma_val n (x, y)))
        with ((Gi0 - RiemannInt pr_i0) + (Gi1 - RiemannInt pr_i1) +
              (RiemannInt Hdiff_1 + RiemannInt Hdiff_2) +
              (RiemannInt Hpr_ai - snd (euler_gamma_val n (x, y))))
        by (rewrite Hch_d, Hlin_d, <- Hch_ian, HGi_sum; ring).
      pose proof (Rabs_triang ((Gi0 - RiemannInt pr_i0) + (Gi1 - RiemannInt pr_i1) + (RiemannInt Hdiff_1 + RiemannInt Hdiff_2))
                              (RiemannInt Hpr_ai - snd (euler_gamma_val n (x, y)))).
      pose proof (Rabs_triang ((Gi0 - RiemannInt pr_i0) + (Gi1 - RiemannInt pr_i1))
                              (RiemannInt Hdiff_1 + RiemannInt Hdiff_2)).
      pose proof (Rabs_triang (Gi0 - RiemannInt pr_i0) (Gi1 - RiemannInt pr_i1)).
      pose proof (Rabs_triang (RiemannInt Hdiff_1) (RiemannInt Hdiff_2)).
      rewrite (Rabs_minus_sym Gi0), (Rabs_minus_sym Gi1) in *.
      lra. }
  (* Conclude (Gr, Gi) <> c_zero from uniform lower bound! *)
  intros Heq. inversion Heq as [[HGr0 HGi0]]. subst Gr Gi.
  set (c_lo := / (c_norm2 (x, y) * exp (2 * x + 2 * c_norm2 (x, y)))).
  assert (Hc_lo : 0 < c_lo).
  { unfold c_lo. apply Rinv_0_lt_compat.
    assert (Hn2 : 0 < c_norm2 (x, y)) by (unfold c_norm2; simpl; nra).
    pose proof (exp_pos (2 * x + 2 * c_norm2 (x, y))). nra. }
  destruct (Happrox (sqrt (c_lo / 2)) ltac:(apply sqrt_lt_R0; lra)) as [n [Hn [Hr Hi]]].
  pose proof (euler_gamma_val_norm2_ge n (x, y) ltac:(lia) Hx) as Hge.
  cbn [fst] in Hge. fold c_lo in Hge.
  rewrite Rminus_0_l, Rabs_Ropp in Hr, Hi.
  assert (Hr2 : fst (euler_gamma_val n (x, y)) * fst (euler_gamma_val n (x, y)) < c_lo / 2).
  { change (fst (euler_gamma_val n (x, y)) * fst (euler_gamma_val n (x, y)))
      with (Rsqr (fst (euler_gamma_val n (x, y)))).
    rewrite Rsqr_abs. unfold Rsqr.
    rewrite <- (sqrt_sqrt (c_lo / 2)) by lra.
    pose proof (Rabs_pos (fst (euler_gamma_val n (x, y)))). nra. }
  assert (Hi2 : snd (euler_gamma_val n (x, y)) * snd (euler_gamma_val n (x, y)) < c_lo / 2).
  { change (snd (euler_gamma_val n (x, y)) * snd (euler_gamma_val n (x, y)))
      with (Rsqr (snd (euler_gamma_val n (x, y)))).
    rewrite Rsqr_abs. unfold Rsqr.
    rewrite <- (sqrt_sqrt (c_lo / 2)) by lra.
    pose proof (Rabs_pos (snd (euler_gamma_val n (x, y)))). nra. }
  unfold c_norm2 in Hge. lra.
Qed.
