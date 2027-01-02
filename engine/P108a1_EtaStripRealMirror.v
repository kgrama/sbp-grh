(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108a1_EtaStripRealMirror.v — Terms n^(-s), Mirror Forms, Real Segment
    Non-Vanishing, Zeta/Eta Strip Bridge & Cauchy-Riemann Checks (Sections 1-5 & 7 of P108a).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith Lia Reals Lra Rseries SeqProp List.
From SBP Require Import N05_ContinuousLine N06a_RimDeltaLine N07_ComplexLine N08_SentinelLine
                        P00P_SbpLogHeights P00Q_DecayOscillationCylinder
                        P00R_CylinderEquivalence
                        P85e_EulerSieve P85f_ComplexDirichlet
                        P87c_PsiEtaModular P87d_EtaZeroMirror
                        P87e_CylinderEta P87f_MirrorShellAsymmetry
                        P87j2_BoundaryEtaNonVanishing.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. TERMS n^(-s) AS POINTS OF THE CONTINUOUS COMPLEX LINE                  *)
(** ========================================================================= *)

Definition line_of_nat (n : nat) : R := cenc_exp 0 1 (INR n).

Definition term_rho   (s : C) (n : nat) : R := cline_scale 0 (- fst s) (line_of_nat n).
Definition term_theta (s : C) (n : nat) : R := cline_scale 0 (- snd s) (line_of_nat n).

Theorem line_of_nat_value : forall n,
  (1 <= n)%nat -> cval_exp 0 1 (line_of_nat n) = INR n.
Proof.
  intros n Hn. unfold line_of_nat.
  apply cval_exp_cenc_exp; [lra | apply lt_0_INR; lia].
Qed.

Theorem nat_cpow_neg_on_line : forall n s,
  nat_cpow_neg n s = c_exp_cyl (term_rho s n) (term_theta s n).
Proof.
  intros n [sg t].
  unfold nat_cpow_neg, term_rho, term_theta, line_of_nat, cline_scale, cenc_exp; simpl.
  f_equal; ring.
Qed.

Theorem line_of_nat_mul : forall m n,
  (1 <= m)%nat -> (1 <= n)%nat ->
  line_of_nat (m * n) = cline_add 0 (line_of_nat m) (line_of_nat n).
Proof.
  intros m n Hm Hn.
  assert (HmR : 0 < INR m) by (apply lt_0_INR; lia).
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  unfold line_of_nat, cenc_exp, cline_add.
  rewrite mult_INR, ln_mult by assumption. ring.
Qed.

Theorem term_line_add : forall s m n,
  (1 <= m)%nat -> (1 <= n)%nat ->
  term_rho s (m * n) = cline_add 0 (term_rho s m) (term_rho s n) /\
  term_theta s (m * n) = cline_add 0 (term_theta s m) (term_theta s n).
Proof.
  intros s m n Hm Hn. unfold term_rho, term_theta.
  rewrite (line_of_nat_mul m n Hm Hn).
  split; apply cline_scale_distrib.
Qed.

Lemma line_of_nat_pos : forall n, (2 <= n)%nat -> 0 < line_of_nat n.
Proof.
  intros n Hn. unfold line_of_nat, cenc_exp.
  assert (HnR : 2 <= INR n)
    by (replace 2 with (INR 2) by (simpl; ring); apply le_INR; exact Hn).
  assert (Hln : 0 < ln (INR n)) by (rewrite <- ln_1; apply ln_increasing; lra).
  lra.
Qed.

(** ========================================================================= *)
(** 2. THE SIGN MIRROR ON SIGMA, READ ON THE RADIAL COORDINATE                *)
(** ========================================================================= *)

Theorem term_rho_mirror : forall sg t n,
  term_rho (u_not_sign sg, t) n =
    cline_add 0 (cline_reflect 0 (line_of_nat n))
                (cline_reflect 0 (term_rho (sg, t) n)) /\
  term_theta (u_not_sign sg, t) n = term_theta (sg, t) n.
Proof.
  intros sg t n.
  unfold term_rho, term_theta, cline_scale, cline_add, cline_reflect, u_not_sign; simpl.
  split; ring.
Qed.

Theorem term_rho_mirror_fixed_iff : forall sg t n,
  (2 <= n)%nat ->
  (term_rho (u_not_sign sg, t) n = term_rho (sg, t) n <-> sg = u_sign_mirror).
Proof.
  intros sg t n Hn.
  pose proof (line_of_nat_pos n Hn) as Hx.
  rewrite <- u_not_sign_fixpoint.
  unfold term_rho, cline_scale; simpl.
  split; intros H.
  - assert (Hm : (u_not_sign sg - sg) * line_of_nat n = 0) by lra.
    destruct (Rmult_integral _ _ Hm); lra.
  - rewrite H. reflexivity.
Qed.

(** ========================================================================= *)
(** 3. THE RIEMANN STATEMENT AND ITS MIRROR FORMS                             *)
(** ========================================================================= *)

Definition eta_zero (s : C) : Prop :=
  exists E : C, c_lim (eta_partial s) E /\ c_is_zero E.

Definition riemann_hypothesis : Prop :=
  forall s, in_critical_strip s -> eta_zero s -> fst s = u_sign_mirror.

Definition zero_fixed_by_mirror : Prop :=
  forall s, in_critical_strip s -> eta_zero s -> u_not_sign (fst s) = fst s.

Definition zero_term_fixed_by_mirror : Prop :=
  forall s, in_critical_strip s -> eta_zero s ->
    term_rho (u_not_sign (fst s), snd s) 2 = term_rho s 2.

(** 1D rim coordinate of a strip point: [2 * Re(s) - 1], sending boundaries
    [0, 1] to the rims [±1], the critical line [1/2] to the off-line sentinel [0],
    and off-line strip points strictly into [in_rim_open] ([1 > w > -1; w <> 0]). *)
Definition strip_rim_coord (s : C) : R := unit_to_rim (fst s).

Theorem riemann_iff_no_rim_open_zero :
  riemann_hypothesis <->
    (forall s, in_rim_open (strip_rim_coord s) -> ~ eta_zero s).
Proof.
  unfold riemann_hypothesis, strip_rim_coord, in_critical_strip. split.
  - intros Hrh s Hrim Hz.
    destruct (proj2 (unit_to_rim_open_iff (fst s)) Hrim) as [Hu Hne].
    exact (Hne (Hrh s Hu Hz)).
  - intros Hno s Hs Hz.
    destruct (Req_dec (fst s) u_sign_mirror) as [Heq | Hne]; [exact Heq |].
    exfalso. apply (Hno s); [apply (proj1 (unit_to_rim_open_iff (fst s))); exact (conj Hs Hne) | exact Hz].
Qed.

(** For [Re(s) > 0], the leading term [n = 1] sits on the positive rim [+1],
    while every higher term [n >= 2] has magnitude strictly in [in_rim_open]
    ([1 > |n^(-s)| > -1 /\ |n^(-s)| <> 0]). *)
Theorem term_mag_rim_partition : forall s : C,
  0 < fst s ->
  on_rim (c_abs (nat_cpow_neg 1%nat s)) /\
  (forall n : nat, (2 <= n)%nat -> in_rim_open (c_abs (nat_cpow_neg n s))).
Proof.
  intros [sg t] Hsg; cbn [fst] in Hsg. split.
  - rewrite nat_cpow_neg_on_line, c_exp_cyl_abs.
    unfold term_rho, cline_scale, line_of_nat, cenc_exp; cbn [fst INR].
    rewrite ln_1. replace (0 + - sg * (0 + 1 * 0 - 0)) with 0 by ring.
    rewrite exp_0. left; reflexivity.
  - intros n Hn. rewrite nat_cpow_neg_on_line, c_exp_cyl_abs.
    pose proof (line_of_nat_pos n Hn) as Hpos.
    unfold term_rho, cline_scale; cbn [fst].
    assert (Hneg : 0 + - sg * (line_of_nat n - 0) < 0) by nra.
    assert (Hlt1 : exp (0 + - sg * (line_of_nat n - 0)) < 1)
      by (rewrite <- exp_0; apply exp_increasing; exact Hneg).
    pose proof (exp_pos (0 + - sg * (line_of_nat n - 0))).
    unfold in_rim_open; lra.
Qed.

Theorem riemann_iff_zero_fixed_by_mirror :
  riemann_hypothesis <-> zero_fixed_by_mirror.
Proof.
  unfold riemann_hypothesis, zero_fixed_by_mirror.
  split; intros H s Hs Hz.
  - apply (proj2 (u_not_sign_fixpoint (fst s))). apply H; assumption.
  - apply (proj1 (u_not_sign_fixpoint (fst s))). apply H; assumption.
Qed.

Theorem riemann_iff_zero_term_fixed :
  riemann_hypothesis <-> zero_term_fixed_by_mirror.
Proof.
  unfold riemann_hypothesis, zero_term_fixed_by_mirror.
  split; intros H s Hs Hz; destruct s as [sg t]; simpl in *.
  - apply (proj2 (term_rho_mirror_fixed_iff sg t 2 ltac:(lia))).
    apply (H (sg, t)); assumption.
  - apply (proj1 (term_rho_mirror_fixed_iff sg t 2 ltac:(lia))).
    apply (H (sg, t)); assumption.
Qed.

Theorem riemann_of_right_half_strip_zero_free :
  (forall sg t, 1 / 2 < sg < 1 -> ~ eta_zero (sg, t)) ->
  riemann_hypothesis.
Proof.
  intros Hright [sg t] [Hs0 Hs1] Hz.
  cbn [fst snd] in *.
  exact (eta_zero_half_plane_implies_critical_line Hright sg t (conj Hs0 Hs1) Hz).
Qed.

(** ========================================================================= *)
(** 4. THE SEGMENT t = 0 OF THE STRIP                                         *)
(** ========================================================================= *)

Theorem no_eta_zero_on_real_segment : forall sg,
  in_critical_strip (sg, 0) -> ~ eta_zero (sg, 0).
Proof.
  intros sg [Hsg0 Hsg1] Hz. cbn [fst snd] in *.
  apply (cyl_eta_nonzero_on_real_axis (sg - u_sign_mirror) ltac:(unfold u_sign_mirror; lra)).
  apply (proj2 (cyl_eta_zero_iff (sg - u_sign_mirror) 0)).
  replace (cyl_to_strip (sg - u_sign_mirror) 0) with (sg, 0)
    by (unfold cyl_to_strip; f_equal; ring).
  exact Hz.
Qed.

Theorem riemann_holds_on_real_segment : forall sg,
  in_critical_strip (sg, 0) -> eta_zero (sg, 0) -> sg = u_sign_mirror.
Proof.
  intros sg Hs Hz. exfalso. exact (no_eta_zero_on_real_segment sg Hs Hz).
Qed.

(** ========================================================================= *)
(** 5. LEMMA LINKS: P00P LOG BOUNDS, ETA-ZETA FACTOR & CONJUGATE SYMMETRY     *)
(** ========================================================================= *)

(** Link to P00P_SbpLogHeights: `term_rho s n` is the exact tight upper and
    lower SBP log-bound of `|n^(-s)|`. *)
Theorem term_sbp_log_bound : forall s n,
  c_abs (nat_cpow_neg n s) = cval_exp 0 1 (term_rho s n) /\
  sbp_log_bound true  (c_abs (nat_cpow_neg n s)) (term_rho s n) /\
  sbp_log_bound false (c_abs (nat_cpow_neg n s)) (term_rho s n).
Proof.
  intros s n.
  assert (Heq : c_abs (nat_cpow_neg n s) = cval_exp 0 1 (term_rho s n)).
  { rewrite nat_cpow_neg_on_line, c_exp_cyl_abs, cval_exp_0_1. reflexivity. }
  split; [exact Heq | split].
  - unfold sbp_log_bound. rewrite <- Heq, Rabs_pos_eq by apply c_abs_nonneg. lra.
  - unfold sbp_log_bound. rewrite <- Heq. lra.
Qed.

(** Link to `P87c_PsiEtaModular.eta_factor` & `P87d_EtaZeroMirror.eta_factor_nonzero_strip`:
    The conversion factor `1 - 2^(1-s) = 1 - 2 * 2^(-s)` NEVER vanishes in the
    critical strip `0 < Re(s) < 1`. *)
Theorem eta_zeta_factor_nonzero_in_strip : forall s,
  in_critical_strip s -> eta_factor s <> c_zero.
Proof.
  intros s Hs. exact (eta_factor_nonzero_strip s Hs).
Qed.

(** Limit bridge: whenever `zeta_partial s` converges to `Z` and `eta_partial s`
    converges to `E`, they satisfy `E = eta_factor s * Z` identically! *)
Theorem eta_zeta_limit_relation : forall s Z E,
  c_lim (zeta_partial s) Z ->
  c_lim (eta_partial s) E ->
  E = c_mul (eta_factor s) Z.
Proof.
  exact eta_zeta_lim_gt_1.
Qed.

(** Conjugate symmetry of `eta_zero` via `P87d_EtaZeroMirror.eta_zero_conj_dir`. *)
Theorem eta_zero_conj_iff : forall s,
  eta_zero s <-> eta_zero (c_conj s).
Proof.
  intros [sg t]. split; [apply eta_zero_conj_dir |].
  intros H. apply eta_zero_conj_dir in H.
  replace (c_conj (c_conj (sg, t))) with (sg, t) in H
    by (unfold c_conj; simpl; f_equal; ring).
  exact H.
Qed.

(** ========================================================================= *)
(** 7. CRITICAL-STRIP MIRROR INVARIANCE, ETA CONVERGENCE & ZETA CONSTRUCTION  *)
(** ========================================================================= *)

(** Strip mirror preservation via 1D rim-negation ([N06a_RimDeltaLine]). *)
Theorem mirror_preserves_critical_strip : forall s,
  in_critical_strip s <-> in_critical_strip (u_not_sign (fst s), snd s).
Proof.
  intros [sg t]. unfold in_critical_strip; cbn [fst].
  rewrite !unit_to_rim_in_interval_iff, unit_to_rim_not_sign.
  exact (rim_interval_neg_closed (unit_to_rim sg)).
Qed.

(** Full complex convergence of `eta_partial s` throughout the critical strip. *)
Theorem eta_exists_in_strip : forall s,
  in_critical_strip s ->
  exists E : C, c_lim (eta_partial s) E.
Proof.
  intros s [Hpos _]. apply eta_converges_re_pos; exact Hpos.
Qed.

(** Critical-strip continuation of zeta via `Z := eta(s) / (1 - 2^(1-s))`:
    for every `s` in `0 < Re(s) < 1`, constructs `E` and `Z` such that
    `eta_partial s -> E`, `(1 - 2^(1-s)) * Z = E`, and `Z = 0 <-> eta_zero s`. *)
Theorem zeta_in_strip_exists : forall s,
  in_critical_strip s ->
  exists E Z : C,
    c_lim (eta_partial s) E /\
    c_mul (eta_factor s) Z = E /\
    (c_is_zero Z <-> eta_zero s).
Proof.
  intros s Hs.
  destruct (eta_exists_in_strip s Hs) as [E HE].
  pose proof (eta_zeta_factor_nonzero_in_strip s Hs) as Hfnz.
  set (f := eta_factor s).
  set (Z := c_mul (c_inv f) E).
  assert (Hmul : c_mul f Z = E).
  { unfold Z.
    replace (c_mul f (c_mul (c_inv f) E)) with (c_mul (c_mul f (c_inv f)) E)
      by (destruct f as [fr fi], (c_inv (fr, fi)) as [ir ii], E as [er ei];
          unfold c_mul; simpl; f_equal; ring).
    rewrite c_mul_inv_r by exact Hfnz.
    destruct E as [er ei]; unfold c_mul, c_one; simpl; f_equal; ring. }
  exists E, Z. split; [exact HE | split; [exact Hmul | split]].
  - intros HZ. unfold c_is_zero in HZ. rewrite HZ in Hmul.
    assert (HE0 : E = c_zero).
    { rewrite <- Hmul. destruct f as [fr fi]; unfold c_mul, c_zero; simpl; f_equal; ring. }
    exists E. split; [exact HE | exact HE0].
  - intros [E' [HE' HE'0]].
    assert (HeqE : E = E').
    { destruct HE as [Hre Him], HE' as [Hre' Him'], E as [er ei], E' as [er' ei'];
        simpl in *.
      f_equal; [exact (UL_sequence _ _ _ Hre Hre') | exact (UL_sequence _ _ _ Him Him')]. }
    clear Hmul. unfold c_is_zero in *. subst E' E.
    unfold Z. destruct (c_inv f) as [ir ii]; unfold c_mul, c_zero; simpl; f_equal; ring.
Qed.

(** For ALL `1 < Re(s)`, both `eta_partial s` and `zeta_partial s` converge
    and satisfy the exact identity `E = (1 - 2^(1-s)) * Z`. *)
Theorem zeta_eta_agree_re_gt_1 : forall s,
  1 < fst s ->
  exists E Z : C,
    c_lim (eta_partial s) E /\
    c_lim (zeta_partial s) Z /\
    E = c_mul (eta_factor s) Z.
Proof.
  intros s Hsg.
  destruct (eta_converges_re_pos s ltac:(lra)) as [E HE].
  destruct (zeta_converges_re_gt_1 s Hsg) as [Z HZ].
  exists E, Z. split; [exact HE | split; [exact HZ |]].
  exact (eta_zeta_limit_relation s Z E HZ HE).
Qed.

(** Pure composition of `P85f_ComplexDirichlet` Row 6:
    for ALL `1 < Re(s)`, `zeta(s)` exists, is nonzero, and equals the Euler product limit. *)
Theorem riemann_euler_product_re_gt_1 : forall s,
  1 < fst s ->
  exists Z : C,
    c_lim (zeta_partial s) Z /\
    ~ c_is_zero Z /\
    c_lim (fun P => euler_partial (primes_up_to P) s) Z.
Proof.
  intros s Hsg.
  destruct (zeta_converges_re_gt_1 s Hsg) as [Z HZ].
  exists Z. split; [exact HZ | split].
  - exact (zeta_nonzero_re_gt_1 s Z Hsg HZ).
  - exact (euler_product_converges_to_zeta s Z Hsg HZ).
Qed.

(** Explicit real-segment sign of zeta in the critical strip:
    for all [0 < sg < 1], [eta(sg) > 0] and [1 - 2^(1 - sg) < 0],
    so [zeta(sg) < 0] and [Im(zeta(sg)) = 0]. *)
Theorem zeta_real_negative_in_strip : forall sg : R,
  0 < sg -> sg < 1 ->
  exists E Z : C,
    c_lim (eta_partial (sg, 0)) E /\
    c_mul (eta_factor (sg, 0)) Z = E /\
    0 < fst E /\ snd E = 0 /\
    fst Z < 0 /\ snd Z = 0.
Proof.
  intros sg Hsg0 Hsg1.
  destruct (eta_real_converges_and_nonzero_in_critical_strip sg Hsg0 Hsg1)
    as [E [HE [Hlo0 [[Hlo1 _] [Hsn _]]]]].
  assert (Hef_eval : eta_factor (sg, 0) = (1 - 2 * exp (- sg * ln 2), 0)).
  { unfold eta_factor, c_sub, c_one, c_scale, nat_cpow_neg, c_exp_cyl, cyl_decode.
    cbn [fst snd].
    destruct (ccx_0_1_eval (- sg * ln (INR 2)) (- 0 * ln (INR 2))) as [Hre Him].
    rewrite Hre, Him.
    replace (- 0 * ln (INR 2)) with 0 by ring.
    rewrite cos_0, sin_0. replace (INR 2) with 2 by (simpl; ring).
    f_equal; ring. }
  assert (Hef_neg : 1 - 2 * exp (- sg * ln 2) < 0).
  { assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
    replace (2 * exp (- sg * ln 2)) with (exp ((1 - sg) * ln 2)).
    - pose proof (exp_increasing 0 ((1 - sg) * ln 2) ltac:(nra)) as Hgt.
      rewrite exp_0 in Hgt; lra.
    - replace ((1 - sg) * ln 2) with (ln 2 + - sg * ln 2) by ring.
      rewrite exp_plus, exp_ln by lra. ring. }
  set (f0 := 1 - 2 * exp (- sg * ln 2)).
  set (Z := (fst E / f0, 0)).
  exists E, Z.
  assert (Hmul : c_mul (eta_factor (sg, 0)) Z = E).
  { rewrite Hef_eval. destruct E as [er ei]; simpl in *. subst ei.
    unfold Z, f0, c_mul; simpl. f_equal; [field; lra | ring]. }
  assert (HE_pos : 0 < fst E).
  { assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
    assert (He2 : exp (- sg * ln 2) < 1) by (rewrite <- exp_0; apply exp_increasing; nra).
    lra. }
  split; [exact HE | split; [exact Hmul | split; [exact HE_pos | split; [exact Hsn | split; [| reflexivity]]]]].
  unfold Z; simpl.
  apply (Rmult_lt_reg_r (- f0)); [unfold f0; lra |].
  replace (fst E / f0 * - f0) with (- fst E) by (field; unfold f0; lra).
  lra.
Qed.

(** Termwise real-axis differentiability of every Dirichlet eta partial sum
    [N >= 0] on all of [R]:
      [d/dsg (Re (eta_partial (sg, 0) N)) =
       sum_{n=1}^N (-1)^n * ln n * exp (- sg * ln n)]. *)
Fixpoint eta_real_deriv_partial (sg : R) (N : nat) : R :=
  match N with
  | 0%nat => 0
  | S k => eta_real_deriv_partial sg k +
           pow (- 1) (S k) * ln (INR (S k)) * exp (- sg * ln (INR (S k)))
  end.

Theorem eta_partial_real_derivable : forall (N : nat) (sg : R),
  derivable_pt_lim (fun x => fst (eta_partial (x, 0) N)) sg (eta_real_deriv_partial sg N).
Proof.
  intros N sg. induction N as [| k IH].
  - unfold eta_partial, c_sum_from1; cbn [c_sum fst eta_real_deriv_partial].
    apply derivable_pt_lim_const.
  - assert (Hstep : forall x,
      fst (eta_partial (x, 0) (S k)) =
      fst (eta_partial (x, 0) k) +
      pow (- 1) k * exp (- x * ln (INR (S k)))).
    { intro x. unfold eta_partial, c_sum_from1. cbn [c_sum].
      unfold c_add, c_scale, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
      destruct (ccx_0_1_eval (- x * ln (INR (S k))) (- 0 * ln (INR (S k)))) as [Hre _].
      rewrite Hre.
      replace (S k - 1)%nat with k by lia.
      replace (- 0 * ln (INR (S k))) with 0 by ring.
      rewrite cos_0. ring. }
    assert (Hterm : derivable_pt_lim
      (fun x => pow (- 1) k * exp (- x * ln (INR (S k)))) sg
      (pow (- 1) (S k) * ln (INR (S k)) * exp (- sg * ln (INR (S k))))).
    { set (L := ln (INR (S k))).
      assert (Hlin : derivable_pt_lim (fun x => - x * L) sg (- L)).
      { replace (- L) with (- 1 * L + - sg * 0) by ring.
        apply derivable_pt_lim_mult; [apply derivable_pt_lim_opp, derivable_pt_lim_id | apply derivable_pt_lim_const]. }
      pose proof (derivable_pt_lim_comp (fun x => - x * L) exp sg (- L) (exp (- sg * L))
                    Hlin (derivable_pt_lim_exp (- sg * L))) as Hcomp.
      pose proof (derivable_pt_lim_scal (fun x => exp (- x * L)) (pow (- 1) k) sg
                    (exp (- sg * L) * - L) Hcomp) as Hsc.
      fold L.
      replace (pow (- 1) (S k) * L * exp (- sg * L))
        with (pow (- 1) k * (exp (- sg * L) * - L)) by (cbn [pow]; ring).
      exact Hsc. }
    cbn [eta_real_deriv_partial].
    pose proof (derivable_pt_lim_plus _ _ _ _ _ IH Hterm) as Hsum.
    intros eps Heps. destruct (Hsum eps Heps) as [d Hd].
    exists d. intros h Hh1 Hh2.
    rewrite !Hstep. apply Hd; assumption.
Qed.

(** Full 2D Cauchy-Riemann equations (holomorphicity) for EVERY finite
    Dirichlet eta partial sum [eta_partial (sg, t) N] on ALL of [C]:
      [du/dsg = dv/dt]  and  [du/dt = - dv/dsg]. *)
Fixpoint eta_du_dsg (sg t : R) (N : nat) : R :=
  match N with
  | 0%nat => 0
  | S k => eta_du_dsg sg t k +
           pow (- 1) (S k) * ln (INR (S k)) * exp (- sg * ln (INR (S k))) *
           cos (t * ln (INR (S k)))
  end.

Fixpoint eta_du_dt (sg t : R) (N : nat) : R :=
  match N with
  | 0%nat => 0
  | S k => eta_du_dt sg t k +
           pow (- 1) (S k) * ln (INR (S k)) * exp (- sg * ln (INR (S k))) *
           sin (t * ln (INR (S k)))
  end.

Theorem eta_partial_cauchy_riemann : forall (N : nat) (sg t : R),
  let u := fun x y => fst (eta_partial (x, y) N) in
  let v := fun x y => snd (eta_partial (x, y) N) in
  derivable_pt_lim (fun x => u x t) sg (eta_du_dsg sg t N) /\
  derivable_pt_lim (fun y => v sg y) t (eta_du_dsg sg t N) /\
  derivable_pt_lim (fun y => u sg y) t (eta_du_dt sg t N) /\
  derivable_pt_lim (fun x => v x t) sg (- eta_du_dt sg t N).
Proof.
  intros N sg t.
  induction N as [| k [IHus [IHvt [IHut IHvs]]]].
  - unfold eta_partial, c_sum_from1; cbn [c_sum fst snd eta_du_dsg eta_du_dt].
    replace (- 0) with 0 by ring.
    repeat split; apply derivable_pt_lim_const.
  - set (L := ln (INR (S k))).
    assert (Hu_step : forall x y,
      fst (eta_partial (x, y) (S k)) =
      fst (eta_partial (x, y) k) + pow (- 1) k * exp (- x * L) * cos (y * L)).
    { intros x y. unfold eta_partial, c_sum_from1; cbn [c_sum].
      unfold c_add, c_scale, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd]; fold L.
      destruct (ccx_0_1_eval (- x * L) (- y * L)) as [Hre _].
      rewrite Hre.
      replace (S k - 1)%nat with k by lia.
      replace (- y * L) with (- (y * L)) by ring.
      rewrite cos_neg. ring. }
    assert (Hv_step : forall x y,
      snd (eta_partial (x, y) (S k)) =
      snd (eta_partial (x, y) k) + (- pow (- 1) k) * exp (- x * L) * sin (y * L)).
    { intros x y. unfold eta_partial, c_sum_from1; cbn [c_sum].
      unfold c_add, c_scale, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd]; fold L.
      destruct (ccx_0_1_eval (- x * L) (- y * L)) as [_ Him].
      rewrite Him.
      replace (S k - 1)%nat with k by lia.
      replace (- y * L) with (- (y * L)) by ring.
      rewrite sin_neg. ring. }
    assert (Hlin_x : derivable_pt_lim (fun x => - x * L) sg (- L)).
    { replace (- L) with (- 1 * L + - sg * 0) by ring.
      apply derivable_pt_lim_mult; [apply derivable_pt_lim_opp, derivable_pt_lim_id | apply derivable_pt_lim_const]. }
    assert (Hexp_x : derivable_pt_lim (fun x => exp (- x * L)) sg (exp (- sg * L) * - L)).
    { exact (derivable_pt_lim_comp (fun x => - x * L) exp sg (- L) (exp (- sg * L))
               Hlin_x (derivable_pt_lim_exp (- sg * L))). }
    assert (Hlin_y : derivable_pt_lim (fun y => y * L) t L).
    { intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h H1 _.
      replace (((t + h) * L - t * L) / h - L) with 0 by (field; exact H1).
      rewrite Rabs_R0; exact Heps. }
    assert (Hcos_y : derivable_pt_lim (fun y => cos (y * L)) t (- sin (t * L) * L)).
    { exact (derivable_pt_lim_comp (fun y => y * L) cos t L (- sin (t * L))
               Hlin_y (derivable_pt_lim_cos (t * L))). }
    assert (Hsin_y : derivable_pt_lim (fun y => sin (y * L)) t (cos (t * L) * L)).
    { exact (derivable_pt_lim_comp (fun y => y * L) sin t L (cos (t * L))
               Hlin_y (derivable_pt_lim_sin (t * L))). }
    cbn [eta_du_dsg eta_du_dt]. fold L.
    split; [| split; [| split]].
    + (* du / dsg *)
      assert (Ht : derivable_pt_lim (fun x => pow (- 1) k * exp (- x * L) * cos (t * L)) sg
                     (pow (- 1) (S k) * L * exp (- sg * L) * cos (t * L))).
      { pose proof (derivable_pt_lim_scal (fun x => exp (- x * L)) (pow (- 1) k * cos (t * L)) sg
                      (exp (- sg * L) * - L) Hexp_x) as Hs.
        intros eps Heps. destruct (Hs eps Heps) as [d Hd].
        exists d. intros h H1 H2.
        replace ((pow (- 1) k * exp (- (sg + h) * L) * cos (t * L) -
                  pow (- 1) k * exp (- sg * L) * cos (t * L)) / h -
                 pow (- 1) (S k) * L * exp (- sg * L) * cos (t * L))
          with ((mult_real_fct (pow (- 1) k * cos (t * L)) (fun x => exp (- x * L)) (sg + h) -
                 mult_real_fct (pow (- 1) k * cos (t * L)) (fun x => exp (- x * L)) sg) / h -
                pow (- 1) k * cos (t * L) * (exp (- sg * L) * - L))
          by (unfold mult_real_fct; cbn [pow]; field; exact H1).
        apply Hd; assumption. }
      pose proof (derivable_pt_lim_plus _ _ _ _ _ IHus Ht) as Hp.
      intros eps Heps. destruct (Hp eps Heps) as [d Hd].
      exists d. intros h H1 H2. rewrite !Hu_step. apply Hd; assumption.
    + (* dv / dt *)
      assert (Ht : derivable_pt_lim (fun y => (- pow (- 1) k) * exp (- sg * L) * sin (y * L)) t
                     (pow (- 1) (S k) * L * exp (- sg * L) * cos (t * L))).
      { pose proof (derivable_pt_lim_scal (fun y => sin (y * L)) (- pow (- 1) k * exp (- sg * L)) t
                      (cos (t * L) * L) Hsin_y) as Hs.
        intros eps Heps. destruct (Hs eps Heps) as [d Hd].
        exists d. intros h H1 H2.
        replace ((- pow (- 1) k * exp (- sg * L) * sin ((t + h) * L) -
                  - pow (- 1) k * exp (- sg * L) * sin (t * L)) / h -
                 pow (- 1) (S k) * L * exp (- sg * L) * cos (t * L))
          with ((mult_real_fct (- pow (- 1) k * exp (- sg * L)) (fun y => sin (y * L)) (t + h) -
                 mult_real_fct (- pow (- 1) k * exp (- sg * L)) (fun y => sin (y * L)) t) / h -
                - pow (- 1) k * exp (- sg * L) * (cos (t * L) * L))
          by (unfold mult_real_fct; cbn [pow]; field; exact H1).
        apply Hd; assumption. }
      pose proof (derivable_pt_lim_plus _ _ _ _ _ IHvt Ht) as Hp.
      intros eps Heps. destruct (Hp eps Heps) as [d Hd].
      exists d. intros h H1 H2. rewrite !Hv_step. apply Hd; assumption.
    + (* du / dt *)
      assert (Ht : derivable_pt_lim (fun y => pow (- 1) k * exp (- sg * L) * cos (y * L)) t
                     (pow (- 1) (S k) * L * exp (- sg * L) * sin (t * L))).
      { pose proof (derivable_pt_lim_scal (fun y => cos (y * L)) (pow (- 1) k * exp (- sg * L)) t
                      (- sin (t * L) * L) Hcos_y) as Hs.
        intros eps Heps. destruct (Hs eps Heps) as [d Hd].
        exists d. intros h H1 H2.
        replace ((pow (- 1) k * exp (- sg * L) * cos ((t + h) * L) -
                  pow (- 1) k * exp (- sg * L) * cos (t * L)) / h -
                 pow (- 1) (S k) * L * exp (- sg * L) * sin (t * L))
          with ((mult_real_fct (pow (- 1) k * exp (- sg * L)) (fun y => cos (y * L)) (t + h) -
                 mult_real_fct (pow (- 1) k * exp (- sg * L)) (fun y => cos (y * L)) t) / h -
                pow (- 1) k * exp (- sg * L) * (- sin (t * L) * L))
          by (unfold mult_real_fct; cbn [pow]; field; exact H1).
        apply Hd; assumption. }
      pose proof (derivable_pt_lim_plus _ _ _ _ _ IHut Ht) as Hp.
      intros eps Heps. destruct (Hp eps Heps) as [d Hd].
      exists d. intros h H1 H2. rewrite !Hu_step. apply Hd; assumption.
    + (* dv / dsg = - du / dt *)
      assert (Ht : derivable_pt_lim (fun x => (- pow (- 1) k) * exp (- x * L) * sin (t * L)) sg
                     (- (pow (- 1) (S k) * L * exp (- sg * L) * sin (t * L)))).
      { pose proof (derivable_pt_lim_scal (fun x => exp (- x * L)) (- pow (- 1) k * sin (t * L)) sg
                      (exp (- sg * L) * - L) Hexp_x) as Hs.
        intros eps Heps. destruct (Hs eps Heps) as [d Hd].
        exists d. intros h H1 H2.
        replace ((- pow (- 1) k * exp (- (sg + h) * L) * sin (t * L) -
                  - pow (- 1) k * exp (- sg * L) * sin (t * L)) / h -
                 - (pow (- 1) (S k) * L * exp (- sg * L) * sin (t * L)))
          with ((mult_real_fct (- pow (- 1) k * sin (t * L)) (fun x => exp (- x * L)) (sg + h) -
                 mult_real_fct (- pow (- 1) k * sin (t * L)) (fun x => exp (- x * L)) sg) / h -
                - pow (- 1) k * sin (t * L) * (exp (- sg * L) * - L))
          by (unfold mult_real_fct; cbn [pow]; field; exact H1).
        apply Hd; assumption. }
      replace (- (eta_du_dt sg t k + pow (- 1) (S k) * L * exp (- sg * L) * sin (t * L)))
        with (- eta_du_dt sg t k + - (pow (- 1) (S k) * L * exp (- sg * L) * sin (t * L))) by ring.
      pose proof (derivable_pt_lim_plus _ _ _ _ _ IHvs Ht) as Hp.
      intros eps Heps. destruct (Hp eps Heps) as [d Hd].
      exists d. intros h H1 H2. rewrite !Hv_step. apply Hd; assumption.
Qed.
