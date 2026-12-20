(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ad2_PolyhedronRelaxFejer.v — P03e Polyhedron Budget Shrink,
 *   Poincare Ricci-Flow Pinch, Damped Convex-Relaxation Dynamics, Blind Fejer
 *   Projection, and Idele-Spectral Collapse Bridge (Sections 4, 5b, 6b, 7, 7B, 7C, 8 of P87ad)
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith List Reals Lra Lia.
From SBP Require Import N01_SignMirrorLine N04_GrayLine N05_ContinuousLine
                        N23_IdeleNormLine N24_ExplicitSpectralLine
                        P00C_Integers P00D_GrayAdder P00R_CylinderEquivalence
                        P00W_HeterodyneSeesaw P03a_SiegelBoundCylinder
                        P03b_PeterssonBoundCylinder P03e_HalfSpacePolyhedron
                        P03f_ClosedSurfaceConsolidation
                        P85n1_PrimeAbelCancel
                        P87ad1_GraySpectralPinpoint.
From SBP Require Export P03e1_PolyhedronFejerRelax.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 4. HILBERT-POLYA SPECTRAL BOUND -> P03e POLYHEDRON BUDGET SHRINK          *)
(** ========================================================================= *)

Theorem hilbert_polya_shrinks_grh_polyhedron :
  forall d q phi_q c_q eps C0,
  0 <= eps -> 0 <= C0 ->
  (forall X, (1 <= X)%nat ->
     prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X))) ->
  forall X, (1 <= X)%nat ->
    exists h_main V_norm err_lo err_hi,
      in_polyhedron
        (grh_polyhedron_4 ((C0 + 1) * exp (eps * ln (INR X)))
                          (exp (ln (INR X) / 2)) 1
                          (prime_remainder d q X phi_q c_q))
        [h_main; V_norm; err_lo; err_hi].
Proof.
  intros d q phi_q c_q eps C0 Heps HC0 Hspec X HX.
  apply grh_polyhedron_4_feasible_iff.
  assert (HXR : 1 <= INR X) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HX).
  assert (Hln0 : 0 <= ln (INR X)).
  { rewrite <- ln_1. destruct HXR as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  assert (He1 : 1 <= exp (eps * ln (INR X))).
  { rewrite <- exp_0. assert (H0 : 0 <= eps * ln (INR X)) by nra.
    destruct H0 as [Hl | <-]; [left; apply exp_increasing; exact Hl | right; reflexivity]. }
  pose proof (Hspec X HX) as Hdx.
  assert (Hmul : exp (ln (INR X) / 2) * prime_remainder d q X phi_q c_q <=
                 exp (ln (INR X) / 2) * (C0 * exp ((eps - 1 / 2) * ln (INR X))))
    by (apply Rmult_le_compat_l; [left; apply exp_pos | exact Hdx]).
  replace (exp (ln (INR X) / 2) * (C0 * exp ((eps - 1 / 2) * ln (INR X))))
    with (C0 * (exp (ln (INR X) / 2) * exp ((eps - 1 / 2) * ln (INR X)))) in Hmul by ring.
  rewrite <- exp_plus in Hmul.
  replace (ln (INR X) / 2 + (eps - 1 / 2) * ln (INR X)) with (eps * ln (INR X)) in Hmul by field.
  lra.
Qed.

(** Unconditional single-point reduction: [grh_gray_spectral_pinpoint] shrinks
    [P03e.grh_polyhedron_4] to [eps] for EVERY [0 <= eps]. *)
Theorem grh_polyhedron_of_gray_spectral_pinpoint :
  forall d q phi_q c_q eps,
  0 <= eps ->
  grh_gray_spectral_pinpoint d q phi_q c_q ->
  exists C0, 0 <= C0 /\
  forall X, (1 <= X)%nat ->
    exists h_main V_norm err_lo err_hi,
      in_polyhedron
        (grh_polyhedron_4 (C0 * exp (eps * ln (INR X)))
                          (exp (ln (INR X) / 2)) 1
                          (prime_remainder d q X phi_q c_q))
        [h_main; V_norm; err_lo; err_hi].
Proof.
  intros d q phi_q c_q eps Heps [W [gs [H [modes [HW [Hherm [Hall Henv]]]]]]].
  set (C0 := spectral_weight_sum modes).
  assert (HC0 : 0 <= C0) by (unfold C0; apply spectral_weight_sum_nonneg).
  exists (C0 + 1). split; [lra |].
  apply (hilbert_polya_shrinks_grh_polyhedron d q phi_q c_q eps C0 Heps HC0).
  intros X HX.
  pose proof (Henv X HX) as Hle.
  rewrite (hermitian_modes_collapse_to_half_decay
             (gray_mirror_grid W gs) H modes X Hherm Hall) in Hle.
  assert (HXR : 1 <= INR X) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HX).
  assert (Hln0 : 0 <= ln (INR X)).
  { rewrite <- ln_1. destruct HXR as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  assert (Hexp_le : exp ((- 1 / 2) * ln (INR X)) <= exp ((eps - 1 / 2) * ln (INR X))).
  { assert (Harg : (- 1 / 2) * ln (INR X) <= (eps - 1 / 2) * ln (INR X)) by nra.
    destruct Harg as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite Heq; right; reflexivity]. }
  apply Rle_trans with (C0 * exp ((- 1 / 2) * ln (INR X))); [exact Hle |].
  apply Rmult_le_compat_l; [exact HC0 | exact Hexp_le].
Qed.

(** Unconditional: Poincare S^3 Ricci-flow contraction on the pinpoint forces
    every [snd lam = 0] (zero on [u_sign_mirror = 1/2]) and shrinks
    [P03e.grh_polyhedron_4] to [eps] for EVERY [0 <= eps]. *)
Theorem grh_polyhedron_of_poincare_gray_pinpoint :
  forall d q phi_q c_q eps,
  0 <= eps ->
  grh_poincare_gray_pinpoint d q phi_q c_q ->
  exists C0, 0 <= C0 /\
  forall X, (1 <= X)%nat ->
    exists h_main V_norm err_lo err_hi,
      in_polyhedron
        (grh_polyhedron_4 (C0 * exp (eps * ln (INR X)))
                          (exp (ln (INR X) / 2)) 1
                          (prime_remainder d q X phi_q c_q))
        [h_main; V_norm; err_lo; err_hi].
Proof.
  intros d q phi_q c_q eps Heps [c [R0 [modes [Hc0 [Hc1 [HR0 [Hall Henv]]]]]]].
  set (ms := map (fun m : (Z -> C) * C * R * Quat => let '(f, lam, w, _) := m in (f, lam, w)) modes).
  set (C0 := spectral_weight_sum ms).
  assert (HC0 : 0 <= C0) by (unfold C0; apply spectral_weight_sum_nonneg).
  assert (Hcollapse : forall X,
    spectral_mode_envelope X ms = C0 * exp ((- 1 / 2) * ln (INR X))).
  { intro X. unfold ms, C0. clear Henv HC0.
    induction modes as [| [[[f lam] w] qk] rest IH]; simpl; [ring |].
    inversion Hall as [| ? ? Hhd Hrest]; subst.
    destruct Hhd as [_ Hricci].
    pose proof (ricci_flow_pinches_defect_to_zero c R0 (snd lam) Hc0 Hc1 HR0 Hricci) as Hs0.
    rewrite Hs0, (IH Hrest).
    unfold u_sign_mirror.
    replace (1 / 2 - 0 - 1) with (- 1 / 2) by field.
    ring. }
  exists (C0 + 1). split; [lra |].
  apply (hilbert_polya_shrinks_grh_polyhedron d q phi_q c_q eps C0 Heps HC0).
  intros X HX.
  pose proof (Henv X HX) as Hle.
  fold ms in Hle. rewrite Hcollapse in Hle.
  assert (HXR : 1 <= INR X) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HX).
  assert (Hln0 : 0 <= ln (INR X)).
  { rewrite <- ln_1. destruct HXR as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  assert (Hexp_le : exp ((- 1 / 2) * ln (INR X)) <= exp ((eps - 1 / 2) * ln (INR X))).
  { assert (Harg : (- 1 / 2) * ln (INR X) <= (eps - 1 / 2) * ln (INR X)) by nra.
    destruct Harg as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite Heq; right; reflexivity]. }
  apply Rle_trans with (C0 * exp ((- 1 / 2) * ln (INR X))); [exact Hle |].
  apply Rmult_le_compat_l; [exact HC0 | exact Hexp_le].
Qed.

(** ========================================================================= *)
(** 7. UNIVERSAL POINCARE RICCI-FLOW PINCH FOR ALL P03e POLYHEDRA             *)
(** ========================================================================= *)

(** Static-point defect-contraction predicate for [P03e] polyhedra
    (logically equivalent to [in_polyhedron H pt], kept for downstream
    compatibility; see [P03e1_PolyhedronFejerRelax] for [hs_defect],
    moving-iterate damped convex-relaxation dynamics [poly_relax_iter],
    and blind orthogonal half-space projection [proj_halfspace]). *)
Definition polyhedron_ricci_contracted
  (c R0 : R) (H : list HalfSpace) (pt : list R) : Prop :=
  0 < c /\ c < 1 /\ 0 <= R0 /\
  Forall (fun hs => forall k : nat, hs_defect hs pt <= ricci_flow_iter c R0 k) H.

(** Static-point pinch: if every half-space defect at [pt] is bounded by
    [ricci_flow_iter c R0 k] for all [k], then [in_polyhedron H pt]. *)
Theorem ricci_flow_pinches_polyhedron :
  forall c R0 H pt,
  polyhedron_ricci_contracted c R0 H pt ->
  in_polyhedron H pt.
Proof.
  intros c R0 H pt [Hc0 [Hc1 [HR0 Hall]]].
  unfold in_polyhedron.
  induction Hall as [| hs rest Hhs Hrest IH]; constructor; [| exact IH].
  unfold in_halfspace.
  assert (Hdef0 : hs_defect hs pt = 0).
  { apply (ricci_flow_pinches_defect_to_zero c R0 (hs_defect hs pt) Hc0 Hc1 HR0).
    intro k.
    assert (Hnn : 0 <= hs_defect hs pt) by (unfold hs_defect; apply Rmax_l).
    rewrite Rabs_pos_eq by exact Hnn. exact (Hhs k). }
  pose proof (Rmax_r 0 (rdot (hs_normal hs) pt - hs_rhs hs)) as Hr.
  unfold hs_defect in Hdef0. lra.
Qed.

(** Converse at the [R0 = 0] fixed point: every feasible [P03e] polyhedron
    point is trivially Ricci-contracted with [c = 1/2, R0 = 0]. *)
Theorem in_polyhedron_implies_ricci_contracted :
  forall H pt,
  in_polyhedron H pt ->
  polyhedron_ricci_contracted (1 / 2) 0 H pt.
Proof.
  intros H pt Hin.
  repeat split; try lra.
  induction Hin as [| hs rest Hhs Hrest IH]; constructor; [| exact IH].
  intro k. unfold hs_defect, in_halfspace, ricci_flow_iter in *.
  rewrite Rmax_left by lra. lra.
Qed.

Theorem in_polyhedron_iff_exists_ricci_contraction :
  forall H pt,
  in_polyhedron H pt <->
  exists c R0, polyhedron_ricci_contracted c R0 H pt.
Proof.
  intros H pt. split.
  - intro Hin. exists (1 / 2), 0.
    exact (in_polyhedron_implies_ricci_contracted H pt Hin).
  - intros [c [R0 Hrc]].
    exact (ricci_flow_pinches_polyhedron c R0 H pt Hrc).
Qed.

(** ========================================================================= *)
(** 8. N23 / N24 / P03f IDELE-SPECTRAL 1D REAL-LINE COLLAPSE BRIDGE           *)
(** ========================================================================= *)

(** Pairs the Hilbert-Polya / Poincare-Gray spectral pinpoint with:
    - [N24_ExplicitSpectralLine]: exact 1D real-line intercept
      [spec_on_real_line (spec_coord sg t) <-> sg = u_sign_mirror],
      Weil prime-power sum reflection symmetry [weil_prime_sum_even_sym],
      and real-line quadratic positivity [spec_quad_sum_nonneg];
    - [N23_IdeleNormLine] & [P03f_ClosedSurfaceConsolidation]:
      principal idele collapse onto the [0] / [1] intercept via
      [idele_and_spectral_collapse_consolidation]. *)
Theorem hilbert_polya_spectral_collapse_bridge :
  forall d q phi_q c_q eps,
  0 <= eps ->
  (grh_gray_spectral_pinpoint d q phi_q c_q ->
   grh_poincare_gray_pinpoint d q phi_q c_q) /\
  (grh_poincare_gray_pinpoint d q phi_q c_q ->
   exists C0, 0 <= C0 /\
   forall X, (1 <= X)%nat ->
     exists h_main V_norm err_lo err_hi,
       in_polyhedron
         (grh_polyhedron_4 (C0 * exp (eps * ln (INR X)))
                           (exp (ln (INR X) / 2)) 1
                           (prime_remainder d q X phi_q c_q))
         [h_main; V_norm; err_lo; err_hi]) /\
  (forall c R0 (modes : list ((Z -> C) * C * R * Quat)),
     0 < c -> c < 1 -> 0 <= R0 ->
     Forall (fun m => let '(_, lam, _, qk) := m in
       on_S3 qk /\
       (forall k : nat, Rabs (snd lam) <= ricci_flow_iter c R0 k)) modes ->
     Forall (fun m => let '(_, lam, _, _) := m in
       spec_on_real_line (spec_coord (u_sign_mirror - snd lam) (fst lam))) modes) /\
  (forall (sg t : R) (z : R * R),
     (spec_on_real_line (spec_coord sg t) <-> sg = u_sign_mirror) /\
     (spec_mirror z = z <-> spec_on_real_line z)) /\
  (forall (f : R -> R) (X : nat),
     weil_prime_sum (fun x => f (- x)) X = weil_prime_sum f X) /\
  (forall cs : list R,
     0 <= spec_quad_sum cs) /\
  (forall xs : list (nat * Z),
     idele_log_norm (idele_principal xs) = 0 /\
     idele_norm (idele_principal xs) = 1).
Proof.
  intros d q phi_q c_q eps Heps.
  destruct idele_and_spectral_collapse_consolidation
    as [Hprin [_ [_ [Hspec [Hweil [_ [Hquad _]]]]]]].
  split; [exact (gray_hermitian_implies_poincare_pinpoint d q phi_q c_q) |].
  split; [exact (grh_polyhedron_of_poincare_gray_pinpoint d q phi_q c_q eps Heps) |].
  split.
  - intros c R0 modes Hc0 Hc1 HR0 Hall.
    induction Hall as [| [[[f lam] w] qk] rest [_ Hricci] _ IH]; constructor; [| exact IH].
    pose proof (ricci_flow_pinches_defect_to_zero c R0 (snd lam) Hc0 Hc1 HR0 Hricci) as Hs0.
    apply (proj2 (proj1 (Hspec (u_sign_mirror - snd lam) (fst lam) (0, 0)))).
    rewrite Hs0. ring.
  - split; [exact Hspec |].
    split; [exact Hweil |].
    split; [exact Hquad | exact Hprin].
Qed.

(** Two-sided GRH force polyhedron ([P03e.grh_force_polyhedron_2sided]) wiring:
    non-zero normal lengths, Gaussian seesaw cylinders, moving damped convex
    relaxation ([poly_relax_iter], [poly_relax_defect_decay], [poly_relax_coord_cv]),
    and blind orthogonal half-space projection ([proj_halfspace_feasible],
    [proj_halfspace_fejer_monotone]). *)
Lemma grh_force_polyhedron_2sided_norm_pos : forall B m diag rem hs,
  In hs (grh_force_polyhedron_2sided B m diag rem) ->
  length (hs_normal hs) = 4%nat /\ 0 < rdot (hs_normal hs) (hs_normal hs).
Proof.
  intros B m diag rem hs Hin.
  unfold grh_force_polyhedron_2sided in Hin.
  destruct Hin as [<- | [<- | [<- | [<- | []]]]];
    cbn [hs_normal length rdot]; split; try reflexivity; lra.
Qed.

Theorem hilbert_polya_2sided_force_relax_bridge :
  forall B m diag off_diag rem,
  0 < m -> 0 < diag -> Rabs off_diag <= diag / 2 ->
  m * Rabs rem + diag <= B ->
  let H := grh_force_polyhedron_2sided B m diag rem in
  exists x_star : list R,
    length x_star = 4%nat /\
    in_polyhedron H x_star /\
    (forall h_main V_norm err_lo err_hi,
       x_star = [h_main; V_norm; err_lo; err_hi] ->
       SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H0 => / Rabs H0)
                      h_main V_norm 0 1 err_lo /\
       PeterssonUpperCyl h_main V_norm 0 1 m (Rabs rem) err_hi diag off_diag /\
       Rabs rem <= (B - diag) / m) /\
    (forall pt0 c, 0 < c -> c < 1 -> length pt0 = 4%nat ->
       Forall (fun hs => forall k : nat,
         hs_defect hs (poly_relax_iter c x_star pt0 k) <=
         pow (1 - c) k * hs_defect hs pt0) H /\
       (forall i, Un_cv (fun k => nth i (poly_relax_iter c x_star pt0 k) 0)
                        (nth i x_star 0))) /\
    (forall hs x, In hs H -> length x = 4%nat ->
       in_halfspace hs (proj_halfspace hs x) /\
       rvec_norm2 (rvec_sub (proj_halfspace hs x) x_star) <=
         rvec_norm2 (rvec_sub x x_star) -
         (hs_defect hs x * hs_defect hs x) / rdot (hs_normal hs) (hs_normal hs)).
Proof.
  intros B m diag off_diag rem Hm Hdiag Hoff Hfeas H.
  destruct (proj2 (grh_force_polyhedron_2sided_feasible_iff B m diag rem Hm) Hfeas)
    as [h_main [V_norm [err_lo [err_hi Hp]]]].
  exists [h_main; V_norm; err_lo; err_hi].
  split; [reflexivity |].
  split; [exact Hp |].
  split.
  - intros h0 V0 lo0 hi0 Heq. inversion Heq; subst.
    destruct (grh_force_polyhedron_2sided_to_seesaw_cylinders
                B m diag off_diag rem h0 V0 lo0 hi0 Hm Hdiag Hoff Hp)
      as [_ [Hsieg [Hpet Hrem]]].
    split; [exact Hsieg | split; [exact Hpet | exact Hrem]].
  - split.
    + intros pt0 c Hc0 Hc1 Hlen. split.
      * apply poly_relax_defect_decay; [exact Hc0 | exact Hc1 | exact Hlen | exact Hp].
      * intro i. apply poly_relax_coord_cv; [exact Hc0 | exact Hc1 | exact Hlen].
    + intros hs x Hin Hlx.
      destruct (grh_force_polyhedron_2sided_norm_pos B m diag rem hs Hin) as [Hla Haa].
      assert (Hstar : in_halfspace hs [h_main; V_norm; err_lo; err_hi]).
      { unfold in_polyhedron in Hp. rewrite Forall_forall in Hp. apply Hp; exact Hin. }
      split.
      * apply proj_halfspace_feasible; [lia | exact Haa].
      * apply proj_halfspace_fejer_monotone; [lia | simpl; lia | exact Haa | exact Hstar].
Qed.

Theorem hilbert_polya_spectral_2sided_shrink :
  forall d q phi_q c_q eps C0,
  0 <= eps -> 0 <= C0 ->
  (forall X, (1 <= X)%nat ->
     Rabs (prime_remainder d q X phi_q c_q) <= C0 * exp ((eps - 1 / 2) * ln (INR X))) ->
  forall X, (1 <= X)%nat ->
    let B := (C0 + 1) * exp (eps * ln (INR X)) in
    let m := exp (ln (INR X) / 2) in
    let H := grh_force_polyhedron_2sided B m 1 (prime_remainder d q X phi_q c_q) in
    exists x_star : list R,
      length x_star = 4%nat /\
      in_polyhedron H x_star /\
      (forall pt0 c, 0 < c -> c < 1 -> length pt0 = 4%nat ->
         Forall (fun hs => forall k : nat,
           hs_defect hs (poly_relax_iter c x_star pt0 k) <=
           pow (1 - c) k * hs_defect hs pt0) H /\
         (forall i, Un_cv (fun k => nth i (poly_relax_iter c x_star pt0 k) 0)
                          (nth i x_star 0))) /\
      (forall hs x, In hs H -> length x = 4%nat ->
         in_halfspace hs (proj_halfspace hs x) /\
         rvec_norm2 (rvec_sub (proj_halfspace hs x) x_star) <=
           rvec_norm2 (rvec_sub x x_star) -
           (hs_defect hs x * hs_defect hs x) / rdot (hs_normal hs) (hs_normal hs)).
Proof.
  intros d q phi_q c_q eps C0 Heps HC0 Hspec X HX B m H.
  assert (Hm : 0 < m) by (unfold m; apply exp_pos).
  assert (HXR : 1 <= INR X) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HX).
  assert (Hln0 : 0 <= ln (INR X)).
  { rewrite <- ln_1. destruct HXR as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  assert (He1 : 1 <= exp (eps * ln (INR X))).
  { rewrite <- exp_0. assert (H0 : 0 <= eps * ln (INR X)) by nra.
    destruct H0 as [Hl | <-]; [left; apply exp_increasing; exact Hl | right; reflexivity]. }
  pose proof (Hspec X HX) as Hdx.
  assert (Hmul : m * Rabs (prime_remainder d q X phi_q c_q) <=
                 m * (C0 * exp ((eps - 1 / 2) * ln (INR X))))
    by (apply Rmult_le_compat_l; [left; exact Hm | exact Hdx]).
  unfold m in Hmul.
  replace (exp (ln (INR X) / 2) * (C0 * exp ((eps - 1 / 2) * ln (INR X))))
    with (C0 * (exp (ln (INR X) / 2) * exp ((eps - 1 / 2) * ln (INR X)))) in Hmul by ring.
  rewrite <- exp_plus in Hmul.
  replace (ln (INR X) / 2 + (eps - 1 / 2) * ln (INR X)) with (eps * ln (INR X)) in Hmul by field.
  assert (Hfeas : m * Rabs (prime_remainder d q X phi_q c_q) + 1 <= B)
    by (unfold B, m in *; lra).
  destruct (hilbert_polya_2sided_force_relax_bridge
              B m 1 0 (prime_remainder d q X phi_q c_q)
              Hm ltac:(lra) ltac:(rewrite Rabs_R0; lra) Hfeas)
    as [x_star [Hlen [Hp [_ [Hrel Hfej]]]]].
  exists x_star; split; [exact Hlen | split; [exact Hp | split; [exact Hrel | exact Hfej]]].
Qed.
