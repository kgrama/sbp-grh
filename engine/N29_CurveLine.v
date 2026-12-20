(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N29_CurveLine.v — Pure 1D SBP Curve Line.
 *
 *  Extends [N06_RebaseLine] + [N27_RebaseIntegralLine] + [N28_HyperbolicLine] with:
 *    1. Smooth 1D parameterized plane curves [Curve1D], arc-length rebase
 *       invariance via [rebase_integral_transport], and signed curvature invariance.
 *    2. Canonical conics: circle curve (constant curvature 1/R) and unit
 *       hyperbola ([sbp_cosh], [sbp_sinh]).
 *    3. Stereographic circle & hyperbola parameterizations, Lambert CF convergence
 *       to the unit hyperbola, and Kuttaka Pythagorean coprime triples.
 *    4. Pure N-series plane curve genus trichotomy (0, 1, >=3) and conservative
 *       gradient line integrals via [RiemannInt_ftc].
 *
 *  Strictly 1D N-series layer (ZERO P00H+ / P01+ / P85+ / P87+ / P108+ / P200+ imports,
 *  zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter]).
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Reals Lra Lia Rseries SeqProp MVT RiemannInt.
From SBP Require Import P00_NumberLine P00F_TwoReadings
                        N05a_ContinuousCore N06_RebaseLine
                        N09b_RiemannCalculusLine
                        N13_SignedCFLine N13a_KuttakaSolverLine
                        N13b_RamanujanCFLine N13c_RamanujanExpPadeLine
                        N27_RebaseIntegralLine N28_HyperbolicLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CURVE REPRESENTATION, REBASE ARC-LENGTH & CURVATURE INVARIANCE         *)
(** ========================================================================= *)

Record Curve1D : Type := mk_curve {
  cx   : R -> R;
  cy   : R -> R;
  cx'  : R -> R;
  cy'  : R -> R;
  cx'' : R -> R;
  cy'' : R -> R
}.

Definition curve_speed (G : Curve1D) (t : R) : R :=
  sqrt (cx' G t * cx' G t + cy' G t * cy' G t).

Definition curve_curvature (G : Curve1D) (t : R) : R :=
  (cx' G t * cy'' G t - cy' G t * cx'' G t) /
  ((cx' G t * cx' G t + cy' G t * cy' G t) * curve_speed G t).

Definition curve_rebase (Qb lnBb Mb Mr b1 b2 : R) (G : Curve1D) : Curve1D :=
  let c := rebase_jac Qb lnBb Mb b1 b2 in
  let T := rebase_transport Qb lnBb Mb Mr b1 b2 in
  mk_curve
    (fun u => cx G (T u))
    (fun u => cy G (T u))
    (fun u => c * cx' G (T u))
    (fun u => c * cy' G (T u))
    (fun u => c * c * cx'' G (T u))
    (fun u => c * c * cy'' G (T u)).

Lemma curve_speed_nonneg : forall G t, 0 <= curve_speed G t.
Proof.
  intros G t. unfold curve_speed. apply sqrt_pos.
Qed.

Lemma curve_speed_rebase : forall Qb lnBb Mb Mr b1 b2 G u,
  0 < Qb ->
  curve_speed (curve_rebase Qb lnBb Mb Mr b1 b2 G) u =
    rebase_jac Qb lnBb Mb b1 b2 *
    curve_speed G (rebase_transport Qb lnBb Mb Mr b1 b2 u).
Proof.
  intros Qb lnBb Mb Mr b1 b2 G u HQ.
  unfold curve_speed, curve_rebase; cbn [cx' cy'].
  set (c := rebase_jac Qb lnBb Mb b1 b2).
  set (T := rebase_transport Qb lnBb Mb Mr b1 b2).
  assert (Hc : 0 < c) by (unfold c; apply rebase_jac_pos; exact HQ).
  pose proof (Rle_0_sqr (cx' G (T u))) as Hx.
  pose proof (Rle_0_sqr (cy' G (T u))) as Hy.
  unfold Rsqr in Hx, Hy.
  replace (c * cx' G (T u) * (c * cx' G (T u)) + c * cy' G (T u) * (c * cy' G (T u)))
    with ((c * c) * (cx' G (T u) * cx' G (T u) + cy' G (T u) * cy' G (T u))) by ring.
  rewrite sqrt_mult by (nra).
  rewrite sqrt_square by lra.
  reflexivity.
Qed.

Theorem curve_curvature_rebase_invariant : forall Qb lnBb Mb Mr b1 b2 G u,
  0 < Qb ->
  0 < cx' G (rebase_transport Qb lnBb Mb Mr b1 b2 u) *
      cx' G (rebase_transport Qb lnBb Mb Mr b1 b2 u) +
      cy' G (rebase_transport Qb lnBb Mb Mr b1 b2 u) *
      cy' G (rebase_transport Qb lnBb Mb Mr b1 b2 u) ->
  curve_curvature (curve_rebase Qb lnBb Mb Mr b1 b2 G) u =
    curve_curvature G (rebase_transport Qb lnBb Mb Mr b1 b2 u).
Proof.
  intros Qb lnBb Mb Mr b1 b2 G u HQ Hreg.
  unfold curve_curvature.
  rewrite curve_speed_rebase by exact HQ.
  unfold curve_rebase; cbn [cx' cy' cx'' cy''].
  set (c := rebase_jac Qb lnBb Mb b1 b2).
  set (T := rebase_transport Qb lnBb Mb Mr b1 b2).
  fold c T in Hreg |- *.
  assert (Hc : 0 < c) by (unfold c; apply rebase_jac_pos; exact HQ).
  assert (Hsp : 0 < curve_speed G (T u))
    by (unfold curve_speed; apply sqrt_lt_R0; exact Hreg).
  assert (Hc_reg : 0 < c * cx' G (T u) * (c * cx' G (T u)) +
                       c * cy' G (T u) * (c * cy' G (T u))).
  { replace (c * cx' G (T u) * (c * cx' G (T u)) + c * cy' G (T u) * (c * cy' G (T u)))
      with ((c * c) * (cx' G (T u) * cx' G (T u) + cy' G (T u) * cy' G (T u))) by ring.
    assert (Hc2 : 0 < c * c) by nra. nra. }
  field; repeat split; lra.
Qed.

Theorem curve_arc_length_rebase_invariant : forall Qb lnBb Mb Mr b1 b2 G a b
  (pr1 : Riemann_integrable (curve_speed (curve_rebase Qb lnBb Mb Mr b1 b2 G)) a b)
  (pr2 : Riemann_integrable (curve_speed G)
           (rebase_transport Qb lnBb Mb Mr b1 b2 a)
           (rebase_transport Qb lnBb Mb Mr b1 b2 b)),
  0 < Qb -> a <= b ->
  (forall x, rebase_transport Qb lnBb Mb Mr b1 b2 a <= x <= rebase_transport Qb lnBb Mb Mr b1 b2 b ->
             continuity_pt (curve_speed G) x) ->
  RiemannInt pr1 = RiemannInt pr2.
Proof.
  intros Qb lnBb Mb Mr b1 b2 G a b pr1 pr2 HQ Hab Hcont.
  set (c := rebase_jac Qb lnBb Mb b1 b2).
  set (T := rebase_transport Qb lnBb Mb Mr b1 b2).
  assert (Hc : 0 < c) by (unfold c; apply rebase_jac_pos; exact HQ).
  assert (HT_le : T a <= T b)
    by (unfold T; rewrite !rebase_transport_affine; fold c; nra).
  assert (pr1' : Riemann_integrable (fun u => c * curve_speed G (T u)) a b).
  { apply continuity_implies_RiemannInt; [exact Hab |].
    intros u Hu. apply continuity_pt_scal.
    apply (continuity_pt_comp T (curve_speed G) u).
    - apply derivable_continuous_pt. exists c.
      apply (derivable_pt_lim_ext_eq (fun y => c * y + Mr * (1 - c)) T).
      + intro y; unfold T, c; rewrite rebase_transport_affine; ring.
      + apply derivable_pt_lim_affine.
    - apply Hcont. unfold T; rewrite !rebase_transport_affine; fold c; nra. }
  transitivity (RiemannInt pr1').
  - apply (RiemannInt_congr_le _ _ a a b b pr1 pr1' Hab eq_refl eq_refl).
    intros u _. apply curve_speed_rebase; exact HQ.
  - exact (rebase_integral_transport Qb lnBb Mb Mr b1 b2 (curve_speed G) a b pr1' pr2 HQ Hab Hcont).
Qed.

(** ========================================================================= *)
(** 2. CANONICAL CIRCLE & HYPERBOLA CURVES                                    *)
(** ========================================================================= *)

Definition circle_curve (rad : R) : Curve1D :=
  mk_curve
    (fun t => rad * cos t)
    (fun t => rad * sin t)
    (fun t => - rad * sin t)
    (fun t => rad * cos t)
    (fun t => - rad * cos t)
    (fun t => - rad * sin t).

Lemma circle_on_locus : forall rad t,
  cx (circle_curve rad) t * cx (circle_curve rad) t +
  cy (circle_curve rad) t * cy (circle_curve rad) t = rad * rad.
Proof.
  intros rad t. unfold circle_curve; cbn [cx cy].
  pose proof (sin2_cos2 t) as Hsc. unfold Rsqr in Hsc.
  replace (rad * cos t * (rad * cos t) + rad * sin t * (rad * sin t))
    with (rad * rad * (sin t * sin t + cos t * cos t)) by ring.
  rewrite Hsc. ring.
Qed.

Lemma circle_speed_const : forall rad t,
  0 < rad -> curve_speed (circle_curve rad) t = rad.
Proof.
  intros rad t Hrad. unfold curve_speed, circle_curve; cbn [cx' cy'].
  pose proof (sin2_cos2 t) as Hsc. unfold Rsqr in Hsc.
  replace (- rad * sin t * (- rad * sin t) + rad * cos t * (rad * cos t))
    with (rad * rad * (sin t * sin t + cos t * cos t)) by ring.
  rewrite Hsc. rewrite Rmult_1_r. apply sqrt_square; lra.
Qed.

Theorem circle_curvature_const : forall rad t,
  0 < rad -> curve_curvature (circle_curve rad) t = / rad.
Proof.
  intros rad t Hrad. unfold curve_curvature.
  rewrite circle_speed_const by exact Hrad.
  unfold circle_curve; cbn [cx' cy' cx'' cy''].
  pose proof (sin2_cos2 t) as Hsc. unfold Rsqr in Hsc.
  replace (- rad * sin t * (- rad * sin t) - rad * cos t * (- rad * cos t))
    with (rad * rad * (sin t * sin t + cos t * cos t)) by ring.
  replace (- rad * sin t * (- rad * sin t) + rad * cos t * (rad * cos t))
    with (rad * rad * (sin t * sin t + cos t * cos t)) by ring.
  rewrite Hsc. field; lra.
Qed.

Definition hyp_curve : Curve1D :=
  mk_curve
    sbp_cosh
    sbp_sinh
    sbp_sinh
    sbp_cosh
    sbp_cosh
    sbp_sinh.

Lemma hyp_on_locus : forall t,
  cx hyp_curve t * cx hyp_curve t -
  cy hyp_curve t * cy hyp_curve t = 1.
Proof.
  intro t. unfold hyp_curve; cbn [cx cy]. apply sbp_hyperbola_id.
Qed.

Lemma hyp_speed_eq : forall t,
  curve_speed hyp_curve t = sqrt (sbp_cosh (2 * t)).
Proof.
  intro t. unfold curve_speed, hyp_curve; cbn [cx' cy'].
  f_equal.
  replace (2 * t) with (t + t) by ring.
  rewrite sbp_cosh_add. ring.
Qed.

Theorem hyp_curvature_eq : forall t,
  curve_curvature hyp_curve t =
    - / ((sbp_cosh (2 * t)) * sqrt (sbp_cosh (2 * t))).
Proof.
  intro t. unfold curve_curvature.
  rewrite hyp_speed_eq. unfold hyp_curve; cbn [cx' cy' cx'' cy''].
  assert (Hs2 : sbp_sinh t * sbp_sinh t + sbp_cosh t * sbp_cosh t = sbp_cosh (2 * t)).
  { replace (2 * t) with (t + t) by ring. rewrite sbp_cosh_add; ring. }
  assert (Hdiff : sbp_sinh t * sbp_sinh t - sbp_cosh t * sbp_cosh t = - 1)
    by (pose proof (sbp_hyperbola_id t); lra).
  rewrite Hs2, Hdiff.
  pose proof (sbp_cosh_pos (2 * t)) as Hc.
  assert (Hsq : 0 < sqrt (sbp_cosh (2 * t))) by (apply sqrt_lt_R0; lra).
  field; split; lra.
Qed.

(** ========================================================================= *)
(** 3. STEREOGRAPHIC CF PARAMETERIZATION & KUTTAKA PYTHAGOREAN TRIPLES        *)
(** ========================================================================= *)

Definition stereo_circle_x (t : R) : R := (1 - t * t) / (1 + t * t).
Definition stereo_circle_y (t : R) : R := (2 * t) / (1 + t * t).

Definition stereo_hyp_x (t : R) : R := (1 + t * t) / (1 - t * t).
Definition stereo_hyp_y (t : R) : R := (2 * t) / (1 - t * t).

Theorem stereo_circle_on_unit : forall t,
  stereo_circle_x t * stereo_circle_x t +
  stereo_circle_y t * stereo_circle_y t = 1.
Proof.
  intro t. unfold stereo_circle_x, stereo_circle_y.
  pose proof (Rle_0_sqr t) as Ht2. unfold Rsqr in Ht2.
  field; lra.
Qed.

Theorem stereo_hyp_on_unit : forall t,
  t * t <> 1 ->
  stereo_hyp_x t * stereo_hyp_x t -
  stereo_hyp_y t * stereo_hyp_y t = 1.
Proof.
  intros t Ht. unfold stereo_hyp_x, stereo_hyp_y.
  field; lra.
Qed.

Theorem stereo_hyp_rapidity_exact : forall u,
  stereo_hyp_x (sbp_tanh (u / 2)) = sbp_cosh u /\
  stereo_hyp_y (sbp_tanh (u / 2)) = sbp_sinh u.
Proof.
  intro u. unfold stereo_hyp_x, stereo_hyp_y, sbp_tanh.
  pose proof (sbp_cosh_pos (u / 2)) as Hc.
  pose proof (sbp_hyperbola_id (u / 2)) as Hid.
  assert (Hden_eq : 1 - (sbp_sinh (u / 2) / sbp_cosh (u / 2)) *
                        (sbp_sinh (u / 2) / sbp_cosh (u / 2)) =
                    1 / (sbp_cosh (u / 2) * sbp_cosh (u / 2))).
  { replace (1 - (sbp_sinh (u / 2) / sbp_cosh (u / 2)) *
                 (sbp_sinh (u / 2) / sbp_cosh (u / 2)))
      with ((sbp_cosh (u / 2) * sbp_cosh (u / 2) -
             sbp_sinh (u / 2) * sbp_sinh (u / 2)) /
            (sbp_cosh (u / 2) * sbp_cosh (u / 2)))
      by (field; lra).
    rewrite Hid. reflexivity. }
  assert (Hden_nz : 1 - (sbp_sinh (u / 2) / sbp_cosh (u / 2)) *
                        (sbp_sinh (u / 2) / sbp_cosh (u / 2)) <> 0).
  { rewrite Hden_eq. unfold Rdiv.
    apply Rmult_integral_contrapositive_currified; [lra |].
    apply Rinv_neq_0_compat; nra. }
  assert (Hc_dbl : sbp_cosh u = sbp_cosh (u / 2) * sbp_cosh (u / 2) +
                                sbp_sinh (u / 2) * sbp_sinh (u / 2)).
  { replace u with (u / 2 + u / 2) at 1 by field. apply sbp_cosh_add. }
  assert (Hs_dbl : sbp_sinh u = 2 * sbp_sinh (u / 2) * sbp_cosh (u / 2)).
  { replace u with (u / 2 + u / 2) at 1 by field. rewrite sbp_sinh_add. ring. }
  rewrite Hc_dbl, Hs_dbl, Hden_eq.
  split; field; lra.
Qed.

Lemma Un_cv_const : forall c : R, Un_cv (fun _ : nat => c) c.
Proof.
  intros c eps Heps. exists 0%nat. intros _ _.
  unfold R_dist. replace (c - c) with 0 by ring. rewrite Rabs_R0. exact Heps.
Qed.

Lemma Un_cv_inv_nz : forall (den : nat -> R) (B : R),
  B <> 0 -> Un_cv den B -> Un_cv (fun k => / den k) (/ B).
Proof.
  intros den B HB Hden eps Heps.
  assert (HB_pos : 0 < Rabs B) by (apply Rabs_pos_lt; exact HB).
  assert (Hd_pos : 0 < Rabs B * Rabs B / 2) by nra.
  destruct (Hden (Rabs B / 2) ltac:(lra)) as [N1 HN1].
  destruct (Hden (eps * (Rabs B * Rabs B / 2)) ltac:(nra)) as [N2 HN2].
  exists (Nat.max N1 N2). intros k Hk.
  pose proof (HN1 k ltac:(lia)) as H1.
  pose proof (HN2 k ltac:(lia)) as H2.
  unfold R_dist in *.
  assert (Habs_dk : Rabs B / 2 < Rabs (den k)).
  { pose proof (Rabs_triang_inv B (den k)) as Htri.
    rewrite Rabs_minus_sym in H1. lra. }
  assert (Hdk_nz : den k <> 0).
  { intro Hz. rewrite Hz, Rabs_R0 in Habs_dk. lra. }
  replace (/ den k - / B) with ((B - den k) / (den k * B)) by (field; split; assumption).
  unfold Rdiv. rewrite Rabs_mult, Rabs_inv, Rabs_mult.
  rewrite <- Rabs_Ropp. replace (- (B - den k)) with (den k - B) by ring.
  assert (Hinv : / (Rabs (den k) * Rabs B) <= / (Rabs B * Rabs B / 2))
    by (apply Rinv_le_contravar; nra).
  eapply Rle_lt_trans.
  - apply Rmult_le_compat_l; [apply Rabs_pos | exact Hinv].
  - apply (Rmult_lt_reg_r (Rabs B * Rabs B / 2)); [exact Hd_pos |].
    replace (Rabs (den k - B) * / (Rabs B * Rabs B / 2) * (Rabs B * Rabs B / 2))
      with (Rabs (den k - B)) by (field; lra).
    exact H2.
Qed.

Lemma Un_cv_div : forall (num den : nat -> R) (A B : R),
  B <> 0 -> Un_cv num A -> Un_cv den B ->
  Un_cv (fun k => num k / den k) (A / B).
Proof.
  intros num den A B HB Hnum Hden.
  unfold Rdiv.
  apply CV_mult; [exact Hnum | apply Un_cv_inv_nz; assumption].
Qed.

Theorem stereo_hyp_lambert_cf_cv : forall u,
  Un_cv (fun k => stereo_hyp_x (lambert_tanh_cf (u / 2) k)) (sbp_cosh u) /\
  Un_cv (fun k => stereo_hyp_y (lambert_tanh_cf (u / 2) k)) (sbp_sinh u).
Proof.
  intro u.
  destruct (stereo_hyp_rapidity_exact u) as [Hx Hy].
  rewrite <- Hx, <- Hy.
  set (t := sbp_tanh (u / 2)).
  set (s := lambert_tanh_cf (u / 2)).
  assert (Hs_cv : Un_cv s t) by (unfold s, t; apply lambert_tanh_cf_converges).
  destruct (sbp_tanh_bounds (u / 2)) as [Ht1 Ht2]. fold t in Ht1, Ht2.
  assert (Hden_nz : 1 - t * t <> 0) by nra.
  assert (Hs2_cv : Un_cv (fun k => s k * s k) (t * t)) by (apply CV_mult; exact Hs_cv).
  assert (Hden_cv : Un_cv (fun k => 1 - s k * s k) (1 - t * t))
    by (apply CV_minus; [apply Un_cv_const | exact Hs2_cv]).
  split.
  - unfold stereo_hyp_x. apply Un_cv_div; [exact Hden_nz | | exact Hden_cv].
    apply CV_plus; [apply Un_cv_const | exact Hs2_cv].
  - unfold stereo_hyp_y. apply Un_cv_div; [exact Hden_nz | | exact Hden_cv].
    apply CV_mult; [apply Un_cv_const | exact Hs_cv].
Qed.

Section KuttakaPythagorean.
  Local Open Scope Z_scope.

  Definition pythag_kuttaka_triple (m n : Z) : Z * Z * Z :=
    (m * m - n * n, 2 * m * n, m * m + n * n).

  Theorem pythag_triple_id : forall m n,
    let '(a, b, c) := pythag_kuttaka_triple m n in
    a * a + b * b = c * c.
  Proof.
    intros m n. unfold pythag_kuttaka_triple. ring.
  Qed.

  Lemma bezout_from_kuttaka : forall x y,
    Z.gcd x y = 1 ->
    exists u v, u * x + v * y = 1.
  Proof.
    intros x y Hg.
    destruct (kuttaka_bezout_gcd x y) as [_ [Habs Hlin]].
    rewrite Hg in Habs.
    set (M := ke_M (kuttaka_ext_iter (Z.to_nat (Z.abs y)) x y)) in *.
    set (ka := ke_a (kuttaka_ext_iter (Z.to_nat (Z.abs y)) x y)) in *.
    destruct (Z.le_gt_cases 0 ka) as [Hpos | Hneg].
    - rewrite (Z.abs_eq ka Hpos) in Habs.
      exists (m11 M), (m12 M). rewrite <- Hlin. exact Habs.
    - rewrite (Z.abs_neq ka ltac:(lia)) in Habs.
      exists (- m11 M), (- m12 M).
      replace (- m11 M * x + - m12 M * y) with (- (m11 M * x + m12 M * y)) by ring.
      rewrite <- Hlin. lia.
  Qed.

  Lemma Z_odd_diff_sq_odd : forall m n,
    (m - n) mod 2 = 1 -> (m * m - n * n) mod 2 = 1.
  Proof.
    intros m n Hmod.
    pose proof (Z.div_mod (m - n) 2 ltac:(lia)) as Hdm.
    rewrite Hmod in Hdm.
    set (q := (m - n) / 2) in *.
    replace (m * m - n * n)
      with (2 * (2 * q * q + 2 * q * n + 2 * q + n) + 1)
      by (assert (Hm : m = 2 * q + 1 + n) by lia; rewrite Hm; ring).
    rewrite Z.add_comm, Z.mul_comm, Z.mod_add by lia.
    reflexivity.
  Qed.

  Lemma Z_gcd_eq_1_of_bezout : forall a b u v,
    u * a + v * b = 1 -> Z.gcd a b = 1.
  Proof.
    intros a b u v Hbez.
    pose proof (Z.gcd_divide_l a b) as Hdl.
    pose proof (Z.gcd_divide_r a b) as Hdr.
    pose proof (Z.gcd_nonneg a b) as Hg0.
    remember (Z.gcd a b) as g eqn:Hg.
    destruct Hdl as [x Hx]. destruct Hdr as [y Hy].
    assert (Hdiv1 : (g | 1)).
    { exists (u * x + v * y). rewrite <- Hbez, Hx, Hy. ring. }
    apply Z.divide_1_r in Hdiv1. lia.
  Qed.

  Theorem pythag_kuttaka_coprime : forall m n,
    0 < n -> n < m -> Z.gcd m n = 1 -> (m - n) mod 2 = 1 ->
    let '(a, b, c) := pythag_kuttaka_triple m n in
    Z.gcd a b = 1 /\ Z.gcd a c = 1 /\
    let st := kuttaka_ext_iter (Z.to_nat (Z.abs b)) a b in
    Z.abs (ke_a st) = 1 /\
    ke_a st = m11 (ke_M st) * a + m12 (ke_M st) * b.
  Proof.
    intros m n Hn Hm Hgmn Hodd.
    unfold pythag_kuttaka_triple.
    set (a := m * m - n * n).
    set (b := 2 * m * n).
    set (c := m * m + n * n).
    destruct (bezout_from_kuttaka m n Hgmn) as [um [vm Hbez_mn]].
    assert (Hga2 : Z.gcd a 2 = 1).
    { pose proof (Z_odd_diff_sq_odd m n Hodd) as Ha_odd.
      fold a in Ha_odd.
      pose proof (Z.gcd_divide_l a 2) as Hda.
      pose proof (Z.gcd_divide_r a 2) as Hd2.
      pose proof (Z.gcd_nonneg a 2) as Hg0.
      remember (Z.gcd a 2) as g eqn:Hg.
      assert (Hle2 : g <= 2) by (apply Z.divide_pos_le; [lia | exact Hd2]).
      assert (Hg_nz : g <> 0).
      { intro Hz. rewrite Hz in Hd2. destruct Hd2 as [k Hk]. lia. }
      assert (Hg_n2 : g <> 2).
      { intro H2. rewrite H2 in Hda. apply Z.mod_divide in Hda; [| lia]. lia. }
      lia. }
    assert (Hgam : Z.gcd a m = 1).
    { pose proof (Z.gcd_divide_l a m) as Hda.
      pose proof (Z.gcd_divide_r a m) as Hdm.
      pose proof (Z.gcd_nonneg a m) as Hg0.
      remember (Z.gcd a m) as g eqn:Hg.
      destruct Hda as [ka Hka]. destruct Hdm as [km Hkm].
      assert (Hdn2 : (g | n * n)).
      { exists (km * m - ka).
        replace (n * n) with (m * m - a) by (unfold a; ring).
        rewrite Hkm at 1. rewrite Hka. ring. }
      destruct Hdn2 as [kn2 Hkn2].
      assert (Hdn : (g | n)).
      { exists (um * km * n + vm * kn2).
        replace n with (n * (um * m + vm * n)) at 1 by (rewrite Hbez_mn; ring).
        replace (n * (um * m + vm * n)) with (um * m * n + vm * (n * n)) by ring.
        rewrite Hkm, Hkn2. ring. }
      destruct Hdn as [kn Hkn].
      assert (Hdiv1 : (g | 1)).
      { exists (um * km + vm * kn). rewrite <- Hbez_mn, Hkm, Hkn. ring. }
      apply Z.divide_1_r in Hdiv1. lia. }
    assert (Hgan : Z.gcd a n = 1).
    { pose proof (Z.gcd_divide_l a n) as Hda.
      pose proof (Z.gcd_divide_r a n) as Hdn.
      pose proof (Z.gcd_nonneg a n) as Hg0.
      remember (Z.gcd a n) as g eqn:Hg.
      destruct Hda as [ka Hka]. destruct Hdn as [kn Hkn].
      assert (Hdm2 : (g | m * m)).
      { exists (ka + kn * n).
        replace (m * m) with (a + n * n) by (unfold a; ring).
        rewrite Hka. rewrite Hkn at 1. ring. }
      destruct Hdm2 as [km2 Hkm2].
      assert (Hdm : (g | m)).
      { exists (um * km2 + vm * m * kn).
        replace m with (m * (um * m + vm * n)) at 1 by (rewrite Hbez_mn; ring).
        replace (m * (um * m + vm * n)) with (um * (m * m) + vm * m * n) by ring.
        rewrite Hkm2, Hkn. ring. }
      destruct Hdm as [km Hkm].
      assert (Hdiv1 : (g | 1)).
      { exists (um * km + vm * kn). rewrite <- Hbez_mn, Hkm, Hkn. ring. }
      apply Z.divide_1_r in Hdiv1. lia. }
    destruct (bezout_from_kuttaka a 2 Hga2) as [u2 [v2 Hbez2]].
    destruct (bezout_from_kuttaka a m Hgam) as [um' [vm' Hbezm]].
    destruct (bezout_from_kuttaka a n Hgan) as [un' [vn' Hbezn]].
    assert (Hgab : Z.gcd a b = 1).
    { apply (Z_gcd_eq_1_of_bezout a b
        (u2 * um' * un' * a * a +
         (u2 * um' * vn' * n + u2 * vm' * un' * m + v2 * um' * un' * 2) * a +
         v2 * vm' * un' * (2 * m) + v2 * um' * vn' * (2 * n) + u2 * vm' * vn' * (m * n))
        (v2 * vm' * vn')).
      unfold b.
      replace 1 with ((u2 * a + v2 * 2) * (um' * a + vm' * m) * (un' * a + vn' * n))
        by (rewrite Hbez2, Hbezm, Hbezn; ring).
      ring. }
    assert (Hgac : Z.gcd a c = 1).
    { apply (Z_gcd_eq_1_of_bezout a c
        (u2 * un' * un' * a * a +
         (2 * u2 * un' * vn' * n + v2 * un' * un' * 2) * a +
         2 * v2 * un' * vn' * (2 * n) + u2 * vn' * vn' * (n * n) -
         v2 * vn' * vn')
        (v2 * vn' * vn')).
      replace c with (a + 2 * n * n) by (unfold a, c; ring).
      replace 1 with ((u2 * a + v2 * 2) * (un' * a + vn' * n) * (un' * a + vn' * n))
        by (rewrite Hbez2, Hbezn; ring).
      ring. }
    split; [exact Hgab |].
    split; [exact Hgac |].
    cbv zeta.
    destruct (kuttaka_bezout_gcd a b) as [_ [Habs Hlin]].
    rewrite Hgab in Habs.
    split; assumption.
  Qed.
End KuttakaPythagorean.

(** ========================================================================= *)
(** 4. PLANE CURVE GENUS TRICHOTOMY & CONSERVATIVE LINE INTEGRALS             *)
(** ========================================================================= *)

Definition curve_genus (d : nat) : nat :=
  Nat.div ((d - 1) * (d - 2)) 2.

Lemma curve_genus_deg_le2_zero : forall d,
  (d <= 2)%nat -> curve_genus d = 0%nat.
Proof.
  intros d Hd. unfold curve_genus.
  destruct d as [| [| [| d']]]; [cbn; reflexivity | cbn; reflexivity | cbn; reflexivity | lia].
Qed.

Lemma curve_genus_deg3_one : curve_genus 3%nat = 1%nat.
Proof.
  unfold curve_genus. cbn. reflexivity.
Qed.

Lemma curve_genus_deg_ge4_ge3 : forall d,
  (4 <= d)%nat -> (3 <= curve_genus d)%nat.
Proof.
  intros d Hd. unfold curve_genus.
  assert (Hprod : (6 <= (d - 1) * (d - 2))%nat) by nia.
  pose proof (Nat.div_mod ((d - 1) * (d - 2)) 2 ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound ((d - 1) * (d - 2)) 2 ltac:(lia)) as Hmod.
  lia.
Qed.

Theorem conservative_line_int_exact : forall (G : Curve1D) (F Vx Vy : R -> R -> R) a b
  (pr : Riemann_integrable (fun t => Vx (cx G t) (cy G t) * cx' G t +
                                     Vy (cx G t) (cy G t) * cy' G t) a b),
  a <= b ->
  (forall t, a <= t <= b ->
    continuity_pt (fun s => Vx (cx G s) (cy G s) * cx' G s +
                            Vy (cx G s) (cy G s) * cy' G s) t) ->
  (forall t, a <= t <= b ->
    derivable_pt_lim (fun s => F (cx G s) (cy G s)) t
      (Vx (cx G t) (cy G t) * cx' G t + Vy (cx G t) (cy G t) * cy' G t)) ->
  RiemannInt pr = F (cx G b) (cy G b) - F (cx G a) (cy G a).
Proof.
  intros G F Vx Vy a b pr Hab Hcont Hderiv.
  exact (RiemannInt_ftc _ (fun s => F (cx G s) (cy G s)) a b pr Hab Hcont Hderiv).
Qed.
