(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N33_TensorGeometryLineCore.v — General n-Dimensional (0,2)-Tensor Algebra
 *   and 2D Metric Tensor & Musical Isomorphism Foundations.
 *
 *  Part 1 of [N33_TensorGeometryLine]:
 *    1. General n-dimensional (0,2)-tensor algebra on [list R]: bilinearity,
 *       unique symmetric / skew-symmetric decomposition, outer/symmetric/wedge
 *       products, and positive-semidefinite Cauchy-Schwarz & triangle inequality.
 *    2. 2D metric tensors ([Metric2]), positive-definiteness, contravariant inverse
 *       [m2_inv], and musical isomorphisms ([flat2] / [sharp2]).
 *
 *  Strictly 1D N-series layer (zero [Admitted], zero custom [Axiom], zero
 *  [Parameter], zero [Conjecture], zero [vm_compute], zero [Classical]).
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia.
Import ListNotations.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings
                        N01_SignMirrorLine N05a_ContinuousCore N06_RebaseLine
                        N13a_KuttakaSolverLine N27_RebaseIntegralLine
                        N28_HyperbolicLine N29_CurveLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GENERAL n-DIMENSIONAL (0,2)-TENSOR ALGEBRA ON [list R]                 *)
(** ========================================================================= *)

Fixpoint tvec_dot (a x : list R) : R :=
  match a, x with
  | ai :: ar, xi :: xr => ai * xi + tvec_dot ar xr
  | _, _ => 0
  end.

Fixpoint tvec_add (x y : list R) : list R :=
  match x, y with
  | xi :: xr, yi :: yr => (xi + yi) :: tvec_add xr yr
  | _, _ => []
  end.

Fixpoint tvec_scale (c : R) (x : list R) : list R :=
  match x with
  | [] => []
  | xi :: xr => (c * xi) :: tvec_scale c xr
  end.

Lemma tvec_add_length : forall x y,
  length x = length y -> length (tvec_add x y) = length x.
Proof.
  induction x as [| xi xr IH]; intros [| yi yr] Hlen; simpl in *;
    try discriminate; [reflexivity | f_equal; apply IH; lia].
Qed.

Lemma tvec_scale_length : forall c x,
  length (tvec_scale c x) = length x.
Proof.
  intros c x; induction x as [| xi xr IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma tvec_dot_scale_l : forall c a x,
  tvec_dot (tvec_scale c a) x = c * tvec_dot a x.
Proof.
  intros c a; induction a as [| ai ar IH]; intros [| xi xr]; simpl;
    try ring; rewrite IH; ring.
Qed.

Lemma tvec_dot_scale_r : forall a c x,
  tvec_dot a (tvec_scale c x) = c * tvec_dot a x.
Proof.
  intros a c; induction a as [| ai ar IH]; intros [| xi xr]; simpl;
    try ring; rewrite IH; ring.
Qed.

Lemma tvec_dot_add_l : forall a b x,
  length a = length b ->
  tvec_dot (tvec_add a b) x = tvec_dot a x + tvec_dot b x.
Proof.
  intros a; induction a as [| ai ar IH]; intros [| bi br] [| xi xr] Hlen; simpl in *;
    try discriminate; try ring; rewrite IH by lia; ring.
Qed.

Lemma tvec_dot_add_r : forall a x y,
  length x = length y ->
  tvec_dot a (tvec_add x y) = tvec_dot a x + tvec_dot a y.
Proof.
  intros a; induction a as [| ai ar IH]; intros [| xi xr] [| yi yr] Hlen; simpl in *;
    try discriminate; try ring; rewrite IH by lia; ring.
Qed.

Definition Tensor02_n : Type := list R -> list R -> R.

Definition is_bilinear_02 (T : Tensor02_n) : Prop :=
  (forall c u v, T (tvec_scale c u) v = c * T u v) /\
  (forall c u v, T u (tvec_scale c v) = c * T u v) /\
  (forall u1 u2 v, length u1 = length u2 -> T (tvec_add u1 u2) v = T u1 v + T u2 v) /\
  (forall u v1 v2, length v1 = length v2 -> T u (tvec_add v1 v2) = T u v1 + T u v2).

Definition is_sym_02 (T : Tensor02_n) : Prop :=
  forall u v, T u v = T v u.

Definition is_skew_02 (T : Tensor02_n) : Prop :=
  forall u v, T u v = - T v u.

Definition is_pos_semidef_02 (g : Tensor02_n) : Prop :=
  forall u, 0 <= g u u.

Definition sym_part (T : Tensor02_n) : Tensor02_n :=
  fun u v => (T u v + T v u) / 2.

Definition skew_part (T : Tensor02_n) : Tensor02_n :=
  fun u v => (T u v - T v u) / 2.

Theorem tensor02_sym_skew_decomp : forall T u v,
  T u v = sym_part T u v + skew_part T u v.
Proof.
  intros T u v; unfold sym_part, skew_part; field.
Qed.

Lemma sym_part_is_sym : forall T, is_sym_02 (sym_part T).
Proof.
  intros T u v; unfold sym_part; field.
Qed.

Lemma skew_part_is_skew : forall T, is_skew_02 (skew_part T).
Proof.
  intros T u v; unfold skew_part; field.
Qed.

Theorem tensor02_sym_skew_unique : forall T S A : Tensor02_n,
  is_sym_02 S -> is_skew_02 A ->
  (forall u v, T u v = S u v + A u v) ->
  forall u v, S u v = sym_part T u v /\ A u v = skew_part T u v.
Proof.
  intros T S A HS HA Hsum u v.
  pose proof (Hsum u v) as H1.
  pose proof (Hsum v u) as H2.
  rewrite (HS v u), (HA v u) in H2.
  unfold sym_part, skew_part.
  split; lra.
Qed.

Definition outer_prod (a b : list R) : Tensor02_n :=
  fun x y => tvec_dot a x * tvec_dot b y.

Definition sym_prod (a b : list R) : Tensor02_n :=
  fun x y => (outer_prod a b x y + outer_prod b a x y) / 2.

Definition wedge2 (a b : list R) : Tensor02_n :=
  fun x y => outer_prod a b x y - outer_prod b a x y.

Theorem outer_prod_bilinear : forall a b, is_bilinear_02 (outer_prod a b).
Proof.
  intros a b; unfold outer_prod; repeat split.
  - intros c u v; rewrite tvec_dot_scale_r; ring.
  - intros c u v; rewrite tvec_dot_scale_r; ring.
  - intros u1 u2 v Hlen; rewrite tvec_dot_add_r by exact Hlen; ring.
  - intros u v1 v2 Hlen; rewrite tvec_dot_add_r by exact Hlen; ring.
Qed.

Lemma sym_prod_is_sym : forall a b, is_sym_02 (sym_prod a b).
Proof.
  intros a b x y; unfold sym_prod, outer_prod; field.
Qed.

Lemma wedge2_is_skew : forall a b, is_skew_02 (wedge2 a b).
Proof.
  intros a b x y; unfold wedge2, outer_prod; ring.
Qed.

Lemma wedge2_self_zero : forall a x y, wedge2 a a x y = 0.
Proof.
  intros a x y; unfold wedge2, outer_prod; ring.
Qed.

(** General Cauchy-Schwarz for any bilinear symmetric positive-semidefinite
    form on [list R] without any division-by-zero edge cases. *)
Theorem pos_semidef_cauchy_schwarz : forall (g : Tensor02_n) (u v : list R),
  is_bilinear_02 g -> is_sym_02 g -> is_pos_semidef_02 g ->
  length u = length v ->
  g u v * g u v <= g u u * g v v.
Proof.
  intros g u v [Hl [Hr [Hal Har]]] Hsym Hpsd Hlen.
  assert (Hquad : forall a b : R,
    0 <= a * a * g u u + 2 * a * b * g u v + b * b * g v v).
  { intros a b.
    pose proof (Hpsd (tvec_add (tvec_scale a u) (tvec_scale b v))) as Hge.
    rewrite Hal in Hge by (rewrite !tvec_scale_length; exact Hlen).
    rewrite !Har in Hge by (rewrite !tvec_scale_length; exact Hlen).
    rewrite !Hl, !Hr in Hge.
    rewrite (Hsym v u) in Hge.
    lra. }
  destruct (Req_dec (g v v) 0) as [Hv0 | Hvnz].
  - destruct (Req_dec (g u v) 0) as [Huv0 | Huvnz].
    + rewrite Huv0, Hv0; lra.
    + exfalso.
      set (t := - (g u u + 1) / (2 * g u v)).
      pose proof (Hquad 1 t) as Hq.
      rewrite Hv0 in Hq.
      replace (1 * 1 * g u u + 2 * 1 * t * g u v + t * t * 0)
        with (g u u + 2 * t * g u v) in Hq by ring.
      replace (2 * t * g u v) with (- (g u u + 1)) in Hq
        by (unfold t; field; exact Huvnz).
      lra.
  - pose proof (Hpsd v) as Hvv_nn.
    pose proof (Hquad (g v v) (- g u v)) as Hq.
    replace (g v v * g v v * g u u + 2 * g v v * (- g u v) * g u v +
             (- g u v) * (- g u v) * g v v)
      with (g v v * (g u u * g v v - g u v * g u v)) in Hq by ring.
    nra.
Qed.

Definition metric_norm (g : Tensor02_n) (u : list R) : R :=
  sqrt (g u u).

Theorem metric_norm_triangle : forall (g : Tensor02_n) (u v : list R),
  is_bilinear_02 g -> is_sym_02 g -> is_pos_semidef_02 g ->
  length u = length v ->
  metric_norm g (tvec_add u v) <= metric_norm g u + metric_norm g v.
Proof.
  intros g u v Hbil Hsym Hpsd Hlen.
  pose proof (pos_semidef_cauchy_schwarz g u v Hbil Hsym Hpsd Hlen) as Hcs.
  destruct Hbil as [_ [_ [Hal Har]]].
  pose proof (Hpsd u) as Huu.
  pose proof (Hpsd v) as Hvv.
  pose proof (Hpsd (tvec_add u v)) as Huv.
  unfold metric_norm.
  assert (Hsum_eq : g (tvec_add u v) (tvec_add u v) = g u u + 2 * g u v + g v v).
  { rewrite Hal by exact Hlen.
    rewrite !Har by exact Hlen.
    rewrite (Hsym v u). ring. }
  assert (Hprod_le : g u v <= sqrt (g u u) * sqrt (g v v)).
  { destruct (Rle_lt_dec (g u v) 0); [|].
    - apply Rle_trans with 0; [exact r |].
      apply Rmult_le_pos; apply sqrt_pos.
    - rewrite <- (sqrt_square (g u v)) by lra.
      rewrite <- sqrt_mult by assumption.
      apply sqrt_le_1_alt; exact Hcs. }
  assert (Hsq_le : g (tvec_add u v) (tvec_add u v) <=
                   (sqrt (g u u) + sqrt (g v v)) * (sqrt (g u u) + sqrt (g v v))).
  { rewrite Hsum_eq.
    replace ((sqrt (g u u) + sqrt (g v v)) * (sqrt (g u u) + sqrt (g v v)))
      with (sqrt (g u u) * sqrt (g u u) + 2 * (sqrt (g u u) * sqrt (g v v)) +
            sqrt (g v v) * sqrt (g v v)) by ring.
    rewrite !sqrt_sqrt by assumption.
    lra. }
  assert (Hrhs_nn : 0 <= sqrt (g u u) + sqrt (g v v))
    by (pose proof (sqrt_pos (g u u)); pose proof (sqrt_pos (g v v)); lra).
  rewrite <- (sqrt_square (sqrt (g u u) + sqrt (g v v))) by exact Hrhs_nn.
  apply sqrt_le_1_alt; exact Hsq_le.
Qed.

(** ========================================================================= *)
(** 2. 2D METRIC TENSORS, POSITIVE-DEFINITENESS & MUSICAL ISOMORPHISMS        *)
(** ========================================================================= *)

Record Metric2 : Type := mk_metric2 {
  g11 : R;
  g12 : R;
  g22 : R
}.

Definition m2_det (g : Metric2) : R :=
  g11 g * g22 g - g12 g * g12 g.

Definition m2_tr (g : Metric2) : R :=
  g11 g + g22 g.

Definition m2_pos_def (g : Metric2) : Prop :=
  0 < g11 g /\ 0 < m2_det g.

Definition m2_eval (g : Metric2) (u v : R * R) : R :=
  g11 g * fst u * fst v +
  g12 g * (fst u * snd v + snd u * fst v) +
  g22 g * snd u * snd v.

Definition m2_to_rmat2 (g : Metric2) : rmat2 :=
  mk_rmat2 (g11 g) (g12 g) (g12 g) (g22 g).

Lemma m2_pos_def_g22_pos : forall g,
  m2_pos_def g -> 0 < g22 g.
Proof.
  intros [a b c] [Ha Hdet].
  unfold m2_det in Hdet; cbn [g11 g12 g22] in *.
  nra.
Qed.

Lemma m2_eval_sym : forall g u v, m2_eval g u v = m2_eval g v u.
Proof.
  intros g [u1 u2] [v1 v2]; unfold m2_eval; cbn [fst snd]; ring.
Qed.

Theorem m2_pos_def_quad_nonneg : forall g v,
  m2_pos_def g -> 0 <= m2_eval g v v.
Proof.
  intros [a b c] [v1 v2] [Ha Hdet]; unfold m2_eval, m2_det in *;
    cbn [g11 g12 g22 fst snd] in *.
  assert (H1 := Rle_0_sqr (a * v1 + b * v2)).
  assert (H2 := Rle_0_sqr v2).
  unfold Rsqr in H1, H2.
  assert (Hprod : 0 <= a * (a * v1 * v1 + b * (v1 * v2 + v2 * v1) + c * v2 * v2)).
  { replace (a * (a * v1 * v1 + b * (v1 * v2 + v2 * v1) + c * v2 * v2))
      with ((a * v1 + b * v2) * (a * v1 + b * v2) + (a * c - b * b) * (v2 * v2)) by ring.
    nra. }
  nra.
Qed.

Theorem m2_pos_def_quad_pos : forall g v,
  m2_pos_def g -> (fst v <> 0 \/ snd v <> 0) -> 0 < m2_eval g v v.
Proof.
  intros [a b c] [v1 v2] [Ha Hdet] Hnz; unfold m2_eval, m2_det in *;
    cbn [g11 g12 g22 fst snd] in *.
  assert (H1 := Rle_0_sqr (a * v1 + b * v2)).
  assert (H2 := Rle_0_sqr v2).
  unfold Rsqr in H1, H2.
  assert (Hprod : 0 < a * (a * v1 * v1 + b * (v1 * v2 + v2 * v1) + c * v2 * v2)).
  { replace (a * (a * v1 * v1 + b * (v1 * v2 + v2 * v1) + c * v2 * v2))
      with ((a * v1 + b * v2) * (a * v1 + b * v2) + (a * c - b * b) * (v2 * v2)) by ring.
    destruct (Req_dec v2 0) as [Hv20 | Hv2nz].
    - subst v2. destruct Hnz as [Hv1 |]; [| contradiction].
      assert (Hnz1 : a * v1 + b * 0 <> 0) by nra.
      assert (Hsq1 : 0 < (a * v1 + b * 0) * (a * v1 + b * 0)) by nra.
      nra.
    - assert (Hsq2 : 0 < v2 * v2) by nra.
      nra. }
  nra.
Qed.

Theorem m2_cauchy_schwarz : forall g u v,
  m2_pos_def g ->
  m2_eval g u v * m2_eval g u v <= m2_eval g u u * m2_eval g v v.
Proof.
  intros [a b c] [u1 u2] [v1 v2] [Ha Hdet].
  unfold m2_eval, m2_det in *; cbn [g11 g12 g22 fst snd] in *.
  assert (Hsq := Rle_0_sqr (u1 * v2 - u2 * v1)).
  unfold Rsqr in Hsq.
  assert (Hdiff : 0 <= (a * u1 * u1 + b * (u1 * u2 + u2 * u1) + c * u2 * u2) *
                       (a * v1 * v1 + b * (v1 * v2 + v2 * v1) + c * v2 * v2) -
                       (a * u1 * v1 + b * (u1 * v2 + u2 * v1) + c * u2 * v2) *
                       (a * u1 * v1 + b * (u1 * v2 + u2 * v1) + c * u2 * v2)).
  { replace ((a * u1 * u1 + b * (u1 * u2 + u2 * u1) + c * u2 * u2) *
             (a * v1 * v1 + b * (v1 * v2 + v2 * v1) + c * v2 * v2) -
             (a * u1 * v1 + b * (u1 * v2 + u2 * v1) + c * u2 * v2) *
             (a * u1 * v1 + b * (u1 * v2 + u2 * v1) + c * u2 * v2))
      with ((a * c - b * b) * ((u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1))) by ring.
    nra. }
  lra.
Qed.

Definition m2_inv (g : Metric2) : Metric2 :=
  mk_metric2 (g22 g / m2_det g) (- g12 g / m2_det g) (g11 g / m2_det g).

Lemma m2_inv_det : forall g,
  m2_det g <> 0 -> m2_det (m2_inv g) = / m2_det g.
Proof.
  intros [a b c] Hdet; unfold m2_inv, m2_det in *;
    cbn [g11 g12 g22] in *; field; exact Hdet.
Qed.

Lemma m2_inv_pos_def : forall g,
  m2_pos_def g -> m2_pos_def (m2_inv g).
Proof.
  intros g Hpd.
  pose proof (m2_pos_def_g22_pos g Hpd) as Hg22.
  destruct Hpd as [Hg11 Hdet].
  split.
  - unfold m2_inv; cbn [g11]; apply Rdiv_lt_0_compat; assumption.
  - rewrite m2_inv_det by lra; apply Rinv_0_lt_compat; exact Hdet.
Qed.

Theorem m2_inv_right_id : forall g,
  m2_det g <> 0 ->
  rmat2_mul (m2_to_rmat2 g) (m2_to_rmat2 (m2_inv g)) = rmat2_id.
Proof.
  intros [a b c] Hdet.
  unfold m2_to_rmat2, m2_inv, m2_det, rmat2_mul, rmat2_id in *;
    cbn [g11 g12 g22 rm11 rm12 rm21 rm22] in *.
  f_equal; field; exact Hdet.
Qed.

Theorem m2_inv_left_id : forall g,
  m2_det g <> 0 ->
  rmat2_mul (m2_to_rmat2 (m2_inv g)) (m2_to_rmat2 g) = rmat2_id.
Proof.
  intros [a b c] Hdet.
  unfold m2_to_rmat2, m2_inv, m2_det, rmat2_mul, rmat2_id in *;
    cbn [g11 g12 g22 rm11 rm12 rm21 rm22] in *.
  f_equal; field; exact Hdet.
Qed.

(** Musical isomorphisms: flat (lowering index) & sharp (raising index). *)
Definition flat2 (g : Metric2) (v : R * R) : R * R :=
  (g11 g * fst v + g12 g * snd v,
   g12 g * fst v + g22 g * snd v).

Definition sharp2 (g : Metric2) (w : R * R) : R * R :=
  let gi := m2_inv g in
  (g11 gi * fst w + g12 gi * snd w,
   g12 gi * fst w + g22 gi * snd w).

Theorem sharp_flat_id : forall g v,
  m2_det g <> 0 -> sharp2 g (flat2 g v) = v.
Proof.
  intros [a b c] [v1 v2] Hdet.
  unfold sharp2, flat2, m2_inv, m2_det in *; cbn [g11 g12 g22 fst snd] in *.
  f_equal; field; exact Hdet.
Qed.

Theorem flat_sharp_id : forall g w,
  m2_det g <> 0 -> flat2 g (sharp2 g w) = w.
Proof.
  intros [a b c] [w1 w2] Hdet.
  unfold sharp2, flat2, m2_inv, m2_det in *; cbn [g11 g12 g22 fst snd] in *.
  f_equal; field; exact Hdet.
Qed.

Theorem flat_pairing_eq_metric : forall g u v,
  fst (flat2 g u) * fst v + snd (flat2 g u) * snd v = m2_eval g u v.
Proof.
  intros [a b c] [u1 u2] [v1 v2]; unfold flat2, m2_eval; cbn [g11 g12 g22 fst snd]; ring.
Qed.

Theorem sharp_flat_isometry : forall g u v,
  m2_det g <> 0 ->
  m2_eval (m2_inv g) (flat2 g u) (flat2 g v) = m2_eval g u v.
Proof.
  intros [a b c] [u1 u2] [v1 v2] Hdet.
  unfold m2_eval, m2_inv, flat2, m2_det in *; cbn [g11 g12 g22 fst snd] in *.
  field; exact Hdet.
Qed.
