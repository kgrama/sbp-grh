(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N33_TensorGeometryLine.v — Pure 1D / Algebraic / Riemannian Tensor
 *   Geometry Number Line.
 *
 *  Extends the pure N-series stack ([N06_RebaseLine], [N13a_KuttakaSolverLine],
 *  [N27_RebaseIntegralLine], [N28_HyperbolicLine], [N29_CurveLine]) with:
 *    1. General n-dimensional (0,2)-tensor algebra on [list R]: bilinearity,
 *       unique symmetric / skew-symmetric decomposition, outer/symmetric/wedge
 *       products, and positive-semidefinite Cauchy-Schwarz & triangle inequality.
 *    2. 2D metric tensors ([Metric2]), positive-definiteness, contravariant inverse
 *       [m2_inv], musical isomorphisms ([flat2] / [sharp2]), metric contraction
 *       [m2_contract], trace-free (deviatoric) decomposition [m2_tracefree],
 *       tensor Hilbert-Schmidt norm [m2_tensor_norm2] via exact SOS factorization,
 *       and orthogonal Pythagorean splitting.
 *    3. GL(2, R) tensor pullback invariance of contraction & Hilbert-Schmidt norm,
 *       SO+(1,1) Lorentz boost invariance of the Minkowski metric ([N28]), and
 *       SBP rebase conformal action & angle invariance ([N06], [N27]).
 *    4. Levi-Civita connection (Christoffel symbols of 1st & 2nd kind), torsion
 *       symmetry, exact metric compatibility [nabla g = 0], geodesic energy
 *       conservation, 2D conformal Riemann/Ricci/scalar/Einstein curvature (all
 *       Riemann symmetries, first Bianchi identity, Ric = K*g, R = 2*K, G = 0),
 *       canonical constant-curvature models (K = 0, K = -1, K = +1), and 2D
 *       conformal Ricci flow signs.
 *    5. Higher-dimensional (3D & 4D) diagonal metric Einstein trace laws
 *       ([tr G = -(1/2) R] in 3D, [tr G = -R] in 4D, and 4D cosmological trace).
 *
 *  Strictly 1D N-series layer (ZERO P00H+ / P01+ / P85+ / P87+ / P108+ / P200+ imports,
 *  zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]). Verified with Coq / Rocq Prover 9.1.1. *)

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
(** 2. 2D METRIC TENSORS, MUSICAL ISOMORPHISMS, CONTRACTION & TRACE-FREE SPLIT*)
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

(** General 2D (0,2)-tensors via [rmat2], metric contraction, trace-free
    decomposition, and Hilbert-Schmidt tensor norm. *)
Definition rmat2_eval (T : rmat2) (u v : R * R) : R :=
  rm11 T * fst u * fst v + rm12 T * fst u * snd v +
  rm21 T * snd u * fst v + rm22 T * snd u * snd v.

Lemma m2_to_rmat2_eval : forall g u v,
  rmat2_eval (m2_to_rmat2 g) u v = m2_eval g u v.
Proof.
  intros [a b c] [u1 u2] [v1 v2]; unfold rmat2_eval, m2_to_rmat2, m2_eval;
    cbn [g11 g12 g22 rm11 rm12 rm21 rm22 fst snd]; ring.
Qed.

Definition rmat2_add (A B : rmat2) : rmat2 :=
  mk_rmat2 (rm11 A + rm11 B) (rm12 A + rm12 B)
           (rm21 A + rm21 B) (rm22 A + rm22 B).

Definition rmat2_scale (c : R) (A : rmat2) : rmat2 :=
  mk_rmat2 (c * rm11 A) (c * rm12 A) (c * rm21 A) (c * rm22 A).

Definition m2_contract (g : Metric2) (T : rmat2) : R :=
  let gi := m2_inv g in
  g11 gi * rm11 T + g12 gi * (rm12 T + rm21 T) + g22 gi * rm22 T.

Theorem m2_contract_metric_eq_2 : forall g,
  m2_det g <> 0 -> m2_contract g (m2_to_rmat2 g) = 2.
Proof.
  intros [a b c] Hdet.
  unfold m2_contract, m2_inv, m2_to_rmat2, m2_det in *;
    cbn [g11 g12 g22 rm11 rm12 rm21 rm22] in *.
  field; exact Hdet.
Qed.

Definition m2_tracefree (g : Metric2) (T : rmat2) : rmat2 :=
  rmat2_add T (rmat2_scale (- (m2_contract g T / 2)) (m2_to_rmat2 g)).

Theorem m2_tracefree_contract_zero : forall g T,
  m2_det g <> 0 -> m2_contract g (m2_tracefree g T) = 0.
Proof.
  intros [a b c] [t11 t12 t21 t22] Hdet.
  unfold m2_tracefree, m2_contract, m2_inv, rmat2_add, rmat2_scale, m2_to_rmat2, m2_det in *;
    cbn [g11 g12 g22 rm11 rm12 rm21 rm22] in *.
  field; exact Hdet.
Qed.

Theorem m2_tracefree_decomp : forall g T,
  T = rmat2_add (m2_tracefree g T) (rmat2_scale (m2_contract g T / 2) (m2_to_rmat2 g)).
Proof.
  intros [a b c] [t11 t12 t21 t22].
  unfold m2_tracefree, rmat2_add, rmat2_scale, m2_to_rmat2;
    cbn [g11 g12 g22 rm11 rm12 rm21 rm22].
  f_equal; ring.
Qed.

Definition m2_tensor_inner (g : Metric2) (S T : rmat2) : R :=
  let gi := m2_inv g in
  let g11i := g11 gi in
  let g12i := g12 gi in
  let g22i := g22 gi in
  g11i * g11i * rm11 S * rm11 T +
  g11i * g12i * (rm11 S * rm12 T + rm12 S * rm11 T + rm11 S * rm21 T + rm21 S * rm11 T) +
  g12i * g12i * (rm11 S * rm22 T + rm22 S * rm11 T + rm12 S * rm21 T + rm21 S * rm12 T) +
  g11i * g22i * (rm12 S * rm12 T + rm21 S * rm21 T) +
  g12i * g22i * (rm12 S * rm22 T + rm22 S * rm12 T + rm21 S * rm22 T + rm22 S * rm21 T) +
  g22i * g22i * rm22 S * rm22 T.

Definition m2_tensor_norm2 (g : Metric2) (T : rmat2) : R :=
  m2_tensor_inner g T T.

Lemma m2_tensor_norm2_sos_identity : forall g T,
  m2_det g <> 0 ->
  g11 g * g11 g * m2_det g * m2_det g * m2_tensor_norm2 g T =
    m2_det g * m2_det g * (rm11 T * rm11 T) +
    m2_det g * ((g12 g * rm11 T - g11 g * rm12 T) * (g12 g * rm11 T - g11 g * rm12 T)) +
    m2_det g * ((g12 g * rm11 T - g11 g * rm21 T) * (g12 g * rm11 T - g11 g * rm21 T)) +
    (g12 g * g12 g * rm11 T - g11 g * g12 g * rm12 T - g11 g * g12 g * rm21 T + g11 g * g11 g * rm22 T) *
    (g12 g * g12 g * rm11 T - g11 g * g12 g * rm12 T - g11 g * g12 g * rm21 T + g11 g * g11 g * rm22 T).
Proof.
  intros [a b c] [t11 t12 t21 t22] Hdet.
  unfold m2_tensor_norm2, m2_tensor_inner, m2_inv, m2_det in *;
    cbn [g11 g12 g22 rm11 rm12 rm21 rm22] in *.
  field; exact Hdet.
Qed.

Theorem m2_tensor_norm2_nonneg : forall g T,
  m2_pos_def g -> 0 <= m2_tensor_norm2 g T.
Proof.
  intros g T [Ha Hdet].
  pose proof (m2_tensor_norm2_sos_identity g T ltac:(lra)) as Hid.
  set (a := g11 g) in *. set (b := g12 g) in *. set (D := m2_det g) in *.
  set (t11 := rm11 T) in *. set (t12 := rm12 T) in *.
  set (t21 := rm21 T) in *. set (t22 := rm22 T) in *.
  assert (Hs1 := Rle_0_sqr t11).
  assert (Hs2 := Rle_0_sqr (b * t11 - a * t12)).
  assert (Hs3 := Rle_0_sqr (b * t11 - a * t21)).
  assert (Hs4 := Rle_0_sqr (b * b * t11 - a * b * t12 - a * b * t21 + a * a * t22)).
  unfold Rsqr in Hs1, Hs2, Hs3, Hs4.
  assert (Hpos_lhs : 0 < a * a * D * D) by (repeat apply Rmult_lt_0_compat; assumption).
  assert (Hrhs_nn : 0 <= D * D * (t11 * t11) +
    D * ((b * t11 - a * t12) * (b * t11 - a * t12)) +
    D * ((b * t11 - a * t21) * (b * t11 - a * t21)) +
    (b * b * t11 - a * b * t12 - a * b * t21 + a * a * t22) *
    (b * b * t11 - a * b * t12 - a * b * t21 + a * a * t22)).
  { assert (HD2 : 0 <= D * D) by nra.
    assert (HT1 : 0 <= D * D * (t11 * t11)) by (apply Rmult_le_pos; assumption).
    assert (HT2 : 0 <= D * ((b * t11 - a * t12) * (b * t11 - a * t12))) by (apply Rmult_le_pos; lra || exact Hs2).
    assert (HT3 : 0 <= D * ((b * t11 - a * t21) * (b * t11 - a * t21))) by (apply Rmult_le_pos; lra || exact Hs3).
    lra. }
  nra.
Qed.

Theorem m2_tensor_norm2_zero_iff : forall g T,
  m2_pos_def g ->
  (m2_tensor_norm2 g T = 0 <-> T = mk_rmat2 0 0 0 0).
Proof.
  intros g [t11 t12 t21 t22] [Ha Hdet]; split.
  - intro Hz.
    pose proof (m2_tensor_norm2_sos_identity g (mk_rmat2 t11 t12 t21 t22) ltac:(lra)) as Hid.
    rewrite Hz in Hid; cbn [rm11 rm12 rm21 rm22] in Hid.
    set (a := g11 g) in *. set (b := g12 g) in *. set (D := m2_det g) in *.
    assert (Hs1 := Rle_0_sqr t11).
    assert (Hs2 := Rle_0_sqr (b * t11 - a * t12)).
    assert (Hs3 := Rle_0_sqr (b * t11 - a * t21)).
    assert (Hs4 := Rle_0_sqr (b * b * t11 - a * b * t12 - a * b * t21 + a * a * t22)).
    unfold Rsqr in Hs1, Hs2, Hs3, Hs4.
    assert (HD2 : 0 < D * D) by (apply Rmult_lt_0_compat; assumption).
    assert (HT1 : 0 <= D * D * (t11 * t11)) by (apply Rmult_le_pos; lra || exact Hs1).
    assert (HT2 : 0 <= D * ((b * t11 - a * t12) * (b * t11 - a * t12))) by (apply Rmult_le_pos; lra || exact Hs2).
    assert (HT3 : 0 <= D * ((b * t11 - a * t21) * (b * t11 - a * t21))) by (apply Rmult_le_pos; lra || exact Hs3).
    rewrite Rmult_0_r in Hid.
    assert (H1z : D * D * (t11 * t11) = 0) by lra.
    assert (H2z : D * ((b * t11 - a * t12) * (b * t11 - a * t12)) = 0) by lra.
    assert (H3z : D * ((b * t11 - a * t21) * (b * t11 - a * t21)) = 0) by lra.
    assert (H4z : (b * b * t11 - a * b * t12 - a * b * t21 + a * a * t22) *
                  (b * b * t11 - a * b * t12 - a * b * t21 + a * a * t22) = 0) by lra.
    assert (Ht11 : t11 = 0).
    { destruct (Rmult_integral _ _ H1z) as [| Ht]; [lra |].
      destruct (Rmult_integral _ _ Ht); exact H. }
    subst t11.
    assert (Ht12 : t12 = 0).
    { destruct (Rmult_integral _ _ H2z) as [| Ht]; [lra |].
      destruct (Rmult_integral _ _ Ht) as [H | H];
        assert (Hat : a * t12 = 0) by lra;
        destruct (Rmult_integral _ _ Hat); lra. }
    assert (Ht21 : t21 = 0).
    { destruct (Rmult_integral _ _ H3z) as [| Ht]; [lra |].
      destruct (Rmult_integral _ _ Ht) as [H | H];
        assert (Hat : a * t21 = 0) by lra;
        destruct (Rmult_integral _ _ Hat); lra. }
    subst t12 t21.
    assert (Ht22 : t22 = 0).
    { assert (H41 : b * b * 0 - a * b * 0 - a * b * 0 + a * a * t22 = 0)
        by (destruct (Rmult_integral _ _ H4z); assumption).
      assert (Hat : (a * a) * t22 = 0) by (ring_simplify in H41; lra).
      destruct (Rmult_integral _ _ Hat) as [Ha2 | Ht];
        [destruct (Rmult_integral _ _ Ha2); lra | exact Ht]. }
    subst t22; reflexivity.
  - intros ->; unfold m2_tensor_norm2, m2_tensor_inner; cbn [rm11 rm12 rm21 rm22]; ring.
Qed.

Theorem m2_tracefree_orthog : forall g T,
  m2_det g <> 0 ->
  m2_tensor_inner g (m2_tracefree g T) (m2_to_rmat2 g) = 0.
Proof.
  intros [a b c] [t11 t12 t21 t22] Hdet.
  unfold m2_tensor_inner, m2_tracefree, m2_contract, m2_inv, rmat2_add, rmat2_scale,
         m2_to_rmat2, m2_det in *;
    cbn [g11 g12 g22 rm11 rm12 rm21 rm22] in *.
  field; exact Hdet.
Qed.

Theorem m2_tensor_norm2_pythagoras : forall g T,
  m2_det g <> 0 ->
  m2_tensor_norm2 g T =
    m2_tensor_norm2 g (m2_tracefree g T) + (m2_contract g T * m2_contract g T) / 2.
Proof.
  intros [a b c] [t11 t12 t21 t22] Hdet.
  unfold m2_tensor_norm2, m2_tensor_inner, m2_tracefree, m2_contract, m2_inv,
         rmat2_add, rmat2_scale, m2_to_rmat2, m2_det in *;
    cbn [g11 g12 g22 rm11 rm12 rm21 rm22] in *.
  field; exact Hdet.
Qed.

(** ========================================================================= *)
(** 3. GL(2,R) COVARIANCE, SO+(1,1) LORENTZ INVARIANCE & SBP REBASE CONFORMAL *)
(** ========================================================================= *)

Definition rmat2_trans (A : rmat2) : rmat2 :=
  mk_rmat2 (rm11 A) (rm21 A) (rm12 A) (rm22 A).

Definition rmat2_vec (A : rmat2) (v : R * R) : R * R :=
  (rm11 A * fst v + rm12 A * snd v,
   rm21 A * fst v + rm22 A * snd v).

Definition rmat2_pullback (J T : rmat2) : rmat2 :=
  rmat2_mul (rmat2_trans J) (rmat2_mul T J).

Definition m2_pullback (J : rmat2) (g : Metric2) : Metric2 :=
  let P := rmat2_pullback J (m2_to_rmat2 g) in
  mk_metric2 (rm11 P) (rm12 P) (rm22 P).

Lemma rmat2_pullback_id : forall T, rmat2_pullback rmat2_id T = T.
Proof.
  intros [t11 t12 t21 t22]; unfold rmat2_pullback, rmat2_trans, rmat2_mul, rmat2_id;
    cbn [rm11 rm12 rm21 rm22]; f_equal; ring.
Qed.

Lemma rmat2_pullback_comp : forall J1 J2 T,
  rmat2_pullback (rmat2_mul J1 J2) T = rmat2_pullback J2 (rmat2_pullback J1 T).
Proof.
  intros [a11 a12 a21 a22] [b11 b12 b21 b22] [t11 t12 t21 t22].
  unfold rmat2_pullback, rmat2_trans, rmat2_mul; cbn [rm11 rm12 rm21 rm22].
  f_equal; ring.
Qed.

Theorem rmat2_pullback_pairing : forall J T u v,
  rmat2_eval (rmat2_pullback J T) u v =
    rmat2_eval T (rmat2_vec J u) (rmat2_vec J v).
Proof.
  intros [j11 j12 j21 j22] [t11 t12 t21 t22] [u1 u2] [v1 v2].
  unfold rmat2_eval, rmat2_pullback, rmat2_trans, rmat2_mul, rmat2_vec;
    cbn [rm11 rm12 rm21 rm22 fst snd]; ring.
Qed.

Theorem m2_pullback_sym_to_rmat2 : forall J g,
  m2_to_rmat2 (m2_pullback J g) = rmat2_pullback J (m2_to_rmat2 g).
Proof.
  intros [j11 j12 j21 j22] [a b c].
  unfold m2_to_rmat2, m2_pullback, rmat2_pullback, rmat2_trans, rmat2_mul;
    simpl; f_equal; ring.
Qed.

Theorem m2_pullback_pairing : forall J g u v,
  m2_eval (m2_pullback J g) u v = m2_eval g (rmat2_vec J u) (rmat2_vec J v).
Proof.
  intros J g u v.
  rewrite <- !m2_to_rmat2_eval, m2_pullback_sym_to_rmat2.
  apply rmat2_pullback_pairing.
Qed.

Theorem m2_pullback_det : forall J g,
  m2_det (m2_pullback J g) = rmat2_det J * rmat2_det J * m2_det g.
Proof.
  intros [j11 j12 j21 j22] [a b c].
  unfold m2_det, m2_pullback, rmat2_pullback, rmat2_trans, rmat2_mul, m2_to_rmat2, rmat2_det;
    simpl; ring.
Qed.

Theorem m2_pullback_pos_def : forall J g,
  rmat2_det J <> 0 -> m2_pos_def g -> m2_pos_def (m2_pullback J g).
Proof.
  intros J g HdetJ Hpd.
  split.
  - assert (Hg11 : g11 (m2_pullback J g) = m2_eval (m2_pullback J g) (1, 0) (1, 0)).
    { unfold m2_eval; cbn [fst snd]; ring. }
    rewrite Hg11, m2_pullback_pairing.
    apply m2_pos_def_quad_pos; [exact Hpd |].
    destruct J as [j11 j12 j21 j22]; unfold rmat2_vec, rmat2_det in *;
      cbn [rm11 rm12 rm21 rm22 fst snd] in *.
    destruct (Req_dec j11 0), (Req_dec j21 0); [exfalso; nra | right; lra | left; lra | left; lra].
  - rewrite m2_pullback_det.
    destruct Hpd as [_ Hdetg].
    assert (Hsq : 0 < rmat2_det J * rmat2_det J).
    { destruct (Rlt_le_dec 0 (rmat2_det J)); nra. }
    apply Rmult_lt_0_compat; assumption.
Qed.

(** Coordinate invariance of contraction and Hilbert-Schmidt tensor norm under GL(2, R). *)
Theorem m2_contract_coord_invariant : forall J g T,
  m2_det g <> 0 -> rmat2_det J <> 0 ->
  m2_contract (m2_pullback J g) (rmat2_pullback J T) = m2_contract g T.
Proof.
  intros [j11 j12 j21 j22] [a b c] [t11 t12 t21 t22] Hdetg HdetJ.
  assert (HdetP : m2_det (m2_pullback (mk_rmat2 j11 j12 j21 j22) (mk_metric2 a b c)) <> 0).
  { rewrite m2_pullback_det.
    repeat apply Rmult_integral_contrapositive_currified; assumption. }
  unfold m2_contract, m2_inv, m2_pullback, rmat2_pullback, rmat2_trans, rmat2_mul,
         m2_to_rmat2, m2_det, rmat2_det in *;
    simpl in *.
  field; split; [exact Hdetg | exact HdetP].
Qed.

Theorem m2_tensor_norm2_coord_invariant : forall J g T,
  m2_det g <> 0 -> rmat2_det J <> 0 ->
  m2_tensor_norm2 (m2_pullback J g) (rmat2_pullback J T) = m2_tensor_norm2 g T.
Proof.
  intros [j11 j12 j21 j22] [a b c] [t11 t12 t21 t22] Hdetg HdetJ.
  assert (HdetP : m2_det (m2_pullback (mk_rmat2 j11 j12 j21 j22) (mk_metric2 a b c)) <> 0).
  { rewrite m2_pullback_det.
    repeat apply Rmult_integral_contrapositive_currified; assumption. }
  unfold m2_tensor_norm2, m2_tensor_inner, m2_inv, m2_pullback, rmat2_pullback, rmat2_trans,
         rmat2_mul, m2_to_rmat2, m2_det, rmat2_det in *;
    simpl in *.
  field; split; [exact Hdetg | exact HdetP].
Qed.

(** SO+(1,1) Lorentz Boost Invariance of the 2D Minkowski Metric ([N28]). *)
Definition minkowski_metric : Metric2 := mk_metric2 1 0 (-1).

Theorem minkowski_boost_invariant : forall x : R,
  m2_pullback (hyp_boost_mat x) minkowski_metric = minkowski_metric.
Proof.
  intro x.
  pose proof (sbp_hyperbola_id x) as Hhyp.
  unfold m2_pullback, minkowski_metric, hyp_boost_mat, rmat2_pullback,
         rmat2_trans, rmat2_mul, m2_to_rmat2; simpl.
  f_equal.
  - replace (sbp_cosh x * (1 * sbp_cosh x + 0 * sbp_sinh x) +
             sbp_sinh x * (0 * sbp_cosh x + -1 * sbp_sinh x))
      with (sbp_cosh x * sbp_cosh x - sbp_sinh x * sbp_sinh x) by ring.
    exact Hhyp.
  - ring.
  - replace (sbp_sinh x * (1 * sbp_sinh x + 0 * sbp_cosh x) +
             sbp_cosh x * (0 * sbp_sinh x + -1 * sbp_cosh x))
      with (- (sbp_cosh x * sbp_cosh x - sbp_sinh x * sbp_sinh x)) by ring.
    rewrite Hhyp; ring.
Qed.

(** SBP Rebase Conformal Action & Angle Invariance ([N06], [N27]). *)
Definition m2_conformal (lam : R) (g : Metric2) : Metric2 :=
  mk_metric2 (lam * g11 g) (lam * g12 g) (lam * g22 g).

Definition rebase_jac_mat (Qb lnBb Mb b1 b2 : R) : rmat2 :=
  let c := rebase_jac Qb lnBb Mb b1 b2 in
  mk_rmat2 c 0 0 c.

Lemma rebase_jac_mat_det : forall Qb lnBb Mb b1 b2,
  0 < Qb ->
  0 < rmat2_det (rebase_jac_mat Qb lnBb Mb b1 b2).
Proof.
  intros Qb lnBb Mb b1 b2 HQ.
  pose proof (rebase_jac_pos Qb lnBb Mb b1 b2 HQ) as Hc.
  unfold rmat2_det, rebase_jac_mat; cbn [rm11 rm12 rm21 rm22].
  nra.
Qed.

Theorem m2_rebase_is_conformal : forall Qb lnBb Mb b1 b2 g,
  let c := rebase_jac Qb lnBb Mb b1 b2 in
  m2_pullback (rebase_jac_mat Qb lnBb Mb b1 b2) g = m2_conformal (c * c) g.
Proof.
  intros Qb lnBb Mb b1 b2 [a b c0]; simpl.
  unfold m2_pullback, m2_conformal, rebase_jac_mat, rmat2_pullback,
         rmat2_trans, rmat2_mul, m2_to_rmat2;
    cbn [g11 g12 g22 rm11 rm12 rm21 rm22].
  f_equal; ring.
Qed.

Theorem conformal_angle_invariant : forall lam g u v,
  0 < lam ->
  0 < m2_eval g u u ->
  0 < m2_eval g v v ->
  m2_eval (m2_conformal lam g) u v /
    (sqrt (m2_eval (m2_conformal lam g) u u) * sqrt (m2_eval (m2_conformal lam g) v v)) =
  m2_eval g u v / (sqrt (m2_eval g u u) * sqrt (m2_eval g v v)).
Proof.
  intros lam [a b c] [u1 u2] [v1 v2] Hlam Huu Hvv.
  assert (Hscale : forall x y, m2_eval (m2_conformal lam (mk_metric2 a b c)) x y =
                               lam * m2_eval (mk_metric2 a b c) x y).
  { intros [x1 x2] [y1 y2]; unfold m2_conformal, m2_eval; cbn [g11 g12 g22 fst snd]; ring. }
  rewrite !Hscale.
  rewrite !sqrt_mult by lra.
  assert (Hsu : 0 < sqrt (m2_eval (mk_metric2 a b c) (u1, u2) (u1, u2))) by (apply sqrt_lt_R0; exact Huu).
  assert (Hsv : 0 < sqrt (m2_eval (mk_metric2 a b c) (v1, v2) (v1, v2))) by (apply sqrt_lt_R0; exact Hvv).
  assert (Hsl : 0 < sqrt lam) by (apply sqrt_lt_R0; exact Hlam).
  replace (sqrt lam * sqrt (m2_eval (mk_metric2 a b c) (u1, u2) (u1, u2)) *
           (sqrt lam * sqrt (m2_eval (mk_metric2 a b c) (v1, v2) (v1, v2))))
    with ((sqrt lam * sqrt lam) *
          (sqrt (m2_eval (mk_metric2 a b c) (u1, u2) (u1, u2)) *
           sqrt (m2_eval (mk_metric2 a b c) (v1, v2) (v1, v2)))) by ring.
  rewrite sqrt_sqrt by lra.
  field; repeat split; lra.
Qed.

(** ========================================================================= *)
(** 4. LEVI-CIVITA CONNECTION, GEODESIC ENERGY & 2D CONFORMAL CURVATURE       *)
(** ========================================================================= *)

Inductive Idx2 : Type := i0 | i1.
Inductive Idx3 : Type := j0 | j1 | j2.
Inductive Idx4 : Type := k0 | k1 | k2 | k3.

Definition sum_idx2 (f : Idx2 -> R) : R := f i0 + f i1.
Definition sum_idx3 (f : Idx3 -> R) : R := f j0 + f j1 + f j2.
Definition sum_idx4 (f : Idx4 -> R) : R := f k0 + f k1 + f k2 + f k3.

Definition m2_at (g : Metric2) (i j : Idx2) : R :=
  match i, j with
  | i0, i0 => g11 g
  | i0, i1 => g12 g
  | i1, i0 => g12 g
  | i1, i1 => g22 g
  end.

Lemma m2_at_sym : forall g i j, m2_at g i j = m2_at g j i.
Proof. intros g [] []; reflexivity. Qed.

Record MetricField1 : Type := mk_mf1 {
  mf_g   : R -> R -> Metric2;
  mf_dg1 : R -> R -> Metric2;
  mf_dg2 : R -> R -> Metric2
}.

Definition mf_dg (mf : MetricField1) (x y : R) (k i j : Idx2) : R :=
  match k with
  | i0 => m2_at (mf_dg1 mf x y) i j
  | i1 => m2_at (mf_dg2 mf x y) i j
  end.

Definition christoffel1 (mf : MetricField1) (x y : R) (k i j : Idx2) : R :=
  (mf_dg mf x y i j k + mf_dg mf x y j i k - mf_dg mf x y k i j) / 2.

Definition christoffel2 (mf : MetricField1) (x y : R) (m i j : Idx2) : R :=
  sum_idx2 (fun k => m2_at (m2_inv (mf_g mf x y)) m k * christoffel1 mf x y k i j).

Lemma christoffel1_sym : forall mf x y k i j,
  christoffel1 mf x y k i j = christoffel1 mf x y k j i.
Proof.
  intros mf x y k i j; unfold christoffel1, mf_dg, m2_at.
  destruct k, i, j; field.
Qed.

Lemma christoffel2_sym : forall mf x y m i j,
  christoffel2 mf x y m i j = christoffel2 mf x y m j i.
Proof.
  intros mf x y m i j; unfold christoffel2, sum_idx2.
  rewrite (christoffel1_sym mf x y i0 i j), (christoffel1_sym mf x y i1 i j); ring.
Qed.

Theorem levi_civita_metric_compatible_1 : forall mf x y k i j,
  mf_dg mf x y k i j - christoffel1 mf x y i k j - christoffel1 mf x y j k i = 0.
Proof.
  intros mf x y [] [] []; unfold christoffel1, mf_dg, m2_at; field.
Qed.

Theorem levi_civita_metric_compatible_2 : forall mf x y k i j,
  m2_det (mf_g mf x y) <> 0 ->
  mf_dg mf x y k i j =
    sum_idx2 (fun m => m2_at (mf_g mf x y) i m * christoffel2 mf x y m k j +
                       m2_at (mf_g mf x y) j m * christoffel2 mf x y m k i).
Proof.
  intros mf x y k i j Hdet.
  destruct (mf_g mf x y) as [a b c] eqn:Hg.
  destruct (mf_dg1 mf x y) as [a1 b1 c1] eqn:Hd1.
  destruct (mf_dg2 mf x y) as [a2 b2 c2] eqn:Hd2.
  unfold christoffel2, christoffel1, mf_dg, m2_inv, m2_det, m2_at, sum_idx2 in *.
  rewrite Hg, Hd1, Hd2 in *; simpl in *.
  destruct k, i, j; simpl; field; exact Hdet.
Qed.

Definition idx2_vec (v : R * R) (i : Idx2) : R :=
  match i with i0 => fst v | i1 => snd v end.

(** Exact geodesic energy conservation: along any curve satisfying the
    geodesic equation [a^m + Gamma^m_{ij} v^i v^j = 0], the kinetic-energy
    derivative [(1/2)(dg_k g_{ij}) v^k v^i v^j + g_{ij} a^i v^j] vanishes. *)
Theorem geodesic_energy_conservation : forall mf x y (v acc : R * R),
  m2_det (mf_g mf x y) <> 0 ->
  fst acc + sum_idx2 (fun i => sum_idx2 (fun j =>
    christoffel2 mf x y i0 i j * idx2_vec v i * idx2_vec v j)) = 0 ->
  snd acc + sum_idx2 (fun i => sum_idx2 (fun j =>
    christoffel2 mf x y i1 i j * idx2_vec v i * idx2_vec v j)) = 0 ->
  (1 / 2) * sum_idx2 (fun k => sum_idx2 (fun i => sum_idx2 (fun j =>
    mf_dg mf x y k i j * idx2_vec v k * idx2_vec v i * idx2_vec v j))) +
  m2_eval (mf_g mf x y) acc v = 0.
Proof.
  intros mf x y [v1 v2] [a1 a2] Hdet Ha1 Ha2.
  cbn [fst snd] in Ha1, Ha2.
  set (G0 := sum_idx2 (fun i => sum_idx2 (fun j =>
    christoffel2 mf x y i0 i j * idx2_vec (v1, v2) i * idx2_vec (v1, v2) j))) in *.
  set (G1 := sum_idx2 (fun i => sum_idx2 (fun j =>
    christoffel2 mf x y i1 i j * idx2_vec (v1, v2) i * idx2_vec (v1, v2) j))) in *.
  replace a1 with (- G0) by lra.
  replace a2 with (- G1) by lra.
  subst G0 G1.
  destruct (mf_g mf x y) as [ga gb gc] eqn:Hg.
  destruct (mf_dg1 mf x y) as [da1 db1 dc1] eqn:Hd1.
  destruct (mf_dg2 mf x y) as [da2 db2 dc2] eqn:Hd2.
  unfold christoffel2, christoffel1, mf_dg, m2_inv, m2_det, m2_eval,
         m2_at, idx2_vec, sum_idx2 in *.
  rewrite Hg, Hd1, Hd2 in *; simpl in *.
  field; exact Hdet.
Qed.

(** 2D Conformal / Isothermal Metric Field: g = exp(2 * phi) * (dx^2 + dy^2). *)
Record ConfField2 : Type := mk_cf2 {
  cf_phi : R -> R -> R;
  cf_px  : R -> R -> R;
  cf_py  : R -> R -> R;
  cf_pxx : R -> R -> R;
  cf_pxy : R -> R -> R;
  cf_pyy : R -> R -> R
}.

Definition cf_metric (F : ConfField2) (x y : R) : Metric2 :=
  let e2 := exp (2 * cf_phi F x y) in
  mk_metric2 e2 0 e2.

Lemma cf_metric_pos_def : forall F x y, m2_pos_def (cf_metric F x y).
Proof.
  intros F x y; unfold m2_pos_def, m2_det, cf_metric; cbn [g11 g12 g22].
  pose proof (exp_pos (2 * cf_phi F x y)). nra.
Qed.

Definition cf_metric_field (F : ConfField2) : MetricField1 :=
  mk_mf1
    (cf_metric F)
    (fun x y =>
       let e2 := exp (2 * cf_phi F x y) in
       let dx := 2 * cf_px F x y * e2 in
       mk_metric2 dx 0 dx)
    (fun x y =>
       let e2 := exp (2 * cf_phi F x y) in
       let dy := 2 * cf_py F x y * e2 in
       mk_metric2 dy 0 dy).

Definition cf_gamma (F : ConfField2) (x y : R) (m i j : Idx2) : R :=
  match m, i, j with
  | i0, i0, i0 => cf_px F x y
  | i0, i0, i1 => cf_py F x y
  | i0, i1, i0 => cf_py F x y
  | i0, i1, i1 => - cf_px F x y
  | i1, i0, i0 => - cf_py F x y
  | i1, i0, i1 => cf_px F x y
  | i1, i1, i0 => cf_px F x y
  | i1, i1, i1 => cf_py F x y
  end.

Theorem cf_christoffel_eq : forall F x y m i j,
  christoffel2 (cf_metric_field F) x y m i j = cf_gamma F x y m i j.
Proof.
  intros F x y m i j.
  pose proof (exp_pos (2 * cf_phi F x y)) as He.
  unfold christoffel2, christoffel1, cf_metric_field, cf_metric, cf_gamma,
         mf_dg, m2_inv, m2_det, m2_at, sum_idx2; cbn [mf_g mf_dg1 mf_dg2 g11 g12 g22].
  destruct m, i, j; field; lra.
Qed.

Definition cf_lap (F : ConfField2) (x y : R) : R :=
  cf_pxx F x y + cf_pyy F x y.

Definition cf_gauss_K (F : ConfField2) (x y : R) : R :=
  - exp (- 2 * cf_phi F x y) * cf_lap F x y.

Definition cf_riemann_cov (F : ConfField2) (x y : R) (i j k l : Idx2) : R :=
  let r0101 := - exp (2 * cf_phi F x y) * cf_lap F x y in
  match i, j, k, l with
  | i0, i1, i0, i1 => r0101
  | i1, i0, i0, i1 => - r0101
  | i0, i1, i1, i0 => - r0101
  | i1, i0, i1, i0 => r0101
  | _, _, _, _ => 0
  end.

Lemma cf_riemann_0101_gauss_K : forall F x y,
  cf_riemann_cov F x y i0 i1 i0 i1 =
    exp (2 * cf_phi F x y) * exp (2 * cf_phi F x y) * cf_gauss_K F x y.
Proof.
  intros F x y; unfold cf_riemann_cov, cf_gauss_K.
  replace (- 2 * cf_phi F x y) with (- (2 * cf_phi F x y)) by ring.
  rewrite exp_Ropp.
  pose proof (exp_pos (2 * cf_phi F x y)).
  field; lra.
Qed.

Theorem cf_riemann_antisym_12 : forall F x y i j k l,
  cf_riemann_cov F x y i j k l = - cf_riemann_cov F x y j i k l.
Proof.
  intros F x y [] [] [] []; unfold cf_riemann_cov; ring.
Qed.

Theorem cf_riemann_antisym_34 : forall F x y i j k l,
  cf_riemann_cov F x y i j k l = - cf_riemann_cov F x y i j l k.
Proof.
  intros F x y [] [] [] []; unfold cf_riemann_cov; ring.
Qed.

Theorem cf_riemann_pair_sym : forall F x y i j k l,
  cf_riemann_cov F x y i j k l = cf_riemann_cov F x y k l i j.
Proof.
  intros F x y [] [] [] []; unfold cf_riemann_cov; ring.
Qed.

Theorem cf_riemann_first_bianchi : forall F x y i j k l,
  cf_riemann_cov F x y i j k l +
  cf_riemann_cov F x y i k l j +
  cf_riemann_cov F x y i l j k = 0.
Proof.
  intros F x y [] [] [] []; unfold cf_riemann_cov; ring.
Qed.

Definition cf_ricci (F : ConfField2) (x y : R) (j k : Idx2) : R :=
  sum_idx2 (fun i => sum_idx2 (fun l =>
    m2_at (m2_inv (cf_metric F x y)) i l * cf_riemann_cov F x y i j l k)).

Definition cf_scalar (F : ConfField2) (x y : R) : R :=
  sum_idx2 (fun j => sum_idx2 (fun k =>
    m2_at (m2_inv (cf_metric F x y)) j k * cf_ricci F x y j k)).

Definition cf_einstein (F : ConfField2) (x y : R) (j k : Idx2) : R :=
  cf_ricci F x y j k - (1 / 2) * cf_scalar F x y * m2_at (cf_metric F x y) j k.

Theorem cf_ricci_sym : forall F x y j k,
  cf_ricci F x y j k = cf_ricci F x y k j.
Proof.
  intros F x y [] []; unfold cf_ricci, sum_idx2, m2_at, m2_inv, cf_metric, cf_riemann_cov;
    cbn [g11 g12 g22]; ring.
Qed.

Theorem cf_ricci_eq_K_metric : forall F x y j k,
  cf_ricci F x y j k = cf_gauss_K F x y * m2_at (cf_metric F x y) j k.
Proof.
  intros F x y j k.
  pose proof (exp_pos (2 * cf_phi F x y)) as He.
  unfold cf_ricci, cf_gauss_K, sum_idx2, m2_at, m2_inv, m2_det, cf_metric, cf_riemann_cov;
    cbn [g11 g12 g22].
  replace (- 2 * cf_phi F x y) with (- (2 * cf_phi F x y)) by ring.
  rewrite exp_Ropp.
  destruct j, k; field; lra.
Qed.

Theorem cf_scalar_eq_2K : forall F x y,
  cf_scalar F x y = 2 * cf_gauss_K F x y.
Proof.
  intros F x y.
  pose proof (exp_pos (2 * cf_phi F x y)) as He.
  unfold cf_scalar, sum_idx2.
  rewrite !cf_ricci_eq_K_metric.
  unfold m2_at, m2_inv, m2_det, cf_metric; cbn [g11 g12 g22].
  field; lra.
Qed.

Theorem cf_einstein_2d_vanishes : forall F x y j k,
  cf_einstein F x y j k = 0.
Proof.
  intros F x y j k.
  unfold cf_einstein.
  rewrite cf_ricci_eq_K_metric, cf_scalar_eq_2K.
  field.
Qed.

(** Canonical Constant-Curvature 2D Models: K = 0, K = -1, K = +1. *)

Definition flat_euclid_cf : ConfField2 :=
  mk_cf2 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
         (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0).

Definition polar_cyl_cf : ConfField2 :=
  mk_cf2 (fun rho _ => rho) (fun _ _ => 1) (fun _ _ => 0)
         (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0).

Definition hyperbolic_uhp_cf : ConfField2 :=
  mk_cf2 (fun _ y => - ln y)
         (fun _ _ => 0) (fun _ y => - / y)
         (fun _ _ => 0) (fun _ _ => 0) (fun _ y => / (y * y)).

Definition sphere_mercator_cf : ConfField2 :=
  mk_cf2 (fun rho _ => ln 2 + rho - ln (exp (2 * rho) + 1))
         (fun rho _ => 1 - 2 * exp (2 * rho) / (exp (2 * rho) + 1))
         (fun _ _ => 0)
         (fun rho _ => - 4 * exp (2 * rho) / ((exp (2 * rho) + 1) * (exp (2 * rho) + 1)))
         (fun _ _ => 0)
         (fun _ _ => 0).

Theorem flat_euclid_curvature_zero : forall x y i j k l,
  cf_metric flat_euclid_cf x y = mk_metric2 1 0 1 /\
  cf_gauss_K flat_euclid_cf x y = 0 /\
  cf_scalar flat_euclid_cf x y = 0 /\
  cf_riemann_cov flat_euclid_cf x y i j k l = 0.
Proof.
  intros x y i j k l; repeat split.
  - unfold cf_metric, flat_euclid_cf; simpl; replace (2 * 0) with 0 by ring; rewrite exp_0; reflexivity.
  - unfold cf_gauss_K, cf_lap, flat_euclid_cf; simpl; ring.
  - rewrite cf_scalar_eq_2K; unfold cf_gauss_K, cf_lap, flat_euclid_cf; simpl; ring.
  - destruct i, j, k, l; unfold cf_riemann_cov, cf_lap, flat_euclid_cf; simpl; ring.
Qed.

Theorem polar_cyl_curvature_zero : forall rho theta i j k l,
  cf_metric polar_cyl_cf rho theta = mk_metric2 (exp (2 * rho)) 0 (exp (2 * rho)) /\
  cf_gauss_K polar_cyl_cf rho theta = 0 /\
  cf_scalar polar_cyl_cf rho theta = 0 /\
  cf_riemann_cov polar_cyl_cf rho theta i j k l = 0.
Proof.
  intros rho theta i j k l; repeat split.
  - unfold cf_gauss_K, cf_lap, polar_cyl_cf; simpl; ring.
  - rewrite cf_scalar_eq_2K; unfold cf_gauss_K, cf_lap, polar_cyl_cf; simpl; ring.
  - destruct i, j, k, l; unfold cf_riemann_cov, cf_lap, polar_cyl_cf; simpl; ring.
Qed.

Theorem hyperbolic_uhp_curvature_neg1 : forall x y,
  0 < y ->
  cf_metric hyperbolic_uhp_cf x y = mk_metric2 (/ (y * y)) 0 (/ (y * y)) /\
  cf_gauss_K hyperbolic_uhp_cf x y = -1 /\
  cf_scalar hyperbolic_uhp_cf x y = -2 /\
  (forall j k, cf_ricci hyperbolic_uhp_cf x y j k = - m2_at (cf_metric hyperbolic_uhp_cf x y) j k).
Proof.
  intros x y Hy.
  assert (Hexp : exp (2 * - ln y) = / (y * y)).
  { replace (2 * - ln y) with (- (ln y + ln y)) by ring.
    rewrite exp_Ropp, exp_plus, exp_ln by exact Hy. reflexivity. }
  assert (Hexp_neg : exp (- 2 * - ln y) = y * y).
  { replace (- 2 * - ln y) with (ln y + ln y) by ring.
    rewrite exp_plus, exp_ln by exact Hy. reflexivity. }
  split; [unfold cf_metric, hyperbolic_uhp_cf; simpl; rewrite Hexp; reflexivity |].
  assert (HK : cf_gauss_K hyperbolic_uhp_cf x y = -1).
  { unfold cf_gauss_K, cf_lap, hyperbolic_uhp_cf; simpl.
    rewrite Hexp_neg; field; lra. }
  split; [exact HK | split].
  - rewrite cf_scalar_eq_2K, HK; ring.
  - intros j k; rewrite cf_ricci_eq_K_metric, HK; ring.
Qed.

Theorem sphere_mercator_curvature_pos1 : forall rho theta,
  cf_metric sphere_mercator_cf rho theta =
    mk_metric2 (4 * exp (2 * rho) / ((exp (2 * rho) + 1) * (exp (2 * rho) + 1))) 0
               (4 * exp (2 * rho) / ((exp (2 * rho) + 1) * (exp (2 * rho) + 1))) /\
  cf_gauss_K sphere_mercator_cf rho theta = 1 /\
  cf_scalar sphere_mercator_cf rho theta = 2 /\
  (forall j k, cf_ricci sphere_mercator_cf rho theta j k = m2_at (cf_metric sphere_mercator_cf rho theta) j k).
Proof.
  intros rho theta.
  pose proof (exp_pos rho) as Her.
  pose proof (exp_pos (2 * rho)) as He2r.
  set (e2 := exp (2 * rho)) in *.
  assert (Hden : 0 < e2 + 1) by lra.
  assert (Hphi_exp : exp (2 * (ln 2 + rho - ln (e2 + 1))) = 4 * e2 / ((e2 + 1) * (e2 + 1))).
  { replace (2 * (ln 2 + rho - ln (e2 + 1))) with ((ln 2 + ln 2) + 2 * rho + - (ln (e2 + 1) + ln (e2 + 1))) by ring.
    rewrite !exp_plus, exp_Ropp, exp_plus, !exp_ln by lra.
    fold e2; field; lra. }
  assert (Hphi_neg : exp (- 2 * (ln 2 + rho - ln (e2 + 1))) = ((e2 + 1) * (e2 + 1)) / (4 * e2)).
  { replace (- 2 * (ln 2 + rho - ln (e2 + 1))) with (- (2 * (ln 2 + rho - ln (e2 + 1)))) by ring.
    rewrite exp_Ropp, Hphi_exp. field; lra. }
  split; [unfold cf_metric, sphere_mercator_cf; simpl; fold e2; rewrite Hphi_exp; reflexivity |].
  assert (HK : cf_gauss_K sphere_mercator_cf rho theta = 1).
  { unfold cf_gauss_K, cf_lap, sphere_mercator_cf; simpl; fold e2; rewrite Hphi_neg; field; lra. }
  split; [exact HK | split].
  - rewrite cf_scalar_eq_2K, HK; ring.
  - intros j k; rewrite cf_ricci_eq_K_metric, HK; ring.
Qed.

(** 2D Conformal Ricci flow: d/dt phi = - K (so d/dt g_{ij} = -2 R_{ij} = -2 K g_{ij}). *)
Definition ricci_flow_phi_deriv (F : ConfField2) (x y : R) : R :=
  - cf_gauss_K F x y.

Theorem ricci_flow_2d_signs : forall F x y,
  (0 < cf_gauss_K F x y -> ricci_flow_phi_deriv F x y < 0) /\
  (cf_gauss_K F x y = 0 -> ricci_flow_phi_deriv F x y = 0) /\
  (cf_gauss_K F x y < 0 -> 0 < ricci_flow_phi_deriv F x y).
Proof.
  intros F x y; unfold ricci_flow_phi_deriv; repeat split; lra.
Qed.

(** ========================================================================= *)
(** 5. HIGHER-DIMENSIONAL (3D & 4D) EINSTEIN TENSOR TRACE & COSMOLOGICAL LAWS *)
(** ========================================================================= *)

Definition diag3 (g : Idx3 -> R) (i j : Idx3) : R :=
  match i, j with
  | j0, j0 => g j0 | j1, j1 => g j1 | j2, j2 => g j2 | _, _ => 0
  end.

Definition trace3 (g : Idx3 -> R) (T : Idx3 -> Idx3 -> R) : R :=
  sum_idx3 (fun i => (/ g i) * T i i).

Definition einstein3 (g : Idx3 -> R) (Ric : Idx3 -> Idx3 -> R) (i j : Idx3) : R :=
  Ric i j - (1 / 2) * trace3 g Ric * diag3 g i j.

Theorem einstein_3d_trace : forall (g : Idx3 -> R) (Ric : Idx3 -> Idx3 -> R),
  (forall i, g i <> 0) ->
  trace3 g (einstein3 g Ric) = - (1 / 2) * trace3 g Ric.
Proof.
  intros g Ric Hg.
  unfold einstein3, trace3, diag3, sum_idx3.
  pose proof (Hg j0); pose proof (Hg j1); pose proof (Hg j2).
  field; repeat split; assumption.
Qed.

Definition diag4 (g : Idx4 -> R) (i j : Idx4) : R :=
  match i, j with
  | k0, k0 => g k0 | k1, k1 => g k1 | k2, k2 => g k2 | k3, k3 => g k3 | _, _ => 0
  end.

Definition trace4 (g : Idx4 -> R) (T : Idx4 -> Idx4 -> R) : R :=
  sum_idx4 (fun i => (/ g i) * T i i).

Definition einstein4 (g : Idx4 -> R) (Ric : Idx4 -> Idx4 -> R) (i j : Idx4) : R :=
  Ric i j - (1 / 2) * trace4 g Ric * diag4 g i j.

Theorem einstein_4d_trace : forall (g : Idx4 -> R) (Ric : Idx4 -> Idx4 -> R),
  (forall i, g i <> 0) ->
  trace4 g (einstein4 g Ric) = - trace4 g Ric.
Proof.
  intros g Ric Hg.
  unfold einstein4, trace4, diag4, sum_idx4.
  pose proof (Hg k0); pose proof (Hg k1); pose proof (Hg k2); pose proof (Hg k3).
  field; repeat split; assumption.
Qed.

Theorem einstein_4d_cosmological_trace :
  forall (g : Idx4 -> R) (Ric T_stress : Idx4 -> Idx4 -> R) (Lambda kappa : R),
  (forall i, g i <> 0) ->
  (forall i j, einstein4 g Ric i j + Lambda * diag4 g i j = kappa * T_stress i j) ->
  - trace4 g Ric + 4 * Lambda = kappa * trace4 g T_stress.
Proof.
  intros g Ric T_stress Lambda kappa Hg Hfe.
  assert (Htr : trace4 g (fun i j => einstein4 g Ric i j + Lambda * diag4 g i j) =
                trace4 g (fun i j => kappa * T_stress i j)).
  { unfold trace4, sum_idx4; rewrite !(Hfe k0 k0), !(Hfe k1 k1), !(Hfe k2 k2), !(Hfe k3 k3); reflexivity. }
  assert (Hlhs : trace4 g (fun i j => einstein4 g Ric i j + Lambda * diag4 g i j) =
                 trace4 g (einstein4 g Ric) + 4 * Lambda).
  { unfold einstein4, trace4, diag4, sum_idx4.
    pose proof (Hg k0); pose proof (Hg k1); pose proof (Hg k2); pose proof (Hg k3).
    field; repeat split; assumption. }
  assert (Hrhs : trace4 g (fun i j => kappa * T_stress i j) = kappa * trace4 g T_stress).
  { unfold trace4, sum_idx4; ring. }
  rewrite Hlhs, Hrhs, (einstein_4d_trace g Ric Hg) in Htr.
  exact Htr.
Qed.

