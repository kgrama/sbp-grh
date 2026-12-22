(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N33_TensorGeometryLineCovariance.v — 2D Tensor Contraction, Trace-Free
 *   Decomposition, Hilbert-Schmidt Norm, GL(2,R) Covariance & Conformal Action.
 *
 *  Part 2 of [N33_TensorGeometryLine]:
 *    1. 2D (0,2)-tensor operations via [rmat2], metric contraction [m2_contract],
 *       trace-free (deviatoric) decomposition [m2_tracefree], tensor
 *       Hilbert-Schmidt norm [m2_tensor_norm2] via exact SOS factorization, and
 *       orthogonal Pythagorean splitting.
 *    2. GL(2, R) tensor pullback invariance of contraction & Hilbert-Schmidt norm,
 *       SO+(1,1) Lorentz boost invariance of the Minkowski metric ([N28]), and
 *       SBP rebase conformal action & angle invariance ([N06], [N27]).
 *
 *  Strictly 1D N-series layer (zero [Admitted], zero custom [Axiom], zero
 *  [Parameter], zero [Conjecture], zero [vm_compute], zero [Classical]).
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import List Reals Lra.
From SBP Require Import N06_RebaseLine N13a_KuttakaSolverLine
                        N27_RebaseIntegralLine N28_HyperbolicLine
                        N33_TensorGeometryLineCore.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. 2D (0,2)-TENSORS, CONTRACTION, TRACE-FREE SPLIT & HILBERT-SCHMIDT NORM *)
(** ========================================================================= *)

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
(** 2. GL(2,R) COVARIANCE, SO+(1,1) LORENTZ INVARIANCE & SBP REBASE CONFORMAL *)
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
