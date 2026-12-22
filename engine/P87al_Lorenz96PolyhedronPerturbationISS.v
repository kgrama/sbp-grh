(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87al_Lorenz96PolyhedronPerturbationISS.v — Multi-Step Projected Dynamical
 *   System & Input-to-State Stability (ISS) under Persistent Lorenz-96
 *
 *  Proves (zero Admitted, zero custom Axiom, zero Parameter):
 *    (a) Explicit uniform L2 norm bound ||f_L96(F, x)||_2 <= M_L96(N,F,R)
 *        for all states x in the absorbing ball ||x||_2^2 <= R^2;
 *    (b) Exact Fejer non-expansiveness of sequential polyhedron
 *        projection [proj_polyhedron Hs];
 *    (c) Undamped multi-step linear drift bound on
 *          y_{k+1} = proj_polyhedron Hs (y_k + eps * f_L96(F, x_k));
 *    (d) Damped multi-step Input-to-State Stability (ISS) bound on
 *          y_{k+1} = proj_polyhedron Hs ((1-lam)*y_k + lam*x* + eps*f):
 *          ||y_k - x*||_2 <= (1-lam)^k ||y_0 - x*||_2 + (eps/lam)*M_L96
 *        uniformly for ALL k : nat, plus instantiation on the 4D
 *        Chebyshev-Mertens polyhedron with absorbing ball R = 2*|F|.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith Lia Reals Lra Rseries SeqProp List.
Import ListNotations.
From SBP Require Import
  N15_VonMangoldtLine
  P03e_HalfSpacePolyhedron
  P87ad_HilbertPolyaSpectral
  P87al_Lorenz96PolyhedronPerturbationCore.

Open Scope R_scope.

(** ========================================================================= *)
(** 5. MULTI-STEP PROJECTED DYNAMICAL SYSTEM (ISS) UNDER PERSISTENT L96       *)
(** ========================================================================= *)

Definition l96_ball_rhs_bound (N : nat) (F R_ball : R) : R :=
  sqrt (3 * (4 * (R_ball * R_ball * R_ball * R_ball) +
             R_ball * R_ball + INR N * (F * F))).

Lemma l96_ball_rhs_bound_nonneg : forall N F R_ball,
  0 <= l96_ball_rhs_bound N F R_ball.
Proof.
  intros; unfold l96_ball_rhs_bound; apply sqrt_pos.
Qed.

Lemma rvec_norm2_map_seq : forall (f : nat -> R) (start len : nat),
  rvec_norm2 (map f (seq start len)) =
  Rsum_l (map (fun i => f i * f i) (seq start len)).
Proof.
  intros f start len. revert start.
  induction len as [| k IH]; intros start; unfold rvec_norm2 in *; simpl; [reflexivity |].
  rewrite IH; ring.
Qed.

Lemma l96_get_sq_le_energy2 : forall (N : nat) (x : list R) (i : nat),
  (1 <= N)%nat ->
  l96_get N x i * l96_get N x i <= l96_energy2 N x.
Proof.
  intros N x i HN. unfold l96_energy2.
  set (j := (i mod N)%nat).
  assert (Hj : (j < N)%nat) by (unfold j; apply Nat.mod_upper_bound; lia).
  assert (Hget : l96_get N x i = l96_get N x j).
  { unfold l96_get, j. rewrite Nat.Div0.mod_mod; reflexivity. }
  rewrite Hget.
  assert (Hin : In j (seq 0 N)) by (apply in_seq; lia).
  clear - Hin.
  induction (seq 0 N) as [| a rest IH]; simpl in *; [contradiction |].
  assert (Hnn_rest : 0 <= Rsum_l (map (fun k => l96_get N x k * l96_get N x k) rest)).
  { clear; induction rest as [| b r IHr]; simpl; [lra | nra]. }
  destruct Hin as [<- | Hrest]; [nra |].
  specialize (IH Hrest); nra.
Qed.

(** Explicit uniform L2 norm bound on the Lorenz-96 vector field [l96_rhs N F x]
    for EVERY state [x] inside the absorbing ball [l96_energy2 N x <= R_ball^2]. *)
Theorem l96_rhs_norm_bound_in_ball : forall (N : nat) (F R_ball : R) (x : list R),
  (4 <= N)%nat ->
  l96_energy2 N x <= R_ball * R_ball ->
  rvec_norm2 (l96_rhs N F x) <=
    3 * (4 * (R_ball * R_ball * R_ball * R_ball) +
         R_ball * R_ball + INR N * (F * F)) /\
  sqrt (rvec_norm2 (l96_rhs N F x)) <= l96_ball_rhs_bound N F R_ball.
Proof.
  intros N F R_ball x HN Hball.
  assert (Hnorm_eq : rvec_norm2 (l96_rhs N F x) =
    Rsum_l (map (fun i => l96_rhs_coord N F x i * l96_rhs_coord N F x i) (seq 0 N)))
    by apply rvec_norm2_map_seq.
  assert (Hsq_pt : forall i,
    l96_rhs_coord N F x i * l96_rhs_coord N F x i <=
    3 * (4 * (R_ball * R_ball) * (l96_get N x (i + N - 1) * l96_get N x (i + N - 1)) +
         l96_get N x i * l96_get N x i + F * F)).
  { intro i. unfold l96_rhs_coord, l96_adv_coord.
    set (a := (l96_get N x (i + 1) - l96_get N x (i + N - 2)) * l96_get N x (i + N - 1)).
    set (b := l96_get N x i).
    assert (H3 : (a - b + F) * (a - b + F) <= 3 * (a * a + b * b + F * F)).
    { pose proof (Rle_0_sqr (a + b)); pose proof (Rle_0_sqr (a - F)); pose proof (Rle_0_sqr (b + F)).
      unfold Rsqr in *; lra. }
    assert (Ha_sq : a * a <= 4 * (R_ball * R_ball) * (l96_get N x (i + N - 1) * l96_get N x (i + N - 1))).
    { unfold a.
      set (u := l96_get N x (i + 1)); set (v := l96_get N x (i + N - 2)); set (w := l96_get N x (i + N - 1)).
      assert (Hu : u * u <= R_ball * R_ball) by (eapply Rle_trans; [apply l96_get_sq_le_energy2; lia | exact Hball]).
      assert (Hv : v * v <= R_ball * R_ball) by (eapply Rle_trans; [apply l96_get_sq_le_energy2; lia | exact Hball]).
      assert (Huv : (u - v) * (u - v) <= 2 * (u * u + v * v))
        by (pose proof (Rle_0_sqr (u + v)); unfold Rsqr in *; lra).
      replace ((u - v) * w * ((u - v) * w)) with (((u - v) * (u - v)) * (w * w)) by ring.
      assert (Hw : 0 <= w * w) by nra.
      nra. }
    lra. }
  assert (Hsum_le :
    rvec_norm2 (l96_rhs N F x) <=
    Rsum_l (map (fun i => 3 * (4 * (R_ball * R_ball) * (l96_get N x (i + N - 1) * l96_get N x (i + N - 1)) +
                               l96_get N x i * l96_get N x i + F * F)) (seq 0 N))).
  { rewrite Hnorm_eq; apply Rsum_l_map_le; intros i _; apply Hsq_pt. }
  assert (Hshift_e :
    Rsum_l (map (fun i => l96_get N x (i + N - 1) * l96_get N x (i + N - 1)) (seq 0 N)) =
    l96_energy2 N x).
  { unfold l96_energy2.
    set (h := fun i => l96_get N x i * l96_get N x i).
    assert (Hper : forall i, h (i mod N) = h i).
    { intro i; unfold h, l96_get; rewrite Nat.Div0.mod_mod; reflexivity. }
    change (fun i => l96_get N x (i + N - 1) * l96_get N x (i + N - 1)) with (fun i => h (i + N - 1)%nat).
    change (fun i => l96_get N x i * l96_get N x i) with h.
    rewrite <- (Rsum_l_cyclic_shift_1 N (fun i => h (i + N - 1)%nat) ltac:(lia)).
    - apply Rsum_l_map_ext; intros i _.
      rewrite <- (Hper (i + 1 + N - 1)%nat), <- (Hper i).
      replace (i + 1 + N - 1)%nat with (i + 1 * N)%nat by lia.
      rewrite Nat.Div0.mod_add; reflexivity.
    - intro i. rewrite <- (Hper (i mod N + N - 1)%nat), <- (Hper (i + N - 1)%nat).
      replace (i mod N + N - 1)%nat with (i mod N + (N - 1))%nat by lia.
      replace (i + N - 1)%nat with (i + (N - 1))%nat by lia.
      rewrite Nat.Div0.add_mod, Nat.Div0.mod_mod, <- Nat.Div0.add_mod; reflexivity. }
  assert (Hlin :
    Rsum_l (map (fun i => 3 * (4 * (R_ball * R_ball) * (l96_get N x (i + N - 1) * l96_get N x (i + N - 1)) +
                               l96_get N x i * l96_get N x i + F * F)) (seq 0 N)) =
    3 * (4 * (R_ball * R_ball) * l96_energy2 N x + l96_energy2 N x + INR N * (F * F))).
  { assert (Hsc : forall c (g : nat -> R) l, Rsum_l (map (fun i => c * g i) l) = c * Rsum_l (map g l)).
    { clear; intros c g l; induction l as [| a r IH]; simpl; [ring | rewrite IH; ring]. }
    assert (Hconst : forall c l, Rsum_l (map (fun _ : nat => c) l) = INR (length l) * c).
    { clear; intros c l; induction l as [| a r IH]; simpl; [ring | rewrite IH; destruct (length r); simpl; ring]. }
    rewrite Hsc, !Rsum_l_map_add, Hsc, Hshift_e, Hconst, length_seq.
    unfold l96_energy2; ring. }
  assert (Hfinal : rvec_norm2 (l96_rhs N F x) <=
    3 * (4 * (R_ball * R_ball * R_ball * R_ball) + R_ball * R_ball + INR N * (F * F))).
  { rewrite Hlin in Hsum_le.
    assert (HR2 : 0 <= R_ball * R_ball) by nra. nra. }
  split; [exact Hfinal | unfold l96_ball_rhs_bound; apply sqrt_le_1_alt; exact Hfinal].
Qed.

(** Euclidean vector helpers: triangle inequality, scaling, and sequential
    polyhedron projection [proj_polyhedron]. *)
Lemma rvec_norm2_nonneg : forall v, 0 <= rvec_norm2 v.
Proof.
  induction v as [| a r IH]; unfold rvec_norm2 in *; simpl; [lra | nra].
Qed.

Lemma rvec_cauchy_schwarz : forall u v,
  length u = length v ->
  rdot u v * rdot u v <= rvec_norm2 u * rvec_norm2 v.
Proof.
  induction u as [| a tu IH]; intros [| b tv] Hlen; simpl in *; try lia.
  - unfold rvec_norm2; simpl; lra.
  - pose proof (IH tv ltac:(lia)) as Hih.
    unfold rvec_norm2 in *; simpl in *.
    pose proof (rvec_norm2_nonneg tu) as Hnu; unfold rvec_norm2 in Hnu.
    pose proof (rvec_norm2_nonneg tv) as Hnv; unfold rvec_norm2 in Hnv.
    assert (Hcross : 2 * (a * b * rdot tu tv) <= a * a * rdot tv tv + b * b * rdot tu tu).
    { assert (Hsq_le : (a * b * rdot tu tv) * (a * b * rdot tu tv) <=
                       (a * a * rdot tv tv) * (b * b * rdot tu tu)).
      { replace ((a * b * rdot tu tv) * (a * b * rdot tu tv))
          with ((a * a) * (b * b) * (rdot tu tv * rdot tu tv)) by ring.
        replace ((a * a * rdot tv tv) * (b * b * rdot tu tu))
          with ((a * a) * (b * b) * (rdot tu tu * rdot tv tv)) by ring.
        apply Rmult_le_compat_l; [nra | exact Hih]. }
      assert (H1 : 0 <= a * a * rdot tv tv) by nra.
      assert (H2 : 0 <= b * b * rdot tu tu) by nra.
      pose proof (Rle_0_sqr (sqrt (a * a * rdot tv tv) - sqrt (b * b * rdot tu tu))) as Hdiff.
      unfold Rsqr in Hdiff.
      assert (Hprod : sqrt (a * a * rdot tv tv) * sqrt (b * b * rdot tu tu) =
                      sqrt ((a * a * rdot tv tv) * (b * b * rdot tu tu)))
        by (symmetry; apply sqrt_mult; assumption).
      assert (Hdiff_exp :
        0 <= sqrt (a * a * rdot tv tv) * sqrt (a * a * rdot tv tv) -
             2 * (sqrt (a * a * rdot tv tv) * sqrt (b * b * rdot tu tu)) +
             sqrt (b * b * rdot tu tu) * sqrt (b * b * rdot tu tu)) by lra.
      rewrite sqrt_def in Hdiff_exp by exact H1.
      rewrite sqrt_def in Hdiff_exp by exact H2.
      rewrite Hprod in Hdiff_exp.
      assert (Habs : Rabs (a * b * rdot tu tv) <= sqrt ((a * a * rdot tv tv) * (b * b * rdot tu tu))).
      { rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr; exact Hsq_le. }
      pose proof (Rle_abs (a * b * rdot tu tv)).
      nra. }
    nra.
Qed.

Lemma rvec_norm_triang : forall u v,
  length u = length v ->
  sqrt (rvec_norm2 (rvec_add u v)) <= sqrt (rvec_norm2 u) + sqrt (rvec_norm2 v).
Proof.
  intros u v Hlen.
  assert (Hnu : 0 <= rvec_norm2 u) by apply rvec_norm2_nonneg.
  assert (Hnv : 0 <= rvec_norm2 v) by apply rvec_norm2_nonneg.
  assert (Hexp : rvec_norm2 (rvec_add u v) = rvec_norm2 u + 2 * rdot u v + rvec_norm2 v).
  { clear - Hlen. revert v Hlen.
    induction u as [| a tu IH]; intros [| b tv] Hlen; unfold rvec_norm2 in *; simpl in *; try lia; [ring |].
    rewrite (IH tv ltac:(lia)); ring. }
  assert (Hcs : rdot u v <= sqrt (rvec_norm2 u) * sqrt (rvec_norm2 v)).
  { pose proof (rvec_cauchy_schwarz u v Hlen) as Hsq.
    rewrite <- sqrt_mult by assumption.
    eapply Rle_trans; [apply Rle_abs |].
    rewrite <- sqrt_Rsqr_abs; apply sqrt_le_1_alt; unfold Rsqr; exact Hsq. }
  rewrite <- (sqrt_square (sqrt (rvec_norm2 u) + sqrt (rvec_norm2 v)))
    by (pose proof (sqrt_pos (rvec_norm2 u)); pose proof (sqrt_pos (rvec_norm2 v)); lra).
  apply sqrt_le_1_alt.
  rewrite Hexp.
  replace ((sqrt (rvec_norm2 u) + sqrt (rvec_norm2 v)) * (sqrt (rvec_norm2 u) + sqrt (rvec_norm2 v)))
    with (sqrt (rvec_norm2 u) * sqrt (rvec_norm2 u) +
          2 * (sqrt (rvec_norm2 u) * sqrt (rvec_norm2 v)) +
          sqrt (rvec_norm2 v) * sqrt (rvec_norm2 v)) by ring.
  rewrite !sqrt_def by assumption. lra.
Qed.

Lemma rvec_norm_scale : forall c v,
  0 <= c ->
  sqrt (rvec_norm2 (rvec_scale c v)) = c * sqrt (rvec_norm2 v).
Proof.
  intros c v Hc.
  assert (Hsq : rvec_norm2 (rvec_scale c v) = (c * c) * rvec_norm2 v).
  { clear. induction v as [| a r IH]; unfold rvec_norm2 in *; simpl; [ring | rewrite IH; ring]. }
  rewrite Hsq, sqrt_mult by (try nra; apply rvec_norm2_nonneg).
  rewrite sqrt_square by exact Hc. reflexivity.
Qed.

Lemma rvec_sub_length : forall u v,
  length u = length v -> length (rvec_sub u v) = length u.
Proof.
  induction u as [| a tu IH]; intros [| b tv] Hlen; simpl in *; try lia.
  f_equal; apply IH; lia.
Qed.

Lemma proj_halfspace_length : forall H y,
  length (hs_normal H) = length y ->
  length (proj_halfspace H y) = length y.
Proof.
  intros [a b] y Hlen. unfold proj_halfspace; cbn [hs_normal hs_rhs] in *.
  destruct (Rle_dec (rdot a y) b); [reflexivity |].
  apply rvec_add_length; rewrite rvec_scale_length; symmetry; exact Hlen.
Qed.

(** Sequential orthogonal projection [Pi_P] onto a list of half-spaces [Hs]. *)
Fixpoint proj_polyhedron (Hs : list HalfSpace) (y : list R) : list R :=
  match Hs with
  | [] => y
  | H :: rest => proj_polyhedron rest (proj_halfspace H y)
  end.

Lemma proj_polyhedron_length : forall N Hs y,
  length y = N ->
  Forall (fun H => length (hs_normal H) = N) Hs ->
  length (proj_polyhedron Hs y) = N.
Proof.
  intros N Hs. induction Hs as [| H rest IH]; intros y Hy Hall; simpl; [exact Hy |].
  inversion Hall as [| ? ? Hlen Hrest]; subst.
  apply IH; [rewrite proj_halfspace_length; [reflexivity | exact Hlen] | exact Hrest].
Qed.

(** Exact Fejer non-expansiveness of sequential polyhedron projection [Pi_P]:
    for EVERY feasible point [x_star in P], [||Pi_P(y) - x_star||_2 <= ||y - x_star||_2]. *)
Theorem proj_polyhedron_fejer_nonexpansive : forall N Hs y x_star,
  length y = N ->
  length x_star = N ->
  Forall (fun H => length (hs_normal H) = N /\ 0 < rdot (hs_normal H) (hs_normal H)) Hs ->
  in_polyhedron Hs x_star ->
  rvec_norm2 (rvec_sub (proj_polyhedron Hs y) x_star) <= rvec_norm2 (rvec_sub y x_star) /\
  sqrt (rvec_norm2 (rvec_sub (proj_polyhedron Hs y) x_star)) <= sqrt (rvec_norm2 (rvec_sub y x_star)).
Proof.
  intros N Hs. induction Hs as [| H rest IH]; intros y x_star Hy Hx Hwf Hfeas; simpl.
  - split; lra.
  - inversion Hwf as [| ? ? [Hlen Hnrm] Hwf_rest].
    inversion Hfeas as [| ? ? Hfx Hfeas_rest].
    pose proof (proj_halfspace_fejer_monotone H y x_star ltac:(lia) ltac:(lia) Hnrm Hfx) as Hstep.
    assert (Hdrop : 0 <= (hs_defect H y * hs_defect H y) / rdot (hs_normal H) (hs_normal H)).
    { unfold Rdiv; apply Rmult_le_pos; [nra | left; apply Rinv_0_lt_compat; exact Hnrm]. }
    assert (Hy1_len : length (proj_halfspace H y) = N)
      by (rewrite proj_halfspace_length; lia).
    destruct (IH (proj_halfspace H y) x_star Hy1_len Hx Hwf_rest Hfeas_rest) as [Hrec _].
    assert (Hsq : rvec_norm2 (rvec_sub (proj_polyhedron rest (proj_halfspace H y)) x_star) <=
                  rvec_norm2 (rvec_sub y x_star)) by lra.
    split; [exact Hsq | apply sqrt_le_1_alt; exact Hsq].
Qed.

(** Multi-step undamped projected L96 trajectory:
      [y_{k+1} = Pi_P(y_k + eps * f_L96(F, x_k))]. *)
Fixpoint l96_proj_traj_undamped
  (N : nat) (F eps : R) (Hs : list HalfSpace) (x_seq : nat -> list R)
  (y0 : list R) (k : nat) : list R :=
  match k with
  | O => y0
  | S k' =>
      let yk := l96_proj_traj_undamped N F eps Hs x_seq y0 k' in
      proj_polyhedron Hs (l96_perturb_vec N F eps yk (x_seq k'))
  end.

Lemma l96_proj_traj_undamped_length : forall N F eps Hs x_seq y0 k,
  length y0 = N ->
  Forall (fun H => length (hs_normal H) = N) Hs ->
  length (l96_proj_traj_undamped N F eps Hs x_seq y0 k) = N.
Proof.
  intros N F eps Hs x_seq y0 k Hy0 Hall.
  induction k as [| k' IH]; simpl; [exact Hy0 |].
  apply (proj_polyhedron_length N Hs); [| exact Hall].
  unfold l96_perturb_vec; rewrite rvec_add_length; [exact IH | rewrite rvec_scale_length, length_l96_rhs; lia].
Qed.

(** Undamped multi-step drift bound: under persistent L96 disturbances inside
    the absorbing ball [||x_k||_2^2 <= R_ball^2], the undamped projected trajectory
    satisfies [||y_k - x*||_2 <= ||y_0 - x*||_2 + k * eps * M_L96(N, F, R_ball)]. *)
Theorem l96_proj_undamped_multistep_bound :
  forall (N : nat) (F eps R_ball : R) (Hs : list HalfSpace)
         (x_seq : nat -> list R) (y0 x_star : list R),
  (4 <= N)%nat ->
  0 <= eps ->
  length y0 = N ->
  length x_star = N ->
  Forall (fun H => length (hs_normal H) = N /\ 0 < rdot (hs_normal H) (hs_normal H)) Hs ->
  in_polyhedron Hs x_star ->
  (forall k, l96_energy2 N (x_seq k) <= R_ball * R_ball) ->
  forall k : nat,
    sqrt (rvec_norm2 (rvec_sub (l96_proj_traj_undamped N F eps Hs x_seq y0 k) x_star)) <=
    sqrt (rvec_norm2 (rvec_sub y0 x_star)) + INR k * (eps * l96_ball_rhs_bound N F R_ball).
Proof.
  intros N F eps R_ball Hs x_seq y0 x_star HN Heps Hy0 Hx Hwf Hfeas Hball.
  assert (Hlen_all : Forall (fun H => length (hs_normal H) = N) Hs).
  { eapply Forall_impl; [| exact Hwf]; intros H [Hl _]; exact Hl. }
  induction k as [| k' IH].
  - simpl; lra.
  - cbn [l96_proj_traj_undamped].
    set (yk := l96_proj_traj_undamped N F eps Hs x_seq y0 k') in *.
    assert (Hyk_len : length yk = N) by (apply l96_proj_traj_undamped_length; assumption).
    assert (Hpert_len : length (l96_perturb_vec N F eps yk (x_seq k')) = N).
    { unfold l96_perturb_vec; rewrite rvec_add_length; [exact Hyk_len | rewrite rvec_scale_length, length_l96_rhs; lia]. }
    destruct (proj_polyhedron_fejer_nonexpansive N Hs (l96_perturb_vec N F eps yk (x_seq k')) x_star
                Hpert_len Hx Hwf Hfeas) as [_ Hfejer].
    assert (Hsub_eq : rvec_sub (l96_perturb_vec N F eps yk (x_seq k')) x_star =
                      rvec_add (rvec_sub yk x_star) (rvec_scale eps (l96_rhs N F (x_seq k')))).
    { unfold l96_perturb_vec.
      assert (Hlen_rhs : length (l96_rhs N F (x_seq k')) = N) by apply length_l96_rhs.
      assert (Haux : forall u v w, length u = length v -> length v = length w ->
        rvec_sub (rvec_add u (rvec_scale eps w)) v = rvec_add (rvec_sub u v) (rvec_scale eps w)).
      { clear; induction u as [| a ta IHa]; intros [| b tb] [| c tc] H1 H2; unfold rvec_sub in *; simpl in *; try lia;
          first [reflexivity | f_equal; [ring | apply IHa; lia]]. }
      apply Haux; lia. }
    rewrite Hsub_eq in Hfejer.
    pose proof (rvec_norm_triang (rvec_sub yk x_star) (rvec_scale eps (l96_rhs N F (x_seq k')))
                  ltac:(rewrite rvec_sub_length, rvec_scale_length, length_l96_rhs; lia)) as Htri.
    rewrite (rvec_norm_scale eps _ Heps) in Htri.
    pose proof (proj2 (l96_rhs_norm_bound_in_ball N F R_ball (x_seq k') HN (Hball k'))) as Hrhs.
    rewrite S_INR. nra.
Qed.

(** Multi-step damped projected dynamical system with persistent L96 disturbance:
      [y_{k+1} = Pi_P((1 - lam) * y_k + lam * x_star + eps * f_L96(F, x_k))]. *)
Fixpoint l96_proj_traj_iss
  (N : nat) (F eps lam : R) (Hs : list HalfSpace) (x_seq : nat -> list R)
  (x_star y0 : list R) (k : nat) : list R :=
  match k with
  | O => y0
  | S k' =>
      let yk := l96_proj_traj_iss N F eps lam Hs x_seq x_star y0 k' in
      let y_damp := rvec_add (rvec_scale (1 - lam) yk) (rvec_scale lam x_star) in
      proj_polyhedron Hs (l96_perturb_vec N F eps y_damp (x_seq k'))
  end.

Lemma l96_proj_traj_iss_length : forall N F eps lam Hs x_seq x_star y0 k,
  length y0 = N ->
  length x_star = N ->
  Forall (fun H => length (hs_normal H) = N) Hs ->
  length (l96_proj_traj_iss N F eps lam Hs x_seq x_star y0 k) = N.
Proof.
  intros N F eps lam Hs x_seq x_star y0 k Hy0 Hx Hall.
  induction k as [| k' IH]; simpl; [exact Hy0 |].
  apply (proj_polyhedron_length N Hs); [| exact Hall].
  unfold l96_perturb_vec; rewrite rvec_add_length.
  - rewrite rvec_add_length; rewrite !rvec_scale_length; lia.
  - rewrite rvec_add_length; rewrite !rvec_scale_length; try rewrite length_l96_rhs; lia.
Qed.

(** MULTI-STEP INPUT-TO-STATE STABILITY (ISS) THEOREM UNDER PERSISTENT L96:
    For ANY damping gain [0 < lam <= 1], disturbance amplitude [0 <= eps],
    and ANY persistent Lorenz-96 sequence [k |-> x_k] inside the absorbing ball
    [||x_k||_2^2 <= R_ball^2], the multi-step projected trajectory satisfies,
    for ALL [k : nat]:
      (1) Exact geometric ISS bound:
            ||y_k - x*||_2 <= (1 - lam)^k * ||y_0 - x*||_2
                              + ((1 - (1 - lam)^k) / lam) * eps * M_L96(N, F, R_ball),
      (2) Uniform all-time ISS bound (independent of k!):
            ||y_k - x*||_2 <= (1 - lam)^k * ||y_0 - x*||_2
                              + (eps / lam) * M_L96(N, F, R_ball). *)
Theorem l96_projected_multistep_iss :
  forall (N : nat) (F eps lam R_ball : R) (Hs : list HalfSpace)
         (x_seq : nat -> list R) (x_star y0 : list R),
  (4 <= N)%nat ->
  0 <= eps ->
  0 < lam -> lam <= 1 ->
  length y0 = N ->
  length x_star = N ->
  Forall (fun H => length (hs_normal H) = N /\ 0 < rdot (hs_normal H) (hs_normal H)) Hs ->
  in_polyhedron Hs x_star ->
  (forall k, l96_energy2 N (x_seq k) <= R_ball * R_ball) ->
  forall k : nat,
    sqrt (rvec_norm2 (rvec_sub (l96_proj_traj_iss N F eps lam Hs x_seq x_star y0 k) x_star)) <=
      pow (1 - lam) k * sqrt (rvec_norm2 (rvec_sub y0 x_star)) +
      ((1 - pow (1 - lam) k) / lam) * (eps * l96_ball_rhs_bound N F R_ball) /\
    sqrt (rvec_norm2 (rvec_sub (l96_proj_traj_iss N F eps lam Hs x_seq x_star y0 k) x_star)) <=
      pow (1 - lam) k * sqrt (rvec_norm2 (rvec_sub y0 x_star)) +
      (eps / lam) * l96_ball_rhs_bound N F R_ball.
Proof.
  intros N F eps lam R_ball Hs x_seq x_star y0 HN Heps Hlam0 Hlam1 Hy0 Hx Hwf Hfeas Hball.
  assert (Hlen_all : Forall (fun H => length (hs_normal H) = N) Hs).
  { eapply Forall_impl; [| exact Hwf]; intros H [Hl _]; exact Hl. }
  assert (Hpow_nn : forall k, 0 <= pow (1 - lam) k).
  { clear - Hlam1. induction k as [| k' IH]; cbn [pow]; [lra | nra]. }
  assert (Hexact : forall k,
    sqrt (rvec_norm2 (rvec_sub (l96_proj_traj_iss N F eps lam Hs x_seq x_star y0 k) x_star)) <=
      pow (1 - lam) k * sqrt (rvec_norm2 (rvec_sub y0 x_star)) +
      ((1 - pow (1 - lam) k) / lam) * (eps * l96_ball_rhs_bound N F R_ball)).
  { induction k as [| k' IH].
    - cbn [l96_proj_traj_iss pow].
      replace ((1 - 1) / lam) with 0 by (field; lra). lra.
    - cbn [l96_proj_traj_iss pow].
      set (yk := l96_proj_traj_iss N F eps lam Hs x_seq x_star y0 k') in *.
      set (y_damp := rvec_add (rvec_scale (1 - lam) yk) (rvec_scale lam x_star)) in *.
      assert (Hyk_len : length yk = N) by (apply l96_proj_traj_iss_length; assumption).
      assert (Hyd_len : length y_damp = N)
        by (unfold y_damp; rewrite rvec_add_length; rewrite !rvec_scale_length; lia).
      assert (Hpert_len : length (l96_perturb_vec N F eps y_damp (x_seq k')) = N)
        by (unfold l96_perturb_vec; rewrite rvec_add_length; [exact Hyd_len | rewrite rvec_scale_length, length_l96_rhs; lia]).
      destruct (proj_polyhedron_fejer_nonexpansive N Hs (l96_perturb_vec N F eps y_damp (x_seq k')) x_star
                  Hpert_len Hx Hwf Hfeas) as [_ Hfejer].
      assert (Hsub_eq : rvec_sub (l96_perturb_vec N F eps y_damp (x_seq k')) x_star =
                        rvec_add (rvec_scale (1 - lam) (rvec_sub yk x_star))
                                 (rvec_scale eps (l96_rhs N F (x_seq k')))).
      { unfold l96_perturb_vec, y_damp.
        assert (Hlen_rhs : length (l96_rhs N F (x_seq k')) = N) by apply length_l96_rhs.
        assert (Haux : forall u v w, length u = length v -> length v = length w ->
          rvec_sub (rvec_add (rvec_add (rvec_scale (1 - lam) u) (rvec_scale lam v)) (rvec_scale eps w)) v =
          rvec_add (rvec_scale (1 - lam) (rvec_sub u v)) (rvec_scale eps w)).
        { clear; induction u as [| a ta IHa]; intros [| b tb] [| c tc] H1 H2; unfold rvec_sub in *; simpl in *; try lia;
            first [reflexivity | f_equal; [ring | apply IHa; lia]]. }
        apply Haux; lia. }
      rewrite Hsub_eq in Hfejer.
      pose proof (rvec_norm_triang
                    (rvec_scale (1 - lam) (rvec_sub yk x_star))
                    (rvec_scale eps (l96_rhs N F (x_seq k')))
                    ltac:(rewrite !rvec_scale_length, rvec_sub_length, length_l96_rhs; lia)) as Htri.
      rewrite (rvec_norm_scale (1 - lam) _ ltac:(lra)) in Htri.
      rewrite (rvec_norm_scale eps _ Heps) in Htri.
      pose proof (proj2 (l96_rhs_norm_bound_in_ball N F R_ball (x_seq k') HN (Hball k'))) as Hrhs.
      assert (Hstep1 :
        sqrt (rvec_norm2 (rvec_sub (proj_polyhedron Hs (l96_perturb_vec N F eps y_damp (x_seq k'))) x_star)) <=
        (1 - lam) * sqrt (rvec_norm2 (rvec_sub yk x_star)) + eps * l96_ball_rhs_bound N F R_ball) by nra.
      assert (Hstep2 :
        (1 - lam) * sqrt (rvec_norm2 (rvec_sub yk x_star)) <=
        (1 - lam) * (pow (1 - lam) k' * sqrt (rvec_norm2 (rvec_sub y0 x_star)) +
                     ((1 - pow (1 - lam) k') / lam) * (eps * l96_ball_rhs_bound N F R_ball)))
        by (apply Rmult_le_compat_l; [lra | exact IH]).
      assert (Halg :
        (1 - lam) * (pow (1 - lam) k' * sqrt (rvec_norm2 (rvec_sub y0 x_star)) +
                     ((1 - pow (1 - lam) k') / lam) * (eps * l96_ball_rhs_bound N F R_ball)) +
        eps * l96_ball_rhs_bound N F R_ball =
        (1 - lam) * pow (1 - lam) k' * sqrt (rvec_norm2 (rvec_sub y0 x_star)) +
        ((1 - (1 - lam) * pow (1 - lam) k') / lam) * (eps * l96_ball_rhs_bound N F R_ball))
        by (field; lra).
      lra. }
  intro k; split; [exact (Hexact k) |].
  eapply Rle_trans; [exact (Hexact k) |].
  pose proof (Hpow_nn k) as Hpk.
  pose proof (l96_ball_rhs_bound_nonneg N F R_ball) as HM.
  assert (Hinv : 0 < / lam) by (apply Rinv_0_lt_compat; exact Hlam0).
  assert (Hfrac : (1 - pow (1 - lam) k) / lam <= / lam).
  { unfold Rdiv; nra. }
  replace ((eps / lam) * l96_ball_rhs_bound N F R_ball)
    with (/ lam * (eps * l96_ball_rhs_bound N F R_ball)) by (field; lra).
  assert (Hmul : ((1 - pow (1 - lam) k) / lam) * (eps * l96_ball_rhs_bound N F R_ball) <=
                 / lam * (eps * l96_ball_rhs_bound N F R_ball))
    by (apply Rmult_le_compat_r; [nra | exact Hfrac]).
  lra.
Qed.

(** Concrete instantiation on the 4D two-sided Chebyshev-Mertens polyhedron
    with Lorenz-96 absorbing ball [R_ball = 2 * Rabs F] (i.e. [||x_k||_2^2 <= 4 * F^2]):
    for ALL [k : nat], the multi-step projected trajectory stays within an
    explicit exponential-decay + uniform L96-gain tube around the true
    Chebyshev-Mertens state [chebyshev_mertens_state X]. *)
Theorem l96_chebyshev_mertens_multistep_iss :
  forall (X : nat) (F eps lam : R) (x_seq : nat -> list R) (y0 : list R),
  (2 <= X)%nat ->
  0 <= eps ->
  0 < lam -> lam <= 1 ->
  length y0 = 4%nat ->
  (forall k, l96_energy2 4 (x_seq k) <= 4 * (F * F)) ->
  forall k : nat,
    sqrt (rvec_norm2 (rvec_sub (l96_proj_traj_iss 4 F eps lam
                                  (chebyshev_mertens_polyhedron X) x_seq
                                  (chebyshev_mertens_state X) y0 k)
                               (chebyshev_mertens_state X))) <=
      pow (1 - lam) k * sqrt (rvec_norm2 (rvec_sub y0 (chebyshev_mertens_state X))) +
      (eps / lam) * l96_ball_rhs_bound 4 F (2 * Rabs F).
Proof.
  intros X F eps lam x_seq y0 HX Heps Hlam0 Hlam1 Hy0 Hball k.
  assert (Hwf : Forall (fun H => length (hs_normal H) = 4%nat /\ 0 < rdot (hs_normal H) (hs_normal H))
                       (chebyshev_mertens_polyhedron X)).
  { unfold chebyshev_mertens_polyhedron.
    repeat (apply Forall_cons; [simpl; split; [reflexivity | lra] |]); apply Forall_nil. }
  assert (Hball' : forall m, l96_energy2 4 (x_seq m) <= (2 * Rabs F) * (2 * Rabs F)).
  { intro m. replace ((2 * Rabs F) * (2 * Rabs F)) with (4 * (Rabs F * Rabs F)) by ring.
    replace (Rabs F * Rabs F) with (F * F) by (unfold Rabs; destruct Rcase_abs; ring).
    apply Hball. }
  exact (proj2 (l96_projected_multistep_iss 4 F eps lam (2 * Rabs F)
                  (chebyshev_mertens_polyhedron X) x_seq (chebyshev_mertens_state X) y0
                  ltac:(lia) Heps Hlam0 Hlam1 Hy0 eq_refl Hwf
                  (chebyshev_mertens_state_in_polyhedron X HX) Hball' k)).
Qed.
