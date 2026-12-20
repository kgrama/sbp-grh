(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P03e1_PolyhedronFejerRelax.v — Universal Polyhedron Half-Space Defect,
 *   Damped Convex-Relaxation Dynamics, and Blind Orthogonal Fejer Projection.
 *
 *  Built strictly on [Stdlib] + [P03e_HalfSpacePolyhedron] (ZERO higher-P
 *  imports, zero [vm_compute], zero [Admitted], zero custom [Axiom],
 *  zero [Parameter]):
 *    1. Half-space violation defect [hs_defect], vector length helpers
 *       ([rvec_scale_length], [rvec_add_length]), and geometric decay
 *       helper [pow_1_sub_c_le_exp] / [pow_1_sub_c_decay_lt].
 *    2. Damped convex-relaxation dynamics [poly_relax_step], [poly_relax_iter],
 *       exact linear/coordinate evolution ([poly_relax_defect_decay],
 *       [poly_relax_coord_cv]), and limit feasibility
 *       [poly_seq_defect_limit_in_polyhedron].
 *    3. Blind orthogonal half-space projection [proj_halfspace] requiring NO
 *       known feasible anchor [x_star], exact feasibility
 *       [proj_halfspace_feasible], Fejer monotonicity
 *       [proj_halfspace_fejer_monotone], and the unified theorem
 *       [polyhedron_relax_and_fejer_universal].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith List Reals Lra Lia Rseries.
From SBP Require Export P03e_HalfSpacePolyhedron.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. HALF-SPACE DEFECT & DAMPED CONVEX-RELAXATION DYNAMICS                  *)
(** ========================================================================= *)

(** Non-negative half-space violation defect of [pt] against [hs]. *)
Definition hs_defect (hs : HalfSpace) (pt : list R) : R :=
  Rmax 0 (rdot (hs_normal hs) pt - hs_rhs hs).

Definition poly_relax_step (c : R) (x_star pt : list R) : list R :=
  rvec_add (rvec_scale (1 - c) pt) (rvec_scale c x_star).

Fixpoint poly_relax_iter (c : R) (x_star pt0 : list R) (k : nat) : list R :=
  match k with
  | 0%nat => pt0
  | S j => poly_relax_step c x_star (poly_relax_iter c x_star pt0 j)
  end.

Lemma rvec_scale_length : forall c v,
  length (rvec_scale c v) = length v.
Proof.
  intros c v. induction v as [| x xs IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma rvec_add_length : forall u v,
  length u = length v ->
  length (rvec_add u v) = length u.
Proof.
  induction u as [| x xs IH]; intros [| y ys] Hlen; simpl in *;
    try discriminate; [reflexivity | rewrite IH by lia; reflexivity].
Qed.

Lemma poly_relax_iter_length : forall c x_star pt0 k,
  length pt0 = length x_star ->
  length (poly_relax_iter c x_star pt0 k) = length x_star.
Proof.
  intros c x_star pt0 k Hlen.
  induction k as [| j IH]; simpl; [exact Hlen |].
  unfold poly_relax_step.
  rewrite rvec_add_length, rvec_scale_length; [exact IH |].
  rewrite !rvec_scale_length; exact IH.
Qed.

Lemma poly_relax_iter_rdot : forall a c x_star pt0 k,
  length pt0 = length x_star ->
  rdot a (poly_relax_iter c x_star pt0 k) =
    pow (1 - c) k * rdot a pt0 + (1 - pow (1 - c) k) * rdot a x_star.
Proof.
  intros a c x_star pt0 k Hlen.
  induction k as [| j IH]; cbn [poly_relax_iter pow]; [ring |].
  unfold poly_relax_step.
  assert (Hl : length (rvec_scale (1 - c) (poly_relax_iter c x_star pt0 j)) =
               length (rvec_scale c x_star)).
  { rewrite !rvec_scale_length. apply poly_relax_iter_length; exact Hlen. }
  rewrite rdot_add_r by exact Hl.
  rewrite !rdot_scale_r, IH. ring.
Qed.

Lemma nth_rvec_scale : forall c v i,
  nth i (rvec_scale c v) 0 = c * nth i v 0.
Proof.
  intros c v. induction v as [| x xs IH]; intros [| i]; simpl; try ring; apply IH.
Qed.

Lemma nth_rvec_add : forall u v i,
  length u = length v ->
  nth i (rvec_add u v) 0 = nth i u 0 + nth i v 0.
Proof.
  induction u as [| x xs IH]; intros [| y ys] [| i] Hlen; simpl in *;
    try discriminate; try ring.
  apply IH; lia.
Qed.

Lemma poly_relax_iter_nth : forall c x_star pt0 k i,
  length pt0 = length x_star ->
  nth i (poly_relax_iter c x_star pt0 k) 0 =
    pow (1 - c) k * nth i pt0 0 + (1 - pow (1 - c) k) * nth i x_star 0.
Proof.
  intros c x_star pt0 k i Hlen.
  induction k as [| j IH]; cbn [poly_relax_iter pow]; [ring |].
  unfold poly_relax_step.
  assert (Hl : length (rvec_scale (1 - c) (poly_relax_iter c x_star pt0 j)) =
               length (rvec_scale c x_star)).
  { rewrite !rvec_scale_length. apply poly_relax_iter_length; exact Hlen. }
  rewrite nth_rvec_add by exact Hl.
  rewrite !nth_rvec_scale, IH. ring.
Qed.

Lemma pow_1_sub_c_le_exp : forall c R0 k,
  0 < c -> c < 1 -> 0 <= R0 ->
  pow (1 - c) k * R0 <= exp (- c * INR k) * R0.
Proof.
  intros c R0 k Hc0 Hc1 HR0.
  apply Rmult_le_compat_r; [exact HR0 |].
  induction k as [| m IH].
  - cbn [pow INR]. rewrite Rmult_0_r, exp_0; lra.
  - cbn [pow]. rewrite S_INR.
    replace (- c * (INR m + 1)) with (- c + - c * INR m) by ring.
    rewrite exp_plus.
    pose proof (exp_ineq1_le (- c)) as He1.
    assert (Hm0 : 0 <= pow (1 - c) m).
    { clear - Hc0 Hc1. induction m as [| j IHj]; cbn [pow]; [lra | nra]. }
    apply Rmult_le_compat; [lra | exact Hm0 | lra | exact IH].
Qed.

Lemma pow_1_sub_c_decay_lt : forall c R0 eps,
  0 < c -> c < 1 -> 0 <= R0 -> 0 < eps ->
  exists N : nat, forall k : nat, (k >= N)%nat -> pow (1 - c) k * R0 < eps.
Proof.
  intros c R0 eps Hc0 Hc1 HR0 Heps.
  destruct HR0 as [HRpos | <-].
  - set (M := R0 / (c * eps)).
    destruct (archimed M) as [Hup _].
    assert (HM0 : 0 < M) by (unfold M; apply Rdiv_lt_0_compat; [exact HRpos | nra]).
    exists (S (Z.to_nat (up M))).
    intros k Hk.
    eapply Rle_lt_trans; [apply (pow_1_sub_c_le_exp c R0 k Hc0 Hc1 ltac:(lra)) |].
    assert (HkM : M < INR k).
    { assert (Hu : (0 < up M)%Z) by (apply lt_IZR; simpl; lra).
      assert (Hle : IZR (up M) <= INR k) by (rewrite INR_IZR_INZ; apply IZR_le; lia).
      lra. }
    assert (Hexp_gt : R0 / eps < exp (c * INR k)).
    { pose proof (exp_ineq1_le (c * INR k)) as H1.
      assert (Hce : R0 / eps < c * INR k).
      { unfold M in HkM.
        apply (Rmult_lt_reg_r (/ c)); [apply Rinv_0_lt_compat; exact Hc0 |].
        replace (R0 / eps * / c) with (R0 / (c * eps)) by (field; lra).
        replace (c * INR k * / c) with (INR k) by (field; lra).
        exact HkM. }
      lra. }
    assert (Hexp_pos : 0 < exp (c * INR k)) by apply exp_pos.
    replace (- c * INR k) with (- (c * INR k)) by ring.
    rewrite exp_Ropp.
    apply (Rmult_lt_reg_l (exp (c * INR k))); [exact Hexp_pos |].
    replace (exp (c * INR k) * (/ exp (c * INR k) * R0)) with R0 by (field; lra).
    apply (Rmult_lt_reg_r (/ eps)); [apply Rinv_0_lt_compat; exact Heps |].
    replace (exp (c * INR k) * eps * / eps) with (exp (c * INR k)) by (field; lra).
    exact Hexp_gt.
  - exists 0%nat. intros k _. rewrite Rmult_0_r; exact Heps.
Qed.

Theorem poly_relax_defect_decay : forall c H x_star pt0,
  0 < c -> c < 1 ->
  length pt0 = length x_star ->
  in_polyhedron H x_star ->
  Forall (fun hs => forall k : nat,
    hs_defect hs (poly_relax_iter c x_star pt0 k) <=
    pow (1 - c) k * hs_defect hs pt0) H.
Proof.
  intros c H x_star pt0 Hc0 Hc1 Hlen Hin.
  unfold in_polyhedron in Hin.
  induction Hin as [| hs rest Hhs Hrest IH]; constructor; [| exact IH].
  intro k.
  assert (Hpow : 0 <= pow (1 - c) k /\ pow (1 - c) k <= 1).
  { clear - Hc0 Hc1. induction k as [| j [H0 H1]]; cbn [pow]; [lra | split; nra]. }
  unfold hs_defect, in_halfspace in *.
  rewrite poly_relax_iter_rdot by exact Hlen.
  pose proof (Rmax_l 0 (rdot (hs_normal hs) pt0 - hs_rhs hs)) as Hm0.
  pose proof (Rmax_r 0 (rdot (hs_normal hs) pt0 - hs_rhs hs)) as Hmr.
  apply Rmax_lub; [nra |].
  assert (Hlin : pow (1 - c) k * rdot (hs_normal hs) pt0 +
                 (1 - pow (1 - c) k) * rdot (hs_normal hs) x_star - hs_rhs hs =
                 pow (1 - c) k * (rdot (hs_normal hs) pt0 - hs_rhs hs) +
                 (1 - pow (1 - c) k) * (rdot (hs_normal hs) x_star - hs_rhs hs)) by ring.
  rewrite Hlin. nra.
Qed.

Theorem poly_relax_coord_cv : forall c x_star pt0 i,
  0 < c -> c < 1 ->
  length pt0 = length x_star ->
  Un_cv (fun k => nth i (poly_relax_iter c x_star pt0 k) 0) (nth i x_star 0).
Proof.
  intros c x_star pt0 i Hc0 Hc1 Hlen eps Heps.
  destruct (pow_1_sub_c_decay_lt c (Rabs (nth i pt0 0 - nth i x_star 0)) eps
              Hc0 Hc1 (Rabs_pos _) Heps) as [N HN].
  exists N. intros k Hk.
  unfold R_dist.
  rewrite poly_relax_iter_nth by exact Hlen.
  replace (pow (1 - c) k * nth i pt0 0 + (1 - pow (1 - c) k) * nth i x_star 0 - nth i x_star 0)
    with (pow (1 - c) k * (nth i pt0 0 - nth i x_star 0)) by ring.
  assert (Hpow0 : 0 <= pow (1 - c) k).
  { clear - Hc0 Hc1. induction k as [| j IH]; cbn [pow]; [lra | nra]. }
  rewrite Rabs_mult, Rabs_pos_eq by exact Hpow0.
  apply HN; exact Hk.
Qed.

Theorem poly_seq_defect_limit_in_polyhedron :
  forall c R0 H (pt : nat -> list R) (pt_lim : list R),
  0 < c -> c < 1 -> 0 <= R0 ->
  Forall (fun hs =>
    Un_cv (fun k => rdot (hs_normal hs) (pt k)) (rdot (hs_normal hs) pt_lim) /\
    forall k : nat, hs_defect hs (pt k) <= pow (1 - c) k * R0) H ->
  in_polyhedron H pt_lim.
Proof.
  intros c R0 H pt pt_lim Hc0 Hc1 HR0 Hall.
  unfold in_polyhedron.
  induction Hall as [| hs rest [Hcv Hdef] Hrest IH]; constructor; [| exact IH].
  unfold in_halfspace.
  destruct (Rle_lt_dec (rdot (hs_normal hs) pt_lim) (hs_rhs hs)) as [Hle | Hgt]; [exact Hle |].
  exfalso.
  set (delta := rdot (hs_normal hs) pt_lim - hs_rhs hs).
  assert (Hdel : 0 < delta) by (unfold delta; lra).
  destruct (Hcv (delta / 2) ltac:(lra)) as [N1 HN1].
  destruct (pow_1_sub_c_decay_lt c R0 (delta / 2) Hc0 Hc1 HR0 ltac:(lra)) as [N2 HN2].
  set (n := Nat.max N1 N2).
  pose proof (HN1 n ltac:(unfold n; lia)) as Hdist.
  pose proof (HN2 n ltac:(unfold n; lia)) as Hdec.
  pose proof (Hdef n) as Hdn.
  unfold R_dist in Hdist.
  apply Rabs_def2 in Hdist.
  pose proof (Rmax_r 0 (rdot (hs_normal hs) (pt n) - hs_rhs hs)) as Hmr.
  unfold hs_defect in Hdn. unfold delta in *. lra.
Qed.

(** ========================================================================= *)
(** 2. BLIND ORTHOGONAL HALF-SPACE PROJECTION & FEJER MONOTONICITY            *)
(** ========================================================================= *)

Definition rvec_sub (x y : list R) : list R :=
  rvec_add x (rvec_scale (- 1) y).

Definition rvec_norm2 (v : list R) : R :=
  rdot v v.

Lemma rdot_comm : forall u v, rdot u v = rdot v u.
Proof.
  induction u as [| x xs IH]; intros [| y ys]; simpl; try ring.
  rewrite IH; ring.
Qed.

Definition proj_halfspace (hs : HalfSpace) (x : list R) : list R :=
  let a := hs_normal hs in
  let b := hs_rhs hs in
  if Rle_dec (rdot a x) b then x
  else rvec_add x (rvec_scale (- (rdot a x - b) / rdot a a) a).

Theorem proj_halfspace_feasible : forall hs x,
  length (hs_normal hs) = length x ->
  0 < rdot (hs_normal hs) (hs_normal hs) ->
  in_halfspace hs (proj_halfspace hs x).
Proof.
  intros [a b] x Hlen Haa.
  unfold proj_halfspace, in_halfspace; cbn [hs_normal hs_rhs] in *.
  destruct (Rle_dec (rdot a x) b) as [Hle | Hgt]; [exact Hle |].
  rewrite rdot_add_r by (rewrite rvec_scale_length; symmetry; exact Hlen).
  rewrite rdot_scale_r.
  replace (rdot a x + - (rdot a x - b) / rdot a a * rdot a a) with b by (field; lra).
  lra.
Qed.

Theorem proj_halfspace_fejer_monotone : forall hs x x_star,
  length (hs_normal hs) = length x ->
  length x = length x_star ->
  0 < rdot (hs_normal hs) (hs_normal hs) ->
  in_halfspace hs x_star ->
  rvec_norm2 (rvec_sub (proj_halfspace hs x) x_star) <=
    rvec_norm2 (rvec_sub x x_star) -
    (hs_defect hs x * hs_defect hs x) / rdot (hs_normal hs) (hs_normal hs).
Proof.
  intros [a b] x x_star Hla Hlx Haa Hstar.
  unfold proj_halfspace, hs_defect, in_halfspace in *; cbn [hs_normal hs_rhs] in *.
  destruct (Rle_dec (rdot a x) b) as [Hle | Hgt].
  - rewrite Rmax_left by lra.
    replace (0 * 0 / rdot a a) with 0 by (field; lra). lra.
  - rewrite Rmax_right by lra.
    set (t := (rdot a x - b) / rdot a a).
    assert (Ht0 : 0 < t) by (unfold t; apply Rdiv_lt_0_compat; lra).
    set (d := rvec_sub x x_star).
    assert (Hd_len : length d = length a).
    { unfold d, rvec_sub. rewrite rvec_add_length; [lia | rewrite rvec_scale_length; exact Hlx]. }
    assert (Hrvec_reassoc : forall u v w,
      length u = length v -> length v = length w ->
      rvec_add (rvec_add u v) w = rvec_add (rvec_add u w) v).
    { induction u as [| u0 ur IHu]; intros [| v0 vr] [| w0 wr] H1 H2; simpl in *;
        try discriminate; [reflexivity | f_equal; [ring | apply IHu; lia]]. }
    assert (Hsub_eq :
      rvec_norm2 (rvec_sub (rvec_add x (rvec_scale (- t) a)) x_star) =
      rvec_norm2 d - 2 * t * rdot a d + t * t * rdot a a).
    { unfold rvec_sub at 1.
      rewrite Hrvec_reassoc by (rewrite !rvec_scale_length; lia).
      change (rvec_add x (rvec_scale (- 1) x_star)) with d. unfold rvec_norm2.
      assert (Hld : length d = length (rvec_scale (- t) a))
        by (rewrite rvec_scale_length; exact Hd_len).
      rewrite rdot_add_l by exact Hld.
      rewrite !rdot_add_r by exact Hld.
      rewrite !rdot_scale_l, !rdot_scale_r.
      rewrite (rdot_comm d a). ring. }
    replace (- (rdot a x - b) / rdot a a) with (- t) by (unfold t; field; lra).
    rewrite Hsub_eq.
    assert (Had : rdot a d = rdot a x - rdot a x_star).
    { unfold d, rvec_sub. rewrite rdot_add_r by (rewrite rvec_scale_length; exact Hlx).
      rewrite rdot_scale_r; ring. }
    rewrite Had.
    assert (Hge : rdot a x - b <= rdot a x - rdot a x_star) by lra.
    assert (Hquad : - 2 * t * (rdot a x - rdot a x_star) + t * t * rdot a a <=
                    - ((rdot a x - b) * (rdot a x - b)) / rdot a a).
    { assert (H2t : - 2 * t * (rdot a x - rdot a x_star) <= - 2 * t * (rdot a x - b)) by nra.
      assert (Heq : - 2 * t * (rdot a x - b) + t * t * rdot a a =
                    - ((rdot a x - b) * (rdot a x - b)) / rdot a a)
        by (unfold t; field; lra).
      lra. }
    lra.
Qed.

Theorem polyhedron_relax_and_fejer_universal :
  forall (H : list HalfSpace) (x_star : list R),
  in_polyhedron H x_star ->
  (forall pt0 c, 0 < c -> c < 1 -> length pt0 = length x_star ->
     Forall (fun hs => forall k : nat,
       hs_defect hs (poly_relax_iter c x_star pt0 k) <=
       pow (1 - c) k * hs_defect hs pt0) H /\
     (forall i, Un_cv (fun k => nth i (poly_relax_iter c x_star pt0 k) 0)
                      (nth i x_star 0))) /\
  (forall hs x, In hs H ->
     length (hs_normal hs) = length x -> length x = length x_star ->
     0 < rdot (hs_normal hs) (hs_normal hs) ->
     in_halfspace hs (proj_halfspace hs x) /\
     rvec_norm2 (rvec_sub (proj_halfspace hs x) x_star) <=
       rvec_norm2 (rvec_sub x x_star) -
       (hs_defect hs x * hs_defect hs x) / rdot (hs_normal hs) (hs_normal hs)).
Proof.
  intros H x_star Hp. split.
  - intros pt0 c Hc0 Hc1 Hlen. split.
    + apply poly_relax_defect_decay; assumption.
    + intro i. apply poly_relax_coord_cv; assumption.
  - intros hs x Hin Hla Hlx Haa.
    assert (Hstar : in_halfspace hs x_star).
    { unfold in_polyhedron in Hp. rewrite Forall_forall in Hp. apply Hp; exact Hin. }
    split; [apply proj_halfspace_feasible; assumption | apply proj_halfspace_fejer_monotone; assumption].
Qed.
