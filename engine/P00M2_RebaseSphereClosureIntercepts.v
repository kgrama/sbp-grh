(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00M2_RebaseSphereClosureIntercepts.v — Mirror Intercept Bounds
    and Continuous Rebase Transport Scaling on the Rebase Cylinder.

    Submodule 2 of [P00M2_RebaseSphereClosure] (Section 6 of P00M_RebaseCylinder).
    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Bool.
From SBP Require Import P00_NumberLine P00C_Integers P00F_TwoReadings
                        P00G_ReadingDomains P00H_SignMirrorPlane
                        P00J_PolarMirrorCylinder P00K_GrayPolarCylinder
                        N05_ContinuousLine N06_RebaseLine
                        P00M1_RebaseCore P00M2_RebaseSphereClosureContinuous.

Open Scope Z_scope.

(** ========================================================================= *)
(** 6. MIRROR INTERCEPTS AS EXPLICIT BOUNDS ON THE REBASE CYLINDER            *)
(** ========================================================================= *)

Section RebaseCylinderMirrorInterceptBounds.

  Open Scope Z_scope.

  Variables Wr Wt Wb : Z.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.
  Hypothesis HWb : 3 <= Wb.

  (** Doubled virtual mirror intercepts on L_rho x S^1_theta x L_beta:
      - Radial unit-circle mirror `|z| = 1` at `Hr - 1/2` (doubled: `2 * Hr - 1`).
      - Phase real-axis mirror between `Ft - 1` and `0` (doubled midpoint: `Ft - 1`).
      - Identity-rebase mirror `alpha = 1` at `Hb - 1/2` (doubled: `2 * Hb - 1`). *)
  Definition rcyl_rad_intercept2    : Z := cyl_rad_intercept2 Wr.
  Definition rcyl_phase_intercept2  : Z := cyl_phase_intercept2 Wt.
  Definition rcyl_rebase_intercept2 : Z := 2 * Hb Wb - 1.

  (** 6.1 Identity-rebase virtual mirror intercept (`alpha = 1` / `Hb - 1/2`) bounds. *)

  Theorem rcyl_rebase_mirror_intercept_bounds : forall q,
    2 * rc_beta q - rcyl_rebase_intercept2 <> 0 /\
    1 <= Z.abs (2 * rc_beta q - rcyl_rebase_intercept2) /\
    (is_rcyl_fine Wr Wt Wb q ->
       2 <= rc_beta q <= Hb Wb - 1 /\
       -(2 * Hb Wb - 5) <= 2 * rc_beta q - rcyl_rebase_intercept2 <= -1 /\
       is_rcyl_coarse Wr Wt Wb (rcyl_not_rebase Wb q)) /\
    (is_rcyl_coarse Wr Wt Wb q ->
       Hb Wb <= rc_beta q <= 2 * Hb Wb - 3 /\
       1 <= 2 * rc_beta q - rcyl_rebase_intercept2 <= 2 * Hb Wb - 5 /\
       is_rcyl_fine Wr Wt Wb (rcyl_not_rebase Wb q)).
  Proof.
    intros [[r t] b].
    pose proof (Hb_ge_4 Wb HWb) as H4.
    pose proof (Fb_is_full_Hb Wb HWb) as Hfb_full.
    pose proof (odd_diff_abs_ge_1 b (Hb Wb)) as [Hne Habs].
    unfold rcyl_rebase_intercept2, is_rcyl_fine, is_rcyl_coarse,
           is_rebase_fine, is_rebase_coarse, is_finite_neg, is_finite_pos,
           rcyl_not_rebase, not_rebase, not_sign, Fb, full in *; simp_rcyl.
    split; [exact Hne | split; [exact Habs | split]].
    - intros [Hfc Hfine]. split; [lia | split; [lia |]].
      rewrite (sbp_not_is_complement Wb b) by lia.
      split; [exact Hfc | lia].
    - intros [Hfc Hcoarse]. split; [lia | split; [lia |]].
      rewrite (sbp_not_is_complement Wb b) by lia.
      split; [exact Hfc | lia].
  Qed.

  Theorem rcyl_rebase_mirror_reflection_bounds : forall q,
    is_rcyl_finite Wr Wt Wb q ->
    rc_beta q + rc_beta (rcyl_not_rebase Wb q) = rcyl_rebase_intercept2 /\
    2 * rc_beta (rcyl_not_rebase Wb q) - rcyl_rebase_intercept2 =
      - (2 * rc_beta q - rcyl_rebase_intercept2) /\
    1 <= Z.abs (2 * rc_beta q - rcyl_rebase_intercept2) <= 2 * Hb Wb - 5 /\
    Z.abs (2 * rc_beta (rcyl_not_rebase Wb q) - rcyl_rebase_intercept2) =
      Z.abs (2 * rc_beta q - rcyl_rebase_intercept2) /\
    (is_rcyl_fine Wr Wt Wb q <-> is_rcyl_coarse Wr Wt Wb (rcyl_not_rebase Wb q)) /\
    (is_rcyl_coarse Wr Wt Wb q <-> is_rcyl_fine Wr Wt Wb (rcyl_not_rebase Wb q)).
  Proof.
    intros [[r t] b] [Hfc Hfb]; simp_rcyl.
    pose proof (Hb_ge_4 Wb HWb) as H4.
    pose proof (Fb_is_full_Hb Wb HWb) as Hfb_full.
    unfold is_rebase_finite in Hfb.
    apply (proj1 (is_finite_line_bounds (Hb Wb) b H4)) in Hfb.
    unfold rcyl_rebase_intercept2, is_rcyl_fine, is_rcyl_coarse,
           is_rebase_fine, is_rebase_coarse, is_finite_neg, is_finite_pos,
           rcyl_not_rebase, not_rebase, not_sign, Fb, full in *; simp_rcyl.
    rewrite (sbp_not_is_complement Wb b) by lia.
    destruct (Z.le_gt_cases (Hb Wb) b).
    - rewrite (Z.abs_eq (2 * b - (2 * Hb Wb - 1))) by lia.
      rewrite (Z.abs_neq (2 * (2 ^ Wb - 1 - b) - (2 * Hb Wb - 1))) by lia.
      split; [lia | split; [lia | split; [lia | split; [lia |]]]].
      split; (split; intros [_ Hbnd]; (split; [exact Hfc | lia])).
    - rewrite (Z.abs_neq (2 * b - (2 * Hb Wb - 1))) by lia.
      rewrite (Z.abs_eq (2 * (2 ^ Wb - 1 - b) - (2 * Hb Wb - 1))) by lia.
      split; [lia | split; [lia | split; [lia | split; [lia |]]]].
      split; (split; intros [_ Hbnd]; (split; [exact Hfc | lia])).
  Qed.

  Theorem rcyl_rebase_mirror_intercept_R_bounds : forall (Qb lnBb : R) q,
    (0 < Qb)%R -> (0 < lnBb)%R ->
    ((/ 2 <= Rabs (IZR (rc_beta q) - (IZR (Hb Wb) - / 2)))%R /\
     (is_rcyl_fine Wr Wt Wb q ->
        (IZR (rc_beta q) <= IZR (Hb Wb) - 1 /\
         IZR (rc_beta q) < IZR (Hb Wb) - / 2 /\
         0 < rebase_alpha Qb lnBb Wb (rc_beta q) < 1 /\
         1 < rebase_alpha Qb lnBb Wb (rc_beta (rcyl_not_rebase Wb q)))%R) /\
     (is_rcyl_coarse Wr Wt Wb q ->
        (IZR (Hb Wb) - / 2 < IZR (rc_beta q) /\
         IZR (Hb Wb) <= IZR (rc_beta q) /\
         1 < rebase_alpha Qb lnBb Wb (rc_beta q) /\
         0 < rebase_alpha Qb lnBb Wb (rc_beta (rcyl_not_rebase Wb q)) < 1)%R) /\
     (is_rebase_code Wb (rc_beta q) ->
        (rebase_alpha Qb lnBb Wb (rc_beta (rcyl_not_rebase Wb q)) =
           / rebase_alpha Qb lnBb Wb (rc_beta q) /\
         rebase_alpha Qb lnBb Wb (rc_beta q) *
           rebase_alpha Qb lnBb Wb (rc_beta (rcyl_not_rebase Wb q)) = 1)%R)).
  Proof.
    intros Qb lnBb [[r t] b] HQb Hln; simp_rcyl.
    pose proof (Hb_ge_4 Wb HWb) as H4.
    pose proof (Fb_is_full_Hb Wb HWb) as Hfb_full.
    pose proof (rebase_alpha_pos Qb lnBb Wb b) as Hpos.
    destruct (rebase_fine_lt_one_coarse_gt_one Qb lnBb HQb Wb b Hln) as [Hflt Hcgt].
    split; [| split; [| split]].
    - destruct (Z.le_gt_cases (Hb Wb) b) as [Hge | Hlt].
      + apply IZR_le in Hge. rewrite Rabs_pos_eq by lra. lra.
      + assert (Hle : (b <= Hb Wb - 1)%Z) by lia.
        apply IZR_le in Hle. rewrite minus_IZR in Hle. simpl in Hle.
        rewrite Rabs_left1 by lra. lra.
    - intros [Hfc Hfine]; simp_rcyl.
      assert (Hcoarse_not : is_rebase_coarse Wb (not_rebase Wb b)).
      { apply (proj2 (not_rebase_swaps_fine_coarse Wb b HWb (or_introl Hfine))).
        exact Hfine. }
      pose proof (proj2 (rebase_fine_lt_one_coarse_gt_one Qb lnBb HQb Wb (not_rebase Wb b) Hln) Hcoarse_not) as Hgt1.
      pose proof (Hflt Hfine) as Hlt1.
      unfold is_rebase_fine, is_finite_neg in Hfine.
      assert (Hle : (b <= Hb Wb - 1)%Z) by lia.
      apply IZR_le in Hle. rewrite minus_IZR in Hle. simpl in Hle.
      unfold rcyl_not_rebase; simp_rcyl.
      repeat split; lra.
    - intros [Hfc Hcoarse]; simp_rcyl.
      assert (Hfine_not : is_rebase_fine Wb (not_rebase Wb b)).
      { assert (Hinv : not_rebase Wb (not_rebase Wb b) = b) by apply not_rebase_involutive.
        destruct (not_rebase_swaps_fine_coarse Wb b HWb (or_intror Hcoarse)) as [Hfb_not _].
        destruct (not_rebase_swaps_fine_coarse Wb (not_rebase Wb b) HWb Hfb_not) as [_ Hsw].
        apply Hsw. rewrite Hinv. exact Hcoarse. }
      pose proof (proj1 (rebase_fine_lt_one_coarse_gt_one Qb lnBb HQb Wb (not_rebase Wb b) Hln) Hfine_not) as Hlt1.
      pose proof (rebase_alpha_pos Qb lnBb Wb (not_rebase Wb b)) as Hpos_not.
      pose proof (Hcgt Hcoarse) as Hgt1.
      unfold is_rebase_coarse, is_finite_pos in Hcoarse.
      assert (Hge : (Hb Wb <= b)%Z) by lia.
      apply IZR_le in Hge.
      unfold rcyl_not_rebase; simp_rcyl.
      repeat split; lra.
    - intros Hb_c.
      pose proof (not_rebase_is_exact_inverse Qb lnBb HQb Wb HWb b Hb_c) as Hinv.
      unfold rcyl_not_rebase; simp_rcyl.
      split; [exact Hinv | rewrite Hinv; field; lra].
  Qed.

  (** 6.2 Discrete radial and phase mirror intercepts are invariant under rebase. *)

  Theorem rcyl_rebase_preserves_rad_and_phase_intercepts :
    (forall r t b1 b2,
       2 * rc_rho ((r, t), b2) - rcyl_rad_intercept2 =
         2 * rc_rho ((r, t), b1) - rcyl_rad_intercept2 /\
       2 * rc_theta ((r, t), b2) - rcyl_phase_intercept2 =
         2 * rc_theta ((r, t), b1) - rcyl_phase_intercept2 /\
       cyl_ang Wt (rc_theta ((r, t), b2)) = cyl_ang Wt (rc_theta ((r, t), b1))) /\
    (forall q,
       rc_rho (rcyl_not_rebase Wb q) = rc_rho q /\
       rc_theta (rcyl_not_rebase Wb q) = rc_theta q /\
       2 * rc_rho (rcyl_not_rebase Wb q) - rcyl_rad_intercept2 =
         2 * rc_rho q - rcyl_rad_intercept2 /\
       2 * rc_theta (rcyl_not_rebase Wb q) - rcyl_phase_intercept2 =
         2 * rc_theta q - rcyl_phase_intercept2 /\
       cyl_ang Wt (rc_theta (rcyl_not_rebase Wb q)) = cyl_ang Wt (rc_theta q)).
  Proof.
    split.
    - intros r t b1 b2; repeat split; reflexivity.
    - intros [[r t] b]; unfold rcyl_not_rebase; simp_rcyl; repeat split; reflexivity.
  Qed.

  (** 6.3 Distinctness and orthogonality of the three mirror intercepts on L_rho x S^1_theta x L_beta. *)

  Lemma pow2_neq_of_neq : forall w1 w2,
    0 <= w1 -> 0 <= w2 -> w1 <> w2 -> 2 ^ w1 <> 2 ^ w2.
  Proof.
    intros w1 w2 Hw1 Hw2 Hneq Hpow.
    destruct (Z.lt_total w1 w2) as [Hlt | [Heq | Hgt]].
    - pose proof (Z.pow_lt_mono_r 2 w1 w2 ltac:(lia) Hw2 Hlt). lia.
    - contradiction.
    - pose proof (Z.pow_lt_mono_r 2 w2 w1 ltac:(lia) Hw1 Hgt). lia.
  Qed.

  Theorem rcyl_three_mirror_intercepts_distinct_and_orthogonal :
    (forall q,
       rc_theta (rcyl_not_rad Wr q) = rc_theta q /\
       rc_beta (rcyl_not_rad Wr q) = rc_beta q /\
       rc_rho (rcyl_not_conj Wt q) = rc_rho q /\
       rc_beta (rcyl_not_conj Wt q) = rc_beta q /\
       rc_rho (rcyl_not_rebase Wb q) = rc_rho q /\
       rc_theta (rcyl_not_rebase Wb q) = rc_theta q) /\
    (forall q,
       is_rcyl_code Wr Wt Wb q ->
       rc_rho (rcyl_not_rad Wr q) <> rc_rho q /\
       rc_theta (rcyl_not_conj Wt q) <> rc_theta q /\
       rc_beta (rcyl_not_rebase Wb q) <> rc_beta q /\
       rcyl_not_rad Wr q <> q /\
       rcyl_not_conj Wt q <> q /\
       rcyl_not_rebase Wb q <> q /\
       rcyl_not_rad Wr q <> rcyl_not_conj Wt q /\
       rcyl_not_rad Wr q <> rcyl_not_rebase Wb q /\
       rcyl_not_conj Wt q <> rcyl_not_rebase Wb q) /\
    (7 <= rcyl_rad_intercept2 /\
     3 <= rcyl_phase_intercept2 /\
     7 <= rcyl_rebase_intercept2) /\
    (Wr <> Wt -> rcyl_rad_intercept2 <> rcyl_phase_intercept2) /\
    (Wr <> Wb -> rcyl_rad_intercept2 <> rcyl_rebase_intercept2) /\
    (Wt <> Wb -> rcyl_phase_intercept2 <> rcyl_rebase_intercept2).
  Proof.
    pose proof (Hr_ge_4 Wr HWr) as H4r.
    pose proof (Fr_is_full_Hr Wr HWr) as Hfr_full.
    pose proof (Qt_pos Wt HWt) as HQt.
    pose proof (Ft_is_4Qt Wt HWt) as HFt.
    pose proof (Hb_ge_4 Wb HWb) as H4b.
    pose proof (Fb_is_full_Hb Wb HWb) as Hfb_full.
    split; [| split; [| split; [| split; [| split]]]].
    - intros [[r t] b]; unfold rcyl_not_rad, rcyl_not_conj, rcyl_not_rebase;
        simp_rcyl; repeat split; reflexivity.
    - intros [[r t] b] [[Hr_c Ht_c] Hb_c].
      unfold is_rad_code, is_phase_code, is_rebase_code,
             rcyl_not_rad, rcyl_not_conj, rcyl_not_rebase,
             cyl_not_rad, cyl_not_conj, not_rebase, not_sign,
             Fr, Ft, Fb, full in *; simp_rcyl.
      rewrite (sbp_not_is_complement Wr r) by lia.
      rewrite (sbp_not_is_complement Wt t) by lia.
      rewrite (sbp_not_is_complement Wb b) by lia.
      repeat split; try lia; intro Heq; inversion Heq; lia.
    - unfold rcyl_rad_intercept2, rcyl_phase_intercept2, rcyl_rebase_intercept2,
             cyl_rad_intercept2, cyl_phase_intercept2; lia.
    - intros Hneq Heq.
      unfold rcyl_rad_intercept2, rcyl_phase_intercept2,
             cyl_rad_intercept2, cyl_phase_intercept2, Fr, Ft, full in *.
      exact (pow2_neq_of_neq Wr Wt ltac:(lia) ltac:(lia) Hneq ltac:(lia)).
    - intros Hneq Heq.
      unfold rcyl_rad_intercept2, rcyl_rebase_intercept2,
             cyl_rad_intercept2, Fr, Fb, full in *.
      exact (pow2_neq_of_neq Wr Wb ltac:(lia) ltac:(lia) Hneq ltac:(lia)).
    - intros Hneq Heq.
      unfold rcyl_phase_intercept2, rcyl_rebase_intercept2,
             cyl_phase_intercept2, Ft, Fb, full in *.
      exact (pow2_neq_of_neq Wt Wb ltac:(lia) ltac:(lia) Hneq ltac:(lia)).
  Qed.

  (** 6.4 Combined finite rebase-cylinder intercept sandwich bound. *)

  Theorem rcyl_finite_intercept_sandwich_bounds : forall q,
    is_rcyl_finite Wr Wt Wb q ->
    let dr := Z.abs (2 * rc_rho q - rcyl_rad_intercept2) in
    let dt := Z.abs (2 * rc_theta q - rcyl_phase_intercept2) in
    let db := Z.abs (2 * rc_beta q - rcyl_rebase_intercept2) in
    2 <= rc_rho q <= 2 * Hr Wr - 3 /\
    0 <= rc_theta q <= Ft Wt - 1 /\
    2 <= rc_beta q <= 2 * Hb Wb - 3 /\
    1 <= dr <= 2 * Hr Wr - 5 /\
    1 <= dt <= Ft Wt - 1 /\
    1 <= db <= 2 * Hb Wb - 5 /\
    1 <= 2 * rc_theta q + 1 <= 2 * Ft Wt - 1 /\
    3 <= dr + dt + db <= (2 * Hr Wr - 5) + (Ft Wt - 1) + (2 * Hb Wb - 5) /\
    Z.abs (2 * rc_rho (rcyl_not_all Wr Wt Wb q) - rcyl_rad_intercept2) = dr /\
    Z.abs (2 * rc_theta (rcyl_not_all Wr Wt Wb q) - rcyl_phase_intercept2) = dt /\
    Z.abs (2 * rc_beta (rcyl_not_all Wr Wt Wb q) - rcyl_rebase_intercept2) = db.
  Proof.
    intros [[r t] b] [Hfc Hfb] dr dt db; simp_rcyl.
    destruct (cyl_finite_intercept_sandwich_bounds Wr Wt HWr HWt (r, t) Hfc)
      as (Hr_rng & Ht_rng & Hdr & Hdt & Ht_odd & _ & Hdr_rec & Hdt_rec).
    destruct (rcyl_rebase_mirror_reflection_bounds ((r, t), b) (conj Hfc Hfb))
      as (_ & _ & Hdb & Hdb_not & _).
    pose proof (Hb_ge_4 Wb HWb) as H4b.
    unfold is_rebase_finite in Hfb.
    apply (proj1 (is_finite_line_bounds (Hb Wb) b H4b)) in Hfb.
    unfold dr, dt, db, rcyl_rad_intercept2, rcyl_phase_intercept2,
           rcyl_rebase_intercept2, rcyl_not_all, rcyl_not_rebase, full in *; simp_rcyl.
    repeat split; try lia; assumption.
  Qed.

End RebaseCylinderMirrorInterceptBounds.

Section RebaseTransportInterceptBounds.

  Local Open Scope R_scope.

  Variables Qr lnB0 Qb lnBb Mr Mb : R.
  Hypothesis HQr  : 0 < Qr.
  Hypothesis HB0  : 0 < lnB0.
  Hypothesis HQb  : 0 < Qb.
  Hypothesis HBb  : 0 < lnBb.

  (** Continuous rebase transport on the polar coordinates `(rho_c, theta_c)`:
      scales radial displacement from `Mr` by `calpha b1 / calpha b2` and
      leaves the phase coordinate `theta_c` strictly untouched. *)
  Definition rcyl_transport_polar (b1 b2 : R) (p : R * R) : R * R :=
    (rebase_transport Qb lnBb Mb Mr b1 b2 (fst p), snd p).

  (** 6.5 Continuous radial and phase mirror intercept bounds under rebase transport:
      - Radial mirror `Mr` (`|z| = 1`) is strictly fixed by rebase transport.
      - Radial intercept offset scales by the exact positive ratio `k = calpha b1 / calpha b2`,
        preserving side of the unit-circle mirror and contracting under coarsening (`b1 <= b2`)
        while expanding under refinement (`b2 <= b1`).
      - Phase coordinate and any phase mirror offset `theta_c - Mt` are strictly invariant. *)
  Theorem rcyl_transport_intercept_scaling_bounds : forall b1 b2 rho_c theta_c Mt d D,
    let k := calpha Qb lnBb Mb b1 / calpha Qb lnBb Mb b2 in
    let p' := rcyl_transport_polar b1 b2 (rho_c, theta_c) in
    let rho' := fst p' in
    let theta' := snd p' in
    0 < k /\
    rebase_transport Qb lnBb Mb Mr b1 b2 Mr = Mr /\
    rcyl_cmag Qr lnB0 Qb lnBb Mr Mb Mr b2 = 1 /\
    rho' - Mr = k * (rho_c - Mr) /\
    Rabs (rho' - Mr) = k * Rabs (rho_c - Mr) /\
    (rho_c < Mr <-> rho' < Mr) /\
    (Mr < rho_c <-> Mr < rho') /\
    (d <= Rabs (rho_c - Mr) -> k * d <= Rabs (rho' - Mr)) /\
    (Rabs (rho_c - Mr) <= D -> Rabs (rho' - Mr) <= k * D) /\
    (b1 <= b2 -> k <= 1 /\ Rabs (rho' - Mr) <= Rabs (rho_c - Mr)) /\
    (b2 <= b1 -> 1 <= k /\ Rabs (rho_c - Mr) <= Rabs (rho' - Mr)) /\
    theta' = theta_c /\
    Rabs (theta' - Mt) = Rabs (theta_c - Mt) /\
    (sin theta_c = 0 -> rcyl_cim Qr lnB0 Qb lnBb Mr Mb rho' theta' b2 = 0) /\
    (cos theta_c = 0 -> rcyl_cre Qr lnB0 Qb lnBb Mr Mb rho' theta' b2 = 0).
  Proof.
    intros b1 b2 rho_c theta_c Mt d D k p' rho' theta'.
    pose proof (calpha_pos Qb lnBb Mb b1) as Ha1.
    pose proof (calpha_pos Qb lnBb Mb b2) as Ha2.
    assert (Hk : 0 < k) by (unfold k; apply Rdiv_lt_0_compat; assumption).
    assert (Hfix : rebase_transport Qb lnBb Mb Mr b1 b2 Mr = Mr)
      by (unfold rebase_transport, cline_scale; ring).
    assert (Hunit : rcyl_cmag Qr lnB0 Qb lnBb Mr Mb Mr b2 = 1).
    { rewrite rcyl_cmag_is_geo by assumption.
      unfold geo.
      replace (lnB0 * calpha Qb lnBb Mb b2 * (Mr - Mr) / Qr) with 0 by (field; lra).
      apply exp_0. }
    assert (Hoff : rho' - Mr = k * (rho_c - Mr))
      by (unfold rho', p', rcyl_transport_polar, rebase_transport, cline_scale, k; simpl; ring).
    assert (Habs : Rabs (rho' - Mr) = k * Rabs (rho_c - Mr)).
    { rewrite Hoff, Rabs_mult, Rabs_pos_eq by lra. reflexivity. }
    assert (Hmono : forall x y, x <= y -> calpha Qb lnBb Mb x <= calpha Qb lnBb Mb y).
    { intros x y Hxy. unfold calpha, geo.
      destruct (Rle_lt_or_eq_dec x y Hxy) as [Hlt | ->].
      - left. apply exp_increasing.
        unfold Rdiv. apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; exact HQb | nra].
      - right. reflexivity. }
    pose proof (Rabs_pos (rho_c - Mr)) as Hrabs_pos.
    split; [exact Hk |].
    split; [exact Hfix |].
    split; [exact Hunit |].
    split; [exact Hoff |].
    split; [exact Habs |].
    split; [split; nra |].
    split; [split; nra |].
    split; [intros Hd; rewrite Habs; nra |].
    split; [intros HD; rewrite Habs; nra |].
    split.
    - intros Hle.
      pose proof (Hmono b1 b2 Hle) as Hca.
      assert (Hk1 : k <= 1).
      { unfold k. apply (Rmult_le_reg_r (calpha Qb lnBb Mb b2)); [exact Ha2 |].
        unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
      split; [exact Hk1 | rewrite Habs; nra].
    - split.
      + intros Hle.
        pose proof (Hmono b2 b1 Hle) as Hca.
        assert (H1k : 1 <= k).
        { unfold k. apply (Rmult_le_reg_r (calpha Qb lnBb Mb b2)); [exact Ha2 |].
          unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
        split; [exact H1k | rewrite Habs; nra].
      + split; [reflexivity |].
        split; [reflexivity |].
        split.
        * intros Hsin. unfold rcyl_cim, theta', p', rcyl_transport_polar; simpl.
          rewrite Hsin. ring.
        * intros Hcos. unfold rcyl_cre, theta', p', rcyl_transport_polar; simpl.
          rewrite Hcos. ring.
  Qed.

End RebaseTransportInterceptBounds.
