(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00M2_RebaseSphereClosure.v — Continuous Rebase Cylinder,
    Mirror Intercept Bounds & Compact S^2 Surface Closure.

    Continuation of [P00M1_RebaseCore] (Sections 5-7 of P00M_RebaseCylinder).
    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Bool Ranalysis1.
From SBP Require Import P00_NumberLine P00C_Integers P00D_GrayAdder
                        P00E_NumberLineOps P00F_TwoReadings P00G_ReadingDomains
                        P00H_SignMirrorPlane P00I_MirrorIntersections
                        P00J_PolarMirrorCylinder P00K_GrayPolarCylinder
                        N05_ContinuousLine N06_RebaseLine P00M1_RebaseCore.

Open Scope Z_scope.

(** ========================================================================= *)
(** 5. CONTINUOUS REBASE CYLINDER (COMPOSED FROM N05_ContinuousLine & N06)    *)
(** ========================================================================= *)

Section ContinuousRebaseCylinder.

  Local Open Scope R_scope.

  (** 5A. Normalized Continuous Rebase Cylinder `(0, 1)^3` & Discrete Embedding *)

  Definition crcyl_u : Type := ((R * R) * R)%type.

  Definition in_rcyl_open (u : crcyl_u) : Prop :=
    in_unit_open (fst (fst u)) /\
    in_unit_open (snd (fst u)) /\
    in_unit_open (snd u).

  Definition embed_rcyl (Wr Wt Wb : Z) (q : rcyl) : crcyl_u :=
    ((embed_u Wr (rc_rho q), embed_u Wt (rc_theta q)), embed_u Wb (rc_beta q)).

  Definition u_rcyl_not_rad    (u : crcyl_u) : crcyl_u := ((u_not_sign (fst (fst u)), snd (fst u)), snd u).
  Definition u_rcyl_not_conj   (u : crcyl_u) : crcyl_u := ((fst (fst u), u_not_sign (snd (fst u))), snd u).
  Definition u_rcyl_not_recip  (u : crcyl_u) : crcyl_u := ((u_not_sign (fst (fst u)), u_not_sign (snd (fst u))), snd u).
  Definition u_rcyl_not_neg    (u : crcyl_u) : crcyl_u := ((fst (fst u), u_not_msb (snd (fst u))), snd u).
  Definition u_rcyl_not_imag   (u : crcyl_u) : crcyl_u := ((fst (fst u), u_not_mult (snd (fst u))), snd u).
  Definition u_rcyl_not_rebase (u : crcyl_u) : crcyl_u := (fst u, u_not_sign (snd u)).
  Definition u_rcyl_not_all    (u : crcyl_u) : crcyl_u :=
    ((u_not_sign (fst (fst u)), u_not_sign (snd (fst u))), u_not_sign (snd u)).

  (** Every discrete rebase-cylinder code embeds strictly into `(0, 1)^3`
      and avoids all three virtual mirrors (`u_r <> 1/2`, `u_t <> 1/2`, `u_b <> 1/2`). *)
  Theorem embed_rcyl_in_open_avoids_mirrors : forall Wr Wt Wb q,
    (3 <= Wr)%Z -> (2 <= Wt)%Z -> (3 <= Wb)%Z ->
    is_rcyl_code Wr Wt Wb q ->
    in_rcyl_open (embed_rcyl Wr Wt Wb q) /\
    fst (fst (embed_rcyl Wr Wt Wb q)) <> u_sign_mirror /\
    snd (fst (embed_rcyl Wr Wt Wb q)) <> u_sign_mirror /\
    snd (embed_rcyl Wr Wt Wb q) <> u_sign_mirror.
  Proof.
    intros Wr Wt Wb [[r t] b] HWr HWt HWb [[Hr_c Ht_c] Hb_c].
    unfold is_rad_code, is_phase_code, is_rebase_code, Fr, Ft, Fb in *; simpl in *.
    unfold in_rcyl_open, embed_rcyl; simp_rcyl.
    repeat split;
      first [ apply embed_u_in_open; lia
            | apply embed_u_avoids_sign_mirror; lia ].
  Qed.

  (** Exact intertwining of ALL 7 discrete NOT symmetries on the rebase cylinder
      with the continuous normalized mirror symmetries on `(0, 1)^3`! *)
  Theorem embed_rcyl_intertwines_not : forall Wr Wt Wb q,
    (3 <= Wr)%Z -> (2 <= Wt)%Z -> (3 <= Wb)%Z ->
    is_rcyl_code Wr Wt Wb q ->
    embed_rcyl Wr Wt Wb (rcyl_not_rad Wr q)       = u_rcyl_not_rad    (embed_rcyl Wr Wt Wb q) /\
    embed_rcyl Wr Wt Wb (rcyl_not_conj Wt q)      = u_rcyl_not_conj   (embed_rcyl Wr Wt Wb q) /\
    embed_rcyl Wr Wt Wb (rcyl_not_recip Wr Wt q)  = u_rcyl_not_recip  (embed_rcyl Wr Wt Wb q) /\
    embed_rcyl Wr Wt Wb (rcyl_not_neg Wt q)       = u_rcyl_not_neg    (embed_rcyl Wr Wt Wb q) /\
    embed_rcyl Wr Wt Wb (rcyl_not_imag Wt q)      = u_rcyl_not_imag   (embed_rcyl Wr Wt Wb q) /\
    embed_rcyl Wr Wt Wb (rcyl_not_rebase Wb q)    = u_rcyl_not_rebase (embed_rcyl Wr Wt Wb q) /\
    embed_rcyl Wr Wt Wb (rcyl_not_all Wr Wt Wb q) = u_rcyl_not_all    (embed_rcyl Wr Wt Wb q).
  Proof.
    intros Wr Wt Wb [[r t] b] HWr HWt HWb [[Hr_c Ht_c] Hb_c].
    unfold is_rad_code, is_phase_code, is_rebase_code, Fr, Ft, Fb in *; simpl in *.
    unfold embed_rcyl, rcyl_not_rad, rcyl_not_conj, rcyl_not_recip,
           rcyl_not_neg, rcyl_not_imag, rcyl_not_rebase, rcyl_not_all,
           cyl_not_rad, cyl_not_conj, cyl_not_recip, cyl_not_neg, cyl_not_imag,
           not_rebase, u_rcyl_not_rad, u_rcyl_not_conj, u_rcyl_not_recip,
           u_rcyl_not_neg, u_rcyl_not_imag, u_rcyl_not_rebase, u_rcyl_not_all; simp_rcyl.
    rewrite (embed_u_intertwines_not_sign Wr r ltac:(lia) Hr_c).
    rewrite (embed_u_intertwines_not_sign Wt t ltac:(lia) Ht_c).
    rewrite (embed_u_intertwines_not_msb  Wt t ltac:(lia) Ht_c).
    rewrite (embed_u_intertwines_not_mult Wt t ltac:(lia) Ht_c).
    rewrite (embed_u_intertwines_not_sign Wb b ltac:(lia) Hb_c).
    repeat split; reflexivity.
  Qed.

  (** Density: discrete rebase-cylinder codes are dense in `(0, 1)^3`! *)
  Theorem discrete_rcyl_dense_in_cube : forall u eps,
    in_rcyl_open u -> 0 < eps ->
    exists (W : Z) (q : rcyl),
      (3 <= W)%Z /\
      is_rcyl_code W W W q /\
      Rabs (fst (fst (embed_rcyl W W W q)) - fst (fst u)) < eps /\
      Rabs (snd (fst (embed_rcyl W W W q)) - snd (fst u)) < eps /\
      Rabs (snd (embed_rcyl W W W q) - snd u) < eps.
  Proof.
    intros [[ur ut] ub] eps [Hur [Hut Hub]] Heps; simpl in *.
    destruct (archimed (/ eps)) as [Hn _].
    set (W := Z.max 3 (up (/ eps))).
    assert (HW3 : (3 <= W)%Z) by (unfold W; lia).
    destruct (embed_u_quantization_bound ur W Hur ltac:(lia)) as [r [Hr Hbr]].
    destruct (embed_u_quantization_bound ut W Hut ltac:(lia)) as [t [Ht Hbt]].
    destruct (embed_u_quantization_bound ub W Hub ltac:(lia)) as [b [Hb Hbb]].
    assert (Hp : 0 < IZR (2 ^ W)) by (apply pow2_Z_pos_R; lia).
    assert (HW_lt : (W < 2 ^ W)%Z).
    { pose proof (pow2_Z_ge_nat (Z.to_nat W)) as Hn2.
      rewrite Z2Nat.id in Hn2 by lia. exact Hn2. }
    assert (HWup : (up (/ eps) <= W)%Z) by (unfold W; lia).
    assert (Hinv_lt : / eps < IZR (2 ^ W)).
    { apply Rlt_le_trans with (IZR (up (/ eps))); [exact Hn |].
      apply IZR_le. lia. }
    assert (Hhalf_lt : / (2 * IZR (2 ^ W)) < eps).
    { apply (Rmult_lt_reg_l (2 * IZR (2 ^ W))); [lra |].
      rewrite Rinv_r by lra.
      assert (H1 : 1 < eps * IZR (2 ^ W)).
      { apply (Rmult_lt_reg_l (/ eps)); [apply Rinv_0_lt_compat; lra |].
        rewrite Rmult_1_r, <- Rmult_assoc, Rinv_l by lra. lra. }
      nra. }
    exists W, ((r, t), b).
    unfold is_rcyl_code, is_cyl_code, is_rad_code, is_phase_code, is_rebase_code,
           embed_rcyl, Fr, Ft, Fb; simp_rcyl.
    repeat split; try assumption; try lia; lra.
  Qed.

  (** 5B. Continuous Exponential Chart (`N05.cval_exp`, `N05.cline_*`) &
          Value-Preserving Continuous Rebase Transport (`N06.rebase_transport`) *)

  Variables Qr lnB0 Qb lnBb Mr Mb : R.
  Hypothesis HQr  : 0 < Qr.
  Hypothesis HB0  : 0 < lnB0.
  Hypothesis HQb  : 0 < Qb.
  Hypothesis HBb  : 0 < lnBb.

  Definition rcyl_cmag (rho_c beta_c : R) : R :=
    cval_exp Mr (Qr / (lnB0 * calpha Qb lnBb Mb beta_c)) rho_c.

  Definition rcyl_cre (rho_c theta_c beta_c : R) : R :=
    rcyl_cmag rho_c beta_c * cos theta_c.

  Definition rcyl_cim (rho_c theta_c beta_c : R) : R :=
    rcyl_cmag rho_c beta_c * sin theta_c.

  Lemma rcyl_cscale_pos : forall beta_c,
    0 < Qr / (lnB0 * calpha Qb lnBb Mb beta_c).
  Proof.
    intros beta_c.
    pose proof (calpha_pos Qb lnBb Mb beta_c) as Ha.
    apply Rdiv_lt_0_compat; [exact HQr | nra].
  Qed.

  (** Exact agreement of `rcyl_cmag` with `geo` and with discrete `rcyl_mag`
      at cell midpoints `(IZR rho + 1/2, IZR beta + 1/2)`. *)
  Theorem rcyl_cmag_is_geo : forall rho_c beta_c,
    rcyl_cmag rho_c beta_c =
      geo Qr (lnB0 * calpha Qb lnBb Mb beta_c) (rho_c - Mr).
  Proof.
    intros rho_c beta_c.
    pose proof (calpha_pos Qb lnBb Mb beta_c) as Ha.
    unfold rcyl_cmag, cval_exp, geo. f_equal. field. repeat split; nra.
  Qed.

  Theorem rcyl_cmag_extends_discrete : forall Wr Wb rho beta,
    Mr = IZR (Hr Wr) -> Mb = IZR (Hb Wb) ->
    rcyl_cmag (IZR rho + / 2) (IZR beta + / 2) =
      rcyl_mag Qr lnB0 Qb lnBb Wr Wb rho beta.
  Proof.
    intros Wr Wb rho beta HMr HMb.
    rewrite rcyl_cmag_is_geo.
    unfold rcyl_mag, cyl_mag, rebase_lnB, rebase_alpha, calpha, geo.
    rewrite HMr, HMb, !minus_IZR.
    replace (IZR rho + / 2 - IZR (Hr Wr)) with (IZR rho - IZR (Hr Wr) + / 2) by ring.
    replace (IZR beta + / 2 - IZR (Hb Wb)) with (IZR beta - IZR (Hb Wb) + / 2) by ring.
    reflexivity.
  Qed.

  (** Continuous complex ops at common base `beta_c` via `N05.cline_add`,
      `cline_sub`, `cline_reflect`, and `cline_scale`:
        - `cline_add`     -> complex multiplication
        - `cline_reflect` -> radial reciprocal `1/|z|`
        - `cline_scale t` -> real radial power `|z|^t`
        - `rcyl_cmag`     -> continuous at every `rho_c in R` (`continuity_pt`). *)
  Theorem rcyl_continuous_ops_same_base : forall beta_c r1 r2 t1 t2 t,
    rcyl_cre (cline_add Mr r1 r2) (t1 + t2) beta_c =
      rcyl_cre r1 t1 beta_c * rcyl_cre r2 t2 beta_c -
      rcyl_cim r1 t1 beta_c * rcyl_cim r2 t2 beta_c /\
    rcyl_cim (cline_add Mr r1 r2) (t1 + t2) beta_c =
      rcyl_cre r1 t1 beta_c * rcyl_cim r2 t2 beta_c +
      rcyl_cim r1 t1 beta_c * rcyl_cre r2 t2 beta_c /\
    rcyl_cmag (cline_reflect Mr r1) beta_c = / rcyl_cmag r1 beta_c /\
    rcyl_cmag (cline_scale Mr t r1) beta_c = exp (t * ln (rcyl_cmag r1 beta_c)) /\
    continuity_pt (fun r => rcyl_cmag r beta_c) r1.
  Proof.
    intros beta_c r1 r2 t1 t2 t.
    pose proof (rcyl_cscale_pos beta_c) as Hs.
    unfold rcyl_cre, rcyl_cim, rcyl_cmag.
    rewrite (cval_exp_add Mr _ Hs r1 r2).
    rewrite (cval_exp_reflect Mr _ Hs r1).
    rewrite (cval_exp_scale Mr _ Hs t r1).
    rewrite cos_plus, sin_plus.
    repeat split; try ring.
    apply cval_exp_continuous; exact Hs.
  Qed.

  (** Exact 0-ULP value-preserving continuous rebase transport on the cylinder:
      lifts `N06_RebaseLine.rebase_transport` directly onto `(rho_c, theta_c, beta_c)`,
      preserving magnitude, real part, and imaginary part identically! *)
  Theorem rcyl_transport_preserves_complex : forall b1 b2 rho_c theta_c,
    let rho' := rebase_transport Qb lnBb Mb Mr b1 b2 rho_c in
    rcyl_cmag rho' b2 = rcyl_cmag rho_c b1 /\
    rcyl_cre rho' theta_c b2 = rcyl_cre rho_c theta_c b1 /\
    rcyl_cim rho' theta_c b2 = rcyl_cim rho_c theta_c b1.
  Proof.
    intros b1 b2 rho_c theta_c rho'.
    pose proof (rebase_transport_preserves_geo Qb lnBb Mb Qr lnB0 Mr b1 b2 rho_c HQr) as Hmag.
    unfold rcyl_cre, rcyl_cim, rho'.
    rewrite !rcyl_cmag_is_geo, Hmag. repeat split; reflexivity.
  Qed.

End ContinuousRebaseCylinder.

(** Concrete 48-bit (16:16:16) Rebase Cylinder verification via vm_compute. *)
Open Scope Z_scope.
Example p00m_rebase_cylinder48_check :
  let q := ((0x8000, 0x0000), 0x8000) in
  let g := rcyl_gray_encode q in
  pack_rcyl 16 16 q = 0x800000008000 /\
  sbp_not 48 (pack_rcyl 16 16 q) = 0x7FFFFFFF7FFF /\
  unpack_rcyl 16 16 0x7FFFFFFF7FFF = ((0x7FFF, 0xFFFF), 0x7FFF) /\
  rcyl_not_all 16 16 16 q = ((0x7FFF, 0xFFFF), 0x7FFF) /\
  rcyl_not_rebase 16 q = ((0x8000, 0x0000), 0x7FFF) /\
  g = ((0xC000, 0x0000), 0xC000) /\
  rcyl_gray_decode 16%nat 16%nat 16%nat g = q /\
  Z.lxor 0x800080008000 (pack_rcyl 16 16 g) =
    pack_rcyl 16 16 (rcyl_gray_encode (rcyl_not_all 16 16 16 q)).
Proof. repeat split; vm_compute; reflexivity. Qed.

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
      split; [lia |].
      split; [lia |].
      split; [lia |].
      split; [lia |].
      split; (split; intros [_ Hbnd]; (split; [exact Hfc | lia])).
    - rewrite (Z.abs_neq (2 * b - (2 * Hb Wb - 1))) by lia.
      rewrite (Z.abs_eq (2 * (2 ^ Wb - 1 - b) - (2 * Hb Wb - 1))) by lia.
      split; [lia |].
      split; [lia |].
      split; [lia |].
      split; [lia |].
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
      assert (Hpow : 2 ^ Wr = 2 ^ Wt) by lia.
      destruct (Z.lt_total Wr Wt) as [Hlt | [Heqw | Hgt]].
      + pose proof (Z.pow_lt_mono_r 2 Wr Wt ltac:(lia) ltac:(lia) Hlt). lia.
      + contradiction.
      + pose proof (Z.pow_lt_mono_r 2 Wt Wr ltac:(lia) ltac:(lia) Hgt). lia.
    - intros Hneq Heq.
      unfold rcyl_rad_intercept2, rcyl_rebase_intercept2,
             cyl_rad_intercept2, Fr, Fb, full in *.
      assert (Hpow : 2 ^ Wr = 2 ^ Wb) by lia.
      destruct (Z.lt_total Wr Wb) as [Hlt | [Heqw | Hgt]].
      + pose proof (Z.pow_lt_mono_r 2 Wr Wb ltac:(lia) ltac:(lia) Hlt). lia.
      + contradiction.
      + pose proof (Z.pow_lt_mono_r 2 Wb Wr ltac:(lia) ltac:(lia) Hgt). lia.
    - intros Hneq Heq.
      unfold rcyl_phase_intercept2, rcyl_rebase_intercept2,
             cyl_phase_intercept2, Ft, Fb, full in *.
      assert (Hpow : 2 ^ Wt = 2 ^ Wb) by lia.
      destruct (Z.lt_total Wt Wb) as [Hlt | [Heqw | Hgt]].
      + pose proof (Z.pow_lt_mono_r 2 Wt Wb ltac:(lia) ltac:(lia) Hlt). lia.
      + contradiction.
      + pose proof (Z.pow_lt_mono_r 2 Wb Wt ltac:(lia) ltac:(lia) Hgt). lia.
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

(** ========================================================================= *)
(** 7. COMPACT S^2 SURFACE CLOSURE OF THE CONTINUOUS REBASE CYLINDER          *)
(** ========================================================================= *)

Section RebaseCylinderS2Closure.
  Open Scope R_scope.

  Variables Qr lnB0 Qb lnBb Mr Mb : R.
  Hypothesis HQr   : 0 < Qr.
  Hypothesis HlnB0 : 0 < lnB0.
  Hypothesis HQb   : 0 < Qb.
  Hypothesis HlnBb : 0 < lnBb.

  Inductive rcyl_ext : Type :=
  | rcyl_zero : rcyl_ext
  | rcyl_inf  : rcyl_ext
  | rcyl_fin  : R -> R -> R -> rcyl_ext.

  Definition rcyl_ext_to_S2 (v : rcyl_ext) : R * R * R :=
    match v with
    | rcyl_zero => (0, 0, -1)
    | rcyl_inf  => (0, 0, 1)
    | rcyl_fin rho_c theta_c b =>
        let x  := rcyl_cre Qr lnB0 Qb lnBb Mr Mb rho_c theta_c b in
        let y  := rcyl_cim Qr lnB0 Qb lnBb Mr Mb rho_c theta_c b in
        let r2 := x * x + y * y in
        (2 * x / (r2 + 1), 2 * y / (r2 + 1), (r2 - 1) / (r2 + 1))
    end.

  Definition rcyl_ext_mirror (v : rcyl_ext) : rcyl_ext :=
    match v with
    | rcyl_zero => rcyl_inf
    | rcyl_inf  => rcyl_zero
    | rcyl_fin rho_c theta_c b => rcyl_fin (cline_reflect Mr rho_c) theta_c b
    end.

  Definition rcyl_ext_rebase (b2 : R) (v : rcyl_ext) : rcyl_ext :=
    match v with
    | rcyl_zero => rcyl_zero
    | rcyl_inf  => rcyl_inf
    | rcyl_fin rho_c theta_c b1 =>
        rcyl_fin (rebase_transport Qb lnBb Mb Mr b1 b2 rho_c) theta_c b2
    end.

  Theorem rcyl_ext_to_S2_unit_sphere : forall v : rcyl_ext,
    let '(X, Y, Z) := rcyl_ext_to_S2 v in
    X * X + Y * Y + Z * Z = 1.
  Proof.
    intros [| | rho_c theta_c b]; simpl; [ring | ring |].
    set (x := rcyl_cre Qr lnB0 Qb lnBb Mr Mb rho_c theta_c b).
    set (y := rcyl_cim Qr lnB0 Qb lnBb Mr Mb rho_c theta_c b).
    assert (Hden : x * x + y * y + 1 <> 0) by nra.
    field; exact Hden.
  Qed.

  Theorem rcyl_ext_rebase_preserves_S2 : forall b2 (v : rcyl_ext),
    rcyl_ext_to_S2 (rcyl_ext_rebase b2 v) = rcyl_ext_to_S2 v.
  Proof.
    intros b2 [| | rho_c theta_c b1]; [reflexivity | reflexivity |].
    simpl.
    destruct (rcyl_transport_preserves_complex Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 b1 b2 rho_c theta_c)
      as [_ [Hre Him]].
    rewrite Hre, Him. reflexivity.
  Qed.

  Theorem rcyl_ext_mirror_flips_Z : forall v : rcyl_ext,
    let '(X, Y, Z) := rcyl_ext_to_S2 v in
    rcyl_ext_to_S2 (rcyl_ext_mirror v) = (X, Y, - Z).
  Proof.
    intros [| | rho_c theta_c b]; simpl.
    - f_equal; ring.
    - reflexivity.
    - destruct (rcyl_continuous_ops_same_base Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 b rho_c rho_c theta_c theta_c 1)
        as [_ [_ [Hinv _]]].
      unfold rcyl_cre, rcyl_cim.
      rewrite Hinv.
      set (m := rcyl_cmag Qr lnB0 Qb lnBb Mr Mb rho_c b).
      assert (Hm_pos : 0 < m).
      { unfold m, rcyl_cmag. apply cval_exp_pos. }
      assert (Hsc : cos theta_c * cos theta_c + sin theta_c * sin theta_c = 1).
      { rewrite Rplus_comm; apply sin2_cos2. }
      assert (Hr2 : m * cos theta_c * (m * cos theta_c) + m * sin theta_c * (m * sin theta_c) = m * m).
      { replace (m * cos theta_c * (m * cos theta_c) + m * sin theta_c * (m * sin theta_c))
          with (m * m * (cos theta_c * cos theta_c + sin theta_c * sin theta_c)) by ring.
        rewrite Hsc; ring. }
      assert (Hr2' : / m * cos theta_c * (/ m * cos theta_c) + / m * sin theta_c * (/ m * sin theta_c) = / (m * m)).
      { replace (/ m * cos theta_c * (/ m * cos theta_c) + / m * sin theta_c * (/ m * sin theta_c))
          with (/ m * / m * (cos theta_c * cos theta_c + sin theta_c * sin theta_c)) by ring.
        rewrite Hsc, Rmult_1_r, <- Rinv_mult. reflexivity. }
      rewrite Hr2, Hr2'.
      f_equal; [f_equal |]; field; nra.
  Qed.

End RebaseCylinderS2Closure.
