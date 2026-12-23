(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00M2_RebaseSphereClosureContinuous.v — Continuous Rebase Cylinder
    on `(0, 1)^3`, Exponential Chart, and Value-Preserving Transport.

    Submodule 1 of [P00M2_RebaseSphereClosure] (Section 5 of P00M_RebaseCylinder).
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

(** Concrete 48-bit (16:16:16) Rebase Cylinder verification. *)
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
Proof. repeat split; cbv; reflexivity. Qed.
