(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P01_BaseVariantCylinder.v — Base-Line Variant Cylinders linked via
    N07_ComplexLine, unifying all RH-relevant P00 cylinders (P00J, P00M, P00P,
    P00Q, P00R) under explicit variant coordinates `(r_rho, r_theta, lnB)`.

    Architecture:
      - Base axis (`N06_RebaseLine`) supplies `lnB <> 0` (continuous or discrete
        `rebase_lnB lnB0 Qb lnBb Wb beta`).
      - Complex number line (`N07_ComplexLine`) links the base line to both
        cylinder coordinates `(r_rho, r_theta)` via the continuous exponential
        chart `(ccx_re 0 1, ccx_im 0 1)` and discrete word `cx_word`.
      - Every `bvcyl` carries BOTH readings simultaneously:
          * Variant reading   : `(r_rho, r_theta)` in base `lnB`, scaling by
                                `lnB1 / lnB2` under `bvcyl_rebase lnB2`.
          * Invariant reading : `(lnB * r_rho, lnB * r_theta)` and `cyl_decode`,
                                strictly 0-ULP invariant under every rebase.

    Sections:
      1. `bvcyl` record, Complex-Line link (`bvcyl_decode`, `bvcyl_to_cyl`),
         and discrete `N07.cx_word` + `N06.rebase_lnB` embedding.
      2. Rebase group action (`bvcyl_rebase`): identity, composition, inverse,
         0-ULP decode invariance, zero separation (`bvcyl_decode <> (0, 0)`),
         and commutation with mirror, conjugate, and reciprocal.
      3. Variant strip (`|r_rho| < 1 / (2|lnB|)`), variant height band
         (`|r_theta| <= T / |lnB|`), and invariant ratio scaling.
      4. Decay-oscillation Dirichlet term `bvcyl_term` (`P00Q` lift):
         rebase invariance, mirror product `1/n`, and `P00P` log-height link.
      5. Universal cylinder equivalence iff (`P00R` lift) across arbitrary bases.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From Stdlib Require Import ZArith Lia Reals Lra.
From SBP Require Import N01_SignMirrorLine N04_GrayLine N05_ContinuousLine
                        N06_RebaseLine N07_ComplexLine N22_HadamardLine
                        P00C_Integers
                        P00J_PolarMirrorCylinder P00M_RebaseCylinder
                        P00P_SbpLogHeights P00Q_DecayOscillationCylinder
                        P00R_CylinderEquivalence.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. BASE-VARIANT CYLINDER & COMPLEX-LINE LINK (N06 + N07 + P00R)           *)
(** ========================================================================= *)

Record bvcyl : Type := mk_bvcyl {
  bv_rho   : R;   (** variant radial coordinate in base `bv_lnB` *)
  bv_theta : R;   (** variant angular/height coordinate in base `bv_lnB` *)
  bv_lnB   : R    (** active log-base `ln B <> 0` *)
}.

Definition bvcyl_valid (p : bvcyl) : Prop := bv_lnB p <> 0.

(** Invariant natural-log coordinates decoded from the base line. *)
Definition bvcyl_inv_rho   (p : bvcyl) : R := bv_lnB p * bv_rho p.
Definition bvcyl_inv_theta (p : bvcyl) : R := bv_lnB p * bv_theta p.

(** Link to `P00R.cyl_val` and `N07_ComplexLine` exponential chart. *)
Definition bvcyl_to_cyl (p : bvcyl) : cyl_val :=
  cyl_finite (bvcyl_inv_rho p) (bvcyl_inv_theta p).

Definition bvcyl_decode (p : bvcyl) : R * R :=
  (ccx_re 0 1 (bvcyl_inv_rho p) (bvcyl_inv_theta p),
   ccx_im 0 1 (bvcyl_inv_rho p) (bvcyl_inv_theta p)).

Theorem bvcyl_decode_eq_cyl_decode : forall p,
  bvcyl_decode p = cyl_decode (bvcyl_to_cyl p).
Proof.
  intros p; reflexivity.
Qed.

Theorem bvcyl_decode_nonzero : forall p,
  bvcyl_decode p <> (0, 0).
Proof.
  intros p H.
  pose proof (cyl_zero_neq_finite (bvcyl_inv_rho p) (bvcyl_inv_theta p)) as Hnz.
  apply Hnz; symmetry; exact H.
Qed.

(** Discrete link: embed an `N07.cx_word` with a discrete `N06.rebase_lnB` base
    directly onto `bvcyl`, recovering `(cx_re, cx_im)` with 0 ULP error. *)
Definition bvcyl_of_cx_word (Q Qb lnBb lnB0 : R) (Wr Wt Wb : Z) (beta w : Z) : bvcyl :=
  let lnB := rebase_lnB Qb lnBb Wb lnB0 beta in
  mk_bvcyl ((IZR (cx_rho Wt w) - IZR (Hr Wr) + / 2) / Q)
           (cx_ang Wt w / lnB)
           lnB.

Theorem bvcyl_of_cx_word_decode : forall Q Qb lnBb lnB0 Wr Wt Wb beta w,
  0 < Q -> 0 < rebase_lnB Qb lnBb Wb lnB0 beta ->
  bvcyl_decode (bvcyl_of_cx_word Q Qb lnBb lnB0 Wr Wt Wb beta w) =
    (cx_re Q (rebase_lnB Qb lnBb Wb lnB0 beta) Wr Wt w,
     cx_im Q (rebase_lnB Qb lnBb Wb lnB0 beta) Wr Wt w).
Proof.
  intros Q Qb lnBb lnB0 Wr Wt Wb beta w HQ HlnB.
  set (lnB := rebase_lnB Qb lnBb Wb lnB0 beta) in *.
  destruct (ccx_extends_discrete (IZR (Hr Wr)) (Q / lnB) Q lnB Wr Wt w HQ HlnB
              eq_refl eq_refl) as [Hre Him].
  rewrite <- Hre, <- Him.
  unfold bvcyl_decode, bvcyl_of_cx_word, bvcyl_inv_rho, bvcyl_inv_theta; cbn [bv_rho bv_theta bv_lnB].
  fold lnB.
  replace (lnB * (cx_ang Wt w / lnB)) with (cx_ang Wt w) by (field; lra).
  unfold ccx_re, ccx_im, cval_exp.
  replace ((lnB * ((IZR (cx_rho Wt w) - IZR (Hr Wr) + / 2) / Q) - 0) / 1)
    with ((IZR (cx_rho Wt w) + / 2 - IZR (Hr Wr)) / (Q / lnB)) by (field; lra).
  reflexivity.
Qed.

(** ========================================================================= *)
(** 2. REBASE GROUP ACTION & COMPLEX SYMMETRY COMMUTATION                     *)
(** ========================================================================= *)

Definition bvcyl_rebase (lnB2 : R) (p : bvcyl) : bvcyl :=
  mk_bvcyl (bv_rho p * (bv_lnB p / lnB2))
           (bv_theta p * (bv_lnB p / lnB2))
           lnB2.

Definition bvcyl_mirror (p : bvcyl) : bvcyl :=
  mk_bvcyl (- bv_rho p) (bv_theta p) (bv_lnB p).

Definition bvcyl_conj (p : bvcyl) : bvcyl :=
  mk_bvcyl (bv_rho p) (- bv_theta p) (bv_lnB p).

Definition bvcyl_recip (p : bvcyl) : bvcyl :=
  mk_bvcyl (- bv_rho p) (- bv_theta p) (bv_lnB p).

Theorem bvcyl_rebase_id : forall p,
  bvcyl_valid p -> bvcyl_rebase (bv_lnB p) p = p.
Proof.
  intros [r t b] Hb; unfold bvcyl_valid in Hb; cbn [bv_lnB] in Hb.
  unfold bvcyl_rebase; cbn [bv_rho bv_theta bv_lnB].
  f_equal; field; exact Hb.
Qed.

Theorem bvcyl_rebase_compose : forall lnB2 lnB3 p,
  lnB2 <> 0 -> lnB3 <> 0 ->
  bvcyl_rebase lnB3 (bvcyl_rebase lnB2 p) = bvcyl_rebase lnB3 p.
Proof.
  intros lnB2 lnB3 [r t b] H2 H3; unfold bvcyl_rebase; cbn [bv_rho bv_theta bv_lnB].
  f_equal; field; split; assumption.
Qed.

Theorem bvcyl_rebase_inv : forall lnB2 p,
  bvcyl_valid p -> lnB2 <> 0 ->
  bvcyl_rebase (bv_lnB p) (bvcyl_rebase lnB2 p) = p.
Proof.
  intros lnB2 p Hp H2.
  rewrite bvcyl_rebase_compose by (exact H2 || exact Hp).
  apply bvcyl_rebase_id; exact Hp.
Qed.

Theorem bvcyl_rebase_preserves_inv : forall lnB2 p,
  lnB2 <> 0 ->
  bvcyl_inv_rho (bvcyl_rebase lnB2 p) = bvcyl_inv_rho p /\
  bvcyl_inv_theta (bvcyl_rebase lnB2 p) = bvcyl_inv_theta p.
Proof.
  intros lnB2 [r t b] H2; unfold bvcyl_inv_rho, bvcyl_inv_theta, bvcyl_rebase;
    cbn [bv_rho bv_theta bv_lnB]; split; field; exact H2.
Qed.

Theorem bvcyl_rebase_preserves_decode : forall lnB2 p,
  lnB2 <> 0 ->
  bvcyl_decode (bvcyl_rebase lnB2 p) = bvcyl_decode p.
Proof.
  intros lnB2 p H2; unfold bvcyl_decode.
  destruct (bvcyl_rebase_preserves_inv lnB2 p H2) as [Hr Ht]; rewrite Hr, Ht; reflexivity.
Qed.

Theorem bvcyl_mirror_commutes_rebase : forall lnB2 p,
  bvcyl_mirror (bvcyl_rebase lnB2 p) = bvcyl_rebase lnB2 (bvcyl_mirror p).
Proof.
  intros lnB2 [r t b]; unfold bvcyl_mirror, bvcyl_rebase; cbn [bv_rho bv_theta bv_lnB];
    f_equal; ring.
Qed.

Theorem bvcyl_conj_commutes_rebase : forall lnB2 p,
  bvcyl_conj (bvcyl_rebase lnB2 p) = bvcyl_rebase lnB2 (bvcyl_conj p).
Proof.
  intros lnB2 [r t b]; unfold bvcyl_conj, bvcyl_rebase; cbn [bv_rho bv_theta bv_lnB];
    f_equal; ring.
Qed.

Theorem bvcyl_recip_commutes_rebase : forall lnB2 p,
  bvcyl_recip (bvcyl_rebase lnB2 p) = bvcyl_rebase lnB2 (bvcyl_recip p).
Proof.
  intros lnB2 [r t b]; unfold bvcyl_recip, bvcyl_rebase; cbn [bv_rho bv_theta bv_lnB];
    f_equal; ring.
Qed.

Theorem bvcyl_mirror_fixed_iff : forall p,
  bvcyl_mirror p = p <-> bv_rho p = 0.
Proof.
  intros [r t b]; unfold bvcyl_mirror; cbn [bv_rho bv_theta bv_lnB]; split.
  - intros H; injection H as Hr; lra.
  - intros ->; f_equal; ring.
Qed.

(** ========================================================================= *)
(** 3. VARIANT STRIP, VARIANT CUTOFF & INVARIANT RATIO SCALING                *)
(** ========================================================================= *)

Definition bvcyl_in_strip (p : bvcyl) : Prop :=
  bvcyl_valid p /\ Rabs (bv_rho p) < 1 / (2 * Rabs (bv_lnB p)).

Definition bvcyl_in_height_band (T : R) (p : bvcyl) : Prop :=
  bvcyl_valid p /\ Rabs (bv_theta p) <= T / Rabs (bv_lnB p).

Theorem bvcyl_in_strip_iff_inv : forall p,
  bvcyl_valid p ->
  (bvcyl_in_strip p <-> - (1 / 2) < bvcyl_inv_rho p < 1 / 2).
Proof.
  intros p Hp; unfold bvcyl_in_strip, bvcyl_inv_rho.
  assert (Hpos : 0 < Rabs (bv_lnB p)) by (apply Rabs_pos_lt; exact Hp).
  split.
  - intros [_ Hlt].
    assert (H1 : Rabs (bv_lnB p * bv_rho p) < 1 / 2).
    { rewrite Rabs_mult.
      assert (Hm : Rabs (bv_lnB p) * Rabs (bv_rho p) < Rabs (bv_lnB p) * (1 / (2 * Rabs (bv_lnB p))))
        by (apply Rmult_lt_compat_l; assumption).
      replace (Rabs (bv_lnB p) * (1 / (2 * Rabs (bv_lnB p)))) with (1 / 2) in Hm by (field; lra); exact Hm. }
    unfold Rabs in H1; destruct (Rcase_abs _) in H1; lra.
  - intros [H1 H2]; split; [exact Hp |].
    assert (Habs : Rabs (bv_lnB p * bv_rho p) < 1 / 2) by (unfold Rabs; destruct (Rcase_abs _); lra).
    rewrite Rabs_mult in Habs.
    apply Rmult_lt_reg_l with (r := Rabs (bv_lnB p)); [exact Hpos |].
    replace (Rabs (bv_lnB p) * (1 / (2 * Rabs (bv_lnB p)))) with (1 / 2) by (field; lra); exact Habs.
Qed.

Theorem bvcyl_in_strip_rebase_iff : forall lnB2 p,
  bvcyl_valid p -> lnB2 <> 0 ->
  (bvcyl_in_strip (bvcyl_rebase lnB2 p) <-> bvcyl_in_strip p).
Proof.
  intros lnB2 p Hp H2.
  rewrite (bvcyl_in_strip_iff_inv (bvcyl_rebase lnB2 p) H2), (bvcyl_in_strip_iff_inv p Hp).
  rewrite (proj1 (bvcyl_rebase_preserves_inv lnB2 p H2)); tauto.
Qed.

Theorem bvcyl_in_height_band_iff_inv : forall T p,
  bvcyl_valid p ->
  (bvcyl_in_height_band T p <-> Rabs (bvcyl_inv_theta p) <= T).
Proof.
  intros T p Hp; unfold bvcyl_in_height_band, bvcyl_inv_theta.
  assert (Hpos : 0 < Rabs (bv_lnB p)) by (apply Rabs_pos_lt; exact Hp).
  split.
  - intros [_ Hle]; rewrite Rabs_mult.
    assert (Hm : Rabs (bv_lnB p) * Rabs (bv_theta p) <= Rabs (bv_lnB p) * (T / Rabs (bv_lnB p)))
      by (apply Rmult_le_compat_l; lra).
    replace (Rabs (bv_lnB p) * (T / Rabs (bv_lnB p))) with T in Hm by (field; lra); exact Hm.
  - intros Hle; split; [exact Hp |]; rewrite Rabs_mult in Hle.
    apply Rmult_le_reg_l with (r := Rabs (bv_lnB p)); [exact Hpos |].
    replace (Rabs (bv_lnB p) * (T / Rabs (bv_lnB p))) with T by (field; lra); exact Hle.
Qed.

Theorem bvcyl_in_height_band_rebase_iff : forall T lnB2 p,
  bvcyl_valid p -> lnB2 <> 0 ->
  (bvcyl_in_height_band T (bvcyl_rebase lnB2 p) <-> bvcyl_in_height_band T p).
Proof.
  intros T lnB2 p Hp H2.
  rewrite (bvcyl_in_height_band_iff_inv T (bvcyl_rebase lnB2 p) H2), (bvcyl_in_height_band_iff_inv T p Hp).
  rewrite (proj2 (bvcyl_rebase_preserves_inv lnB2 p H2)); tauto.
Qed.

Theorem bvcyl_height_ratio_invariant : forall T p,
  bvcyl_valid p -> T <> 0 ->
  Rabs (bv_theta p) / (T / Rabs (bv_lnB p)) = Rabs (bvcyl_inv_theta p) / T.
Proof.
  intros T p Hp HT; unfold bvcyl_inv_theta; rewrite Rabs_mult.
  assert (Hpos : 0 < Rabs (bv_lnB p)) by (apply Rabs_pos_lt; exact Hp).
  field; lra.
Qed.

(** ========================================================================= *)
(** 4. DECAY-OSCILLATION DIRICHLET TERM ON bvcyl (P00Q + P00P LIFT)           *)
(** ========================================================================= *)

Definition bvcyl_strip_sigma (p : bvcyl) : R := u_sign_mirror + bvcyl_inv_rho p.

(** Variant radial height of `n^{-s}` in base `bv_lnB p`, matching `P00Q`. *)
Definition bvcyl_term_rad_height (p : bvcyl) (k : nat) : R :=
  dcyl_radial_height (bv_lnB p) (bvcyl_strip_sigma p) k.

Definition bvcyl_term_point (p : bvcyl) (k : nat) : R * R :=
  dcyl_point (bv_lnB p) (bvcyl_strip_sigma p) (bvcyl_inv_theta p) k.

Theorem bvcyl_term_point_rebase_inv : forall lnB2 p k,
  bvcyl_valid p -> lnB2 <> 0 ->
  bvcyl_term_point (bvcyl_rebase lnB2 p) k = bvcyl_term_point p k.
Proof.
  intros lnB2 p k Hp H2; unfold bvcyl_term_point, bvcyl_strip_sigma.
  destruct (bvcyl_rebase_preserves_inv lnB2 p H2) as [Hr Ht]; rewrite Hr, Ht.
  unfold dcyl_point; cbn [bv_lnB].
  rewrite (dcyl_radial_intercept_eq lnB2 H2), (dcyl_radial_intercept_eq (bv_lnB p) Hp); reflexivity.
Qed.

Theorem bvcyl_term_mirror_product : forall p k,
  bvcyl_valid p ->
  dcyl_radial_intercept (bv_lnB p) (bvcyl_strip_sigma p) k *
  dcyl_radial_intercept (bv_lnB (bvcyl_mirror p)) (bvcyl_strip_sigma (bvcyl_mirror p)) k =
  / INR (S k).
Proof.
  intros p k Hp.
  assert (Hmir : bvcyl_strip_sigma (bvcyl_mirror p) = u_not_sign (bvcyl_strip_sigma p)).
  { unfold bvcyl_strip_sigma, bvcyl_mirror, bvcyl_inv_rho, u_not_sign, u_sign_mirror;
      cbn [bv_rho bv_lnB]; field. }
  cbn [bv_lnB]; rewrite Hmir.
  exact (dcyl_radial_mirror_intercept (bv_lnB p) Hp (bvcyl_strip_sigma p) k).
Qed.

(** ========================================================================= *)
(** 5. UNIVERSAL EQUIVALENCE IFF ACROSS ARBITRARY BASES (P00R LIFT)           *)
(** ========================================================================= *)

Definition bvcyl_equiv (p1 p2 : bvcyl) : Prop :=
  cyl_equiv (bvcyl_to_cyl p1) (bvcyl_to_cyl p2).

Theorem bvcyl_equiv_iff_decode_eq : forall p1 p2,
  bvcyl_equiv p1 p2 <-> bvcyl_decode p1 = bvcyl_decode p2.
Proof.
  intros p1 p2; unfold bvcyl_equiv; rewrite !bvcyl_decode_eq_cyl_decode.
  apply cyl_equiv_iff_decode_eq.
Qed.

Theorem bvcyl_rebase_equiv : forall lnB2 p,
  lnB2 <> 0 -> bvcyl_equiv (bvcyl_rebase lnB2 p) p.
Proof.
  intros lnB2 p H2; apply bvcyl_equiv_iff_decode_eq.
  apply bvcyl_rebase_preserves_decode; exact H2.
Qed.

(** ========================================================================= *)
(** 6. UNIT-FRAME SCALE REBASE (lnB := ln x, REUSABLE ACROSS P108-P202)       *)
(** ========================================================================= *)

(** Rebasing any scale [1 < x] to active log-base [lnB := ln x] places:
      - [x]           at variant coordinate [1],
      - [sqrt x]      at variant coordinate [1 / 2],
      - [x ^ alpha]   at variant coordinate [alpha]. *)
Definition bvcyl_unit_frame (x alpha : R) : bvcyl :=
  mk_bvcyl alpha 0 (ln x).

Lemma bvcyl_unit_frame_valid : forall x alpha,
  1 < x -> bvcyl_valid (bvcyl_unit_frame x alpha).
Proof.
  intros x alpha Hx. unfold bvcyl_valid, bvcyl_unit_frame; cbn [bv_lnB].
  rewrite <- ln_1. pose proof (ln_increasing 1 x ltac:(lra) Hx). lra.
Qed.

Theorem bvcyl_unit_frame_inv_rho : forall x alpha,
  bvcyl_inv_rho (bvcyl_unit_frame x alpha) = alpha * ln x.
Proof.
  intros x alpha; unfold bvcyl_inv_rho, bvcyl_unit_frame; cbn [bv_lnB bv_rho]; ring.
Qed.

Theorem bvcyl_unit_frame_val : forall x alpha,
  fst (bvcyl_decode (bvcyl_unit_frame x alpha)) = exp (alpha * ln x).
Proof.
  intros x alpha. unfold bvcyl_decode, bvcyl_inv_rho, bvcyl_inv_theta, bvcyl_unit_frame;
    cbn [fst bv_rho bv_theta bv_lnB].
  destruct (ccx_0_1_eval (ln x * alpha) (ln x * 0)) as [Hre _].
  rewrite Hre. replace (ln x * 0) with 0 by ring.
  rewrite cos_0. replace (ln x * alpha) with (alpha * ln x) by ring. ring.
Qed.

Theorem bvcyl_unit_frame_rebase_from_1 : forall x alpha,
  1 < x ->
  bvcyl_rebase (ln x) (mk_bvcyl (alpha * ln x) 0 1) = bvcyl_unit_frame x alpha.
Proof.
  intros x alpha Hx.
  assert (Hln : 0 < ln x) by (rewrite <- ln_1; apply ln_increasing; lra).
  unfold bvcyl_rebase, bvcyl_unit_frame; cbn [bv_rho bv_theta bv_lnB].
  f_equal; field; lra.
Qed.

Theorem bvcyl_unit_frame_order_iff : forall x a1 a2,
  1 < x ->
  (bv_rho (bvcyl_unit_frame x a1) <= bv_rho (bvcyl_unit_frame x a2) <->
   exp (a1 * ln x) <= exp (a2 * ln x)).
Proof.
  intros x a1 a2 Hx.
  assert (Hln : 0 < ln x) by (rewrite <- ln_1; apply ln_increasing; lra).
  unfold bvcyl_unit_frame; cbn [bv_rho]. split; intros H.
  - destruct H as [Hlt | ->]; [left; apply exp_increasing; nra | right; reflexivity].
  - destruct (Rle_lt_dec a1 a2) as [Hle | Hgt]; [exact Hle | exfalso].
    pose proof (exp_increasing (a2 * ln x) (a1 * ln x) ltac:(nra)). lra.
Qed.

(** Universal power-law inequality equivalence in the unit frame [lnB := ln x]:
      [y <= C * exp (alpha * ln x) <-> (ln y - ln C) / ln x <= alpha].
    Reusable across GRH (P108), ABC (P109), Roth (P110), Vojta (P202d), etc. *)
Theorem bvcyl_unit_frame_scale_le_iff : forall x C y alpha,
  1 < x -> 0 < C -> 0 < y ->
  (y <= C * exp (alpha * ln x) <->
   (ln y - ln C) / ln x <= bv_rho (bvcyl_unit_frame x alpha)).
Proof.
  intros x C y alpha Hx HC Hy.
  assert (Hln : 0 < ln x) by (rewrite <- ln_1; apply ln_increasing; lra).
  unfold bvcyl_unit_frame; cbn [bv_rho]. split; intros H.
  - assert (Hln_le : ln y <= ln (C * exp (alpha * ln x))).
    { destruct H as [Hlt | ->]; [left; apply ln_increasing; lra | right; reflexivity]. }
    rewrite ln_mult, ln_exp in Hln_le by (try exact HC; apply exp_pos).
    apply Rmult_le_reg_r with (r := ln x); [exact Hln |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; lra.
  - assert (Hmul : ln y - ln C <= alpha * ln x).
    { pose proof (Rmult_le_compat_r (ln x) ((ln y - ln C) / ln x) alpha ltac:(lra) H) as Hm.
      unfold Rdiv in Hm; rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Hm by lra; exact Hm. }
    assert (Hexp : exp (ln y) <= exp (ln C + alpha * ln x)).
    { assert (Hle : ln y <= ln C + alpha * ln x) by lra.
      destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
    rewrite exp_ln, exp_plus, exp_ln in Hexp by assumption.
    exact Hexp.
Qed.

(** ========================================================================= *)
(** 6. WALSH-HADAMARD BUTTERFLY & SEQUENCY EMBEDDING (VIA N22_HadamardLine)   *)
(** ========================================================================= *)

Definition bvcyl_had2_sum (p1 p2 : bvcyl) : bvcyl :=
  mk_bvcyl (bv_rho p1 + bv_rho p2) (bv_theta p1 + bv_theta p2) (bv_lnB p1).

Definition bvcyl_had2_diff (p1 p2 : bvcyl) : bvcyl :=
  mk_bvcyl (bv_rho p1 - bv_rho p2) (bv_theta p1 - bv_theta p2) (bv_lnB p1).

Theorem bvcyl_had2_involutive : forall p1 p2 : bvcyl,
  bv_lnB p1 = bv_lnB p2 ->
  let s := bvcyl_had2_sum p1 p2 in
  let d := bvcyl_had2_diff p1 p2 in
  bvcyl_had2_sum s d = mk_bvcyl (2 * bv_rho p1) (2 * bv_theta p1) (bv_lnB p1) /\
  bvcyl_had2_diff s d = mk_bvcyl (2 * bv_rho p2) (2 * bv_theta p2) (bv_lnB p2).
Proof.
  intros p1 p2 HlnB.
  unfold bvcyl_had2_sum, bvcyl_had2_diff; cbn [bv_rho bv_theta bv_lnB].
  rewrite <- HlnB. split; f_equal; ring.
Qed.

Theorem bvcyl_had2_parseval : forall p1 p2 : bvcyl,
  let s := bvcyl_had2_sum p1 p2 in
  let d := bvcyl_had2_diff p1 p2 in
  (bv_rho s ^ 2 + bv_rho d ^ 2 = 2 * (bv_rho p1 ^ 2 + bv_rho p2 ^ 2)) /\
  (bv_theta s ^ 2 + bv_theta d ^ 2 = 2 * (bv_theta p1 ^ 2 + bv_theta p2 ^ 2)).
Proof.
  intros p1 p2.
  unfold bvcyl_had2_sum, bvcyl_had2_diff; cbn [bv_rho bv_theta].
  split; ring.
Qed.

Theorem bvcyl_had2_rebase_commute : forall lnB2 p1 p2,
  lnB2 <> 0 -> bv_lnB p1 = bv_lnB p2 ->
  bvcyl_rebase lnB2 (bvcyl_had2_sum p1 p2) =
    bvcyl_had2_sum (bvcyl_rebase lnB2 p1) (bvcyl_rebase lnB2 p2) /\
  bvcyl_rebase lnB2 (bvcyl_had2_diff p1 p2) =
    bvcyl_had2_diff (bvcyl_rebase lnB2 p1) (bvcyl_rebase lnB2 p2).
Proof.
  intros lnB2 p1 p2 H2 HlnB.
  unfold bvcyl_rebase, bvcyl_had2_sum, bvcyl_had2_diff; cbn [bv_rho bv_theta bv_lnB].
  rewrite <- HlnB. split; f_equal; field; exact H2.
Qed.

Definition bvcyl_of_walsh_sequency (W : nat) (k x : Z) (lnB : R) : bvcyl :=
  mk_bvcyl (IZR (hadamard_sequency W k x))
           (IZR (walsh_char W k x))
           lnB.

Theorem bvcyl_walsh_valid : forall W k x lnB,
  lnB <> 0 -> bvcyl_valid (bvcyl_of_walsh_sequency W k x lnB).
Proof.
  intros W k x lnB HlnB. exact HlnB.
Qed.

Theorem bvcyl_walsh_rebase_invariant : forall W k x lnB1 lnB2,
  lnB2 <> 0 ->
  bvcyl_decode (bvcyl_rebase lnB2 (bvcyl_of_walsh_sequency W k x lnB1)) =
  bvcyl_decode (bvcyl_of_walsh_sequency W k x lnB1).
Proof.
  intros W k x lnB1 lnB2 H2.
  apply bvcyl_rebase_preserves_decode; exact H2.
Qed.

Theorem bvcyl_walsh_gray_mirror_sign : forall (W : nat) (k x : Z) (lnB : R),
  (1 <= W)%nat -> (0 <= x < 2 ^ Z.of_nat W)%Z ->
  bv_theta (bvcyl_of_walsh_sequency W k (gray_encode (not_sign (Z.of_nat W) x)) lnB) =
  IZR (if Z.testbit k (Z.of_nat (W - 1)) then (- 1)%Z else 1%Z) *
  bv_theta (bvcyl_of_walsh_sequency W k (gray_encode x) lnB).
Proof.
  intros W k x lnB HW Hx.
  unfold bvcyl_of_walsh_sequency; cbn [bv_theta].
  rewrite (walsh_gray_msb_mirror_flip W k x HW Hx).
  rewrite mult_IZR. reflexivity.
Qed.

(** ========================================================================= *)
(** 7. RIEMANN SPHERE (S^2) SENTINEL COMPACTIFICATION (P00R LIFT)             *)
(** ========================================================================= *)

(** Closing the 3D base-variant cylinder `(rho, theta, lnB)` with the two
    sentinel poles `bvc_zero` (south pole, `r -> 0`) and `bvc_inf` (north pole,
    `r -> +oo`) projects every base-variant cylinder point onto the compact
    unit 2-sphere `S^2` (`P00R_CylinderEquivalence.cyl_sphere_val` / `cs_to_S2`),
    with exact 0-ULP rebase invariance across all bases `lnB <> 0`. *)

Inductive bvcyl_ext : Type :=
  | bvc_zero : bvcyl_ext
  | bvc_fin  : bvcyl -> bvcyl_ext
  | bvc_inf  : bvcyl_ext.

Definition bvc_rebase_ext (lnB2 : R) (v : bvcyl_ext) : bvcyl_ext :=
  match v with
  | bvc_zero  => bvc_zero
  | bvc_fin p => bvc_fin (bvcyl_rebase lnB2 p)
  | bvc_inf   => bvc_inf
  end.

Definition bvc_to_sphere (v : bvcyl_ext) : cyl_sphere_val :=
  match v with
  | bvc_zero  => cs_zero
  | bvc_fin p => cs_finite (bvcyl_inv_rho p) (bvcyl_inv_theta p)
  | bvc_inf   => cs_inf
  end.

Definition bvc_to_S2 (v : bvcyl_ext) : R * R * R :=
  cs_to_S2 (bvc_to_sphere v).

Definition bvc_rad_mirror_ext (v : bvcyl_ext) : bvcyl_ext :=
  match v with
  | bvc_zero  => bvc_inf
  | bvc_fin p => bvc_fin (bvcyl_mirror p)
  | bvc_inf   => bvc_zero
  end.

Definition bvc_recip_ext (v : bvcyl_ext) : bvcyl_ext :=
  match v with
  | bvc_zero  => bvc_inf
  | bvc_fin p => bvc_fin (bvcyl_recip p)
  | bvc_inf   => bvc_zero
  end.

Theorem bvc_to_S2_unit_sphere : forall v,
  let '(X, Y, Z) := bvc_to_S2 v in
  X * X + Y * Y + Z * Z = 1.
Proof.
  intros v. unfold bvc_to_S2.
  exact (cs_to_S2_unit_sphere (bvc_to_sphere v)).
Qed.

Theorem bvc_rebase_ext_fixes_poles : forall lnB2,
  bvc_rebase_ext lnB2 bvc_zero = bvc_zero /\
  bvc_rebase_ext lnB2 bvc_inf = bvc_inf.
Proof.
  intros lnB2. split; reflexivity.
Qed.

Theorem bvc_rebase_ext_preserves_sphere : forall lnB2 v,
  lnB2 <> 0 ->
  bvc_to_sphere (bvc_rebase_ext lnB2 v) = bvc_to_sphere v /\
  bvc_to_S2 (bvc_rebase_ext lnB2 v) = bvc_to_S2 v.
Proof.
  intros lnB2 [| p |] H2.
  - split; reflexivity.
  - assert (Hs : bvc_to_sphere (bvc_rebase_ext lnB2 (bvc_fin p)) = bvc_to_sphere (bvc_fin p)).
    { cbn [bvc_rebase_ext bvc_to_sphere].
      destruct (bvcyl_rebase_preserves_inv lnB2 p H2) as [Hr Ht].
      rewrite Hr, Ht. reflexivity. }
    split; [exact Hs | unfold bvc_to_S2; rewrite Hs; reflexivity].
  - split; reflexivity.
Qed.

Theorem bvc_rad_mirror_ext_invol : forall v,
  bvc_rad_mirror_ext (bvc_rad_mirror_ext v) = v.
Proof.
  intros [| [r t b] |]; simpl; [reflexivity | | reflexivity].
  unfold bvcyl_mirror; cbn [bv_rho bv_theta bv_lnB].
  f_equal; f_equal; ring.
Qed.

Theorem bvc_recip_ext_invol : forall v,
  bvc_recip_ext (bvc_recip_ext v) = v.
Proof.
  intros [| [r t b] |]; simpl; [reflexivity | | reflexivity].
  unfold bvcyl_recip; cbn [bv_rho bv_theta bv_lnB].
  f_equal; f_equal; ring.
Qed.

Theorem bvc_mirrors_ext_swap_poles :
  bvc_rad_mirror_ext bvc_zero = bvc_inf /\
  bvc_rad_mirror_ext bvc_inf = bvc_zero /\
  bvc_recip_ext bvc_zero = bvc_inf /\
  bvc_recip_ext bvc_inf = bvc_zero.
Proof.
  repeat split; reflexivity.
Qed.

Lemma bvc_to_sphere_rad_mirror : forall v,
  bvc_to_sphere (bvc_rad_mirror_ext v) = cs_rad_mirror (bvc_to_sphere v).
Proof.
  intros [| [r t b] |]; simpl; [reflexivity | | reflexivity].
  unfold bvcyl_inv_rho, bvcyl_inv_theta, bvcyl_mirror; cbn [bv_rho bv_theta bv_lnB].
  f_equal; ring.
Qed.

Lemma bvc_to_sphere_recip : forall v,
  bvc_to_sphere (bvc_recip_ext v) = cs_recip (bvc_to_sphere v).
Proof.
  intros [| [r t b] |]; simpl; [reflexivity | | reflexivity].
  unfold bvcyl_inv_rho, bvcyl_inv_theta, bvcyl_recip; cbn [bv_rho bv_theta bv_lnB].
  f_equal; ring.
Qed.

Theorem bvc_to_S2_equator_iff_zero_rho : forall p,
  bvcyl_valid p ->
  let '(_, _, Z) := bvc_to_S2 (bvc_fin p) in
  Z = 0 <-> bv_rho p = 0.
Proof.
  intros p Hp. unfold bvc_to_S2, bvc_to_sphere.
  pose proof (cs_to_S2_equator_iff_unit_circle (bvcyl_inv_rho p) (bvcyl_inv_theta p)) as Heq.
  destruct (cs_to_S2 (cs_finite (bvcyl_inv_rho p) (bvcyl_inv_theta p))) as [[X Y] Z].
  rewrite Heq. unfold bvcyl_inv_rho, bvcyl_valid in *.
  split.
  - intros Hmul. destruct (Rmult_integral _ _ Hmul) as [Hb | Hr]; [contradiction | exact Hr].
  - intros ->. ring.
Qed.

Theorem bvc_to_S2_rad_mirror_flips_Z : forall v,
  let '(X, Y, Z) := bvc_to_S2 v in
  bvc_to_S2 (bvc_rad_mirror_ext v) = (X, Y, - Z) /\
  bvc_to_S2 (bvc_recip_ext v) = (X, - Y, - Z).
Proof.
  intros v. unfold bvc_to_S2.
  rewrite bvc_to_sphere_rad_mirror, bvc_to_sphere_recip.
  exact (cs_to_S2_rad_mirror_flips_Z (bvc_to_sphere v)).
Qed.
