(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00R_CylinderEquivalenceMirrors.v — Mirror Intercepts as Explicit Bounds
    on the Universal Cylinder (Section 6 of `P00R_CylinderEquivalence`).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Reals Lra.
From SBP Require Import P00R_CylinderEquivalenceCore.

Open Scope R_scope.

(** ========================================================================= *)
(** 6. MIRROR INTERCEPTS AS EXPLICIT BOUNDS ON THE UNIVERSAL CYLINDER         *)
(** ========================================================================= *)

(** 6.1 Unit-circle radial mirror (`rho |-> - rho`, intercept `rho = 0`, `|z| = 1`) *)

Definition cyl_rad_mirror (v : cyl_val) : cyl_val :=
  match v with
  | cyl_zero => cyl_zero
  | cyl_finite rho theta => cyl_finite (- rho) theta
  end.

Lemma cyl_rad_mirror_invol : forall v,
  cyl_rad_mirror (cyl_rad_mirror v) = v.
Proof.
  intros [| rho theta]; simpl; [reflexivity | f_equal; ring].
Qed.

Lemma cyl_rad_mirror_preserves_equiv : forall u v,
  cyl_equiv u v <-> cyl_equiv (cyl_rad_mirror u) (cyl_rad_mirror v).
Proof.
  intros [| r1 t1] [| r2 t2]; simpl; try tauto.
  split; intros [Hr [Hc Hs]]; repeat split; lra || exact Hc || exact Hs.
Qed.

Lemma cyl_rad_mirror_preserves_abs_rho : forall rho,
  Rabs (- rho) = Rabs rho.
Proof.
  intros rho. apply Rabs_Ropp.
Qed.

Lemma cyl_finite_abs : forall rho theta,
  c_abs (cyl_decode (cyl_finite rho theta)) = exp rho.
Proof.
  intros rho theta. exact (c_exp_cyl_abs rho theta).
Qed.

Lemma cyl_rad_mirror_abs : forall rho theta,
  c_abs (cyl_decode (cyl_rad_mirror (cyl_finite rho theta))) =
    / c_abs (cyl_decode (cyl_finite rho theta)) /\
  c_abs (cyl_decode (cyl_finite rho theta)) *
    c_abs (cyl_decode (cyl_rad_mirror (cyl_finite rho theta))) = 1.
Proof.
  intros rho theta. cbn [cyl_rad_mirror]. rewrite !cyl_finite_abs, exp_Ropp.
  split; [reflexivity | field; pose proof (exp_pos rho); lra].
Qed.

(** Radial mirror reverses sub-unit (`rho < 0`, `|z| < 1`) and super-unit
    (`0 < rho`, `1 < |z|`) across the unit-circle intercept `rho = 0`. *)
Theorem cyl_rad_mirror_unit_circle_reverses : forall rho theta,
  (rho < 0 <-> c_abs (cyl_decode (cyl_finite rho theta)) < 1) /\
  (0 < rho <-> 1 < c_abs (cyl_decode (cyl_finite rho theta))) /\
  (rho < 0 <-> 1 < c_abs (cyl_decode (cyl_rad_mirror (cyl_finite rho theta)))) /\
  (0 < rho <-> c_abs (cyl_decode (cyl_rad_mirror (cyl_finite rho theta))) < 1).
Proof.
  intros rho theta. cbn [cyl_rad_mirror]. rewrite !cyl_finite_abs.
  repeat split.
  - intros H. rewrite <- exp_0. apply exp_increasing. exact H.
  - intros H. rewrite <- exp_0 in H. apply exp_lt_inv. exact H.
  - intros H. rewrite <- exp_0. apply exp_increasing. exact H.
  - intros H. rewrite <- exp_0 in H. apply exp_lt_inv. exact H.
  - intros H. rewrite <- exp_0. apply exp_increasing. lra.
  - intros H. rewrite <- exp_0 in H. apply exp_lt_inv in H. lra.
  - intros H. rewrite <- exp_0. apply exp_increasing. lra.
  - intros H. rewrite <- exp_0 in H. apply exp_lt_inv in H. lra.
Qed.

(** Radial mirror fixes a finite point up to `cyl_equiv` iff `rho = 0` (`|z| = 1`). *)
Theorem cyl_rad_mirror_fixed_iff_unit_circle : forall rho theta,
  (cyl_equiv (cyl_rad_mirror (cyl_finite rho theta)) (cyl_finite rho theta) <-> rho = 0) /\
  (c_abs (cyl_decode (cyl_finite rho theta)) = 1 <-> rho = 0).
Proof.
  intros rho theta. cbn [cyl_rad_mirror cyl_equiv]. rewrite cyl_finite_abs. split.
  - split; [intros [Hr _]; lra | intros ->; repeat split; lra || reflexivity].
  - split.
    + intros He. rewrite <- (ln_exp rho), He, ln_1. reflexivity.
    + intros ->. exact exp_0.
Qed.

(** Explicit two-sided modulus bounds around the unit-circle intercept `rho = 0`:
    `exp (- |rho|) <= |z| <= exp (|rho|)` and identically for its radial mirror. *)
Theorem cyl_rad_intercept_modulus_bounds : forall rho theta,
  exp (- Rabs rho) <= c_abs (cyl_decode (cyl_finite rho theta)) /\
  c_abs (cyl_decode (cyl_finite rho theta)) <= exp (Rabs rho) /\
  exp (- Rabs rho) <= c_abs (cyl_decode (cyl_rad_mirror (cyl_finite rho theta))) /\
  c_abs (cyl_decode (cyl_rad_mirror (cyl_finite rho theta))) <= exp (Rabs rho) /\
  exp (- Rabs rho) <= 1 /\
  1 <= exp (Rabs rho).
Proof.
  intros rho theta. cbn [cyl_rad_mirror]. rewrite !cyl_finite_abs.
  assert (Hexp_le : forall x y, x <= y -> exp x <= exp y).
  { intros x y [Hlt | ->]; [left; apply exp_increasing; exact Hlt | lra]. }
  assert (Habs : - Rabs rho <= rho /\ rho <= Rabs rho).
  { unfold Rabs. destruct (Rcase_abs rho); lra. }
  assert (Hpos : 0 <= Rabs rho) by apply Rabs_pos.
  repeat split; try (rewrite <- exp_0); apply Hexp_le; lra.
Qed.

(** 6.2 Real-axis phase mirror (`theta |-> - theta`, intercept `sin theta = 0`) *)

Definition cyl_phase_mirror (v : cyl_val) : cyl_val :=
  match v with
  | cyl_zero => cyl_zero
  | cyl_finite rho theta => cyl_finite rho (- theta)
  end.

Lemma cyl_phase_mirror_invol : forall v,
  cyl_phase_mirror (cyl_phase_mirror v) = v.
Proof.
  intros [| rho theta]; simpl; [reflexivity | f_equal; ring].
Qed.

Lemma cyl_phase_mirror_preserves_equiv : forall u v,
  cyl_equiv u v <-> cyl_equiv (cyl_phase_mirror u) (cyl_phase_mirror v).
Proof.
  intros [| r1 t1] [| r2 t2]; simpl; try tauto.
  rewrite !cos_neg, !sin_neg.
  split; intros [Hr [Hc Hs]]; repeat split; lra || exact Hc.
Qed.

Theorem cyl_phase_mirror_decode_conj : forall v,
  cyl_decode (cyl_phase_mirror v) = c_conj (cyl_decode v).
Proof.
  intros [| rho theta]; simpl.
  - unfold c_conj; simpl. f_equal; ring.
  - destruct (ccx_0_1_eval rho (- theta)) as [Hre1 Him1].
    destruct (ccx_0_1_eval rho theta) as [Hre2 Him2].
    unfold c_conj; simpl. rewrite Hre1, Him1, Hre2, Him2, cos_neg, sin_neg.
    f_equal; ring.
Qed.

Theorem cyl_phase_mirror_preserves_abs : forall v,
  c_abs (cyl_decode (cyl_phase_mirror v)) = c_abs (cyl_decode v).
Proof.
  intros v. rewrite cyl_phase_mirror_decode_conj.
  destruct (cyl_decode v) as [a b].
  unfold c_abs, c_norm2, c_conj; simpl. f_equal; ring.
Qed.

Theorem cyl_phase_mirror_negates_im : forall v,
  snd (cyl_decode (cyl_phase_mirror v)) = - snd (cyl_decode v) /\
  fst (cyl_decode (cyl_phase_mirror v)) = fst (cyl_decode v).
Proof.
  intros v. rewrite cyl_phase_mirror_decode_conj.
  unfold c_conj; simpl. split; reflexivity.
Qed.

(** Phase mirror fixes a finite point up to `cyl_equiv` iff `sin theta = 0`
    (the real-axis intercept `theta = 0` mod `PI`, equivalently `Im(z) = 0`). *)
Theorem cyl_phase_mirror_fixed_iff_real_axis : forall rho theta,
  (cyl_equiv (cyl_phase_mirror (cyl_finite rho theta)) (cyl_finite rho theta) <->
     sin theta = 0) /\
  (snd (cyl_decode (cyl_finite rho theta)) = 0 <-> sin theta = 0).
Proof.
  intros rho theta. simpl. rewrite cos_neg, sin_neg.
  destruct (ccx_0_1_eval rho theta) as [_ Him]. rewrite Him.
  pose proof (exp_pos rho) as Hpos.
  split.
  - split; [intros [_ [_ Hs]]; lra | intros Hs; repeat split; lra || reflexivity].
  - split; [intros H; nra | intros ->; ring].
Qed.

Theorem cyl_phase_intercept_im_bounds : forall rho theta,
  - exp rho <= snd (cyl_decode (cyl_finite rho theta)) /\
  snd (cyl_decode (cyl_finite rho theta)) <= exp rho.
Proof.
  intros rho theta.
  pose proof (c_abs_components (cyl_decode (cyl_finite rho theta))) as [_ [Him _]].
  rewrite cyl_finite_abs in Him.
  unfold Rabs in Him. destruct (Rcase_abs (snd (cyl_decode (cyl_finite rho theta)))); lra.
Qed.

(** 6.3 Sentinel separation bound (`cyl_zero` strictly separated from finite points) *)

Lemma cyl_zero_abs :
  c_abs (cyl_decode cyl_zero) = 0.
Proof.
  unfold c_abs, c_norm2, cyl_decode; simpl.
  replace (0 * 0 + 0 * 0) with 0 by ring. exact sqrt_0.
Qed.

Theorem cyl_sentinel_separation_bound : forall rho theta,
  0 < exp rho /\
  c_abs (cyl_decode (cyl_finite rho theta)) = exp rho /\
  c_abs (cyl_decode cyl_zero) < c_abs (cyl_decode (cyl_finite rho theta)).
Proof.
  intros rho theta.
  rewrite cyl_zero_abs, cyl_finite_abs.
  pose proof (exp_pos rho). repeat split; assumption || reflexivity.
Qed.

Theorem cyl_mirrors_preserve_sentinel_separation : forall rho theta,
  cyl_rad_mirror cyl_zero = cyl_zero /\
  cyl_phase_mirror cyl_zero = cyl_zero /\
  0 < c_abs (cyl_decode (cyl_rad_mirror (cyl_finite rho theta))) /\
  0 < c_abs (cyl_decode (cyl_phase_mirror (cyl_finite rho theta))) /\
  ~ cyl_equiv (cyl_rad_mirror (cyl_finite rho theta)) cyl_zero /\
  ~ cyl_equiv (cyl_phase_mirror (cyl_finite rho theta)) cyl_zero.
Proof.
  intros rho theta. cbn [cyl_rad_mirror cyl_phase_mirror cyl_equiv]. rewrite !cyl_finite_abs.
  pose proof (exp_pos (- rho)). pose proof (exp_pos rho).
  repeat split; try assumption; intros [].
Qed.

(** 6.4 Rebased cylinder (`rcyl_cont`) intercept invariance & mirror distinctness *)

Definition rcyl_cont_equiv (p q : rcyl_cont) : Prop :=
  cyl_equiv (rcyl_to_e p) (rcyl_to_e q).

Theorem rcyl_cont_unit_intercept_invariant : forall p q r1 t1 r2 t2,
  rc_val p = cyl_finite r1 t1 ->
  rc_val q = cyl_finite r2 t2 ->
  rcyl_cont_equiv p q ->
  (rc_lnB p * r1 = 0 <-> rc_lnB q * r2 = 0) /\
  (r1 = 0 <-> r2 = 0) /\
  (c_abs (cyl_decode (rcyl_to_e p)) = 1 <-> rc_lnB p * r1 = 0).
Proof.
  intros [vp lnBp HlnBp] [vq lnBq HlnBq] r1 t1 r2 t2 Hp Hq Heq.
  unfold rcyl_cont_equiv, rcyl_to_e in *; simpl in *.
  rewrite Hp, Hq in *. simpl in Heq. destruct Heq as [Hr _].
  repeat split.
  - intros H. lra.
  - intros H. lra.
  - intros ->. nra.
  - intros ->. nra.
  - intros Habs. rewrite cyl_finite_abs in Habs.
    rewrite <- (ln_exp (lnBp * r1)), Habs, ln_1. reflexivity.
  - intros H0. rewrite cyl_finite_abs, H0. exact exp_0.
Qed.

Theorem rcyl_transport_preserves_intercepts : forall p r t lnB' H',
  rc_val p = cyl_finite r t ->
  (rc_lnB (rcyl_transport p lnB' H') * ((rc_lnB p / lnB') * r) = 0 <->
     rc_lnB p * r = 0) /\
  c_abs (cyl_decode (rcyl_to_e (rcyl_transport p lnB' H'))) =
    c_abs (cyl_decode (rcyl_to_e p)).
Proof.
  intros [vp lnBp HlnBp] r t lnB' H' Hp.
  unfold rcyl_transport, rcyl_to_e; simpl in *. rewrite Hp.
  rewrite !cyl_finite_abs.
  assert (Hmul : lnB' * (lnBp / lnB' * r) = lnBp * r) by (field; lra).
  split; [rewrite Hmul; reflexivity | rewrite Hmul; reflexivity].
Qed.

Lemma cyl_mirrors_commute : forall v,
  cyl_rad_mirror (cyl_phase_mirror v) = cyl_phase_mirror (cyl_rad_mirror v).
Proof.
  intros [| rho theta]; simpl; reflexivity.
Qed.

Theorem cyl_mirrors_compose_inv : forall rho theta,
  cyl_decode (cyl_rad_mirror (cyl_phase_mirror (cyl_finite rho theta))) =
    c_inv (cyl_decode (cyl_finite rho theta)).
Proof.
  intros rho theta. simpl.
  unfold c_inv, c_norm2; simpl.
  rewrite ccx_0_1_norm2.
  destruct (ccx_0_1_eval (- rho) (- theta)) as [Hre1 Him1].
  destruct (ccx_0_1_eval rho theta) as [Hre2 Him2].
  rewrite Hre1, Him1, Hre2, Him2, cos_neg, sin_neg, exp_Ropp.
  pose proof (exp_pos rho) as Hpos.
  f_equal; field; lra.
Qed.

(** Radial mirror (`rho |-> -rho`) and phase mirror (`theta |-> -theta`) act on
    orthogonal coordinates with distinct fixed loci (`rho = 0` vs `sin theta = 0`),
    intersecting exactly at the real unit-circle intercepts (`rho = 0 /\ sin theta = 0`). *)
Theorem cyl_mirrors_orthogonal_distinct_loci :
  (exists v, cyl_equiv (cyl_rad_mirror v) v /\ ~ cyl_equiv (cyl_phase_mirror v) v) /\
  (exists v, cyl_equiv (cyl_phase_mirror v) v /\ ~ cyl_equiv (cyl_rad_mirror v) v) /\
  (forall rho theta,
     (cyl_equiv (cyl_rad_mirror (cyl_finite rho theta)) (cyl_finite rho theta) /\
      cyl_equiv (cyl_phase_mirror (cyl_finite rho theta)) (cyl_finite rho theta)) <->
     (rho = 0 /\ sin theta = 0)).
Proof.
  split; [| split].
  - exists (cyl_finite 0 (PI / 2)). split.
    + apply (proj2 (proj1 (cyl_rad_mirror_fixed_iff_unit_circle 0 (PI / 2)))). reflexivity.
    + intros Hfix. apply (proj1 (proj1 (cyl_phase_mirror_fixed_iff_real_axis 0 (PI / 2)))) in Hfix.
      rewrite sin_PI2 in Hfix. lra.
  - exists (cyl_finite 1 0). split.
    + apply (proj2 (proj1 (cyl_phase_mirror_fixed_iff_real_axis 1 0))). exact sin_0.
    + intros Hfix. apply (proj1 (proj1 (cyl_rad_mirror_fixed_iff_unit_circle 1 0))) in Hfix.
      lra.
  - intros r t. split.
    + intros [Hrad Hph]. split.
      * apply (proj1 (proj1 (cyl_rad_mirror_fixed_iff_unit_circle r t))). exact Hrad.
      * apply (proj1 (proj1 (cyl_phase_mirror_fixed_iff_real_axis r t))). exact Hph.
    + intros [Hr Hs]. split.
      * apply (proj2 (proj1 (cyl_rad_mirror_fixed_iff_unit_circle r t))). exact Hr.
      * apply (proj2 (proj1 (cyl_phase_mirror_fixed_iff_real_axis r t))). exact Hs.
Qed.
