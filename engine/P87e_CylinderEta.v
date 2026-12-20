(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87e_CylinderEta.v — Critical-Strip Dirichlet Eta on the SBP Cylinder
    (`P00R_CylinderEquivalence`), Klein Four-Group Flips, and Mirror Confinement
    (P87 composed analysis series).

    Note: `P87e_CylinderEta` is NOT a new cylinder; it maps critical-strip
    `eta_partial` onto the universal SBP cylinder (`P00R_CylinderEquivalence.cyl_val`):
      1. Strip-cylinder chart `cyl_to_strip rho theta := (rho + u_sign_mirror, theta)`
         with exact Klein four-group intertwining (`c_conj`, `s_mirror`, `u_not_sign`).
      2. Cylinder zero-sentinel symmetry (`cyl_eta_zero_rad_flip`,
         `cyl_eta_zero_full_flip`, `cyl_eta_zero_ang_flip`) and uniqueness via
         `P00R_CylinderEquivalence.cyl_equiv_iff_decode_eq`.
      3. Cylinder mirror confinement (`cyl_mirror_confinement`).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Reals Lra Rseries SeqProp.
From SBP Require Import N05_ContinuousLine N07_ComplexLine
                        P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P87c_PsiEtaModular P87d_EtaZeroMirror.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CYLINDER CHART OF THE CRITICAL STRIP & KLEIN FOUR-GROUP FLIPS          *)
(** ========================================================================= *)

Definition cyl_to_strip (rho theta : R) : C :=
  (rho + u_sign_mirror, theta).

Definition strip_to_cyl (s : C) : R * R :=
  (fst s - u_sign_mirror, snd s).

Lemma cyl_to_strip_strip_to_cyl : forall s,
  cyl_to_strip (fst (strip_to_cyl s)) (snd (strip_to_cyl s)) = s.
Proof.
  intros [sg t]. unfold cyl_to_strip, strip_to_cyl; cbn [fst snd]. f_equal; ring.
Qed.

Lemma strip_to_cyl_cyl_to_strip : forall rho theta,
  strip_to_cyl (cyl_to_strip rho theta) = (rho, theta).
Proof.
  intros rho theta. unfold cyl_to_strip, strip_to_cyl; cbn [fst snd]. f_equal; ring.
Qed.

Lemma cyl_in_strip_iff : forall rho theta,
  - (1 / 2) < rho < 1 / 2 <-> in_critical_strip (cyl_to_strip rho theta).
Proof.
  intros rho theta. unfold in_critical_strip, cyl_to_strip, u_sign_mirror; cbn [fst snd].
  split; intros [H1 H2]; split; lra.
Qed.

Theorem cyl_to_strip_ang_flip : forall rho theta,
  cyl_to_strip rho (- theta) = c_conj (cyl_to_strip rho theta).
Proof.
  intros rho theta. unfold cyl_to_strip, c_conj; cbn [fst snd]. reflexivity.
Qed.

Theorem cyl_to_strip_full_flip : forall rho theta,
  cyl_to_strip (- rho) (- theta) = s_mirror (cyl_to_strip rho theta).
Proof.
  intros rho theta. unfold cyl_to_strip, s_mirror, u_not_sign, u_sign_mirror; cbn [fst snd].
  f_equal; lra.
Qed.

Theorem cyl_to_strip_rad_flip : forall rho theta,
  cyl_to_strip (- rho) theta =
    (u_not_sign (fst (cyl_to_strip rho theta)), snd (cyl_to_strip rho theta)).
Proof.
  intros rho theta. unfold cyl_to_strip, u_not_sign, u_sign_mirror; cbn [fst snd].
  f_equal; lra.
Qed.

(** ========================================================================= *)
(** 2. CYLINDER ZERO-SENTINEL SYMMETRY, UNIQUENESS & MIRROR CONFINEMENT       *)
(** ========================================================================= *)

Definition cyl_eta_has_val (rho theta : R) (v : cyl_val) : Prop :=
  c_lim (eta_partial (cyl_to_strip rho theta)) (cyl_decode v).

(** By `P00R_CylinderEquivalence.cyl_equiv_iff_decode_eq`, two cylinder values
    of `eta` at the same point are equal iff their cylinders are equivalent. *)
Theorem cyl_eta_val_unique : forall rho theta u v,
  cyl_eta_has_val rho theta u ->
  cyl_eta_has_val rho theta v ->
  cyl_equiv u v.
Proof.
  intros rho theta u v [Hur Hui] [Hvr Hvi].
  apply (proj2 (cyl_equiv_iff_decode_eq u v)).
  destruct (cyl_decode u) as [a1 b1], (cyl_decode v) as [a2 b2]; cbn [fst snd] in *.
  f_equal; [exact (UL_sequence _ _ _ Hur Hvr) | exact (UL_sequence _ _ _ Hui Hvi)].
Qed.

Lemma cyl_eta_zero_iff : forall rho theta,
  cyl_eta_has_val rho theta cyl_zero <->
    (exists E : C, c_lim (eta_partial (cyl_to_strip rho theta)) E /\ c_is_zero E).
Proof.
  intros rho theta. unfold cyl_eta_has_val, cyl_decode, c_is_zero, c_zero. split.
  - intros H. exists (0, 0). split; [exact H | reflexivity].
  - intros [E [HE HE0]]. subst E. exact HE.
Qed.

Theorem cyl_eta_zero_rad_flip : forall rho theta,
  - (1 / 2) < rho < 1 / 2 ->
  (cyl_eta_has_val rho theta cyl_zero <-> cyl_eta_has_val (- rho) theta cyl_zero).
Proof.
  intros rho theta Hrho.
  rewrite !cyl_eta_zero_iff, cyl_to_strip_rad_flip.
  unfold cyl_to_strip, u_sign_mirror in *; cbn [fst snd].
  apply eta_zero_mirror_iff. lra.
Qed.

Theorem cyl_eta_zero_full_flip : forall rho theta,
  - (1 / 2) < rho < 1 / 2 ->
  (cyl_eta_has_val rho theta cyl_zero <-> cyl_eta_has_val (- rho) (- theta) cyl_zero).
Proof.
  intros rho theta Hrho.
  rewrite !cyl_eta_zero_iff, cyl_to_strip_full_flip.
  apply eta_zero_s_mirror_iff.
  unfold cyl_to_strip, u_sign_mirror; cbn [fst]; lra.
Qed.

Theorem cyl_eta_zero_ang_flip : forall rho theta,
  cyl_eta_has_val rho theta cyl_zero <-> cyl_eta_has_val rho (- theta) cyl_zero.
Proof.
  intros rho theta. rewrite !cyl_eta_zero_iff, cyl_to_strip_ang_flip. split.
  - apply eta_zero_conj_dir.
  - intros H. apply eta_zero_conj_dir in H.
    replace (c_conj (c_conj (cyl_to_strip rho theta))) with (cyl_to_strip rho theta) in H
      by (unfold cyl_to_strip, c_conj; cbn [fst snd]; f_equal; ring).
    exact H.
Qed.

(** Cylinder Mirror Confinement: if the right exterior shell `0 < rho < 1/2`
    avoids `cyl_zero`, then every critical-strip zero lies on `rho = 0`. *)
Theorem cyl_mirror_confinement :
  (forall rho theta, 0 < rho < 1 / 2 -> ~ cyl_eta_has_val rho theta cyl_zero) ->
  forall rho theta, - (1 / 2) < rho < 1 / 2 ->
    cyl_eta_has_val rho theta cyl_zero -> rho = 0.
Proof.
  intros Hno_right rho theta Hrho Hz.
  destruct (Rtotal_order rho 0) as [Hlt | [Heq | Hgt]].
  - exfalso.
    apply (Hno_right (- rho) theta ltac:(lra)).
    apply (proj1 (cyl_eta_zero_rad_flip rho theta Hrho)); exact Hz.
  - exact Heq.
  - exfalso. exact (Hno_right rho theta ltac:(lra) Hz).
Qed.
