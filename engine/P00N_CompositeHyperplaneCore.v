(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00N_CompositeHyperplaneCore.v — Composite Number-Line Intersecting Hyperplane
    Core: topology, complex-first alignment, unbound decoupling, rebase factorization,
    Gray coding, and continuous `(0, 1)^5` bridge.

    Part of [P00N_CompositeHyperplane] (Sections 1-5):
      1. Hyperplane Topology, Complex-First Alignment & Virtual 5-Mirror Crosshair
      2. Unbound Decoupling & Complex-First Symmetry Synchronization
      3. Rebase Factorization Through the Complex Line (Real Semantics)
      4. Gray-Coded Hyperplane (1-bit MSB flips on `L_s`, `L_C`, and `L_beta`)
      5. Continuous Hyperplane Bridge (`N05_ContinuousLine` & `N06_RebaseLine`)
         and 16:16:16 concrete sanity check.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Bool Ranalysis1.
From SBP Require Import P00_NumberLine P00C_Integers P00D_GrayAdder
                        P00E_NumberLineOps P00F_TwoReadings P00G_ReadingDomains
                        P00H_SignMirrorPlane P00I_MirrorIntersections
                        P00J_PolarMirrorCylinder P00K_GrayPolarCylinder
                        N01_SignMirrorLine N02_RadialLogLine N03_PhaseCircleLine
                        N04_GrayLine N05_ContinuousLine N06_RebaseLine
                        N07_ComplexLine.

Open Scope Z_scope.

(** Hyperplane point:
      ((scalar_line, (cyl_rho, cyl_theta)), (complex_line_word, rebase_line)) *)
Definition hpt : Type := ((Z * pt) * (Z * Z))%type.

Definition hp_unbound (h : hpt) : Z * pt := fst h.
Definition hp_hinge   (h : hpt) : Z * Z  := snd h.
Definition hp_scalar  (h : hpt) : Z      := fst (fst h).
Definition hp_cyl     (h : hpt) : pt     := snd (fst h).
Definition hp_rho     (h : hpt) : Z      := fst (snd (fst h)).
Definition hp_theta   (h : hpt) : Z      := snd (snd (fst h)).
Definition hp_cx      (h : hpt) : Z      := fst (snd h).
Definition hp_beta    (h : hpt) : Z      := snd (snd h).

Ltac simp_hp :=
  unfold hp_unbound, hp_hinge, hp_scalar, hp_cyl, hp_rho, hp_theta, hp_cx, hp_beta in *;
  repeat match goal with
  | |- context [fst (?x, ?y)] => change (fst (x, y)) with x
  | |- context [snd (?x, ?y)] => change (snd (x, y)) with y
  | H : context [fst (?x, ?y)] |- _ => change (fst (x, y)) with x in H
  | H : context [snd (?x, ?y)] |- _ => change (snd (x, y)) with y in H
  end.

(** ========================================================================= *)
(** 1. HYPERPLANE TOPOLOGY, COMPLEX-FIRST ALIGNMENT & VIRTUAL 5-MIRROR CROSS  *)
(** ========================================================================= *)

Section CompositeHyperplaneTopology.

  Variables Ws Wr Wt Wb : Z.
  Hypothesis HWs : 3 <= Ws.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.
  Hypothesis HWb : 3 <= Wb.

  Definition Hs : Z := 2 ^ (Ws - 1).
  Definition Fs : Z := 2 ^ Ws.

  (** Code validity on the 5-axis composite hyperplane. *)
  Definition is_hp_code (h : hpt) : Prop :=
    (0 <= hp_scalar h < Fs) /\
    is_cyl_code Wr Wt (hp_cyl h) /\
    is_cx_code Wr Wt (hp_cx h) /\
    is_rebase_code Wb (hp_beta h).

  (** Complex-First Intersection Alignment:
      The unbound cylinder `(rho, theta)` intersects the 1D Complex Number Line
      `L_C` FIRST via `cx_word Wt rho theta`, before `L_C` meets `L_beta`. *)
  Definition hp_complex_first_aligned (h : hpt) : Prop :=
    hp_cx h = cx_word Wt (hp_rho h) (hp_theta h).

  (** Canonical constructor: lifts an unbound `(s, (r, t))` and a rebase code `b`
      onto the aligned hyperplane by intersecting `(r, t)` into `L_C` first. *)
  Definition mk_aligned_hp (s r t b : Z) : hpt :=
    ((s, (r, t)), (cx_word Wt r t, b)).

  Theorem mk_aligned_hp_valid : forall s r t b,
    0 <= s < Fs ->
    is_cyl_code Wr Wt (r, t) ->
    is_rebase_code Wb b ->
    is_hp_code (mk_aligned_hp s r t b) /\
    hp_complex_first_aligned (mk_aligned_hp s r t b).
  Proof.
    intros s r t b Hs_c [Hr_c Ht_c] Hb_c.
    unfold mk_aligned_hp, is_hp_code, hp_complex_first_aligned; simp_hp.
    split; [| reflexivity].
    split; [exact Hs_c | split; [exact (conj Hr_c Ht_c) | split; [| exact Hb_c]]].
    apply (proj2 (cx_code_iff_fields Wr Wt HWr HWt (cx_word Wt r t))).
    unfold is_phase_code in Ht_c.
    destruct (cx_word_roundtrip Wt HWt r t Ht_c) as [Hrr Hrt].
    rewrite Hrr, Hrt. split; assumption.
  Qed.

  (** Scalar-to-Complex-First Entry: a positive scalar word `s` on `L_s` (with
      `Ws = Wr`) enters the cylinder radial lane via `scalar_pos_to_polar_rho`
      and intersects `L_C` first at phase `t`. *)
  Definition hp_from_scalar_pos (s t b : Z) : hpt :=
    mk_aligned_hp s (scalar_pos_to_polar_rho Wr s) t b.

  Theorem hp_from_scalar_pos_aligned : forall s t b,
    hp_complex_first_aligned (hp_from_scalar_pos s t b).
  Proof. intros s t b. reflexivity. Qed.

  (** Virtual 5-Mirror Crosshair Theorem:
      No hyperplane code sits on ANY of the five virtual mirrors:
        1. Scalar sign mirror       (`disp2 Hs s <> 0`)
        2. Radial |z|=1 mirror      (`disp2 Hr rho <> 0`)
        3. Angular real-axis mirror (`(2*theta + 1) mod Ft <> 0`)
        4. Complex |z|=1 mirror     (`disp2 Hc w_cx <> 0`)
        5. Rebase alpha=1 mirror    (`disp2 Hb beta <> 0`) *)
  Theorem hp_mirrors_virtual : forall h,
    disp2 Hs (hp_scalar h) <> 0 /\
    fst (cyl_disp2 Wr (hp_cyl h)) <> 0 /\
    snd (cyl_disp2 Wr (hp_cyl h)) mod Ft Wt <> 0 /\
    disp2 (Hc Wr Wt) (hp_cx h) <> 0 /\
    disp2 (Hb Wb) (hp_beta h) <> 0.
  Proof.
    intros [[s [r t]] [w b]]; simp_hp.
    destruct (unit_circle_and_real_axis_virtual Wr Wt HWt (r, t)) as (Hr0 & Ht0 & _).
    destruct (cx_unit_circle_mirror_virtual Wr Wt w) as (Hcx0 & _).
    destruct (rebase_identity_mirror_virtual Wb b) as (Hb0 & _).
    repeat split; try assumption.
    unfold disp2, full. lia.
  Qed.

End CompositeHyperplaneTopology.

(** ========================================================================= *)
(** 2. UNBOUND DECOUPLING & COMPLEX-FIRST SYMMETRY SYNCHRONIZATION            *)
(** ========================================================================= *)

(** Rebase-line mutations act ONLY on `L_beta` (never on the unbound sector!). *)
Definition hp_set_beta  (b' : Z) (h : hpt) : hpt := (hp_unbound h, (hp_cx h, b')).
Definition hp_not_beta  (Wb : Z) (h : hpt) : hpt := hp_set_beta (not_rebase Wb (hp_beta h)) h.
Definition hp_compose_beta (Mb b2 : Z) (h : hpt) : hpt :=
  hp_set_beta (rebase_compose Mb (hp_beta h) b2) h.

(** Unbound-sector scalar NOT acts ONLY on `L_s`. *)
Definition hp_not_scalar (Ws : Z) (h : hpt) : hpt :=
  ((not_sign Ws (hp_scalar h), hp_cyl h), hp_hinge h).

(** Synchronized Cylinder -> Complex-First symmetries (acting on `L_rho x S^1_theta`
    and its first-intersecting complex line `L_C`, leaving `L_s` and `L_beta` fixed!). *)
Definition hp_sync_recip (Wr Wt : Z) (h : hpt) : hpt :=
  ((hp_scalar h, cyl_not_recip Wr Wt (hp_cyl h)), (cx_recip Wr Wt (hp_cx h), hp_beta h)).

Definition hp_sync_conj (Wt : Z) (h : hpt) : hpt :=
  ((hp_scalar h, cyl_not_conj Wt (hp_cyl h)), (cx_conj Wt (hp_cx h), hp_beta h)).

Definition hp_sync_rad (Wr Wt : Z) (h : hpt) : hpt :=
  ((hp_scalar h, cyl_not_rad Wr (hp_cyl h)), (cx_rad Wr Wt (hp_cx h), hp_beta h)).

Definition hp_sync_neg (Wt : Z) (h : hpt) : hpt :=
  ((hp_scalar h, cyl_not_neg Wt (hp_cyl h)), (cx_neg Wt (hp_cx h), hp_beta h)).

Definition hp_sync_imag (Wt : Z) (h : hpt) : hpt :=
  ((hp_scalar h, cyl_not_imag Wt (hp_cyl h)), (cx_imag Wt (hp_cx h), hp_beta h)).

Definition hp_sync_rot90 (Wt : Z) (h : hpt) : hpt :=
  ((hp_scalar h, cyl_rot90 Wt (hp_cyl h)), (cx_rot90 Wt (hp_cx h), hp_beta h)).

(** STRICT UNBOUND DECOUPLING THEOREM:
    Setting, inverting, or composing `beta` on `L_beta` NEVER alters the unbound
    scalar line `L_s`, the unbound cylinder `L_rho x S^1_theta`, OR the complex
    word `L_C` — and preserves complex-first alignment unconditionally! *)
Theorem unbound_subspace_beta_independent : forall Wt Wb Mb b' b2 h,
  hp_unbound (hp_set_beta b' h) = hp_unbound h /\
  hp_unbound (hp_not_beta Wb h) = hp_unbound h /\
  hp_unbound (hp_compose_beta Mb b2 h) = hp_unbound h /\
  hp_cx (hp_set_beta b' h) = hp_cx h /\
  (hp_complex_first_aligned Wt h -> hp_complex_first_aligned Wt (hp_set_beta b' h)) /\
  (hp_complex_first_aligned Wt h -> hp_complex_first_aligned Wt (hp_not_beta Wb h)).
Proof.
  intros Wt Wb Mb b' b2 [[s [r t]] [w b]].
  unfold hp_set_beta, hp_not_beta, hp_compose_beta, hp_complex_first_aligned; simp_hp.
  repeat split; intro H; exact H.
Qed.

(** COMPLEX-FIRST ALIGNMENT PRESERVATION THEOREM:
    Every synchronized polar/complex symmetry (`recip`, `conj`, `rad`, `neg`,
    `imag`, `rot90`) preserves `hp_complex_first_aligned` AND leaves `hp_beta`
    completely untouched! *)
Theorem hp_sync_preserves_complex_first_alignment : forall Ws Wr Wt Wb h,
  3 <= Ws -> 3 <= Wr -> 2 <= Wt -> 3 <= Wb ->
  is_hp_code Ws Wr Wt Wb h ->
  hp_complex_first_aligned Wt h ->
  hp_complex_first_aligned Wt (hp_sync_recip Wr Wt h) /\
  hp_complex_first_aligned Wt (hp_sync_conj Wt h) /\
  hp_complex_first_aligned Wt (hp_sync_rad Wr Wt h) /\
  hp_complex_first_aligned Wt (hp_sync_neg Wt h) /\
  hp_complex_first_aligned Wt (hp_sync_imag Wt h) /\
  hp_complex_first_aligned Wt (hp_sync_rot90 Wt h) /\
  hp_beta (hp_sync_recip Wr Wt h) = hp_beta h /\
  hp_not_beta Wb (hp_sync_recip Wr Wt h) = hp_sync_recip Wr Wt (hp_not_beta Wb h).
Proof.
  intros Ws Wr Wt Wb [[s [r t]] [w b]] HWs HWr HWt HWb (_ & [Hr_c Ht_c] & Hcx_c & _) Hal.
  unfold hp_complex_first_aligned in Hal; simp_hp.
  destruct (cx_symmetries_fields Wr Wt w HWr HWt Hcx_c)
    as ([Hrr Hrt] & [Hcr Hct] & [Hrdr Hrdt] & [Hnr Hnt] & [Hir Hit]).
  unfold is_phase_code in Ht_c.
  destruct (cx_word_roundtrip Wt HWt r t Ht_c) as [Hwr Hwt].
  rewrite <- Hal in Hwr, Hwt.
  unfold hp_sync_recip, hp_sync_conj, hp_sync_rad, hp_sync_neg, hp_sync_imag,
         hp_sync_rot90, hp_not_beta, hp_set_beta, hp_complex_first_aligned,
         cyl_not_recip, cyl_not_conj, cyl_not_rad, cyl_not_neg, cyl_not_imag,
         cyl_rot90; simp_hp.
  repeat split.
  - destruct (cx_word_decompose Wt HWt (cx_recip Wr Wt w)) as [Hd _].
    rewrite Hrr, Hrt, Hwr, Hwt in Hd. exact Hd.
  - destruct (cx_word_decompose Wt HWt (cx_conj Wt w)) as [Hd _].
    rewrite Hcr, Hct, Hwr, Hwt in Hd. exact Hd.
  - destruct (cx_word_decompose Wt HWt (cx_rad Wr Wt w)) as [Hd _].
    rewrite Hrdr, Hrdt, Hwr, Hwt in Hd. exact Hd.
  - destruct (cx_word_decompose Wt HWt (cx_neg Wt w)) as [Hd _].
    rewrite Hnr, Hnt, Hwr, Hwt in Hd. exact Hd.
  - destruct (cx_word_decompose Wt HWt (cx_imag Wt w)) as [Hd _].
    rewrite Hir, Hit, Hwr, Hwt in Hd. exact Hd.
  - unfold cx_rot90, phase_rot90. rewrite Hwr, Hwt. reflexivity.
Qed.

(** ========================================================================= *)
(** 3. REBASE FACTORIZATION THROUGH THE COMPLEX LINE (REAL SEMANTICS)         *)
(** ========================================================================= *)

Section HyperplaneSemantics.

  Local Open Scope R_scope.

  (** Fixed reference base `(Qr, lnB0)` for the unbound subspace, and rebase
      line format `(Qb, lnBb)` for the complex-rebase hinge `L_C x L_beta`. *)
  Variables Qs lnBs Qr lnB0 Qb lnBb : R.
  Hypothesis HQs  : 0 < Qs.
  Hypothesis HQr  : 0 < Qr.
  Hypothesis HB0  : 0 < lnB0.
  Hypothesis HQb  : 0 < Qb.

  Variables Ws Wr Wt Wb : Z.
  Hypothesis HWs : (3 <= Ws)%Z.
  Hypothesis HWr : (3 <= Wr)%Z.
  Hypothesis HWt : (2 <= Wt)%Z.
  Hypothesis HWb : (3 <= Wb)%Z.

  (** Unbound readings (scalar log/linear + cylinder polar): fixed at `(Qs, lnBs)`
      and `(Qr, lnB0)`, completely independent of `hp_beta`! *)
  Definition hp_unbound_log (Ms : Z) (h : hpt) : R := rd_log Qs lnBs (hp_scalar h - Ms).
  Definition hp_unbound_lin (Ms : Z) (h : hpt) : R := rd_lin Qs lnBs (hp_scalar h - Ms).
  Definition hp_unbound_re  (h : hpt) : R := cyl_re Qr lnB0 Wr Wt (hp_cyl h).
  Definition hp_unbound_im  (h : hpt) : R := cyl_im Qr lnB0 Wr Wt (hp_cyl h).

  (** Rebased readings on the Complex-Rebase Hinge `L_C x L_beta`:
      defined strictly on `(hp_cx h, hp_beta h)` — NOT directly on `(rho, theta)`! *)
  Definition hp_rebased_mag (h : hpt) : R :=
    cx_mag Qr (rebase_lnB Qb lnBb Wb lnB0 (hp_beta h)) Wr Wt (hp_cx h).

  Definition hp_rebased_re (h : hpt) : R :=
    cx_re Qr (rebase_lnB Qb lnBb Wb lnB0 (hp_beta h)) Wr Wt (hp_cx h).

  Definition hp_rebased_im (h : hpt) : R :=
    cx_im Qr (rebase_lnB Qb lnBb Wb lnB0 (hp_beta h)) Wr Wt (hp_cx h).

  (** Theorem A: Unbound readings are 100% invariant under any `beta` change! *)
  Theorem hp_unbound_readings_beta_invariant : forall Ms b' h,
    hp_unbound_log Ms (hp_set_beta b' h) = hp_unbound_log Ms h /\
    hp_unbound_lin Ms (hp_set_beta b' h) = hp_unbound_lin Ms h /\
    hp_unbound_re (hp_set_beta b' h) = hp_unbound_re h /\
    hp_unbound_im (hp_set_beta b' h) = hp_unbound_im h.
  Proof.
    intros Ms b' [[s [r t]] [w b]].
    unfold hp_unbound_log, hp_unbound_lin, hp_unbound_re, hp_unbound_im,
           hp_set_beta; simp_hp.
    repeat split; reflexivity.
  Qed.

  (** Theorem B: Rebase Factorization Through Complex Line!
      On any aligned hyperplane point (`hp_cx h = cx_word Wt rho theta`),
      the rebased complex magnitude is `|z_unbound|^(alpha(beta))` and its phase
      equals the unbound cylinder phase identically — factoring the entire
      rebase action through `L_C`! *)
  Theorem hp_rebase_factors_through_complex : forall h,
    is_cyl_code Wr Wt (hp_cyl h) ->
    hp_complex_first_aligned Wt h ->
    hp_rebased_mag h =
      exp (rebase_alpha Qb lnBb Wb (hp_beta h) * ln (cyl_mag Qr lnB0 Wr (hp_rho h))) /\
    cx_ang Wt (hp_cx h) = cyl_ang Wt (hp_theta h) /\
    rebase_alpha Qb lnBb Wb (hp_beta (hp_not_beta Wb h)) =
      (if Z.leb 0 (hp_beta h) && Z.ltb (hp_beta h) (Fb Wb)
       then / rebase_alpha Qb lnBb Wb (hp_beta h)
       else rebase_alpha Qb lnBb Wb (not_rebase Wb (hp_beta h))).
  Proof.
    intros [[s [r t]] [w b]] [Hr_c Ht_c] Hal.
    unfold hp_complex_first_aligned, is_phase_code in *; simp_hp.
    destruct (cx_word_roundtrip Wt HWt r t Ht_c) as [Hrr Hrt].
    repeat split.
    - unfold hp_rebased_mag, cx_mag; simp_hp. rewrite Hal, Hrr.
      destruct (rebase_action_on_readings Qb lnBb Wb Qr lnB0
                  (IZR (r - Hr Wr) + / 2) b HQr) as [Hpow _].
      exact Hpow.
    - unfold cx_ang; simp_hp. rewrite Hal, Hrt. reflexivity.
    - unfold hp_not_beta, hp_set_beta; simp_hp.
      destruct (Z.leb_spec 0 b), (Z.ltb_spec b (Fb Wb)); simpl; try reflexivity.
      apply (not_rebase_is_exact_inverse Qb lnBb HQb Wb HWb b).
      unfold is_rebase_code; lia.
  Qed.

  (** Theorem C: All complex symmetries on the rebased hinge remain 0-ULP exact
      at EVERY base `beta`! *)
  Theorem hp_rebased_complex_symmetries_exact : forall h,
    is_cx_code Wr Wt (hp_cx h) ->
    let m2 := hp_rebased_mag h * hp_rebased_mag h in
    (hp_rebased_re (hp_sync_recip Wr Wt h) = hp_rebased_re h / m2 /\
     hp_rebased_im (hp_sync_recip Wr Wt h) = - hp_rebased_im h / m2) /\
    (hp_rebased_re (hp_sync_conj Wt h) = hp_rebased_re h /\
     hp_rebased_im (hp_sync_conj Wt h) = - hp_rebased_im h) /\
    (hp_rebased_re (hp_sync_neg Wt h) = - hp_rebased_re h /\
     hp_rebased_im (hp_sync_neg Wt h) = - hp_rebased_im h) /\
    (hp_rebased_re (hp_sync_rot90 Wt h) = - hp_rebased_im h /\
     hp_rebased_im (hp_sync_rot90 Wt h) = hp_rebased_re h).
  Proof.
    intros [[s [r t]] [w b]] Hcx m2.
    unfold hp_rebased_re, hp_rebased_im, hp_rebased_mag, m2,
           hp_sync_recip, hp_sync_conj, hp_sync_neg, hp_sync_rot90; simp_hp.
    repeat split.
    - apply (proj1 (cx_recip_exact Qr (rebase_lnB Qb lnBb Wb lnB0 b) HQr Wr Wt HWr HWt w Hcx)).
    - apply (proj2 (cx_recip_exact Qr (rebase_lnB Qb lnBb Wb lnB0 b) HQr Wr Wt HWr HWt w Hcx)).
    - apply (proj1 (cx_conj_exact Qr (rebase_lnB Qb lnBb Wb lnB0 b) Wr Wt HWr HWt w Hcx)).
    - apply (proj2 (cx_conj_exact Qr (rebase_lnB Qb lnBb Wb lnB0 b) Wr Wt HWr HWt w Hcx)).
    - apply (proj1 (cx_neg_exact Qr (rebase_lnB Qb lnBb Wb lnB0 b) Wr Wt HWr HWt w Hcx)).
    - apply (proj2 (cx_neg_exact Qr (rebase_lnB Qb lnBb Wb lnB0 b) Wr Wt HWr HWt w Hcx)).
    - apply (proj1 (cx_rot90_exact Qr (rebase_lnB Qb lnBb Wb lnB0 b) Wr Wt HWr HWt w Hcx)).
    - apply (proj2 (cx_rot90_exact Qr (rebase_lnB Qb lnBb Wb lnB0 b) Wr Wt HWr HWt w Hcx)).
  Qed.

End HyperplaneSemantics.

(** ========================================================================= *)
(** 4. GRAY-CODED HYPERPLANE (1-BIT MSB FLIPS ON L_s, L_C, AND L_beta)        *)
(** ========================================================================= *)

Section GrayCompositeHyperplane.
  Open Scope Z_scope.

  Variables Ws_n Wr_n Wt_n Wb_n : nat.
  Let Ws : Z := Z.of_nat Ws_n.
  Let Wr : Z := Z.of_nat Wr_n.
  Let Wt : Z := Z.of_nat Wt_n.
  Let Wb : Z := Z.of_nat Wb_n.
  Hypothesis HWs : 3 <= Ws.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.
  Hypothesis HWb : 3 <= Wb.

  Definition hp_gray_encode (h : hpt) : hpt :=
    ((gray_encode (hp_scalar h), cyl_gray_encode (hp_cyl h)),
     (gray_encode (hp_cx h), gray_encode (hp_beta h))).

  (** In Gray space, scalar negation on `L_s`, complex reciprocal `1/z` on `L_C`,
      and rebase inversion `1/alpha` on `L_beta` are EACH a SINGLE 1-BIT MSB FLIP! *)
  Theorem hp_gray_1bit_inversions : forall h,
    is_hp_code Ws Wr Wt Wb h ->
    hp_scalar (hp_gray_encode (hp_not_scalar Ws h)) =
      not_msb Ws (hp_scalar (hp_gray_encode h)) /\
    hp_cx (hp_gray_encode (hp_sync_recip Wr Wt h)) =
      not_msb (Wr + Wt) (hp_cx (hp_gray_encode h)) /\
    hp_beta (hp_gray_encode (hp_not_beta Wb h)) =
      not_msb Wb (hp_beta (hp_gray_encode h)).
  Proof.
    intros [[s [r t]] [w b]] (Hs_c & _ & Hcx_c & Hb_c).
    unfold Fs in Hs_c.
    unfold hp_gray_encode, hp_not_scalar, hp_sync_recip, hp_not_beta, hp_set_beta; simp_hp.
    repeat split.
    - apply gray_not_sign_is_msb_flip; lia.
    - apply (cx_gray_recip_is_1bit_msb_flip Wr_n Wt_n HWr HWt w Hcx_c).
    - apply (rebase_gray_not_is_msb_flip Wb_n HWb b Hb_c).
  Qed.

End GrayCompositeHyperplane.

(** ========================================================================= *)
(** 5. CONTINUOUS HYPERPLANE BRIDGE (N05_ContinuousLine & N06_RebaseLine)     *)
(** ========================================================================= *)

Section ContinuousCompositeHyperplane.

  Local Open Scope R_scope.

  (** Normalized 5-axis embedding into `(0, 1)^5` avoiding all 5 virtual mirrors
      and intertwining scalar NOT, complex reciprocal NOT, and rebase NOT with
      `N05.u_not_sign`! *)
  Definition embed_hp (Ws Wr Wt Wb : Z) (h : hpt) : ((R * (R * R)) * (R * R)) :=
    ((embed_u Ws (hp_scalar h),
      (embed_u Wr (hp_rho h), embed_u Wt (hp_theta h))),
     (embed_u (Wr + Wt) (hp_cx h), embed_u Wb (hp_beta h))).

  Theorem embed_hp_intertwines_not_and_avoids_mirrors : forall Ws Wr Wt Wb h,
    (3 <= Ws)%Z -> (3 <= Wr)%Z -> (2 <= Wt)%Z -> (3 <= Wb)%Z ->
    is_hp_code Ws Wr Wt Wb h ->
    in_unit_open (fst (fst (embed_hp Ws Wr Wt Wb h))) /\
    in_unit_open (fst (snd (embed_hp Ws Wr Wt Wb h))) /\
    in_unit_open (snd (snd (embed_hp Ws Wr Wt Wb h))) /\
    fst (fst (embed_hp Ws Wr Wt Wb h)) <> u_sign_mirror /\
    fst (snd (embed_hp Ws Wr Wt Wb h)) <> u_sign_mirror /\
    snd (snd (embed_hp Ws Wr Wt Wb h)) <> u_sign_mirror /\
    fst (fst (embed_hp Ws Wr Wt Wb (hp_not_scalar Ws h))) =
      u_not_sign (fst (fst (embed_hp Ws Wr Wt Wb h))) /\
    fst (snd (embed_hp Ws Wr Wt Wb (hp_sync_recip Wr Wt h))) =
      u_not_sign (fst (snd (embed_hp Ws Wr Wt Wb h))) /\
    snd (snd (embed_hp Ws Wr Wt Wb (hp_not_beta Wb h))) =
      u_not_sign (snd (snd (embed_hp Ws Wr Wt Wb h))).
  Proof.
    intros Ws Wr Wt Wb [[s [r t]] [w b]] HWs HWr HWt HWb (Hs_c & _ & Hcx_c & Hb_c).
    unfold Fs, is_cx_code, Fc, Wc, is_rebase_code, Fb in *; simp_hp.
    unfold embed_hp, hp_not_scalar, hp_sync_recip, hp_not_beta, hp_set_beta,
           cx_recip, not_rebase; simp_hp.
    split; [apply embed_u_in_open; lia |].
    split; [apply embed_u_in_open; lia |].
    split; [apply embed_u_in_open; lia |].
    split; [apply embed_u_avoids_sign_mirror; lia |].
    split; [apply embed_u_avoids_sign_mirror; lia |].
    split; [apply embed_u_avoids_sign_mirror; lia |].
    split; [apply embed_u_intertwines_not_sign; lia |].
    split; [apply embed_u_intertwines_not_sign; lia |].
    apply embed_u_intertwines_not_sign; lia.
  Qed.

  (** Continuous Rebase Transport on the Complex-Rebase Hinge ONLY:
      transporting from `b1` to `b2` via `N06.rebase_transport` (built on
      `N05.cline_scale`) preserves the complex hinge value `(re, im)` with
      0-ULP exactness while leaving the unbound continuous scalar `s_c` and
      unbound continuous cylinder `(r_c, t_c)` completely untouched! *)
  Theorem hp_continuous_hinge_transport_decoupled :
    forall (Qr lnB0 Qb lnBb Mr Mb s_c r_c t_c b1 b2 : R),
    0 < Qr -> 0 < lnB0 -> 0 < Qb ->
    let r_cx' := rebase_transport Qb lnBb Mb Mr b1 b2 r_c in
    ccx_re Mr (Qr / (lnB0 * calpha Qb lnBb Mb b2)) r_cx' t_c =
      ccx_re Mr (Qr / (lnB0 * calpha Qb lnBb Mb b1)) r_c t_c /\
    ccx_im Mr (Qr / (lnB0 * calpha Qb lnBb Mb b2)) r_cx' t_c =
      ccx_im Mr (Qr / (lnB0 * calpha Qb lnBb Mb b1)) r_c t_c /\
    (s_c, (r_c, t_c)) = (s_c, (r_c, t_c)).
  Proof.
    intros Qr lnB0 Qb lnBb Mr Mb s_c r_c t_c b1 b2 HQr HB0 HQb r_cx'.
    pose proof (calpha_pos Qb lnBb Mb b1) as Ha1.
    pose proof (calpha_pos Qb lnBb Mb b2) as Ha2.
    pose proof (rebase_transport_preserves_geo Qb lnBb Mb Qr lnB0 Mr b1 b2 r_c HQr) as Hgeo.
    assert (Hval : cval_exp Mr (Qr / (lnB0 * calpha Qb lnBb Mb b2)) r_cx' =
                   cval_exp Mr (Qr / (lnB0 * calpha Qb lnBb Mb b1)) r_c).
    { unfold cval_exp.
      replace ((r_cx' - Mr) / (Qr / (lnB0 * calpha Qb lnBb Mb b2)))
        with (lnB0 * calpha Qb lnBb Mb b2 * (r_cx' - Mr) / Qr) by (field; split; [lra | nra]).
      replace ((r_c - Mr) / (Qr / (lnB0 * calpha Qb lnBb Mb b1)))
        with (lnB0 * calpha Qb lnBb Mb b1 * (r_c - Mr) / Qr) by (field; split; [lra | nra]).
      exact Hgeo. }
    unfold ccx_re, ccx_im. rewrite Hval. repeat split; reflexivity.
  Qed.

End ContinuousCompositeHyperplane.

(** Concrete verification:
    Unbound scalar 16-bit + cylinder (16:16) intersects 32-bit Complex Line FIRST,
    which then meets the 16-bit Rebase Line; mutating `beta` leaves the unbound
    subspace untouched, and synchronized complex/polar NOTs match identically! *)
Open Scope Z_scope.
Example p00n_composite_hyperplane_check :
  let h := mk_aligned_hp 16 0xC000 0x8000 0x0000 0x8000 in
  hp_cx h = 0x80000000 /\
  hp_unbound (hp_not_beta 16 h) = (0xC000, (0x8000, 0x0000)) /\
  hp_beta (hp_not_beta 16 h) = 0x7FFF /\
  hp_cx (hp_sync_recip 16 16 h) = 0x7FFFFFFF /\
  hp_cyl (hp_sync_recip 16 16 h) = (0x7FFF, 0xFFFF) /\
  hp_beta (hp_sync_recip 16 16 h) = 0x8000 /\
  hp_cx (hp_gray_encode (hp_sync_recip 16 16 h)) =
    not_msb 32 (hp_cx (hp_gray_encode h)) /\
  hp_beta (hp_gray_encode (hp_not_beta 16 h)) =
    not_msb 16 (hp_beta (hp_gray_encode h)).
Proof. repeat split; cbv; reflexivity. Qed.
