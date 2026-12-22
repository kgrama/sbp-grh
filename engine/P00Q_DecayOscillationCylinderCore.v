(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00Q_DecayOscillationCylinderCore.v — Core intercepts and discrete
    bridges for the SBP Decay-Oscillation Rebase Cylinder:
      1. Radial Decay Intercept (`dcyl_radial_height`, `dcyl_radial_intercept`):
         - Exact rebase invariance across every base `lnB <> 0`.
         - Mirrored strip product intercept `/ INR (S k)`.
         - p-series convergence for ALL `1 < sg`.
      2. Phase Oscillation Intercept (`dcyl_phase_angle`, `dcyl_point`):
         - Exact cylinder coordinates `(phase_osc_cos, phase_osc_sin)`.
         - Phase-mirror conjugation (`t |-> -t`).
         - Full alternating convergence for ALL `0 < sg` and `t : R`, plus
           simultaneous mirror-pair convergence across `0 < sg < 1`.
      3. Discrete Rebase-Cylinder & 1D Complex-Word Bridge:
         - Exact equivalence of `P00M.rcyl` and `N07.cx_word` with the
           continuous cylinder `(exp u * cos th, exp u * sin th)` and
           algebraic reciprocal.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith Lia Reals Lra Rseries SeqProp.
From SBP Require Import P00E_NumberLineOps P00F_TwoReadings P00J_PolarMirrorCylinder.
From SBP Require Export N05_ContinuousLine P00M_RebaseCylinder N07_ComplexLine
                        N09_RadialDecayLine N10_PhaseOscillationLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. RADIAL DECAY INTERCEPT ON THE REBASE CYLINDER                          *)
(** ========================================================================= *)

Section RadialDecayIntercept.

  Variable lnB : R.
  Hypothesis HlnB : lnB <> 0.

  (** Base-`B` log-radial height of `n^{-sg}` for `n = S k`. *)
  Definition dcyl_radial_height (sg : R) (k : nat) : R :=
    (- sg * ln (INR (S k))) / lnB.

  (** Radial intercept on the rebase cylinder `exp (lnB * height)`. *)
  Definition dcyl_radial_intercept (sg : R) (k : nat) : R :=
    exp (lnB * dcyl_radial_height sg k).

  (** Exact 0-ULP rebase invariance: the radial intercept equals `radial_decay sg k`
      independently of the chosen base `lnB <> 0`. *)
  Theorem dcyl_radial_intercept_eq : forall sg k,
    dcyl_radial_intercept sg k = radial_decay sg k.
  Proof.
    intros sg k. unfold dcyl_radial_intercept, dcyl_radial_height, radial_decay.
    f_equal. field. exact HlnB.
  Qed.

  (** Mirrored radial intercept product collapses to the harmonic axis `1 / (k + 1)`. *)
  Theorem dcyl_radial_mirror_intercept : forall sg k,
    dcyl_radial_intercept sg k * dcyl_radial_intercept (u_not_sign sg) k = / INR (S k).
  Proof.
    intros sg k. rewrite !dcyl_radial_intercept_eq.
    apply radial_decay_mirror_product.
  Qed.

  (** Radial intercept convergence for ALL `1 < sg` on any rebase cylinder. *)
  Theorem dcyl_radial_pseries_converges : forall sg,
    1 < sg ->
    exists L : R, Un_cv (Rsum_nat (dcyl_radial_intercept sg)) L.
  Proof.
    intros sg Hsg.
    destruct (pseries_converges_gt_1 sg Hsg) as [L HL].
    assert (Heq : forall N, Rsum_nat (dcyl_radial_intercept sg) N = Rsum_nat (radial_decay sg) N).
    { induction N as [| k IH]; cbn [Rsum_nat]; [reflexivity |].
      rewrite IH, dcyl_radial_intercept_eq. reflexivity. }
    exists L. intros eps Heps.
    destruct (HL eps Heps) as [N HN].
    exists N. intros n Hn. rewrite Heq. apply HN; exact Hn.
  Qed.

End RadialDecayIntercept.

(** ========================================================================= *)
(** 2. PHASE OSCILLATION INTERCEPT ON THE REBASE CYLINDER                     *)
(** ========================================================================= *)

Section PhaseOscillationIntercept.

  Variable lnB : R.
  Hypothesis HlnB : lnB <> 0.

  (** Phase circle intercept angle for `n^{-it}` with `n = S k`. *)
  Definition dcyl_phase_angle (t : R) (k : nat) : R :=
    - t * ln (INR (S k)).

  (** Cylinder point at `(sg, t)` for integer `n = S k` in base `lnB`. *)
  Definition dcyl_point (sg t : R) (k : nat) : R * R :=
    (dcyl_radial_intercept lnB sg k * cos (dcyl_phase_angle t k),
     dcyl_radial_intercept lnB sg k * sin (dcyl_phase_angle t k)).

  Theorem dcyl_point_components : forall sg t k,
    fst (dcyl_point sg t k) = phase_osc_cos sg t (INR (S k)) /\
    snd (dcyl_point sg t k) = phase_osc_sin sg t (INR (S k)).
  Proof.
    intros sg t k. unfold dcyl_point, dcyl_phase_angle, phase_osc_cos, phase_osc_sin.
    cbn [fst snd]. rewrite (dcyl_radial_intercept_eq lnB HlnB).
    unfold radial_decay. split; reflexivity.
  Qed.

  (** Phase mirror `t |-> -t` conjugates the cylinder point (matching `rcyl_not_conj`). *)
  Theorem dcyl_point_conj_mirror : forall sg t k,
    fst (dcyl_point sg (- t) k) = fst (dcyl_point sg t k) /\
    snd (dcyl_point sg (- t) k) = - snd (dcyl_point sg t k).
  Proof.
    intros sg t k.
    destruct (dcyl_point_components sg (- t) k) as [Hr1 Hi1].
    destruct (dcyl_point_components sg t k) as [Hr2 Hi2].
    rewrite Hr1, Hi1, Hr2, Hi2.
    split; [apply phase_osc_cos_even_mirror | apply phase_osc_sin_odd_mirror].
  Qed.

  (** Squared Euclidean norm of the cylinder point equals `(radial_decay sg k)^2`. *)
  Theorem dcyl_point_norm2 : forall sg t k,
    let p := dcyl_point sg t k in
    fst p * fst p + snd p * snd p = radial_decay sg k * radial_decay sg k.
  Proof.
    intros sg t k. unfold dcyl_point; cbn [fst snd].
    rewrite (dcyl_radial_intercept_eq lnB HlnB).
    set (r := radial_decay sg k).
    set (th := dcyl_phase_angle t k).
    replace (r * cos th * (r * cos th) + r * sin th * (r * sin th))
      with (r * r * (cos th * cos th + sin th * sin th)) by ring.
    pose proof (sin2_cos2 th) as Hsc. unfold Rsqr in Hsc.
    replace (cos th * cos th + sin th * sin th) with 1 by lra.
    ring.
  Qed.

  (** Alternating cylinder convergence for ALL `0 < sg` and ALL `t : R`
      on every rebase cylinder `lnB <> 0`. *)
  Theorem dcyl_alternating_converges : forall sg t,
    0 < sg ->
    (exists Lr, Un_cv (Rsum_nat (fun k => pow (-1) k * fst (dcyl_point sg t k))) Lr) /\
    (exists Li, Un_cv (Rsum_nat (fun k => pow (-1) k * snd (dcyl_point sg t k))) Li).
  Proof.
    intros sg t Hsg.
    destruct (alternating_phase_cos_converges sg t Hsg) as [Lr HLr].
    destruct (alternating_phase_sin_converges sg t Hsg) as [Li HLi].
    assert (Heq_r : forall N,
      Rsum_nat (fun k => pow (-1) k * fst (dcyl_point sg t k)) N =
      Rsum_nat (fun k => pow (-1) k * phase_osc_cos sg t (INR (S k))) N).
    { induction N as [| k IH]; cbn [Rsum_nat]; [reflexivity |].
      rewrite IH, (proj1 (dcyl_point_components sg t k)). reflexivity. }
    assert (Heq_i : forall N,
      Rsum_nat (fun k => pow (-1) k * snd (dcyl_point sg t k)) N =
      Rsum_nat (fun k => pow (-1) k * phase_osc_sin sg t (INR (S k))) N).
    { induction N as [| k IH]; cbn [Rsum_nat]; [reflexivity |].
      rewrite IH, (proj2 (dcyl_point_components sg t k)). reflexivity. }
    split.
    - exists Lr. intros eps Heps. destruct (HLr eps Heps) as [N HN].
      exists N. intros n Hn. rewrite Heq_r. apply HN; exact Hn.
    - exists Li. intros eps Heps. destruct (HLi eps Heps) as [N HN].
      exists N. intros n Hn. rewrite Heq_i. apply HN; exact Hn.
  Qed.

  (** Simultaneous mirror-pair convergence across the mirrored strip `0 < sg < 1`. *)
  Corollary dcyl_strip_mirror_converges : forall sg t,
    0 < sg < 1 ->
    ((exists Lr, Un_cv (Rsum_nat (fun k => pow (-1) k * fst (dcyl_point sg t k))) Lr) /\
     (exists Li, Un_cv (Rsum_nat (fun k => pow (-1) k * snd (dcyl_point sg t k))) Li)) /\
    ((exists Lr', Un_cv (Rsum_nat (fun k => pow (-1) k * fst (dcyl_point (u_not_sign sg) t k))) Lr') /\
     (exists Li', Un_cv (Rsum_nat (fun k => pow (-1) k * snd (dcyl_point (u_not_sign sg) t k))) Li')).
  Proof.
    intros sg t Hstrip.
    pose proof (proj1 (mirrored_strip_invariance sg) Hstrip) as Hmir.
    split; apply dcyl_alternating_converges; lra.
  Qed.

End PhaseOscillationIntercept.

(** Specialization to any discrete rebase code `b` on `L_beta` from `P00M_RebaseCylinder`. *)
Corollary dcyl_rebase_code_intercept : forall Qb lnBb Wb lnB0 b sg k,
  0 < lnB0 ->
  dcyl_radial_intercept (rebase_lnB Qb lnBb Wb lnB0 b) sg k = radial_decay sg k.
Proof.
  intros Qb lnBb Wb lnB0 b sg k HlnB0.
  apply dcyl_radial_intercept_eq.
  pose proof (rebase_lnB_pos Qb lnBb Wb lnB0 b HlnB0). lra.
Qed.

(** ========================================================================= *)
(** 3. DISCRETE REBASE-CYLINDER & 1D COMPLEX-WORD BRIDGE                      *)
(** ========================================================================= *)

Section DiscreteCylinderBridge.

  Variables Qr lnB0 Qb lnBb : R.
  Hypothesis HQr : 0 < Qr.
  Variables Wr Wt Wb : Z.
  Hypothesis HWr : (3 <= Wr)%Z.
  Hypothesis HWt : (2 <= Wt)%Z.

  Definition rcyl_pair (q : rcyl) : R * R :=
    (rcyl_re Qr lnB0 Qb lnBb Wr Wt Wb q,
     rcyl_im Qr lnB0 Qb lnBb Wr Wt Wb q).

  Theorem rcyl_pair_is_exp_cyl : forall q,
    let u  := rebase_lnB Qb lnBb Wb lnB0 (rc_beta q) *
              (IZR (rc_rho q - Hr Wr) + / 2) / Qr in
    let th := cyl_ang Wt (rc_theta q) in
    rcyl_pair q = (exp u * cos th, exp u * sin th).
  Proof.
    intros [[r t] b]; unfold rcyl_pair, rcyl_re, rcyl_im, cyl_re, cyl_im,
      cyl_mag, geo; simp_rcyl; reflexivity.
  Qed.

  Theorem rcyl_pair_norm2 : forall q,
    let p := rcyl_pair q in
    fst p * fst p + snd p * snd p =
      rcyl_mag Qr lnB0 Qb lnBb Wr Wb (rc_rho q) (rc_beta q) *
      rcyl_mag Qr lnB0 Qb lnBb Wr Wb (rc_rho q) (rc_beta q).
  Proof.
    intros [[r t] b]; unfold rcyl_pair, rcyl_re, rcyl_im, rcyl_mag, cyl_re, cyl_im;
      simp_rcyl; cbn [fst snd].
    set (m := cyl_mag Qr (rebase_lnB Qb lnBb Wb lnB0 b) Wr r).
    set (th := cyl_ang Wt t).
    replace (m * cos th * (m * cos th) + m * sin th * (m * sin th))
      with (m * m * (cos th * cos th + sin th * sin th)) by ring.
    pose proof (sin2_cos2 th) as Hsc. unfold Rsqr in Hsc.
    replace (cos th * cos th + sin th * sin th) with 1 by lra.
    ring.
  Qed.

  Theorem rcyl_not_recip_is_alg_inv : forall q,
    is_cyl_code Wr Wt (rc_cyl q) ->
    let p  := rcyl_pair q in
    let n2 := fst p * fst p + snd p * snd p in
    0 < n2 /\
    rcyl_pair (rcyl_not_recip Wr Wt q) = (fst p / n2, - snd p / n2).
  Proof.
    intros q Hc p n2.
    destruct (rcyl_not_recip_exact Qr lnB0 Qb lnBb HQr Wr Wt Wb HWr HWt q Hc) as [Hre Him].
    pose proof (rcyl_pair_norm2 q) as Hn2.
    assert (Hpos : 0 < rcyl_mag Qr lnB0 Qb lnBb Wr Wb (rc_rho q) (rc_beta q))
      by (unfold rcyl_mag, cyl_mag, geo; apply exp_pos).
    split.
    - unfold n2, p. rewrite Hn2. nra.
    - unfold n2, p. rewrite Hn2. unfold rcyl_pair.
      cbn [fst snd]. rewrite Hre, Him. reflexivity.
  Qed.

End DiscreteCylinderBridge.

Section DiscreteComplexWordBridge.

  Variables Q lnB : R.
  Hypothesis HQ : 0 < Q.
  Variables Wr Wt : Z.
  Hypothesis HWr : (3 <= Wr)%Z.
  Hypothesis HWt : (2 <= Wt)%Z.

  Definition cx_word_pair (w : Z) : R * R :=
    (cx_re Q lnB Wr Wt w, cx_im Q lnB Wr Wt w).

  Theorem cx_word_pair_is_exp_cyl : forall w,
    let u  := lnB * (IZR (cx_rho Wt w - Hr Wr) + / 2) / Q in
    let th := cx_ang Wt w in
    cx_word_pair w = (exp u * cos th, exp u * sin th).
  Proof.
    intros w. unfold cx_word_pair, cx_re, cx_im, cx_mag, cyl_mag, geo.
    reflexivity.
  Qed.

  Theorem cx_word_recip_is_alg_inv : forall w,
    is_cx_code Wr Wt w ->
    let p  := cx_word_pair w in
    let n2 := fst p * fst p + snd p * snd p in
    0 < n2 /\
    cx_word_pair (cx_recip Wr Wt w) = (fst p / n2, - snd p / n2).
  Proof.
    intros w Hw p n2.
    destruct (cx_recip_exact Q lnB HQ Wr Wt HWr HWt w Hw) as [Hre Him].
    assert (Hn2 : n2 = cx_mag Q lnB Wr Wt w * cx_mag Q lnB Wr Wt w).
    { unfold n2, p, cx_word_pair, cx_re, cx_im; cbn [fst snd].
      set (m := cx_mag Q lnB Wr Wt w).
      set (th := cx_ang Wt w).
      replace (m * cos th * (m * cos th) + m * sin th * (m * sin th))
        with (m * m * (cos th * cos th + sin th * sin th)) by ring.
      pose proof (sin2_cos2 th) as Hsc. unfold Rsqr in Hsc.
      replace (cos th * cos th + sin th * sin th) with 1 by lra.
      ring. }
    assert (Hpos : 0 < cx_mag Q lnB Wr Wt w)
      by (unfold cx_mag, cyl_mag, geo; apply exp_pos).
    split.
    - rewrite Hn2. nra.
    - rewrite Hn2. unfold cx_word_pair, p.
      cbn [fst snd]. rewrite Hre, Him. reflexivity.
  Qed.

End DiscreteComplexWordBridge.
