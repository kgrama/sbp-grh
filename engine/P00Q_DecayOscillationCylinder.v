(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00Q_DecayOscillationCylinder.v — The SBP Decay-Oscillation Rebase Cylinder,
    extending P00M_RebaseCylinder (L_rho x S^1_theta x L_beta) with the
    1D mirrored radial decay line (N09_RadialDecayLine) and the 1D mirrored
    phase oscillation line (N10_PhaseOscillationLine).

    Architecture (1D axes composed onto the Rebase Cylinder):
      - N09_RadialDecayLine      : 1D mirrored radial decay `exp(-sg * ln n)`
      - N10_PhaseOscillationLine : 1D mirrored phase oscillation `cos/sin(-t * ln n)`
      - P00M_RebaseCylinder      : 3-line Rebase Cylinder `(L_rho x S^1_theta x L_beta)`
      - N07_ComplexLine          : 1D packed W-bit complex number line `L_C`

    This file adds the radial decay and phase oscillation intercepts onto the
    Rebase Cylinder:
      1. Radial Decay Intercept (`dcyl_radial_height`, `dcyl_radial_intercept`):
         - Exact rebase invariance across every base `lnB <> 0` (including any
           `rebase_lnB Qb lnBb Wb lnB0 b` on `L_beta`).
         - Mirrored strip product intercept:
             `dcyl_radial_intercept lnB sg k * dcyl_radial_intercept lnB (u_not_sign sg) k = / INR (S k)`.
         - p-series convergence for ALL `1 < sg`.
      2. Phase Oscillation Intercept (`dcyl_phase_angle`, `dcyl_point`):
         - Exact cylinder coordinates `(phase_osc_cos, phase_osc_sin)` for any base `lnB <> 0`.
         - Phase-mirror conjugation (`t |-> -t` conjugates `dcyl_point`).
         - Full alternating convergence for ALL `0 < sg` and ALL `t : R`, and
           simultaneous mirror-pair convergence across the mirrored strip `0 < sg < 1`.
      3. Discrete Rebase-Cylinder & 1D Complex-Word Bridge:
         - Exact equivalence of `P00M.rcyl` (`rcyl_re`, `rcyl_im`, `rcyl_not_recip`)
           and `N07.cx_word` (`cx_re`, `cx_im`, `cx_recip`) with the continuous
           cylinder `(exp u * cos th, exp u * sin th)` and algebraic reciprocal.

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

(** ========================================================================= *)
(** 4. MIRROR INTERCEPTS AS EXPLICIT BOUNDS ON THE DECAY-OSCILLATION CYLINDER *)
(** ========================================================================= *)

(** Frequency-mirror intercept `t = 0` on the phase-oscillation axis (`t |-> -t`),
    distinct from the strip sign-mirror intercept `u_sign_mirror = 1/2` on the
    radial-decay axis (`sg |-> u_not_sign sg = 1 - sg`). *)
Definition dcyl_phase_mirror : R := 0.

(** Exact mirror-distance symmetry about the strip sign-mirror intercept `sg = 1/2`. *)
Theorem dcyl_strip_mirror_dist_sym : forall sg,
  Rabs (u_not_sign sg - u_sign_mirror) = Rabs (sg - u_sign_mirror).
Proof.
  intros sg. unfold u_not_sign, u_sign_mirror.
  replace (1 - sg - 1 / 2) with (- (sg - 1 / 2)) by lra.
  apply Rabs_Ropp.
Qed.

(** Exact mirror-distance symmetry about the phase-mirror intercept `t = 0`. *)
Theorem dcyl_phase_mirror_dist_sym : forall t,
  Rabs (- t - dcyl_phase_mirror) = Rabs (t - dcyl_phase_mirror).
Proof.
  intros t. unfold dcyl_phase_mirror.
  replace (- t - 0) with (- (t - 0)) by ring.
  apply Rabs_Ropp.
Qed.

(** Unique fixed point of the phase mirror `t |-> -t` is `t = 0`. *)
Theorem dcyl_phase_mirror_fixpoint : forall t,
  - t = t <-> t = dcyl_phase_mirror.
Proof.
  intros t. unfold dcyl_phase_mirror. lra.
Qed.

(** Distinctness of the strip-mirror intercept (`1/2`) and the phase-mirror intercept (`0`). *)
Theorem dcyl_strip_vs_phase_mirror_distinct :
  u_sign_mirror <> dcyl_phase_mirror.
Proof.
  unfold u_sign_mirror, dcyl_phase_mirror. lra.
Qed.

(** Orthogonality of the strip mirror `(sg, t) |-> (u_not_sign sg, t)` and the
    phase mirror `(sg, t) |-> (sg, -t)` on the `(sg, t)` parameter plane,
    with unique joint fixed point `(u_sign_mirror, dcyl_phase_mirror) = (1/2, 0)`. *)
Theorem dcyl_orthogonal_mirror_axes : forall sg t,
  ((u_not_sign sg, t) = (sg, t) <-> sg = u_sign_mirror) /\
  ((sg, - t) = (sg, t) <-> t = dcyl_phase_mirror) /\
  ((u_not_sign sg, - t) = (sg, t) <-> sg = u_sign_mirror /\ t = dcyl_phase_mirror).
Proof.
  intros sg t. unfold u_not_sign, u_sign_mirror, dcyl_phase_mirror.
  split; [split; intros H; [inversion H; lra | subst; f_equal; lra] |].
  split; [split; intros H; [inversion H; lra | subst; f_equal; lra] |].
  split; intros H.
  - inversion H. split; lra.
  - destruct H as [-> ->]. f_equal; lra.
Qed.

Lemma ln_INR_S_nonneg : forall k : nat, 0 <= ln (INR (S k)).
Proof.
  intros [| k].
  - cbn [INR]. rewrite ln_1. lra.
  - rewrite <- ln_1. left. apply ln_increasing; [lra |].
    replace 1 with (INR 1) by reflexivity. apply lt_INR. lia.
Qed.

Lemma ln_INR_S_pos : forall k : nat, (1 <= k)%nat -> 0 < ln (INR (S k)).
Proof.
  intros k Hk. rewrite <- ln_1. apply ln_increasing; [lra |].
  replace 1 with (INR 1) by reflexivity. apply lt_INR. lia.
Qed.

Lemma radial_decay_antitone : forall sg1 sg2 k,
  sg1 <= sg2 -> radial_decay sg2 k <= radial_decay sg1 k.
Proof.
  intros sg1 sg2 k Hle. unfold radial_decay.
  pose proof (ln_INR_S_nonneg k) as Hln.
  assert (He : - sg2 * ln (INR (S k)) <= - sg1 * ln (INR (S k))) by nra.
  destruct He as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
Qed.

Lemma radial_decay_strict_antitone : forall sg1 sg2 k,
  (1 <= k)%nat -> sg1 < sg2 -> radial_decay sg2 k < radial_decay sg1 k.
Proof.
  intros sg1 sg2 k Hk Hlt. unfold radial_decay.
  pose proof (ln_INR_S_pos k Hk) as Hln.
  apply exp_increasing. nra.
Qed.

(** Exact midpoint self-duality on the radial decay line at `sg = u_sign_mirror = 1/2`:
    its square is `/ INR (S k)` and its value is `/ sqrt (INR (S k))`. *)
Theorem radial_decay_midpoint_square : forall k,
  radial_decay u_sign_mirror k * radial_decay u_sign_mirror k = / INR (S k).
Proof.
  intros k.
  pose proof (radial_decay_mirror_product u_sign_mirror k) as Hprod.
  replace (u_not_sign u_sign_mirror) with u_sign_mirror in Hprod
    by (unfold u_not_sign, u_sign_mirror; lra).
  exact Hprod.
Qed.

Theorem radial_decay_midpoint_inv_sqrt : forall k,
  radial_decay u_sign_mirror k = / sqrt (INR (S k)).
Proof.
  intros k.
  assert (Hn : 0 < INR (S k)) by (apply lt_0_INR; lia).
  assert (Hsq_pos : 0 < sqrt (INR (S k))) by (apply sqrt_lt_R0; exact Hn).
  assert (Hinv_pos : 0 < / sqrt (INR (S k))) by (apply Rinv_0_lt_compat; exact Hsq_pos).
  pose proof (radial_decay_pos u_sign_mirror k) as Hrd_pos.
  pose proof (radial_decay_midpoint_square k) as Hrd_sq.
  assert (Hinv_sq : / sqrt (INR (S k)) * / sqrt (INR (S k)) = / INR (S k)).
  { rewrite <- Rinv_mult, sqrt_sqrt; [reflexivity | lra]. }
  nra.
Qed.

(** Strict separation of the left critical half (`0 < sg < 1/2`) and right
    critical half (`1/2 < sg < 1`) across the midpoint intercept `sg = 1/2`
    for every `n = S k >= 2`. *)
Theorem radial_decay_left_half_strict_sep : forall sg k,
  0 < sg < u_sign_mirror -> (1 <= k)%nat ->
  radial_decay (u_not_sign sg) k < radial_decay u_sign_mirror k /\
  radial_decay u_sign_mirror k < radial_decay sg k.
Proof.
  intros sg k Hsg Hk. unfold u_not_sign, u_sign_mirror in *.
  split; apply radial_decay_strict_antitone; [exact Hk | lra | exact Hk | lra].
Qed.

Theorem radial_decay_right_half_strict_sep : forall sg k,
  u_sign_mirror < sg < 1 -> (1 <= k)%nat ->
  radial_decay sg k < radial_decay u_sign_mirror k /\
  radial_decay u_sign_mirror k < radial_decay (u_not_sign sg) k.
Proof.
  intros sg k Hsg Hk. unfold u_not_sign, u_sign_mirror in *.
  split; apply radial_decay_strict_antitone; [exact Hk | lra | exact Hk | lra].
Qed.

Section MirrorInterceptBounds.

  Variable lnB : R.
  Hypothesis HlnB : lnB <> 0.

  (** Exact midpoint self-duality on any rebase cylinder `lnB <> 0`. *)
  Theorem dcyl_radial_midpoint_self_dual : forall k,
    dcyl_radial_intercept lnB u_sign_mirror k = / sqrt (INR (S k)) /\
    dcyl_radial_intercept lnB u_sign_mirror k *
      dcyl_radial_intercept lnB u_sign_mirror k = / INR (S k).
  Proof.
    intros k. rewrite !dcyl_radial_intercept_eq by exact HlnB.
    split; [apply radial_decay_midpoint_inv_sqrt | apply radial_decay_midpoint_square].
  Qed.

  (** Strict left/right half separation across `sg = u_sign_mirror` on any rebase cylinder. *)
  Theorem dcyl_radial_left_right_separation : forall sg k,
    (1 <= k)%nat ->
    (0 < sg < u_sign_mirror ->
      dcyl_radial_intercept lnB (u_not_sign sg) k < dcyl_radial_intercept lnB u_sign_mirror k /\
      dcyl_radial_intercept lnB u_sign_mirror k < dcyl_radial_intercept lnB sg k) /\
    (u_sign_mirror < sg < 1 ->
      dcyl_radial_intercept lnB sg k < dcyl_radial_intercept lnB u_sign_mirror k /\
      dcyl_radial_intercept lnB u_sign_mirror k < dcyl_radial_intercept lnB (u_not_sign sg) k).
  Proof.
    intros sg k Hk. rewrite !dcyl_radial_intercept_eq by exact HlnB.
    split; intros Hsg.
    - apply radial_decay_left_half_strict_sep; assumption.
    - apply radial_decay_right_half_strict_sep; assumption.
  Qed.

  (** Exact cylinder coordinates at the zero-phase frequency-mirror intercept `t = 0`:
      the cosine channel equals the pure radial decay and the sine channel vanishes. *)
  Theorem dcyl_point_zero_phase_intercept : forall sg k,
    fst (dcyl_point lnB sg dcyl_phase_mirror k) = radial_decay sg k /\
    snd (dcyl_point lnB sg dcyl_phase_mirror k) = 0.
  Proof.
    intros sg k. unfold dcyl_point, dcyl_phase_angle, dcyl_phase_mirror; cbn [fst snd].
    rewrite dcyl_radial_intercept_eq by exact HlnB.
    replace (- 0 * ln (INR (S k))) with 0 by ring.
    rewrite cos_0, sin_0. split; ring.
  Qed.

  (** Phase-mirror even/odd channel symmetries (`cos` even, `sin` odd, `|sin|` symmetric). *)
  Theorem dcyl_point_phase_mirror_channel_bounds : forall sg t k,
    fst (dcyl_point lnB sg (- t) k) = fst (dcyl_point lnB sg t k) /\
    snd (dcyl_point lnB sg (- t) k) = - snd (dcyl_point lnB sg t k) /\
    Rabs (snd (dcyl_point lnB sg (- t) k)) = Rabs (snd (dcyl_point lnB sg t k)).
  Proof.
    intros sg t k.
    destruct (dcyl_point_conj_mirror lnB HlnB sg t k) as [Hre Him].
    repeat split; [exact Hre | exact Him | rewrite Him; apply Rabs_Ropp].
  Qed.

  (** Zero-phase dominance across `t = 0`: both oscillatory channels at any
      frequency `t : R` are bounded in magnitude by the `t = 0` cosine intercept. *)
  Theorem dcyl_point_zero_phase_dominance : forall sg t k,
    Rabs (fst (dcyl_point lnB sg t k)) <= fst (dcyl_point lnB sg dcyl_phase_mirror k) /\
    Rabs (snd (dcyl_point lnB sg t k)) <= fst (dcyl_point lnB sg dcyl_phase_mirror k).
  Proof.
    intros sg t k.
    rewrite (proj1 (dcyl_point_zero_phase_intercept sg k)).
    destruct (dcyl_point_components lnB HlnB sg t k) as [Hre Him].
    rewrite Hre, Him.
    split; [apply phase_osc_cos_bound | apply phase_osc_sin_bound].
  Qed.

  (** Combined critical-strip term modulus sandwich bound in terms of distance
      `d_sg = |sg - 1/2|` from the strip sign-mirror intercept `sg = 1/2`. *)
  Theorem dcyl_point_modulus_intercept_sandwich : forall sg t k,
    let d_sg  := Rabs (sg - u_sign_mirror) in
    let p     := dcyl_point lnB sg t k in
    let mod_p := sqrt (fst p * fst p + snd p * snd p) in
    (/ sqrt (INR (S k))) * exp (- d_sg * ln (INR (S k))) <= mod_p /\
    mod_p <= (/ sqrt (INR (S k))) * exp (d_sg * ln (INR (S k))) /\
    Rabs (fst p) <= (/ sqrt (INR (S k))) * exp (d_sg * ln (INR (S k))) /\
    Rabs (snd p) <= (/ sqrt (INR (S k))) * exp (d_sg * ln (INR (S k))).
  Proof.
    intros sg t k d_sg p mod_p.
    assert (Hmod : mod_p = radial_decay sg k).
    { unfold mod_p, p. rewrite (dcyl_point_norm2 lnB HlnB sg t k).
      apply sqrt_square, radial_decay_nonneg. }
    assert (Hsg_lo : u_sign_mirror - d_sg <= sg)
      by (unfold d_sg; destruct (Rcase_abs (sg - u_sign_mirror));
          [rewrite Rabs_left | rewrite Rabs_right]; lra).
    assert (Hsg_hi : sg <= u_sign_mirror + d_sg)
      by (unfold d_sg; destruct (Rcase_abs (sg - u_sign_mirror));
          [rewrite Rabs_left | rewrite Rabs_right]; lra).
    assert (Hlo_eq : (/ sqrt (INR (S k))) * exp (- d_sg * ln (INR (S k))) =
                     radial_decay (u_sign_mirror + d_sg) k).
    { rewrite <- radial_decay_midpoint_inv_sqrt. unfold radial_decay.
      rewrite <- exp_plus. f_equal. ring. }
    assert (Hhi_eq : (/ sqrt (INR (S k))) * exp (d_sg * ln (INR (S k))) =
                     radial_decay (u_sign_mirror - d_sg) k).
    { rewrite <- radial_decay_midpoint_inv_sqrt. unfold radial_decay.
      rewrite <- exp_plus. f_equal. ring. }
    assert (Hlo : radial_decay (u_sign_mirror + d_sg) k <= radial_decay sg k)
      by (apply radial_decay_antitone; exact Hsg_hi).
    assert (Hhi : radial_decay sg k <= radial_decay (u_sign_mirror - d_sg) k)
      by (apply radial_decay_antitone; exact Hsg_lo).
    destruct (dcyl_point_components lnB HlnB sg t k) as [Hre Him].
    pose proof (phase_osc_cos_bound sg t k) as Hcb.
    pose proof (phase_osc_sin_bound sg t k) as Hsb.
    repeat split.
    - rewrite Hmod, Hlo_eq. exact Hlo.
    - rewrite Hmod, Hhi_eq. exact Hhi.
    - unfold p. rewrite Hre, Hhi_eq. lra.
    - unfold p. rewrite Him, Hhi_eq. lra.
  Qed.

  (** Combined critical-strip pairwise difference bound in terms of BOTH
      intercept distances `d_sg = |sg - 1/2|` and `d_t = |t - 0|`.
      Inside `0 < sg < 1`, the lifted decay exponent `u_sign_mirror - d_sg + 1`
      lies strictly above `1`, giving uniform p-series dominance. *)
  Theorem dcyl_point_pair_diff_intercept_bound : forall sg t k,
    0 < sg < 1 ->
    let d_sg := Rabs (sg - u_sign_mirror) in
    let d_t  := Rabs (t - dcyl_phase_mirror) in
    1 < u_sign_mirror - d_sg + 1 /\
    Rabs (fst (dcyl_point lnB sg t k) - fst (dcyl_point lnB sg t (S k))) <=
      (u_sign_mirror + d_sg + d_t) * radial_decay (u_sign_mirror - d_sg + 1) k /\
    Rabs (snd (dcyl_point lnB sg t k) - snd (dcyl_point lnB sg t (S k))) <=
      (u_sign_mirror + d_sg + d_t) * radial_decay (u_sign_mirror - d_sg + 1) k.
  Proof.
    intros sg t k Hstrip d_sg d_t.
    assert (Hdt : d_t = Rabs t)
      by (unfold d_t, dcyl_phase_mirror; rewrite Rminus_0_r; reflexivity).
    assert (Hdsg_bd : 0 <= d_sg /\ d_sg < 1 / 2 /\
                      u_sign_mirror - d_sg <= sg /\ sg <= u_sign_mirror + d_sg).
    { unfold d_sg, u_sign_mirror.
      destruct (Rcase_abs (sg - 1 / 2)).
      - rewrite Rabs_left by lra. repeat split; lra.
      - rewrite Rabs_right by lra. repeat split; lra. }
    assert (H1 : 1 <= INR (S k))
      by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    destruct (phase_osc_pair_diff_bound sg t (INR (S k)) (proj1 Hstrip) H1) as [Hre_bd Him_bd].
    replace (INR (S k) + 1) with (INR (S (S k))) in Hre_bd, Him_bd
      by (rewrite S_INR; ring).
    assert (Hstep : (sg + Rabs t) * radial_decay (sg + 1) k <=
                    (u_sign_mirror + d_sg + d_t) * radial_decay (u_sign_mirror - d_sg + 1) k).
    { apply Rmult_le_compat.
      - pose proof (Rabs_pos t). lra.
      - apply radial_decay_nonneg.
      - rewrite Hdt. lra.
      - apply radial_decay_antitone. lra. }
    destruct (dcyl_point_components lnB HlnB sg t k) as [Hr1 Hi1].
    destruct (dcyl_point_components lnB HlnB sg t (S k)) as [Hr2 Hi2].
    repeat split.
    - unfold u_sign_mirror. lra.
    - rewrite Hr1, Hr2. exact (Rle_trans _ _ _ Hre_bd Hstep).
    - rewrite Hi1, Hi2. exact (Rle_trans _ _ _ Him_bd Hstep).
  Qed.

  (** Uniform mirror-pair bound across all four critical-strip mirror reflections
      `(sg, t)`, `(u_not_sign sg, t)`, `(sg, -t)`, `(u_not_sign sg, -t)`:
      because both intercept distances `d_sg` and `d_t` are mirror-invariant,
      every reflected point obeys the identical `(d_sg, d_t)` pairwise bound. *)
  Corollary dcyl_strip_phase_mirror_pair_bound : forall sg t k,
    0 < sg < 1 ->
    let d_sg := Rabs (sg - u_sign_mirror) in
    let d_t  := Rabs (t - dcyl_phase_mirror) in
    let B    := (u_sign_mirror + d_sg + d_t) * radial_decay (u_sign_mirror - d_sg + 1) k in
    (Rabs (fst (dcyl_point lnB sg t k) - fst (dcyl_point lnB sg t (S k))) <= B /\
     Rabs (snd (dcyl_point lnB sg t k) - snd (dcyl_point lnB sg t (S k))) <= B) /\
    (Rabs (fst (dcyl_point lnB (u_not_sign sg) t k) - fst (dcyl_point lnB (u_not_sign sg) t (S k))) <= B /\
     Rabs (snd (dcyl_point lnB (u_not_sign sg) t k) - snd (dcyl_point lnB (u_not_sign sg) t (S k))) <= B) /\
    (Rabs (fst (dcyl_point lnB sg (- t) k) - fst (dcyl_point lnB sg (- t) (S k))) <= B /\
     Rabs (snd (dcyl_point lnB sg (- t) k) - snd (dcyl_point lnB sg (- t) (S k))) <= B) /\
    (Rabs (fst (dcyl_point lnB (u_not_sign sg) (- t) k) - fst (dcyl_point lnB (u_not_sign sg) (- t) (S k))) <= B /\
     Rabs (snd (dcyl_point lnB (u_not_sign sg) (- t) k) - snd (dcyl_point lnB (u_not_sign sg) (- t) (S k))) <= B).
  Proof.
    intros sg t k Hstrip d_sg d_t B.
    pose proof (proj1 (mirrored_strip_invariance sg) Hstrip) as Hmir.
    pose proof (dcyl_point_pair_diff_intercept_bound sg t k Hstrip) as [_ H1].
    pose proof (dcyl_point_pair_diff_intercept_bound (u_not_sign sg) t k Hmir) as [_ H2].
    pose proof (dcyl_point_pair_diff_intercept_bound sg (- t) k Hstrip) as [_ H3].
    pose proof (dcyl_point_pair_diff_intercept_bound (u_not_sign sg) (- t) k Hmir) as [_ H4].
    rewrite dcyl_strip_mirror_dist_sym in H2, H4.
    rewrite dcyl_phase_mirror_dist_sym in H3, H4.
    repeat split; [apply H1 | apply H1 | apply H2 | apply H2 | apply H3 | apply H3 | apply H4 | apply H4].
  Qed.

End MirrorInterceptBounds.

(** ========================================================================= *)
(** 5. CLOSED CRITICAL STRIP (`0 <= sg <= 1`) CLOSURE & BOUNDARY ENVELOPE     *)
(** ========================================================================= *)

(** The closed critical strip `in_unit_closed sg` (`0 <= sg <= 1`) is invariant
    under `u_not_sign`, swaps the two boundary endpoints `sg = 0 <-> sg = 1`,
    and fixes the strip sign-mirror intercept `u_sign_mirror = 1/2`. *)
Theorem dcyl_closed_strip_mirror_invariance : forall sg,
  (in_unit_closed sg <-> in_unit_closed (u_not_sign sg)) /\
  (sg = 0 <-> u_not_sign sg = 1) /\
  (sg = 1 <-> u_not_sign sg = 0) /\
  u_not_sign u_sign_mirror = u_sign_mirror.
Proof.
  intros sg. unfold in_unit_closed, u_not_sign, u_sign_mirror.
  repeat split; lra.
Qed.

(** Exact closed-strip radial-decay boundary values, envelope bounds
    `/ INR (S k) <= radial_decay sg k <= 1`, and sharp equality conditions
    across `0 <= sg <= 1`. *)
Theorem radial_decay_closed_strip_bounds : forall sg k,
  in_unit_closed sg ->
  radial_decay 1 k = / INR (S k) /\
  radial_decay 0 k = 1 /\
  (/ INR (S k) <= radial_decay sg k <= 1) /\
  (radial_decay sg k = 1 <-> sg = 0 \/ k = 0%nat) /\
  (radial_decay sg k = / INR (S k) <-> sg = 1 \/ k = 0%nat).
Proof.
  intros sg k [H0 H1].
  assert (Hrd0 : radial_decay 0 k = 1).
  { unfold radial_decay.
    replace (- 0 * ln (INR (S k))) with 0 by ring.
    exact exp_0. }
  assert (Hrd1 : radial_decay 1 k = / INR (S k)).
  { pose proof (radial_decay_mirror_product 0 k) as Hmp.
    rewrite Hrd0, Rmult_1_l in Hmp.
    replace (u_not_sign 0) with 1 in Hmp by (unfold u_not_sign; lra).
    exact Hmp. }
  assert (Hlo : / INR (S k) <= radial_decay sg k).
  { rewrite <- Hrd1. apply radial_decay_antitone. exact H1. }
  assert (Hhi : radial_decay sg k <= 1).
  { rewrite <- Hrd0. apply radial_decay_antitone. exact H0. }
  assert (Hrd_k0 : forall s, radial_decay s 0%nat = 1).
  { intros s. unfold radial_decay. cbn [INR]. rewrite ln_1.
    replace (- s * 0) with 0 by ring. exact exp_0. }
  repeat split.
  - exact Hrd1.
  - exact Hrd0.
  - exact Hlo.
  - exact Hhi.
  - intros Heq. destruct (Nat.eq_dec k 0%nat) as [Hk0 | Hkne].
    + right. exact Hk0.
    + left. destruct (Req_dec sg 0) as [Hsg0 | Hsgne]; [exact Hsg0 |].
      exfalso.
      assert (Hlt : radial_decay sg k < radial_decay 0 k)
        by (apply radial_decay_strict_antitone; [lia | lra]).
      lra.
  - intros [-> | ->]; [exact Hrd0 | apply Hrd_k0].
  - intros Heq. destruct (Nat.eq_dec k 0%nat) as [Hk0 | Hkne].
    + right. exact Hk0.
    + left. destruct (Req_dec sg 1) as [Hsg1 | Hsgne]; [exact Hsg1 |].
      exfalso.
      assert (Hlt : radial_decay 1 k < radial_decay sg k)
        by (apply radial_decay_strict_antitone; [lia | lra]).
      lra.
  - intros [-> | ->]; [exact Hrd1 |].
    rewrite Hrd_k0. cbn [INR]. rewrite Rinv_1. reflexivity.
Qed.

Section ClosedCriticalStripBounds.

  Variable lnB : R.
  Hypothesis HlnB : lnB <> 0.

  (** Closed-strip envelope bounds on the Decay-Oscillation Cylinder for every
      base `lnB <> 0`, `0 <= sg <= 1`, `t : R`, and `k : nat`:
      modulus lies in `[/ INR (S k), 1]`, both real/imaginary coordinates are
      bounded in magnitude by `1`, the left boundary `sg = 0` sits on the unit
      circle (modulus `1`), and the right boundary `sg = 1` sits on the
      harmonic envelope (modulus `/ INR (S k)`). *)
  Theorem dcyl_point_closed_strip_bounds : forall sg t k,
    in_unit_closed sg ->
    let p     := dcyl_point lnB sg t k in
    let mod_p := sqrt (fst p * fst p + snd p * snd p) in
    let p0    := dcyl_point lnB 0 t k in
    let p1    := dcyl_point lnB 1 t k in
    (/ INR (S k) <= mod_p <= 1) /\
    Rabs (fst p) <= 1 /\
    Rabs (snd p) <= 1 /\
    sqrt (fst p0 * fst p0 + snd p0 * snd p0) = 1 /\
    sqrt (fst p1 * fst p1 + snd p1 * snd p1) = / INR (S k).
  Proof.
    intros sg t k Hcl p mod_p p0 p1.
    destruct (radial_decay_closed_strip_bounds sg k Hcl)
      as [Hrd1 [Hrd0 [[Hlo Hhi] _]]].
    assert (Hmod : forall s,
      sqrt (fst (dcyl_point lnB s t k) * fst (dcyl_point lnB s t k) +
            snd (dcyl_point lnB s t k) * snd (dcyl_point lnB s t k)) =
      radial_decay s k).
    { intros s. rewrite (dcyl_point_norm2 lnB HlnB s t k).
      apply sqrt_square, radial_decay_nonneg. }
    destruct (dcyl_point_components lnB HlnB sg t k) as [Hre Him].
    pose proof (phase_osc_cos_bound sg t k) as Hcb.
    pose proof (phase_osc_sin_bound sg t k) as Hsb.
    repeat split.
    - unfold mod_p, p. rewrite Hmod. exact Hlo.
    - unfold mod_p, p. rewrite Hmod. exact Hhi.
    - unfold p. rewrite Hre. lra.
    - unfold p. rewrite Him. lra.
    - unfold p0. rewrite Hmod. exact Hrd0.
    - unfold p1. rewrite Hmod. exact Hrd1.
  Qed.

  (** Across the entire closed critical strip `0 <= sg <= 1` (including both
      boundaries `sg = 0` and `sg = 1`), the product of cylinder moduli at `sg`
      and its mirror `u_not_sign sg` is identically `/ INR (S k)`. *)
  Theorem dcyl_closed_strip_mirror_product : forall sg t k,
    in_unit_closed sg ->
    let p  := dcyl_point lnB sg t k in
    let pm := dcyl_point lnB (u_not_sign sg) t k in
    in_unit_closed (u_not_sign sg) /\
    sqrt (fst p * fst p + snd p * snd p) *
      sqrt (fst pm * fst pm + snd pm * snd pm) = / INR (S k).
  Proof.
    intros sg t k Hcl p pm.
    split.
    - apply u_not_sign_preserves_closed. exact Hcl.
    - unfold p, pm.
      rewrite (dcyl_point_norm2 lnB HlnB sg t k),
              (dcyl_point_norm2 lnB HlnB (u_not_sign sg) t k).
      rewrite !sqrt_square by apply radial_decay_nonneg.
      apply radial_decay_mirror_product.
  Qed.

End ClosedCriticalStripBounds.
