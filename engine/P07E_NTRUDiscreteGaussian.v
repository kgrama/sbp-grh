(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P07E_NTRUDiscreteGaussian.v — Exact Integer Formalization of:
 *    1. The NTRU trapdoor basis equation (f*G - g*F = q) and exact
 *       Falcon signing-implies-verification identity:
 *         s1 * f + s2 * g = c * f - k1 * q  (== c * f  mod q).
 *    2. The log-domain / SBP discrete Gaussian kernel:
 *         dg_log_w(x, c) = -(x - c)^2
 *       proving peak at center, exact mirror symmetry, strict tail decay,
 *       shift invariance, and exact log-ratio formula (zero exp(), zero R).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical].
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. NTRU TRAPDOOR BASIS & EXACT FALCON SIGN-VERIFY IDENTITY                *)
(* ========================================================================= *)

Section NTRUTrapdoor.

  Variables q f g F G : Z.
  Hypothesis Hq   : q > 0.
  Hypothesis Hdet : f * G - g * F = q.

  (** Standard Falcon NTRU basis:
        B = [  g  -f ]
            [  G  -F ]
      Determinant is g*(-F) - (-f)*G = f*G - g*F = q. *)
  Definition ntru_det : Z := g * (-F) - (-f) * G.

  Theorem ntru_basis_det_eq_q : ntru_det = q.
  Proof.
    unfold ntru_det. rewrite <- Hdet. ring.
  Qed.

  (** Lattice vector v = k0 * (g, -f) + k1 * (G, -F). *)
  Definition ntru_v1 (k0 k1 : Z) : Z := k0 * g + k1 * G.
  Definition ntru_v2 (k0 k1 : Z) : Z := -(k0 * f + k1 * F).

  (** Signature (s1, s2) = (c, 0) - v. *)
  Definition ntru_s1 (c k0 k1 : Z) : Z := c - ntru_v1 k0 k1.
  Definition ntru_s2 (k0 k1 : Z) : Z := - ntru_v2 k0 k1.

  (** Exact algebraic core of Falcon verification:
        s1 * f + s2 * g = c * f - k1 * q.
      Notice k0 cancels identically and k1 contributes an exact multiple of q! *)
  Theorem ntru_sign_verify_exact : forall c k0 k1,
    ntru_s1 c k0 k1 * f + ntru_s2 k0 k1 * g = c * f - k1 * q.
  Proof.
    intros c k0 k1.
    unfold ntru_s1, ntru_s2, ntru_v1, ntru_v2.
    rewrite <- Hdet. ring.
  Qed.

  (** Modular congruence corollary: s1 * f + s2 * g === c * f (mod q). *)
  Theorem ntru_sign_verify_mod_q : forall c k0 k1,
    (ntru_s1 c k0 k1 * f + ntru_s2 k0 k1 * g) mod q = (c * f) mod q.
  Proof.
    intros c k0 k1.
    rewrite ntru_sign_verify_exact.
    replace (c * f - k1 * q) with (c * f + (-k1) * q) by ring.
    apply Z_mod_plus. exact Hq.
  Qed.

  (** Zero-error (k0 = k1 = 0) baseline: signature is (c, 0). *)
  Theorem ntru_zero_lattice_vec : forall c,
    ntru_s1 c 0 0 = c /\ ntru_s2 0 0 = 0.
  Proof.
    intros c. unfold ntru_s1, ntru_s2, ntru_v1, ntru_v2. split; ring.
  Qed.

  (** Exact squared Euclidean norm of a signature pair. *)
  Definition ntru_norm_sq (s1 s2 : Z) : Z := s1 * s1 + s2 * s2.

  Theorem ntru_norm_sq_nonneg : forall s1 s2,
    0 <= ntru_norm_sq s1 s2.
  Proof.
    intros s1 s2. unfold ntru_norm_sq.
    pose proof (Z.square_nonneg s1).
    pose proof (Z.square_nonneg s2).
    lia.
  Qed.

  Theorem ntru_norm_sq_neg_sym : forall s1 s2,
    ntru_norm_sq (-s1) (-s2) = ntru_norm_sq s1 s2.
  Proof.
    intros s1 s2. unfold ntru_norm_sq. ring.
  Qed.

  (** Exact signature verification predicate (congruence + norm bound). *)
  Definition ntru_verifies (beta_sq c s1 s2 : Z) : Prop :=
    (s1 * f + s2 * g) mod q = (c * f) mod q /\
    ntru_norm_sq s1 s2 <= beta_sq.

  (** Any rounded trapdoor signature within the norm bound passes verification. *)
  Theorem ntru_signed_verifies : forall beta_sq c k0 k1,
    ntru_norm_sq (ntru_s1 c k0 k1) (ntru_s2 k0 k1) <= beta_sq ->
    ntru_verifies beta_sq c (ntru_s1 c k0 k1) (ntru_s2 k0 k1).
  Proof.
    intros beta_sq c k0 k1 Hnorm.
    split; [apply ntru_sign_verify_mod_q | exact Hnorm].
  Qed.

End NTRUTrapdoor.

(* ========================================================================= *)
(* 2. LOG-DOMAIN / SBP DISCRETE GAUSSIAN KERNEL (ZERO exp(), ZERO R)         *)
(* ========================================================================= *)

Section DiscreteGaussianLog.

  (** In log space, the unnormalized discrete Gaussian exp(-(x-c)^2 / (2*sigma^2))
      has exact integer numerator: -(x - c)^2. *)
  Definition dg_log_w (x c : Z) : Z := -((x - c) * (x - c)).

  Theorem dg_log_nonpos : forall x c,
    dg_log_w x c <= 0.
  Proof.
    intros x c. unfold dg_log_w.
    pose proof (Z.square_nonneg (x - c)) as Hs. lia.
  Qed.

  Theorem dg_log_peak_at_center : forall c,
    dg_log_w c c = 0.
  Proof.
    intros c. unfold dg_log_w. ring.
  Qed.

  Theorem dg_log_eq_zero_iff_center : forall x c,
    dg_log_w x c = 0 <-> x = c.
  Proof.
    intros x c. unfold dg_log_w. split; intro H; [nia | subst; ring].
  Qed.

  (** Exact mirror symmetry around center c (hides the NTRU basis shape). *)
  Theorem dg_log_symmetric : forall c d,
    dg_log_w (c + d) c = dg_log_w (c - d) c.
  Proof.
    intros c d. unfold dg_log_w. ring.
  Qed.

  (** Strict monotonic tail decay as distance |d| grows. *)
  Theorem dg_log_strict_tail_decay : forall c d1 d2,
    0 <= d1 < d2 ->
    dg_log_w (c + d2) c < dg_log_w (c + d1) c.
  Proof.
    intros c d1 d2 [H0 Hlt]. unfold dg_log_w. nia.
  Qed.

  (** Translation invariance (re-centering at 0 preserves weights identically). *)
  Theorem dg_log_shift_invariant : forall x c t,
    dg_log_w (x + t) (c + t) = dg_log_w x c.
  Proof.
    intros x c t. unfold dg_log_w. ring.
  Qed.

  (** Exact log-ratio of two Gaussian samples (pure integer product, zero exp()). *)
  Theorem dg_log_ratio_exact : forall x1 x2 c,
    dg_log_w x1 c - dg_log_w x2 c = (x2 - x1) * (x1 + x2 - 2 * c).
  Proof.
    intros x1 x2 c. unfold dg_log_w. ring.
  Qed.

  (** 2D product Gaussian log-weight = sum of axis log-weights (additive in SBP log). *)
  Definition dg_log_w2 (x y cx cy : Z) : Z :=
    dg_log_w x cx + dg_log_w y cy.

  Theorem dg_log_w2_eq_neg_norm_sq : forall x y cx cy,
    dg_log_w2 x y cx cy = - ntru_norm_sq (x - cx) (y - cy).
  Proof.
    intros x y cx cy. unfold dg_log_w2, dg_log_w, ntru_norm_sq. ring.
  Qed.

  Theorem dg_log_w2_symmetric : forall cx cy dx dy,
    dg_log_w2 (cx + dx) (cy + dy) cx cy = dg_log_w2 (cx - dx) (cy - dy) cx cy.
  Proof.
    intros cx cy dx dy. unfold dg_log_w2, dg_log_w. ring.
  Qed.

End DiscreteGaussianLog.
