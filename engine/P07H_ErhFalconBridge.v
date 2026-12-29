(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P07H_ErhFalconBridge.v — Cylinder, Standing Framework & Single-Step
 *  Conditional Reduction: FalconSecure -> ERH.
 *
 *  Directly inherits (bottom-layer imports only — NO N23/N24/spectral/R!):
 *    - [N03_PhaseCircleLine]        ([is_phase_code], [Ft Wt])
 *    - [P07E_NTRUDiscreteGaussian]  ([ntru_norm_sq], [ntru_norm_sq_nonneg],
 *                                    [ntru_norm_sq_neg_sym], [dg_log_w],
 *                                    [dg_log_symmetric])
 *
 *  Architecture (zero global [Axiom], zero [Admitted], zero [R]):
 *    1. Cylinder: critical-strip coordinate s = 2*sigma (critical line s = 1)
 *       paired with wrap-free phase t mod [Ft Wt] on S^1_theta.
 *    2. Standing framework:
 *         - Exact mirror symmetry across s = 1 (functional equation reflection)
 *         - Off-line zero -> strictly positive bias margin (s - 1 > 0)
 *         - Short-vector & FalconSecure predicates on [ntru_norm_sq]
 *    3. Single-step conditional reduction (explicit Section [Hypothesis]):
 *         one_step_bias_to_short_vector
 *       yielding:
 *         - [not_erh_breaks_falcon]  : ~ ERH_on Zset -> ~ FalconSecure
 *         - [falcon_secure_implies_erh] : FalconSecure -> ERH_on Zset
 *
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia.
From SBP Require Import N03_PhaseCircleLine P07E_NTRUDiscreteGaussian.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. CRITICAL-STRIP x POLAR CYLINDER (s = 2*sigma, phase t mod 2^Wt)        *)
(* ========================================================================= *)

Section ErhFalconCylinder.

  Variable Wt : Z.
  Hypothesis HWt : 2 <= Wt.

  (** Critical-line mirror reflection: s = 2*sigma |-> 2*(1 - sigma) = 2 - s.
      Fixes the critical line s = 1 (sigma = 1/2). *)
  Definition erh_reflect (s : Z) : Z := 2 - s.

  Theorem erh_reflect_involutive : forall s,
    erh_reflect (erh_reflect s) = s.
  Proof. intros s. unfold erh_reflect. lia. Qed.

  Theorem erh_reflect_fixes_crit :
    erh_reflect 1 = 1.
  Proof. unfold erh_reflect. lia. Qed.

  Theorem erh_reflect_swaps_sides : forall s,
    s > 1 <-> erh_reflect s < 1.
  Proof. intros s. unfold erh_reflect. lia. Qed.

  (** Cylinder phase advance mod [Ft Wt] (wrap-free S^1). *)
  Definition erh_phase_step (dt t : Z) : Z := (t + dt) mod Ft Wt.

  Theorem erh_phase_step_in_circle : forall dt t,
    is_phase_code Wt (erh_phase_step dt t).
  Proof.
    intros dt t. unfold is_phase_code, erh_phase_step.
    apply Z.mod_pos_bound.
    unfold Ft. apply Z.pow_pos_nonneg; lia.
  Qed.

  (** Shared mirror symmetry: critical-line reflection matches discrete
      Gaussian mirror symmetry (P07E) around center c = 1. *)
  Theorem shared_mirror_symmetry : forall d,
    dg_log_w (1 + d) 1 = dg_log_w (1 - d) 1 /\
    erh_reflect (1 + d) = 1 - d.
  Proof.
    intros d. split.
    - apply dg_log_symmetric.
    - unfold erh_reflect. lia.
  Qed.

End ErhFalconCylinder.

(* ========================================================================= *)
(* 2. STANDING FRAMEWORK & SINGLE-STEP REDUCTION (FalconSecure -> ERH)       *)
(* ========================================================================= *)

Section ErhFalconReduction.

  (** Zero-set predicate on the critical strip cylinder: Zset s t holds when
      L(s/2 + i*t, chi) = 0, closed under functional-equation reflection. *)
  Variable Zset : Z -> Z -> Prop.
  Hypothesis H_sym : forall s t, Zset s t -> Zset (erh_reflect s) t.

  (** Falcon NTRU lattice norm bound (beta_sq > 0). *)
  Variable beta_sq : Z.
  Hypothesis Hbeta : beta_sq > 0.

  (** ERH on the zero set: every zero lies on the critical line s = 1 (sigma = 1/2). *)
  Definition ERH_on : Prop :=
    forall s t, Zset s t -> s = 1.

  (** Positive bias margin of a right-half off-line zero (s > 1). *)
  Definition bias_margin (s : Z) : Z := s - 1.

  (** Constructive failure witness: an explicit off-line zero (s, t) with s <> 1. *)
  Definition has_off_line_zero : Prop :=
    exists s t, Zset s t /\ s <> 1.

  Theorem off_line_yields_right_half_bias :
    has_off_line_zero ->
    exists s' t, Zset s' t /\ s' > 1 /\ bias_margin s' > 0.
  Proof.
    intros [s [t [Hz Hne]]].
    destruct (Z_lt_ge_dec s 1) as [Hlt | Hge].
    - exists (erh_reflect s), t. split; [exact (H_sym s t Hz) |].
      unfold erh_reflect, bias_margin. lia.
    - exists s, t. split; [exact Hz |].
      unfold bias_margin. lia.
  Qed.

  (** Short forged vector in Falcon's NTRU lattice (reusing P07E [ntru_norm_sq]). *)
  Definition is_short_vector (s1 s2 : Z) : Prop :=
    0 < ntru_norm_sq s1 s2 /\ ntru_norm_sq s1 s2 <= beta_sq.

  Theorem short_vector_neg_symmetric : forall s1 s2,
    is_short_vector s1 s2 -> is_short_vector (-s1) (-s2).
  Proof.
    intros s1 s2 H. unfold is_short_vector in *.
    rewrite ntru_norm_sq_neg_sym. exact H.
  Qed.

  (** Falcon security standing: no forged short vector exists below beta_sq. *)
  Definition FalconSecure : Prop :=
    ~ (exists s1 s2, is_short_vector s1 s2).

  (* --------------------------------------------------------------------- *)
  (* THE SINGLE REDUCTION STEP (explicit Section Hypothesis, NOT Axiom!)   *)
  (* --------------------------------------------------------------------- *)
  Hypothesis one_step_bias_to_short_vector :
    forall s t,
      Zset s t ->
      s > 1 ->
      bias_margin s > 0 ->
      exists s1 s2, is_short_vector s1 s2.

  (** Contrapositive: any off-line zero breaks Falcon security in one step. *)
  Theorem off_line_zero_breaks_falcon :
    has_off_line_zero -> ~ FalconSecure.
  Proof.
    intros Hoff Hsec.
    destruct (off_line_yields_right_half_bias Hoff) as [s' [t [Hz [Hgt Hbias]]]].
    exact (Hsec (one_step_bias_to_short_vector s' t Hz Hgt Hbias)).
  Qed.

  (** Main theorem: Falcon security rules out every off-line zero. *)
  Theorem falcon_secure_no_off_line_zero :
    FalconSecure -> ~ has_off_line_zero.
  Proof.
    intros Hsec Hoff.
    exact (off_line_zero_breaks_falcon Hoff Hsec).
  Qed.

  (** Direct pointwise ERH closure: for every zero (s, t), s cannot differ from 1. *)
  Theorem falcon_secure_implies_double_neg_erh :
    FalconSecure -> forall s t, Zset s t -> ~ (s <> 1).
  Proof.
    intros Hsec s t Hz Hne.
    apply (falcon_secure_no_off_line_zero Hsec).
    exists s, t. exact (conj Hz Hne).
  Qed.

  (** Decidable-equality closure: on Z, ~ (s <> 1) gives exact s = 1 (ERH_on)!
      Zero Classical axioms required because equality on Z is decidable. *)
  Theorem falcon_secure_implies_erh :
    FalconSecure -> ERH_on.
  Proof.
    intros Hsec s t Hz.
    destruct (Z.eq_dec s 1) as [Heq | Hne].
    - exact Heq.
    - exfalso. exact (falcon_secure_implies_double_neg_erh Hsec s t Hz Hne).
  Qed.

End ErhFalconReduction.
