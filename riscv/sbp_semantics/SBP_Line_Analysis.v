(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_Line_Analysis.v — N09–N16 Number-Line Wrappers Using Only SBP Words
      and the Two Mirror Adders (SBP_MirrorAdder, SBP_RebasingMirrorAdder).

    Zero casts, zero raw Z, zero carry bits, zero shifters.
    Every operation takes and returns `SbpWord W` (or pairs/rebased pairs of
    `SbpWord W`) for any arbitrary bitwidth `4 <= W`.

    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import N01_SignMirrorLine.
Require Import SBP_MirrorAdder SBP_RebasingMirrorAdder SBP_Line_Core.

Section AnalysisLines.

Variable W : Z.
Hypothesis HW : 4 <= W.

(** ========================================================================= *)
(** N09: RadialDecayLine (+ N09a PrimeSieve, N09b RiemannCalculus)            *)
(** ========================================================================= *)

Definition n09_decay_step   (r d : SbpWord W) : SbpWord W := mult_half_sub W HW r d.
Definition n09_decay_pair   (r d1 d2 : SbpWord W) : SbpWord W := mult_full_sub W HW r d1 d2.
Definition n09_acc_add      (acc term beta : SbpWord W) : SbpRebased W := rsign_half_add W HW acc term beta.
Definition n09_riemann_step (f dx beta : SbpWord W) : SbpRebased W := rmult_half_add W HW f dx beta.

(** ========================================================================= *)
(** N10: PhaseOscillationLine                                                 *)
(** ========================================================================= *)

Definition n10_osc_mul (z1 z2 : SbpComplex W) : SbpComplex W := n07_mul W HW z1 z2.
Definition n10_osc_div (z1 z2 : SbpComplex W) : SbpComplex W := n07_div W HW z1 z2.
Definition n10_osc_rmul (z1 z2 : SbpComplex W) (beta : SbpWord W) : (SbpRebased W * SbpWord W) :=
  n07_rmul W HW z1 z2 beta.

(** ========================================================================= *)
(** N11: GaussianLine                                                         *)
(** ========================================================================= *)

Definition n11_gauss_combine  (t x y : SbpWord W) : SbpWord W := mult_full_add W HW t x y.
Definition n11_gauss_rcombine (t x y beta : SbpWord W) : SbpRebased W := rmult_full_add W HW t x y beta.
Definition n11_gauss_sym      (x : SbpWord W) : SbpWord W := sw_not_sign W HW x.

Theorem n11_gauss_sym_involutive : forall x : SbpWord W, n11_gauss_sym (n11_gauss_sym x) = x.
Proof. intro x. exact (proj1 (sw_klein_four_group W HW x)). Qed.

(** ========================================================================= *)
(** N12: QuadraticLine (Legendre sign via pure XNOR)                          *)
(** ========================================================================= *)

Definition n12_qleg_mul (a b : SbpWord W) : SbpWord W :=
  sw_apply_sign W HW (sw_same_sign_xnor W a b) (sw_one W HW).

Definition n12_qleg_neg (a : SbpWord W) : SbpWord W := sw_not_sign W HW a.

Theorem n12_qleg_mul_comm : forall a b : SbpWord W, n12_qleg_mul a b = n12_qleg_mul b a.
Proof.
  intros a b. unfold n12_qleg_mul. rewrite sw_same_sign_xnor_comm. reflexivity.
Qed.

Theorem n12_qleg_mul_self : forall a : SbpWord W, n12_qleg_mul a a = sw_one W HW.
Proof.
  intro a. unfold n12_qleg_mul. rewrite sw_same_sign_xnor_refl. reflexivity.
Qed.

(** ========================================================================= *)
(** N13: SignedCFLine (+ N13a–N13f Kuttaka / Ramanujan / Pade)                *)
(** ========================================================================= *)

Definition n13_kuttaka_step  (a b : SbpWord W) : SbpWord W := sign_half_sub W HW a b.
Definition n13_kuttaka_pivot (a b c : SbpWord W) : SbpWord W := sign_full_sub W HW a b c.
Definition n13_cf_recip      (x : SbpWord W) : SbpWord W := sw_not_mult W HW x.
Definition n13_cf_rstep      (a b beta : SbpWord W) : SbpRebased W := rsign_half_sub W HW a b beta.
Definition n13_det2          (a b c d : SbpWord W) : SbpWord W :=
  sign_half_sub W HW (mult_half_add W HW a d) (mult_half_add W HW b c).

Theorem n13_cf_recip_involutive : forall x : SbpWord W, n13_cf_recip (n13_cf_recip x) = x.
Proof. intro x. exact (proj1 (proj2 (sw_klein_four_group W HW x))). Qed.

(** ========================================================================= *)
(** N14: DivisorConvLine                                                      *)
(** ========================================================================= *)

Definition n14_conv_term (a b : SbpWord W) : SbpWord W := mult_half_add W HW a b.
Definition n14_conv_acc  (acc term beta : SbpWord W) : SbpRebased W := rsign_half_add W HW acc term beta.
Definition n14_conv_diff (a b beta : SbpWord W) : SbpRebased W := rsign_half_sub W HW a b beta.

(** ========================================================================= *)
(** N15: VonMangoldtLine (+ N15a WeightedPnt)                                 *)
(** ========================================================================= *)

Definition n15_weight_mul    (wt v : SbpWord W) : SbpWord W := mult_half_add W HW wt v.
Definition n15_chebyshev_acc (acc term beta : SbpWord W) : SbpRebased W := rsign_half_add W HW acc term beta.
Definition n15_interval_diff (hi lo : SbpWord W) : SbpWord W := sign_half_sub W HW hi lo.

(** ========================================================================= *)
(** N16: RadicalLine                                                          *)
(** ========================================================================= *)

Definition n16_rad_mul  (p q : SbpWord W) : SbpWord W := mult_half_add W HW p q.
Definition n16_rad_div  (p q : SbpWord W) : SbpWord W := mult_half_sub W HW p q.
Definition n16_rad_rmul (p q beta : SbpWord W) : SbpRebased W := rmult_half_add W HW p q beta.

End AnalysisLines.
