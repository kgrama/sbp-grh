(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_Line_Algebra.v — N17–N33 Number-Line Wrappers Using Only SBP Words
      and the Two Mirror Adders (SBP_MirrorAdder, SBP_RebasingMirrorAdder).

    Zero casts, zero raw Z, zero carry bits, zero shifters.
    Every operation takes and returns `SbpWord W` (or pairs/rebased pairs of
    `SbpWord W`) for any arbitrary bitwidth `4 <= W`.

    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import N01_SignMirrorLine.
Require Import SBP_MirrorAdder SBP_RebasingMirrorAdder SBP_Line_Core.

Section AlgebraLines.

Variable W : Z.
Hypothesis HW : 4 <= W.

(** ========================================================================= *)
(** N17: SiegelPigeonholeLine (+ N17a LatticeCovolume)                        *)
(** ========================================================================= *)

Definition n17_height_add (a b beta : SbpWord W) : SbpRebased W := rmult_half_add W HW a b beta.
Definition n17_gram_det   (a b c d : SbpWord W) : SbpWord W :=
  sign_half_sub W HW (mult_half_add W HW a d) (mult_half_add W HW b c).

(** ========================================================================= *)
(** N18: LiouvilleLine                                                        *)
(** ========================================================================= *)

Definition n18_gap_sub    (a b beta : SbpWord W) : SbpRebased W := rsign_half_sub W HW a b beta.
Definition n18_power_diff (a b c beta : SbpWord W) : SbpRebased W := rmult_full_add W HW a b c beta.

(** ========================================================================= *)
(** N19: ResidueModLine                                                       *)
(** ========================================================================= *)

Definition n19_res_add  (a b : SbpWord W) : SbpWord W := sign_half_add W HW a b.
Definition n19_res_sub  (a b : SbpWord W) : SbpWord W := sign_half_sub W HW a b.
Definition n19_unit_mul (a b : SbpWord W) : SbpWord W := mult_half_add W HW a b.
Definition n19_unit_inv (a : SbpWord W) : SbpWord W := sw_not_mult W HW a.

(** ========================================================================= *)
(** N20: AffineCocycleLine (+ N20a BlochKatoCohom)                            *)
(** ========================================================================= *)

Definition n20_cocycle_add (a b c : SbpWord W) : SbpWord W := sign_full_add W HW a b c.
Definition n20_coboundary  (a b : SbpWord W) : SbpWord W := sign_half_sub W HW a b.
Definition n20_cup         (a b : SbpWord W) : SbpWord W := mult_half_add W HW a b.

(** ========================================================================= *)
(** N21: EisensteinLine (+ N21a EisensteinNormParity)                         *)
(** ========================================================================= *)

Definition n21_norm_pair       (a b c : SbpWord W) : SbpWord W := sign_full_add W HW a b c.
Definition n21_eisenstein_step (acc term beta : SbpWord W) : SbpRebased W := rsign_half_add W HW acc term beta.

(** ========================================================================= *)
(** N22: HadamardLine (carry-free & rebasing butterfly)                       *)
(** ========================================================================= *)

Definition n22_butterfly (a b : SbpWord W) : (SbpWord W * SbpWord W) :=
  (sign_half_add W HW a b, sign_half_sub W HW a b).

Definition n22_rbutterfly (a b beta : SbpWord W) : (SbpRebased W * SbpRebased W) :=
  (rsign_half_add W HW a b beta, rsign_half_sub W HW a b beta).

(** ========================================================================= *)
(** N23: IdeleNormLine                                                        *)
(** ========================================================================= *)

Definition n23_idele_prod (a b c beta : SbpWord W) : SbpRebased W := rmult_full_add W HW a b c beta.
Definition n23_idele_quot (a b beta : SbpWord W) : SbpRebased W := rmult_half_sub W HW a b beta.

(** ========================================================================= *)
(** N24: ExplicitSpectralLine                                                 *)
(** ========================================================================= *)

Definition n24_dual_pair    (a b : SbpWord W) : (SbpWord W * SbpWord W) :=
  (mult_half_add W HW a b, sign_half_add W HW a b).
Definition n24_spectral_sub (a b beta : SbpWord W) : SbpRebased W := rsign_half_sub W HW a b beta.

(** ========================================================================= *)
(** N25: LogDerivRayLine                                                      *)
(** ========================================================================= *)

Definition n25_logderiv_step (a b beta : SbpWord W) : SbpRebased W := rmult_half_sub W HW a b beta.
Definition n25_ray_acc       (acc term beta : SbpWord W) : SbpRebased W := rsign_half_add W HW acc term beta.

(** ========================================================================= *)
(** N26: ComplexPrimitiveLine                                                 *)
(** ========================================================================= *)

Definition n26_char_mul  (z1 z2 : SbpComplex W) : SbpComplex W := n07_mul W HW z1 z2.
Definition n26_char_conj (z : SbpComplex W) : SbpComplex W := n07_conj W HW z.

(** ========================================================================= *)
(** N27: RebaseIntegralLine                                                   *)
(** ========================================================================= *)

Definition n27_int_step   (acc d beta : SbpWord W) : SbpRebased W := rsign_half_add W HW acc d beta.
Definition n27_int_rscale (a b beta : SbpWord W) : SbpRebased W := rmult_half_add W HW a b beta.

(** ========================================================================= *)
(** N28: HyperbolicLine (+ N28a/N28b Atanh Pade/CF)                           *)
(** ========================================================================= *)

Definition n28_boost_add      (a b : SbpWord W) : SbpWord W := sign_half_add W HW a b.
Definition n28_boost_sub      (a b : SbpWord W) : SbpWord W := sign_half_sub W HW a b.
Definition n28_minkowski_pair (a b : SbpWord W) : (SbpWord W * SbpWord W) :=
  (mult_half_add W HW a b, sign_half_sub W HW a b).

(** ========================================================================= *)
(** N29: CurveLine                                                            *)
(** ========================================================================= *)

Definition n29_tangent_step (p v beta : SbpWord W) : SbpRebased W := rsign_half_add W HW p v beta.
Definition n29_arc_combine  (a b c beta : SbpWord W) : SbpRebased W := rmult_full_add W HW a b c beta.

(** ========================================================================= *)
(** N30: EllipticLine (+ N30a WeierstrassLattice)                             *)
(** ========================================================================= *)

Definition n30_chord_slope   (dy dx beta : SbpWord W) : SbpRebased W := rmult_half_sub W HW dy dx beta.
Definition n30_point_combine (a b c beta : SbpWord W) : SbpRebased W := rsign_full_add W HW a b c beta.

(** ========================================================================= *)
(** N31: ShtukaLine (+ N31a ShtukaEntropy)                                    *)
(** ========================================================================= *)

Definition n31_minor2      (ad bc : SbpWord W) : SbpWord W := sign_half_sub W HW ad bc.
Definition n31_entropy_acc (a b c beta : SbpWord W) : SbpRebased W := rmult_full_add W HW a b c beta.
Definition n31_frob_step   (a b : SbpWord W) : SbpWord W := sign_half_add W HW a b.

(** ========================================================================= *)
(** N32: TwoReadingsSolversLine                                               *)
(** ========================================================================= *)

Definition n32_linear_add (a b : SbpWord W) : SbpWord W := sbp_half_add W HW AxSign a b.
Definition n32_linear_sub (a b : SbpWord W) : SbpWord W := sbp_half_sub W HW AxSign a b.
Definition n32_mult_add   (a b : SbpWord W) : SbpWord W := sbp_half_add W HW AxMult a b.
Definition n32_mult_sub   (a b : SbpWord W) : SbpWord W := sbp_half_sub W HW AxMult a b.
Definition n32_dual_radd  (ax : MirrorAxis) (a b beta : SbpWord W) : SbpRebased W :=
  r_half_add W HW ax a b beta.
Definition n32_dual_rsub  (ax : MirrorAxis) (a b beta : SbpWord W) : SbpRebased W :=
  r_half_sub W HW ax a b beta.

(** ========================================================================= *)
(** N33: TensorGeometryLine                                                   *)
(** ========================================================================= *)

Definition n33_contract2      (a b beta : SbpWord W) : SbpRebased W := rsign_half_add W HW a b beta.
Definition n33_tracefree_step (a b beta : SbpWord W) : SbpRebased W := rsign_half_sub W HW a b beta.
Definition n33_conformal_mul  (a b beta : SbpWord W) : SbpRebased W := rmult_half_add W HW a b beta.
Definition n33_curv_diff      (a b c beta : SbpWord W) : SbpRebased W := rsign_full_sub W HW a b c beta.

End AlgebraLines.
