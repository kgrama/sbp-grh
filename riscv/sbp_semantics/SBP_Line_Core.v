(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_Line_Core.v — N01–N08 Number-Line Wrappers Using Only SBP Words
      and the Two Mirror Adders (SBP_MirrorAdder, SBP_RebasingMirrorAdder).

    Zero casts, zero raw Z, zero carry bits, zero shifters.
    Every operation takes and returns `SbpWord W` (or pairs/rebased pairs of
    `SbpWord W`) for any arbitrary bitwidth `4 <= W`.

    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import P00_NumberLine N01_SignMirrorLine.
Require Import SBP_MirrorAdder SBP_RebasingMirrorAdder.

Section CoreLines.

Variable W : Z.
Hypothesis HW : 4 <= W.

(** ========================================================================= *)
(** N01: SignMirrorLine                                                       *)
(** ========================================================================= *)

Definition n01_neg       (a : SbpWord W) : SbpWord W := sw_not_sign W HW a.
Definition n01_recip     (a : SbpWord W) : SbpWord W := sw_not_mult W HW a.
Definition n01_flip_msb  (a : SbpWord W) : SbpWord W := sw_not_msb W HW a.
Definition n01_same_sign (a b : SbpWord W) : bool := sw_same_sign_xnor W a b.
Definition n01_add       (a b : SbpWord W) : SbpWord W := sign_half_add W HW a b.
Definition n01_sub       (a b : SbpWord W) : SbpWord W := sign_half_sub W HW a b.
Definition n01_mul       (a b : SbpWord W) : SbpWord W := mult_half_add W HW a b.
Definition n01_div       (a b : SbpWord W) : SbpWord W := mult_half_sub W HW a b.
Definition n01_cancel_0  (a b : SbpWord W) : SbpWord W := sign_cancel_zero W HW a b.

Theorem n01_klein4 : forall a : SbpWord W,
  n01_neg (n01_neg a) = a /\
  n01_recip (n01_recip a) = a /\
  n01_flip_msb (n01_flip_msb a) = a /\
  n01_neg (n01_recip a) = n01_recip (n01_neg a).
Proof. exact (sw_klein_four_group W HW). Qed.

Theorem n01_cancel_zero_spec : forall a : SbpWord W,
  n01_cancel_0 a (n01_neg a) = sw_zero W HW.
Proof. exact (sign_cancel_zero_spec W HW). Qed.

(** ========================================================================= *)
(** N02: RadialLogLine                                                        *)
(** ========================================================================= *)

Definition n02_invert (rho : SbpWord W) : SbpWord W := sw_not_sign W HW rho.
Definition n02_mul    (r1 r2 : SbpWord W) : SbpWord W := mult_half_add W HW r1 r2.
Definition n02_div    (r1 r2 : SbpWord W) : SbpWord W := mult_half_sub W HW r1 r2.
Definition n02_mul3   (r1 r2 r3 : SbpWord W) : SbpWord W := mult_full_add W HW r1 r2 r3.
Definition n02_rmul   (r1 r2 beta : SbpWord W) : SbpRebased W := rmult_half_add W HW r1 r2 beta.
Definition n02_rdiv   (r1 r2 beta : SbpWord W) : SbpRebased W := rmult_half_sub W HW r1 r2 beta.
Definition n02_is_ext (rho : SbpWord W) : bool := sw_is_pos_half W rho.

Theorem n02_invert_involutive : forall r : SbpWord W, n02_invert (n02_invert r) = r.
Proof. intro r. exact (proj1 (sw_klein_four_group W HW r)). Qed.

(** ========================================================================= *)
(** N03: PhaseCircleLine                                                      *)
(** ========================================================================= *)

Definition n03_conj      (t : SbpWord W) : SbpWord W := sw_not_sign W HW t.
Definition n03_neg       (t : SbpWord W) : SbpWord W := sw_not_msb W HW t.
Definition n03_imag_refl (t : SbpWord W) : SbpWord W := sw_not_mult W HW t.
Definition n03_add       (t1 t2 : SbpWord W) : SbpWord W := sign_half_add W HW t1 t2.
Definition n03_sub       (t1 t2 : SbpWord W) : SbpWord W := sign_half_sub W HW t1 t2.
Definition n03_add3      (t1 t2 t3 : SbpWord W) : SbpWord W := sign_full_add W HW t1 t2 t3.
Definition n03_radd      (t1 t2 beta : SbpWord W) : SbpRebased W := rsign_half_add W HW t1 t2 beta.

Theorem n03_add_comm : forall t1 t2 : SbpWord W, n03_add t1 t2 = n03_add t2 t1.
Proof. exact (sign_half_add_comm W HW). Qed.

(** ========================================================================= *)
(** N05: ContinuousLine                                                       *)
(** ========================================================================= *)

Definition n05_add   (x y : SbpWord W) : SbpWord W := sign_half_add W HW x y.
Definition n05_sub   (x y : SbpWord W) : SbpWord W := sign_half_sub W HW x y.
Definition n05_radd  (x y beta : SbpWord W) : SbpRebased W := rsign_half_add W HW x y beta.
Definition n05_rsub  (x y beta : SbpWord W) : SbpRebased W := rsign_half_sub W HW x y beta.
Definition n05_mul   (x y : SbpWord W) : SbpWord W := mult_half_add W HW x y.
Definition n05_div   (x y : SbpWord W) : SbpWord W := mult_half_sub W HW x y.
Definition n05_scale (x y s : SbpWord W) : SbpWord W := mult_full_add W HW x y s.

Theorem n05_add_id_r : forall x : SbpWord W, n05_add x (sw_msb W HW) = x.
Proof. exact (sign_half_add_id_r W HW). Qed.

(** ========================================================================= *)
(** N06: RebaseLine                                                           *)
(** ========================================================================= *)

Definition n06_invert      (b : SbpWord W) : SbpWord W := sw_not_sign W HW b.
Definition n06_compose     (b1 b2 : SbpWord W) : SbpWord W := sign_half_add W HW b1 b2.
Definition n06_ratio       (b1 b2 : SbpWord W) : SbpWord W := sign_half_sub W HW b1 b2.
Definition n06_compose3    (b1 b2 b3 : SbpWord W) : SbpWord W := sign_full_add W HW b1 b2 b3.
Definition n06_step_coarse (b : SbpWord W) : SbpWord W := beta_step_coarse W HW b.
Definition n06_step_fine   (b : SbpWord W) : SbpWord W := beta_step_fine W HW b.
Definition n06_rcompose    (b1 b2 beta : SbpWord W) : SbpRebased W := rsign_half_add W HW b1 b2 beta.

Theorem n06_ratio_self : forall b : SbpWord W, n06_ratio b b = sw_msb W HW.
Proof. exact (sign_half_sub_self W HW). Qed.

(** ========================================================================= *)
(** N07: ComplexLine (polar pair of SBP words)                                *)
(** ========================================================================= *)

Definition SbpComplex : Type := (SbpWord W * SbpWord W)%type.

Definition n07_conj (z : SbpComplex) : SbpComplex :=
  (fst z, sw_not_sign W HW (snd z)).

Definition n07_neg (z : SbpComplex) : SbpComplex :=
  (fst z, sw_not_msb W HW (snd z)).

Definition n07_mul (z1 z2 : SbpComplex) : SbpComplex :=
  (mult_half_add W HW (fst z1) (fst z2),
   sign_half_add W HW (snd z1) (snd z2)).

Definition n07_div (z1 z2 : SbpComplex) : SbpComplex :=
  (mult_half_sub W HW (fst z1) (fst z2),
   sign_half_sub W HW (snd z1) (snd z2)).

Definition n07_mul3 (z1 z2 z3 : SbpComplex) : SbpComplex :=
  (mult_full_add W HW (fst z1) (fst z2) (fst z3),
   sign_full_add W HW (snd z1) (snd z2) (snd z3)).

Definition n07_rmul (z1 z2 : SbpComplex) (beta : SbpWord W) : (SbpRebased W * SbpWord W) :=
  (rmult_half_add W HW (fst z1) (fst z2) beta,
   sign_half_add W HW (snd z1) (snd z2)).

Definition n07_rdiv (z1 z2 : SbpComplex) (beta : SbpWord W) : (SbpRebased W * SbpWord W) :=
  (rmult_half_sub W HW (fst z1) (fst z2) beta,
   sign_half_sub W HW (snd z1) (snd z2)).

Theorem n07_conj_involutive : forall z : SbpComplex, n07_conj (n07_conj z) = z.
Proof.
  intros [r t]. unfold n07_conj. simpl.
  rewrite (proj1 (sw_klein_four_group W HW t)). reflexivity.
Qed.

(** ========================================================================= *)
(** N08: SentinelLine                                                         *)
(** ========================================================================= *)

Definition n08_classify    (w : SbpWord W) : SbpClass := sw_classify W w.
Definition n08_sign        (w : SbpWord W) : option SbpSign := sw_sign W w.
Definition n08_is_sentinel (w : SbpWord W) : bool := sw_is_sentinel_b W w.
Definition n08_is_finite   (w : SbpWord W) : bool := sw_is_finite_b W w.
Definition n08_zero        : SbpWord W := sw_zero W HW.
Definition n08_neg_inf     : SbpWord W := sw_neg_inf W HW.
Definition n08_pos_inf     : SbpWord W := sw_pos_inf W HW.
Definition n08_nan         : SbpWord W := sw_nan W HW.
Definition n08_cancel_zero (a b : SbpWord W) : SbpWord W := sign_cancel_zero W HW a b.

Theorem n08_zero_has_no_sign : n08_sign n08_zero = None.
Proof.
  unfold n08_sign, n08_zero. apply sw_sign_none_iff_sentinel; [exact HW |].
  unfold sw_is_sentinel, is_sentinel, c_zero. left. reflexivity.
Qed.

Theorem n08_nan_has_no_sign : n08_sign n08_nan = None.
Proof.
  unfold n08_sign, n08_nan. apply sw_sign_none_iff_sentinel; [exact HW |].
  unfold sw_is_sentinel, is_sentinel, c_nan. right. right. right. reflexivity.
Qed.

End CoreLines.
