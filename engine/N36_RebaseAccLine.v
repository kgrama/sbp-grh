(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N36_RebaseAccLine.v — dot, GEMV and GEMM on one number line: products
    about 1.0, sums about the sign mirror.

    A base is a point b of the line: left of 1.0 it is below 1, at 1.0 it is 1,
    right of 1.0 it is above 1. A code d of a block with base b sits at
    d / Q' * (b - one) from 1.0. Per term (P00I plane_ms_add):
      product axis   the two positions add about 1.0
      sum axis       the product's distance from the sign mirror, on the side
                     its sign gives, adds about the sign mirror
    The two distances of one position differ by the mirror gap one - msb
    (P00I hinge_dual_anchor_step), so the switch is one add.

    The accumulator is the signed sum of sign-mirror distances. ldot, lgemv
    and lgemm are written once over the record sline; P12A sbp_line is the SBP
    word instance that extraction uses.

      place_geo, mul_is_add   a position reads as the value, the add as the
                              product, for every base
      term_dist               a term is sign * (gap + d_w b_w/Q_w + d_x b_x/Q_x)
      ldot_dist, lgemv_dist, lgemm_dist   the accumulator is the sum of them
      ldot_tile               tiles merge by one add
      sum_rebase              a change of the sum's base keeps its value

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Lra List.
From SBP Require Import P00F_TwoReadings N05_ContinuousLine.
Import ListNotations.
Open Scope R_scope.

(** ** 1. The algorithms, once, over any line *)

(** Operands W and X, products P about 1.0, sums A about the sign mirror. *)
Record sline (W X P A : Type) : Type := mk_sline {
  s_mul : W -> X -> P; s_switch : P -> A; s_add : A -> A -> A }.
Arguments mk_sline {W X P A}.
Arguments s_mul {W X P A}.
Arguments s_switch {W X P A}.
Arguments s_add {W X P A}.

Section Generic.
Context {W X P A : Type}.
Variable L : sline W X P A.

Definition lstep (a : A) (p : W * X) : A :=
  s_add L a (s_switch L (s_mul L (fst p) (snd p))).

Definition ldot (a : A) (ws : list W) (xs : list X) : A :=
  fold_left lstep (combine ws xs) a.

(** y + M x, M by rows. *)
Definition lgemv (M : list (list W)) (x : list X) (y : list A) : list A :=
  map (fun p => ldot (snd p) (fst p) x) (combine M y).

(** C + M N, M by rows, N by columns. *)
Definition lgemm (M : list (list W)) (N : list (list X)) (C : list (list A))
  : list (list A) :=
  map (fun p => map (fun q => ldot (snd q) (fst p) (fst q)) (combine N (snd p)))
      (combine M C).
End Generic.

(** ** 2. The continuous line *)

(** A sign, a code position in its own word, and its base's point. *)
Record bop : Type := mk_bop { bo_sg : R; bo_pos : R; bo_base : R }.

Fixpoint rsum (l : list R) : R :=
  match l with [] => 0 | x :: r => x + rsum r end.

Lemma rsum_app : forall a b, rsum (a ++ b) = rsum a + rsum b.
Proof. induction a as [| x a IH]; intros b; simpl; [ring | rewrite IH; ring]. Qed.

Section OneLine.

(** Codes per step Q, log step lnG, the 1.0 and sign mirrors, and the sign
    mirror of the accumulator's line. *)
Variables Q lnG one msb amsb : R.
Hypothesis HQ : 0 < Q.
(** The operand words: codes per idx step and 1.0. *)
Variables Qw Qx onew onex : R.
Hypothesis HQw : 0 < Qw.
Hypothesis HQx : 0 < Qx.

Definition base_ln (b : R) : R := off Q lnG (b - one).

Definition place (Q' one' : R) (o : bop) : R :=
  cline_scale one ((bo_pos o - one') / Q') (bo_base o).

Definition bop_val (Q' one' : R) (o : bop) : R :=
  bo_sg o * geo Q' (base_ln (bo_base o)) (bo_pos o - one').

Theorem place_geo : forall Q' one' o, 0 < Q' ->
  geo Q lnG (place Q' one' o - one) = geo Q' (base_ln (bo_base o)) (bo_pos o - one').
Proof.
  intros Q' one' o H. unfold geo, place, base_ln, off, cline_scale. f_equal. field. lra.
Qed.

Definition mul_pos (w x : bop) : R * R :=
  (bo_sg w * bo_sg x, cline_add one (place Qw onew w) (place Qx onex x)).

Theorem mul_is_add : forall w x,
  fst (mul_pos w x) * geo Q lnG (snd (mul_pos w x) - one)
  = bop_val Qw onew w * bop_val Qx onex x.
Proof.
  intros w x. unfold mul_pos, bop_val. cbn [fst snd].
  rewrite <- (place_geo Qw onew w HQw), <- (place_geo Qx onex x HQx). unfold cline_add.
  match goal with |- _ * geo _ _ (?a + ?b - one - one) = _ =>
    replace (a + b - one - one) with ((a - one) + (b - one)) by ring end.
  rewrite geo_add_is_product by exact HQ. ring.
Qed.

(** The product's sign-mirror distance, set on the accumulator's line. *)
Definition dist_switch (p : R * R) : R := amsb + fst p * (snd p - msb).

Definition line_R : sline bop bop (R * R) R :=
  mk_sline mul_pos dist_switch (cline_add amsb).

Definition term (p : bop * bop) : R :=
  let m := mul_pos (fst p) (snd p) in fst m * (snd m - msb).

Theorem term_dist : forall w x,
  term (w, x) = bo_sg w * bo_sg x *
    ((one - msb) + (bo_pos w - onew) / Qw * (bo_base w - one)
                 + (bo_pos x - onex) / Qx * (bo_base x - one)).
Proof. intros w x. unfold term, mul_pos, place, cline_add, cline_scale. cbn [fst snd]. ring. Qed.

Definition dsum (ws xs : list bop) : R := rsum (map term (combine ws xs)).

Theorem ldot_dist : forall ws xs a,
  ldot line_R a ws xs - amsb = (a - amsb) + dsum ws xs.
Proof.
  intros ws xs. unfold ldot, dsum. generalize (combine ws xs).
  induction l as [| p l IH]; intros a; cbn [fold_left map rsum]; [ring |].
  rewrite IH. unfold lstep, term, dist_switch, line_R, cline_add.
  cbn [s_add s_switch s_mul]. unfold dist_switch. ring.
Qed.

Theorem ldot_tile : forall w1 x1 w2 x2 a, length w1 = length x1 ->
  cline_add amsb (ldot line_R a w1 x1) (ldot line_R amsb w2 x2)
  = ldot line_R a (w1 ++ w2) (x1 ++ x2).
Proof.
  intros w1 x1 w2 x2 a Hl.
  pose proof (ldot_dist w1 x1 a) as E1. pose proof (ldot_dist w2 x2 amsb) as E2.
  pose proof (ldot_dist (w1 ++ w2) (x1 ++ x2) a) as E3.
  assert (E : dsum (w1 ++ w2) (x1 ++ x2) = dsum w1 x1 + dsum w2 x2).
  { unfold dsum. rewrite <- rsum_app, <- map_app. f_equal. f_equal. clear - Hl.
    revert x1 Hl. induction w1 as [| w w1 IH]; intros [| x x1] Hl;
      simpl in *; try discriminate; [reflexivity |]. f_equal. apply IH. congruence. }
  unfold cline_add. lra.
Qed.

(** Base b to base c: the distance scales by b / c and distance * base stays. *)
Theorem sum_rebase : forall b c a, c <> 0 ->
  (cline_scale amsb (b / c) a - amsb) * c = (a - amsb) * b.
Proof. intros b c a Hc. unfold cline_scale. field. exact Hc. Qed.

Theorem lgemv_dist : forall A x y,
  lgemv line_R A x y = map (fun p => snd p + dsum (fst p) x) (combine A y).
Proof.
  intros A x y. apply map_ext. intros p. pose proof (ldot_dist (fst p) x (snd p)). lra.
Qed.

Theorem lgemm_dist : forall A N C,
  lgemm line_R A N C
  = map (fun p => map (fun q => snd q + dsum (fst p) (fst q)) (combine N (snd p)))
        (combine A C).
Proof.
  intros A N C. apply map_ext. intros p. apply map_ext. intros q.
  pose proof (ldot_dist (fst p) (fst q) (snd q)). lra.
Qed.

End OneLine.
