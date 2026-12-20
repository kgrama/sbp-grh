(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87r_PolarWindowIntercepts.v — Two-Intercept Polar Window Principle on the
    SBP Radial Number Line (P87 composed analysis series).

    Singular cylinder-native formulation of the two-scale window criterion
    (`IsPolar.exists_window_sub_mul_le`): two intercepts `0 < a < b` on the
    radial number line split `(0, infty)` into left (`0 < v <= a`), window
    (`a <= v <= b`), and right (`b <= v`):
      1. `two_intercept_pointwise_nonneg`: if `F v > eps` on `[a, b]` and
         `F v - eps >= - B * exp v` on `(0, infty)` (with `2 <= R`, `0 <= B`),
         then for EVERY non-negative weight `w` and EVERY `v > 0`:
           `0 <= w v * (B * exp ((R - 2) * a) * exp (- R * v) +
                        B * exp (- b) * exp (- v) +
                        exp (- 3 * v) * (F v - eps))`.
      2. `improper_int_pos_nonneg`: non-negative integrand on `(0, infty)` has
         non-negative improper integral.
      3. `two_intercept_window_exists`: if the left-intercept, right-intercept,
         and polar-moment integrals are each `< I_eps / 3` (with `I_L + I_R + I_F < I_eps`),
         then there EXISTS `u` between the two intercepts (`a <= u <= b`) with
         `F u <= eps`!

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Reals Lra Rseries SeqProp RiemannInt Classical.
From SBP Require Import N05_ContinuousLine P85g3_ImproperPosIntegral.

Open Scope R_scope.

(** 1. Pointwise non-negativity across the two radial intercepts `0 < a < b`. *)
Theorem two_intercept_pointwise_nonneg : forall (w F : R -> R) a b R0 B eps v,
  0 < a -> a < b -> 2 <= R0 -> 0 <= B ->
  (forall u, 0 < u -> 0 <= w u) ->
  (forall u, 0 < u -> - B * exp u <= F u - eps) ->
  (forall u, a <= u <= b -> eps < F u) ->
  0 < v ->
  0 <= w v * (B * exp ((R0 - 2) * a) * exp (- R0 * v) +
              B * exp (- b) * exp (- v) +
              exp (- 3 * v) * (F v - eps)).
Proof.
  intros w F a b R0 B eps v Ha Hab HR0 HB Hw Hlow Hwin Hv.
  apply Rmult_le_pos; [apply Hw; exact Hv |].
  assert (Hleft_pos : 0 <= B * exp ((R0 - 2) * a) * exp (- R0 * v))
    by (apply Rmult_le_pos; [apply Rmult_le_pos; [exact HB | left; apply exp_pos] | left; apply exp_pos]).
  assert (Hright_pos : 0 <= B * exp (- b) * exp (- v))
    by (apply Rmult_le_pos; [apply Rmult_le_pos; [exact HB | left; apply exp_pos] | left; apply exp_pos]).
  destruct (Rle_lt_dec v a) as [Hle_a | Hgt_a].
  - assert (Hdom : B * exp (- 2 * v) <= B * exp ((R0 - 2) * a) * exp (- R0 * v)).
    { rewrite Rmult_assoc, <- exp_plus.
      assert (Hexp_le : exp (- 2 * v) <= exp ((R0 - 2) * a + - R0 * v)).
      { assert (Hle : - 2 * v <= (R0 - 2) * a + - R0 * v) by nra.
        destruct Hle as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | rewrite Heq; right; reflexivity]. }
      nra. }
    assert (Hlow_v : - (B * exp (- 2 * v)) <= exp (- 3 * v) * (F v - eps)).
    { replace (- (B * exp (- 2 * v))) with (exp (- 3 * v) * (- B * exp v)).
      - apply Rmult_le_compat_l; [left; apply exp_pos | apply Hlow; exact Hv].
      - replace (- 2 * v) with (- 3 * v + v) by ring. rewrite exp_plus; ring. }
    lra.
  - destruct (Rle_lt_dec v b) as [Hle_b | Hgt_b].
    + pose proof (Hwin v (conj (Rlt_le _ _ Hgt_a) Hle_b)).
      pose proof (exp_pos (- 3 * v)); nra.
    + assert (Hdom : B * exp (- 2 * v) <= B * exp (- b) * exp (- v)).
      { rewrite Rmult_assoc, <- exp_plus.
        assert (Hexp_le : exp (- 2 * v) <= exp (- b + - v)).
        { left; apply exp_increasing; lra. }
        nra. }
      assert (Hlow_v : - (B * exp (- 2 * v)) <= exp (- 3 * v) * (F v - eps)).
      { replace (- (B * exp (- 2 * v))) with (exp (- 3 * v) * (- B * exp v)).
        - apply Rmult_le_compat_l; [left; apply exp_pos | apply Hlow; exact Hv].
        - replace (- 2 * v) with (- 3 * v + v) by ring. rewrite exp_plus; ring. }
      lra.
Qed.

(** 2. Non-negativity of improper integrals on `(0, infty)` (`P85g3`). *)
Lemma improper_int_pos_nonneg : forall f L,
  (forall v, 0 < v -> 0 <= f v) ->
  improper_int_pos f L ->
  0 <= L.
Proof.
  intros f L Hf (L0 & L1 & [Hri0 Hcv0] & [Hri1 Hcv1] & ->).
  assert (HL0 : 0 <= L0).
  { destruct (Rle_lt_dec 0 L0) as [Hle | Hlt]; [exact Hle | exfalso].
    destruct (Hcv0 (- L0 / 2) ltac:(lra)) as [a0 [[Ha0 Ha1] Ha]].
    destruct (Hri0 a0 (conj Ha0 Ha1)) as [pr].
    specialize (Ha a0 pr (conj Ha0 (Rle_refl a0))).
    assert (Hpr_nn : 0 <= RiemannInt pr).
    { pose proof (RiemannInt_P19 (RiemannInt_P14 a0 1 0) pr Ha1
                    (fun x Hx => ltac:(unfold fct_cte; apply Hf; lra))) as Hp19.
      rewrite RiemannInt_P15 in Hp19; lra. }
    destruct (Rabs_def2 _ _ Ha); lra. }
  assert (HL1 : 0 <= L1).
  { destruct (Rle_lt_dec 0 L1) as [Hle | Hlt]; [exact Hle | exfalso].
    destruct (Hcv1 (- L1 / 2) ltac:(lra)) as [B0 [HB0 HB]].
    destruct (Hri1 B0 HB0) as [pr].
    specialize (HB B0 pr (Rle_refl B0)).
    assert (Hpr_nn : 0 <= RiemannInt pr).
    { pose proof (RiemannInt_P19 (RiemannInt_P14 1 B0 0) pr HB0
                    (fun x Hx => ltac:(unfold fct_cte; apply Hf; lra))) as Hp19.
      rewrite RiemannInt_P15 in Hp19; lra. }
    destruct (Rabs_def2 _ _ HB); lra. }
  lra.
Qed.

(** 3. Two-Intercept Polar Window Existence Theorem:
       if the left-intercept integral `I_L`, right-intercept integral `I_R`,
       and polar-moment integral `I_F` sum to strictly less than `I_eps`,
       then there EXISTS `u` between the two intercepts (`a <= u <= b`) with
       `F u <= eps`! *)
Theorem two_intercept_window_exists : forall (w F : R -> R) a b R0 B eps I_L I_R I_F I_eps,
  0 < a -> a < b -> 2 <= R0 -> 0 <= B ->
  (forall u, 0 < u -> 0 <= w u) ->
  (forall u, 0 < u -> - B * exp u <= F u - eps) ->
  improper_int_pos (fun v => w v * (B * exp ((R0 - 2) * a) * exp (- R0 * v) +
                                    B * exp (- b) * exp (- v) +
                                    exp (- 3 * v) * (F v - eps)))
                   (I_L + I_R + I_F - I_eps) ->
  I_L + I_R + I_F < I_eps ->
  exists u, a <= u <= b /\ F u <= eps.
Proof.
  intros w F a b R0 B eps I_L I_R I_F I_eps Ha Hab HR0 HB Hw Hlow Hint Hlt.
  apply NNPP; intros Hno.
  assert (Hwin : forall u, a <= u <= b -> eps < F u).
  { intros u Hu. destruct (Rle_lt_dec (F u) eps) as [Hle | Hgt]; [| exact Hgt].
    exfalso; apply Hno; exists u; split; assumption. }
  pose proof (improper_int_pos_nonneg _ _
                (fun v Hv => two_intercept_pointwise_nonneg w F a b R0 B eps v Ha Hab HR0 HB Hw Hlow Hwin Hv)
                Hint) as Hnn.
  lra.
Qed.
