(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00R1_StarHeightSandwich.v — Cylinder-Native `star_inequality` Radial-Shell
    Height Sandwich on `P00P_SbpLogHeights` & `P00R_CylinderEquivalence`.

    Singular cylinder-native model of Item 3 (`star_inequality` deduction spine):
      1. `star_lower_of_height_one`: directly applies
         `P00P_SbpLogHeights.sbp_height_nonneg_of_one` (the adelic product
         formula) to turn an integral-form height bound on `1` into the lower
         radial shell `h_main <= (V + 2 * delta) / rowDim + err_lo`.
      2. `star_inequality_cyl`: cancels `h_main` between the lower shell
         (Theorem C) and upper covolume shell (Theorems A & B) to yield
         `remainder <= (err_lo + err_hi) / m`.
      3. `star_scale_bound_cyl`: at scale `x > 0` with `exp (ln x / 2) <= m`
         and `err_lo + err_hi <= C * exp (eps * ln x)`, yields the one-sided
         decay bound `remainder <= C * exp ((eps - 1 / 2) * ln x)`.
      4. `star_window_elim`: two-scale window elimination
         `R1 - R2 + w * R3 <= B1 -> R2 - w * R3 <= B2 -> R1 <= B1 + B2`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import List Reals Lra.
From SBP Require Import N05_ContinuousLine P00P_SbpLogHeights
                        P00R_CylinderEquivalence.

Open Scope R_scope.

(** 1. Lower radial shell from `P00P_SbpLogHeights.sbp_height_nonneg_of_one`. *)
Theorem star_lower_of_height_one :
  forall (Place : Type) (pbase : Place -> R) (arch_norm : R -> R) (pnorm : Place -> R -> R),
  (forall H, H <> 0 -> 0 < arch_norm H) ->
  (forall H, H <> 0 ->
     exists T : list Place,
       (forall p, In p T -> 0 < pnorm p H) /\
       ln (arch_norm H) + Rsum (map (fun p => ln (pnorm p H)) T) = 0) ->
  forall h_main V delta rowDim err_lo,
    sbp_height_le Place pbase arch_norm pnorm
      ((V + 2 * delta) / rowDim - h_main + err_lo) (fun _ => 1) ->
    h_main <= (V + 2 * delta) / rowDim + err_lo.
Proof.
  intros Place pbase arch_norm pnorm Harch_pos Hprod h_main V delta rowDim err_lo Hht.
  pose proof (sbp_height_nonneg_of_one Place pbase arch_norm pnorm Harch_pos Hprod
                ((V + 2 * delta) / rowDim - h_main + err_lo) Hht) as Hnn.
  lra.
Qed.

(** 2. Core `star_inequality` radial-shell cancellation:
       `h_main <= (V + 2*delta)/rowDim + err_lo` and
       `(V + 2*delta)/rowDim <= h_main - m * remainder + err_hi`
       imply `remainder <= (err_lo + err_hi) / m` (for `0 < m`). *)
Theorem star_inequality_cyl : forall h_main V delta rowDim m remainder err_lo err_hi,
  0 < m ->
  h_main <= (V + 2 * delta) / rowDim + err_lo ->
  (V + 2 * delta) / rowDim <= h_main - m * remainder + err_hi ->
  remainder <= (err_lo + err_hi) / m.
Proof.
  intros h_main V delta rowDim m remainder err_lo err_hi Hm Hlo Hhi.
  assert (Hmr : m * remainder <= err_lo + err_hi) by lra.
  apply (Rmult_le_reg_l m); [exact Hm |].
  unfold Rdiv.
  replace (m * ((err_lo + err_hi) * / m)) with (err_lo + err_hi) by (field; lra).
  exact Hmr.
Qed.

(** 3. Scale-choice corollary on the continuous log cylinder:
       with `x > 0`, `exp (ln x / 2) <= m`, and `0 <= err_lo + err_hi <= C * exp (eps * ln x)`,
       we obtain `remainder <= C * exp ((eps - 1 / 2) * ln x)`. *)
Theorem star_scale_bound_cyl : forall x m C eps remainder err_lo err_hi,
  0 < x -> 0 <= C ->
  exp (ln x / 2) <= m ->
  err_lo + err_hi <= C * exp (eps * ln x) ->
  remainder <= (err_lo + err_hi) / m ->
  remainder <= C * exp ((eps - 1 / 2) * ln x).
Proof.
  intros x m C eps remainder err_lo err_hi Hx HC Hm Herr Hrem.
  assert (Hexp_half : 0 < exp (ln x / 2)) by apply exp_pos.
  assert (Hm_pos : 0 < m) by lra.
  apply Rle_trans with ((err_lo + err_hi) / m); [exact Hrem |].
  apply Rle_trans with ((C * exp (eps * ln x)) / m).
  - unfold Rdiv; apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hm_pos | exact Herr].
  - apply Rle_trans with ((C * exp (eps * ln x)) / exp (ln x / 2)).
    + unfold Rdiv; apply Rmult_le_compat_l;
        [pose proof (exp_pos (eps * ln x)); nra
        | apply Rinv_le_contravar; assumption].
    + replace ((eps - 1 / 2) * ln x) with (eps * ln x + - (ln x / 2)) by field.
      rewrite exp_plus, exp_Ropp. unfold Rdiv; lra.
Qed.

(** 4. Two-scale window elimination (`R1 - R2 + w * R3 <= B1` and `R2 - w * R3 <= B2`). *)
Theorem star_window_elim : forall R1 R2 R3 w B1 B2,
  R1 - R2 + w * R3 <= B1 ->
  R2 - w * R3 <= B2 ->
  R1 <= B1 + B2.
Proof.
  intros; lra.
Qed.
