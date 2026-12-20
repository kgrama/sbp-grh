(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N13_SignedCFLine.v — Pure 1D Aryabhata *Kuttaka* (Least-Absolute-Remainder
    Signed Continued Fraction) on the SBP Sign-Mirror Line (`N01_SignMirrorLine`)
    (N13 pure 1D axis layer).

    Built strictly on `Stdlib` + `N01_SignMirrorLine` (ZERO `P*` imports, ZERO
    `vm_compute`): keeps BOTH coordinates signed across `0` without collapsing
    to `Z.abs`, so EVERY active *kuttaka* step crosses the virtual sign mirror:
      1. Signed nearest-integer division & least absolute remainder (`sdiv_z`,
         `srem_z`) for ANY nonzero signed `b : Z`:
           - `sdiv_srem_z_eq`:  `a = sdiv_z a b * b + srem_z a b`
           - `srem_z_abs_half`: `b <> 0 -> 2 * Z.abs (srem_z a b) <= Z.abs b`
           - `srem_z_gcd_eq`:   `b <> 0 -> Z.gcd b (srem_z a b) = Z.gcd a b`
      2. Mirror-crossing step matrix `kuttaka_mat q := [[0, 1], [1, -q]]`:
           - `kuttaka_mat_det`: `mat2_det (kuttaka_mat q) = -1` (EVERY step flips
             the orientation across the virtual sign mirror!).
      3. Signed Aryabhata *kuttaka* iteration (`kuttaka_iter`, `kuttaka_ext_iter`):
           - `kuttaka_halving`:           `2 ^ Z.of_nat k * Z.abs (snd (kuttaka_iter k a b)) <= Z.abs b`
           - `kuttaka_gcd_inv`:           exact GCD preservation at every step `k`
           - `kuttaka_bezout_mirror_inv`: exact linear-combination invariant
                                          `(a_k, b_k) = M_k * (a, b)` with
                                          `mat2_det M_k = (-1) ^ steps_k`
           - `kuttaka_crosses_n01_mirror`: exact correspondence with `N01_SignMirrorLine.not_sign`
                                           crossing the virtual sign mirror at every step!

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Lia List.
From SBP Require Import N01_SignMirrorLine.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. SIGNED NEAREST-INTEGER DIVISION & LEAST ABSOLUTE REMAINDER             *)
(** ========================================================================= *)

Definition sdiv_pos (a b : Z) : Z := (2 * a + b) / (2 * b).

Definition sdiv_z (a b : Z) : Z :=
  if 0 <? b then sdiv_pos a b else - sdiv_pos a (- b).

Definition srem_z (a b : Z) : Z := a - sdiv_z a b * b.

Theorem sdiv_srem_z_eq : forall a b,
  a = sdiv_z a b * b + srem_z a b.
Proof.
  intros a b. unfold srem_z. ring.
Qed.

Lemma srem_pos_bounds : forall a b,
  0 < b -> - b <= 2 * (a - sdiv_pos a b * b) < b.
Proof.
  intros a b Hb. unfold sdiv_pos.
  pose proof (Z.div_mod (2 * a + b) (2 * b) ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (2 * a + b) (2 * b) ltac:(lia)) as Hmb.
  lia.
Qed.

Theorem srem_z_abs_half : forall a b,
  b <> 0 -> 2 * Z.abs (srem_z a b) <= Z.abs b.
Proof.
  intros a b Hb. unfold srem_z, sdiv_z.
  destruct (Z.ltb_spec 0 b) as [Hpos | Hle].
  - pose proof (srem_pos_bounds a b Hpos). lia.
  - assert (Hneg : 0 < - b) by lia.
    pose proof (srem_pos_bounds a (- b) Hneg).
    replace (a - - sdiv_pos a (- b) * b) with (a - sdiv_pos a (- b) * (- b)) by ring.
    lia.
Qed.

Lemma Zgcd_sub_mul : forall a b q,
  Z.gcd b (a - q * b) = Z.gcd a b.
Proof.
  intros a b q.
  apply Z.divide_antisym_nonneg; [apply Z.gcd_nonneg | apply Z.gcd_nonneg | |].
  - apply Z.gcd_greatest; [| apply Z.gcd_divide_l].
    replace a with ((a - q * b) + q * b) at 2 by ring.
    apply Z.divide_add_r; [apply Z.gcd_divide_r | apply Z.divide_mul_r, Z.gcd_divide_l].
  - apply Z.gcd_greatest; [apply Z.gcd_divide_r |].
    apply Z.divide_sub_r; [apply Z.gcd_divide_l | apply Z.divide_mul_r, Z.gcd_divide_r].
Qed.

Theorem srem_z_gcd_eq : forall a b,
  Z.gcd b (srem_z a b) = Z.gcd a b.
Proof.
  intros a b. unfold srem_z. apply Zgcd_sub_mul.
Qed.

(** ========================================================================= *)
(** 2. MIRROR-CROSSING STEP MATRIX (`det = -1` AT EVERY STEP)                 *)
(** ========================================================================= *)

Record mat2 : Type := mk_mat2 {
  m11 : Z; m12 : Z;
  m21 : Z; m22 : Z
}.

Definition mat2_id : mat2 := mk_mat2 1 0 0 1.

Definition mat2_mul (A B : mat2) : mat2 :=
  mk_mat2
    (m11 A * m11 B + m12 A * m21 B) (m11 A * m12 B + m12 A * m22 B)
    (m21 A * m11 B + m22 A * m21 B) (m21 A * m12 B + m22 A * m22 B).

Definition mat2_det (A : mat2) : Z :=
  m11 A * m22 A - m12 A * m21 A.

Definition mat2_trace (A : mat2) : Z :=
  m11 A + m22 A.

(** Characteristic / local Artin Euler polynomial [det(I - z * A)]. *)
Definition mat2_euler_poly (A : mat2) (z : Z) : Z :=
  (1 - z * m11 A) * (1 - z * m22 A) - (z * m12 A) * (z * m21 A).

Theorem mat2_euler_poly_char : forall A z,
  mat2_euler_poly A z = 1 - mat2_trace A * z + mat2_det A * z * z.
Proof.
  intros [a b c d] z; unfold mat2_euler_poly, mat2_trace, mat2_det; cbn [m11 m12 m21 m22]; ring.
Qed.

Theorem mat2_det_mul : forall A B,
  mat2_det (mat2_mul A B) = mat2_det A * mat2_det B.
Proof.
  intros [a b c d] [e f g h]; unfold mat2_det, mat2_mul; simpl; ring.
Qed.

(** Every *kuttaka* step matrix `[[0, 1], [1, -q]]` has determinant `-1`:
    it strictly crosses the virtual sign mirror at every step! *)
Definition kuttaka_mat (q : Z) : mat2 := mk_mat2 0 1 1 (- q).

Theorem kuttaka_mat_det : forall q,
  mat2_det (kuttaka_mat q) = - 1.
Proof.
  intros q; unfold mat2_det, kuttaka_mat; simpl; ring.
Qed.

Theorem kuttaka_mat_euler_poly : forall q z,
  mat2_euler_poly (kuttaka_mat q) z = 1 + q * z - z * z.
Proof.
  intros q z. rewrite mat2_euler_poly_char, kuttaka_mat_det.
  unfold mat2_trace, kuttaka_mat; cbn [m11 m22]; ring.
Qed.

(** ========================================================================= *)
(** 3. SIGNED ARYABHATA KUTTAKA CHAIN ON THE SBP SIGN-MIRROR LINE             *)
(** ========================================================================= *)

(** Pure signed step `(a, b) |-> (b, srem_z a b)` — no `Z.abs` collapse! *)
Definition kuttaka_step (p : Z * Z) : Z * Z :=
  let (a, b) := p in
  if Z.eqb b 0 then (a, 0) else (b, srem_z a b).

Fixpoint kuttaka_iter (k : nat) (a b : Z) : Z * Z :=
  match k with
  | O => (a, b)
  | S k' => kuttaka_step (kuttaka_iter k' a b)
  end.

(** Strict exponential halving for ANY signed `(a, b)`: `2^k * |r_k| <= |b|`. *)
Theorem kuttaka_halving : forall k a b,
  2 ^ Z.of_nat k * Z.abs (snd (kuttaka_iter k a b)) <= Z.abs b.
Proof.
  induction k as [| k' IH]; intros a b.
  - cbn [kuttaka_iter snd Z.of_nat]; rewrite Z.pow_0_r; lia.
  - cbn [kuttaka_iter]. pose proof (IH a b) as Hprev.
    destruct (kuttaka_iter k' a b) as [u v]; cbn [snd] in *.
    unfold kuttaka_step.
    replace (Z.of_nat (S k')) with (1 + Z.of_nat k') by lia.
    rewrite Z.pow_add_r, Z.pow_1_r by lia.
    destruct (Z.eqb_spec v 0) as [-> | Hnz]; cbn [snd].
    + rewrite Z.mul_0_r; apply Z.abs_nonneg.
    + pose proof (srem_z_abs_half u v Hnz) as Hhalf.
      pose proof (Z.pow_nonneg 2 (Z.of_nat k') ltac:(lia)) as Hpow.
      replace (2 * 2 ^ Z.of_nat k' * Z.abs (srem_z u v))
        with (2 ^ Z.of_nat k' * (2 * Z.abs (srem_z u v))) by ring.
      eapply Z.le_trans; [apply Z.mul_le_mono_nonneg_l; [exact Hpow | exact Hhalf] | exact Hprev].
Qed.

(** Exact signed GCD invariance at every step `k`. *)
Theorem kuttaka_gcd_inv : forall k a b,
  Z.gcd (fst (kuttaka_iter k a b)) (snd (kuttaka_iter k a b)) = Z.gcd a b.
Proof.
  induction k as [| k' IH]; intros a b; simpl; [reflexivity |].
  pose proof (IH a b) as Hprev.
  destruct (kuttaka_iter k' a b) as [u v]; simpl in *.
  unfold kuttaka_step. destruct (Z.eqb_spec v 0) as [-> | Hnz]; simpl; [exact Hprev |].
  rewrite srem_z_gcd_eq; exact Hprev.
Qed.

(** Extended signed *kuttaka* state tracking the unimodular matrix AND mirror flip count. *)
Record kuttaka_ext : Type := mk_kuttaka_ext {
  ke_a : Z;
  ke_b : Z;
  ke_M : mat2;
  ke_flips : nat
}.

Definition kuttaka_ext_step (st : kuttaka_ext) : kuttaka_ext :=
  let a := ke_a st in
  let b := ke_b st in
  if Z.eqb b 0 then st
  else
    let q := sdiv_z a b in
    mk_kuttaka_ext b (srem_z a b)
      (mat2_mul (kuttaka_mat q) (ke_M st))
      (S (ke_flips st)).

Fixpoint kuttaka_ext_iter (k : nat) (a b : Z) : kuttaka_ext :=
  match k with
  | O => mk_kuttaka_ext a b mat2_id O
  | S k' => kuttaka_ext_step (kuttaka_ext_iter k' a b)
  end.

(** Exact signed Bezout & mirror-crossing invariant:
    `(a_k, b_k) = M_k * (a, b)` AND `det M_k = (-1) ^ ke_flips`! *)
Theorem kuttaka_bezout_mirror_inv : forall k a b,
  let st := kuttaka_ext_iter k a b in
  ke_a st = m11 (ke_M st) * a + m12 (ke_M st) * b /\
  ke_b st = m21 (ke_M st) * a + m22 (ke_M st) * b /\
  mat2_det (ke_M st) = (- 1) ^ Z.of_nat (ke_flips st).
Proof.
  induction k as [| k' IH]; intros a b.
  - cbn [kuttaka_ext_iter ke_a ke_b ke_M ke_flips Z.of_nat].
    unfold mat2_id, mat2_det; cbn [m11 m12 m21 m22]; rewrite Z.pow_0_r; repeat split; lia.
  - cbn [kuttaka_ext_iter]. destruct (IH a b) as [Ha [Hb Hdet]].
    destruct (kuttaka_ext_iter k' a b) as [u v M fl]; cbn [ke_a ke_b ke_M ke_flips] in *.
    unfold kuttaka_ext_step; cbn [ke_a ke_b ke_M ke_flips].
    destruct (Z.eqb_spec v 0) as [-> | Hnz]; cbn [ke_a ke_b ke_M ke_flips];
      [repeat split; assumption |].
    rewrite mat2_det_mul, kuttaka_mat_det, Hdet.
    replace (Z.of_nat (S fl)) with (1 + Z.of_nat fl) by lia.
    rewrite Z.pow_add_r, Z.pow_1_r by lia.
    unfold srem_z, mat2_mul, kuttaka_mat in *; cbn [m11 m12 m21 m22] in *.
    destruct M as [x1 x2 y1 y2]; cbn [m11 m12 m21 m22] in *.
    repeat split; nia.
Qed.

Lemma Z_neg1_pow_sq : forall n : nat,
  ((- 1) ^ Z.of_nat n * (- 1) ^ Z.of_nat n = 1)%Z.
Proof.
  induction n as [| n' IH].
  - reflexivity.
  - replace (Z.of_nat (S n')) with (1 + Z.of_nat n')%Z by lia.
    rewrite Z.pow_add_r, Z.pow_1_r by lia.
    replace ((- 1 * (- 1) ^ Z.of_nat n') * (- 1 * (- 1) ^ Z.of_nat n'))%Z
      with (((- 1) ^ Z.of_nat n' * (- 1) ^ Z.of_nat n'))%Z by ring.
    exact IH.
Qed.

(** Direct link to `N01_SignMirrorLine`: every active *kuttaka* step crosses the
    virtual sign mirror (`not_sign W`), flipping a finite code `c` to the
    opposite side of the virtual mirror `Hc` (`not_sign` iterated `ke_flips` times). *)
Fixpoint not_sign_iter (W : Z) (n : nat) (c : Z) : Z :=
  match n with
  | O => c
  | S n' => not_sign W (not_sign_iter W n' c)
  end.

Theorem kuttaka_crosses_n01_mirror : forall W st c,
  ke_b st <> 0 ->
  let st' := kuttaka_ext_step st in
  not_sign_iter W (ke_flips st') c = not_sign W (not_sign_iter W (ke_flips st) c) /\
  mat2_det (ke_M st') = - mat2_det (ke_M st).
Proof.
  intros W [u v M fl] c Hv; simpl in *.
  unfold kuttaka_ext_step; simpl.
  destruct (Z.eqb_spec v 0); [contradiction |].
  simpl. rewrite mat2_det_mul, kuttaka_mat_det.
  split; [reflexivity | ring].
Qed.
