(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P07I_MLKEMCylinder.v — Verified ML-KEM / Kyber (FIPS 203) Post-Quantum
 *  Key-Encapsulation Cylinder on SBP Two Readings & Modular Phase Ring.
 *
 *  Models the exact integer core of FIPS 203 ML-KEM:
 *    - Parameters: n = 256, q = 3329, zeta = 17 (primitive 256th root mod q),
 *      128^(-1) = 3303 mod q, half-modulus q_half = 1665 = ceil(3329/2).
 *    - Negacyclic degree-2 BaseCaseMultiply: (a0 + a1*x)(b0 + b1*x) mod (x^2 - gamma).
 *    - Cooley-Tukey forward / Gentleman-Sande inverse NTT butterfly round-trip:
 *      gs_bf (ct_bf (u, v, z), z_inv) = (2*u mod q, 2*v mod q).
 *    - Message bit encode/decode & exact noise-margin recovery theorem:
 *      for any bit m in {0, 1} and any total noise |e| <= 831 (< q/4),
 *      kem_decode_bit (kem_add (kem_encode_bit m) e) = m.
 *    - Encapsulation/Decapsulation algebraic cancellation:
 *      v - s*u = (t*r - s*A^T*r) + e2 - s*e1 + q_half*m = e_total + q_half*m (mod q).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical], zero floating-point.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia.

Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1. FIPS 203 ML-KEM Parameters & Modular Arithmetic                        *)
(* ------------------------------------------------------------------------- *)

Definition KEM_N      : Z := 256.
Definition KEM_Q      : Z := 3329.
Definition KEM_ZETA   : Z := 17.
Definition KEM_N_INV  : Z := 3303.   (* 128^(-1) mod 3329 *)
Definition KEM_Q_HALF : Z := 1665.   (* ceil(3329 / 2) = round(q / 2) *)
Definition KEM_E_MAX  : Z := 831.    (* strict |e| <= 831 < q/4 = 832.25 *)

Lemma kem_q_pos : 0 < KEM_Q.
Proof. unfold KEM_Q; lia. Qed.

Lemma kem_128_inv_correct : (128 * KEM_N_INV) mod KEM_Q = 1.
Proof. vm_compute; reflexivity. Qed.

Definition kem_mod (x : Z) : Z := x mod KEM_Q.
Definition kem_add (a b : Z) : Z := (a + b) mod KEM_Q.
Definition kem_sub (a b : Z) : Z := (a - b) mod KEM_Q.
Definition kem_mul (a b : Z) : Z := (a * b) mod KEM_Q.

Lemma kem_mod_range : forall x, 0 <= kem_mod x < KEM_Q.
Proof.
  intros x; unfold kem_mod; apply Z.mod_pos_bound; exact kem_q_pos.
Qed.

Lemma kem_add_range : forall a b, 0 <= kem_add a b < KEM_Q.
Proof.
  intros a b; unfold kem_add; apply Z.mod_pos_bound; exact kem_q_pos.
Qed.

Lemma kem_sub_range : forall a b, 0 <= kem_sub a b < KEM_Q.
Proof.
  intros a b; unfold kem_sub; apply Z.mod_pos_bound; exact kem_q_pos.
Qed.

Lemma kem_mul_range : forall a b, 0 <= kem_mul a b < KEM_Q.
Proof.
  intros a b; unfold kem_mul; apply Z.mod_pos_bound; exact kem_q_pos.
Qed.

Lemma kem_add_comm : forall a b, kem_add a b = kem_add b a.
Proof.
  intros a b; unfold kem_add; f_equal; lia.
Qed.

Lemma kem_add_sub_cancel : forall a b,
  kem_sub (kem_add a b) b = kem_mod a.
Proof.
  intros a b; unfold kem_sub, kem_add, kem_mod.
  rewrite Zminus_mod_idemp_l. f_equal; lia.
Qed.

Lemma kem_sub_add_cancel : forall a b,
  kem_add (kem_sub a b) b = kem_mod a.
Proof.
  intros a b; unfold kem_add, kem_sub, kem_mod.
  rewrite Zplus_mod_idemp_l. f_equal; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2. Degree-2 BaseCaseMultiply (FIPS 203 incomplete NTT multiplication)     *)
(* ------------------------------------------------------------------------- *)

Record kem_pair : Type := mk_kem_pair {
  kp_0 : Z;
  kp_1 : Z
}.

Definition kem_base_mul (a b : kem_pair) (gamma : Z) : kem_pair :=
  mk_kem_pair
    (kem_mod (kp_0 a * kp_0 b + kp_1 a * kp_1 b * gamma))
    (kem_mod (kp_0 a * kp_1 b + kp_1 a * kp_0 b)).

Theorem kem_base_mul_range : forall a b gamma,
  0 <= kp_0 (kem_base_mul a b gamma) < KEM_Q /\
  0 <= kp_1 (kem_base_mul a b gamma) < KEM_Q.
Proof.
  intros a b gamma; simpl; split; apply kem_mod_range.
Qed.

Theorem kem_base_mul_comm : forall a b gamma,
  kem_base_mul a b gamma = kem_base_mul b a gamma.
Proof.
  intros a b gamma; unfold kem_base_mul; simpl; f_equal; f_equal; lia.
Qed.

Theorem kem_base_mul_unit : forall a gamma,
  kem_base_mul a (mk_kem_pair 1 0) gamma =
  mk_kem_pair (kem_mod (kp_0 a)) (kem_mod (kp_1 a)).
Proof.
  intros a gamma; unfold kem_base_mul; simpl; f_equal; f_equal; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3. Cooley-Tukey / Gentleman-Sande NTT Butterfly Round-Trip                *)
(* ------------------------------------------------------------------------- *)

Definition kem_ct_bf (u v z : Z) : kem_pair :=
  mk_kem_pair (kem_add u (v * z)) (kem_sub u (v * z)).

Definition kem_gs_bf (p : kem_pair) (z_inv : Z) : kem_pair :=
  mk_kem_pair
    (kem_add (kp_0 p) (kp_1 p))
    (kem_mul (kp_0 p - kp_1 p) z_inv).

Theorem kem_butterfly_roundtrip : forall u v z z_inv,
  (z * z_inv) mod KEM_Q = 1 ->
  kem_gs_bf (kem_ct_bf u v z) z_inv =
  mk_kem_pair (kem_mod (2 * u)) (kem_mod (2 * v)).
Proof.
  intros u v z z_inv Hinv.
  unfold kem_gs_bf, kem_ct_bf, kem_add, kem_sub, kem_mul, kem_mod; simpl.
  f_equal.
  - rewrite Zplus_mod, Zmod_mod, Zmod_mod, <- Zplus_mod.
    replace (u + v * z + (u - v * z)) with (2 * u) by lia.
    reflexivity.
  - rewrite Zmult_mod, Zminus_mod, Zmod_mod, Zmod_mod, <- Zminus_mod.
    replace (u + v * z - (u - v * z)) with (2 * v * z) by lia.
    rewrite <- Zmult_mod.
    replace (2 * v * z * z_inv) with (2 * v * (z * z_inv)) by lia.
    rewrite Zmult_mod, Hinv, Z.mul_1_r, Zmod_mod.
    reflexivity.
Qed.

Theorem kem_butterfly_range : forall u v z z_inv,
  0 <= kp_0 (kem_gs_bf (kem_ct_bf u v z) z_inv) < KEM_Q /\
  0 <= kp_1 (kem_gs_bf (kem_ct_bf u v z) z_inv) < KEM_Q.
Proof.
  intros u v z z_inv; simpl; split; [apply kem_add_range | apply kem_mul_range].
Qed.

(* ------------------------------------------------------------------------- *)
(* 4. Message Bit Encoding, Decoding & Exact Noise-Margin Recovery           *)
(* ------------------------------------------------------------------------- *)

Definition kem_encode_bit (m : Z) : Z :=
  if Z.eq_dec m 0 then 0 else KEM_Q_HALF.

(** Exact integer rounding of (x mod q) * 2 / q into {0, 1}:
    maps [833, 2497] -> 1, and [0, 832] U [2498, 3328] -> 0. *)
Definition kem_decode_bit (x : Z) : Z :=
  let r := kem_mod x in
  if Z_le_gt_dec 833 r then
    if Z_le_gt_dec r 2497 then 1 else 0
  else 0.

Theorem kem_decode_bit_binary : forall x,
  kem_decode_bit x = 0 \/ kem_decode_bit x = 1.
Proof.
  intros x; unfold kem_decode_bit.
  destruct (Z_le_gt_dec 833 (kem_mod x)); [destruct (Z_le_gt_dec (kem_mod x) 2497)|];
  auto.
Qed.

(** Core ML-KEM correctness theorem:
    any noise e with |e| <= 831 (< q/4 = 832.25) is absorbed with zero error. *)
Theorem kem_encode_decode_with_noise : forall m e,
  (m = 0 \/ m = 1) ->
  -KEM_E_MAX <= e <= KEM_E_MAX ->
  kem_decode_bit (kem_add (kem_encode_bit m) e) = m.
Proof.
  intros m e [Hm | Hm] He; subst m;
  unfold kem_decode_bit, kem_encode_bit, kem_add, kem_mod, KEM_Q_HALF, KEM_E_MAX, KEM_Q in *.
  - destruct (Z.eq_dec 0 0); [|lia]. rewrite Z.add_0_l, Zmod_mod.
    destruct (Z_lt_ge_dec e 0) as [Hneg | Hnonneg].
    + assert (Hmod : e mod 3329 = e + 3329).
      { replace e with ((e + 3329) + (-1) * 3329) at 1 by lia.
        rewrite Z_mod_plus_full. apply Z.mod_small; lia. }
      rewrite Hmod.
      destruct (Z_le_gt_dec 833 (e + 3329)); [destruct (Z_le_gt_dec (e + 3329) 2497)|]; lia.
    + rewrite (Z.mod_small e 3329) by lia.
      destruct (Z_le_gt_dec 833 e); [destruct (Z_le_gt_dec e 2497)|]; lia.
  - destruct (Z.eq_dec 1 0); [lia|]. rewrite Zmod_mod, (Z.mod_small (1665 + e) 3329) by lia.
    destruct (Z_le_gt_dec 833 (1665 + e)); [destruct (Z_le_gt_dec (1665 + e) 2497)|]; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 5. Encapsulation / Decapsulation Cancellation & Full Round-Trip           *)
(* ------------------------------------------------------------------------- *)

(** Algebraic cancellation on a coefficient:
    given t = A*s + e, u = A*r + e1, v = t*r + e2 + encode(m),
    decapsulation computes diff = v - s*u = (e*r + e2 - s*e1) + encode(m) (mod q). *)
Theorem kem_decaps_cancels_secret : forall A s e r e1 e2 m,
  let t := A * s + e in
  let u := A * r + e1 in
  let v := t * r + e2 + kem_encode_bit m in
  kem_sub v (s * u) = kem_add (kem_encode_bit m) (e * r + e2 - s * e1).
Proof.
  intros A s e r e1 e2 m t u v.
  unfold kem_sub, kem_add, t, u, v.
  f_equal; nia.
Qed.

Theorem kem_encaps_decaps_roundtrip : forall A s e r e1 e2 m,
  (m = 0 \/ m = 1) ->
  -KEM_E_MAX <= e * r + e2 - s * e1 <= KEM_E_MAX ->
  let t := A * s + e in
  let u := A * r + e1 in
  let v := t * r + e2 + kem_encode_bit m in
  kem_decode_bit (kem_sub v (s * u)) = m.
Proof.
  intros A s e r e1 e2 m Hm Hnoise t u v.
  replace (kem_sub v (s * u)) with (kem_add (kem_encode_bit m) (e * r + e2 - s * e1))
    by (symmetry; exact (kem_decaps_cancels_secret A s e r e1 e2 m)).
  exact (kem_encode_decode_with_noise m (e * r + e2 - s * e1) Hm Hnoise).
Qed.
