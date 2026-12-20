(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P31_PolarAdd.v — Formal Proofs of SBP Log-Polar Multiplication, Division & Operations. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From SBP Require P00_NumberLine.
From SBP Require Import P00E_NumberLineOps.

Open Scope Z_scope.

Definition POLAR_MIRROR16 : Z := P00_NumberLine.H16. (* 0x8000 = encode(|z| = 1.0) *)
Definition POLAR_MODULUS  : Z := P00_NumberLine.full P00_NumberLine.H16. (* 2^16 *)

Definition pmul_rho (r1 r2 : Z) : Z :=
  line_add_mod POLAR_MIRROR16 POLAR_MODULUS r1 r2.

Definition pmul_theta (t1 t2 : Z) : Z :=
  line_add_mod 0 POLAR_MODULUS t1 t2.

Definition pdiv_rho (r1 r2 : Z) : Z :=
  line_sub_mod POLAR_MIRROR16 POLAR_MODULUS r1 r2.

Definition pdiv_theta (t1 t2 : Z) : Z :=
  line_sub_mod 0 POLAR_MODULUS t1 t2.

Definition pconj_theta (t : Z) : Z :=
  line_reflect_mod 0 POLAR_MODULUS t.

Theorem P31_pmul_rho_homomorphism : forall (r1 r2 : Z),
  (r1 - POLAR_MIRROR16) + (r2 - POLAR_MIRROR16) =
  (r1 + r2 - POLAR_MIRROR16) - POLAR_MIRROR16.
Proof.
  intros r1 r2. lia.
Qed.

Theorem P31_pdiv_rho_homomorphism : forall (r1 r2 : Z),
  (r1 - POLAR_MIRROR16) - (r2 - POLAR_MIRROR16) =
  (r1 - r2 + POLAR_MIRROR16) - POLAR_MIRROR16.
Proof.
  intros r1 r2. lia.
Qed.

(** Negating twice under any modulus is the reduction. *)
Lemma opp_opp_mod : forall m t, m <> 0 -> (- ((- t) mod m)) mod m = t mod m.
Proof.
  intros m t Hm. rewrite <- (Z.sub_0_l ((- t) mod m)), Zminus_mod_idemp_r.
  rewrite Z.sub_0_l, Z.opp_involutive. reflexivity.
Qed.

Theorem P31_pconj_involution : forall (t : Z),
  pconj_theta (pconj_theta t) = t mod POLAR_MODULUS.
Proof.
  intros t. unfold pconj_theta. rewrite !line_reflect_mod_zero. apply opp_opp_mod.
  unfold POLAR_MODULUS, P00_NumberLine.full, P00_NumberLine.H16. lia.
Qed.

(** ** On the number line (P00_NumberLine.v)

    The rho lane is a W=16 line: POLAR_MIRROR16 is its HALF, the code of the smallest
    positive, and POLAR_MODULUS is its FULL.  PMUL's rho is the line's OMUL.  Nothing in this
    file adds: the name is historical. *)
Module OnLine.
Import P00_NumberLine.

Theorem mirror16_is_smallest_pos : POLAR_MIRROR16 = c_smallest_pos H16.
Proof. reflexivity. Qed.

Theorem pmul_rho_is_omul : forall r1 r2,
  pmul_rho r1 r2 = (omul_raw H16 r1 r2) mod (full H16).
Proof. intros. reflexivity. Qed.

(** The reciprocal of rho is 2*HALF - r (ONEG, P00 section 8); the line's negation is
    FULL-1-r.  They differ by one on every code but the two unsigned sentinels. *)
Theorem pdiv_unit_is_line_neg_plus_one : forall r,
  0 < r < full H16 - 1 ->
  pdiv_rho POLAR_MIRROR16 r = sbp_neg H16 r + 1.
Proof.
  intros r Hr. rewrite neg_off_sentinels by (unfold c_zero, c_nan; lia).
  unfold pdiv_rho, line_sub_mod, line_sub, POLAR_MIRROR16, POLAR_MODULUS, full, H16 in *.
  rewrite Z.mod_small by lia. lia.
Qed.

(** PCONJ is the two's complement of theta; the line's negation is the one's complement.
    The same gap of one. *)
Theorem pconj_is_line_neg_plus_one : forall t,
  0 < t < full H16 - 1 -> pconj_theta t = sbp_neg H16 t + 1.
Proof.
  intros t Ht. rewrite neg_off_sentinels by (unfold c_zero, c_nan; lia).
  unfold pconj_theta. rewrite line_reflect_mod_zero.
  unfold POLAR_MODULUS, full, H16 in *.
  change (2 * 32768) with 65536 in *.
  replace (- t) with ((65536 - t) + (-1) * 65536) by ring.
  rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
Qed.

End OnLine.
