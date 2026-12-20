(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P38_QuantumPolar.v — Unitary preservation & zero-drift phase rotation in SBP Log-Polar. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From SBP Require P00_NumberLine.
From SBP.polar Require Import P31_PolarAdd.

Open Scope Z_scope.


(** Unitary phase rotation gate: z' = z * e^(i * phi) *)
Definition apply_unitary_phase (rho theta phi : Z) : (Z * Z) :=
  (rho, (theta + phi) mod POLAR_MODULUS).

(** Theorem: Unitary phase rotation strictly conserves log-magnitude rho (Exact 0 Amplitude Drift) *)
Theorem P38_unitary_magnitude_invariance : forall (rho theta phi : Z),
  fst (apply_unitary_phase rho theta phi) = rho.
Proof.
  intros rho theta phi.
  unfold apply_unitary_phase. simpl.
  reflexivity.
Qed.

(** Theorem: Composition of unitary phase rotations is exact modular integer addition *)
Theorem P38_unitary_composition : forall (rho theta phi1 phi2 : Z),
  snd (apply_unitary_phase (fst (apply_unitary_phase rho theta phi1))
                           (snd (apply_unitary_phase rho theta phi1)) phi2) =
  (theta + (phi1 + phi2)) mod POLAR_MODULUS.
Proof.
  intros rho theta phi1 phi2.
  unfold apply_unitary_phase. simpl.
  rewrite Zplus_mod_idemp_l.
  replace (theta + phi1 + phi2) with (theta + (phi1 + phi2)) by ring.
  reflexivity.
Qed.

(** ** On the number line (P00_NumberLine.v)

    rho is a W=16 line code with |z| = 1 at HALF, the smallest positive, so every magnitude
    below one sits in the line's finite-negative half.  A phase rotation never touches rho,
    so it never moves a code across the mirror. *)
Module OnLine.
Import P00_NumberLine.

Theorem sub_unit_is_finite_neg : forall rho,
  2 <= rho < POLAR_MIRROR16 -> is_finite_neg H16 rho.
Proof. intros rho H. unfold is_finite_neg, POLAR_MIRROR16, H16 in *. lia. Qed.

End OnLine.
