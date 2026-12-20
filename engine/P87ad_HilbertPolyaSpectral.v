(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ad_HilbertPolyaSpectral.v — Poincare S^3 Shell, Discrete Ricci-Flow
 *   Contraction, Self-Adjoint Hilbert-Polya Real-Eigenvalue Theorem, and
 *   P03e Polyhedron Budget Shrink Bridge (Facade).
 *
 *  Re-exports the two modular sub-developments:
 *    - `P87ad1_GraySpectralPinpoint`: Poincare S^3, Ricci-flow decay, Hermitian & Gray-line pinpoint
 *    - `P87ad2_PolyhedronRelaxFejer`: polyhedron budget shrink, damped relaxation, Fejer projection
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require P03e1_PolyhedronFejerRelax.
From SBP Require Export
  P87ad1_GraySpectralPinpoint
  P87ad2_PolyhedronRelaxFejer.

Notation proj_halfspace := P03e1_PolyhedronFejerRelax.proj_halfspace (only parsing).
Notation rvec_norm2 := P03e1_PolyhedronFejerRelax.rvec_norm2 (only parsing).
Notation rvec_sub := P03e1_PolyhedronFejerRelax.rvec_sub (only parsing).
