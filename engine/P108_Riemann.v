(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108_Riemann.v — Top-Level Riemann & GRH Facade on SBP
 *
 *  Composes and re-exports the four decomposed single-purpose modules:
 *    - [P108a_RiemannStripEta]:      Terms n^(-s), critical-strip eta & zeta,
 *                                    and mirror formulations of RH
 *    - [P108b_RiemannCylinderSpine]: Polar mirror confinement, analytic spine,
 *                                    prime-position rebase, and Davenport-Heilbronn test
 *    - [P108c_GrhGapContract]:       3-gap GRH contract, P00 cylinder witnesses,
 *                                    polar-window / Kisin builders, unit-frame rebase
 *    - [P108d_GrhPolyhedronHetCF]:   4-half-space GRH polyhedron, unconditional
 *                                    1/2+eps bound, 3-4-1 repulsion width, and
 *                                    heterodyne Ramanujan CF budget bridge.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From SBP Require Export P108a_RiemannStripEta
                        P108b_RiemannCylinderSpine
                        P108c_GrhGapContract
                        P108d_GrhPolyhedronHetCF.
