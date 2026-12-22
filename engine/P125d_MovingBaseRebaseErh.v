(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d_MovingBaseRebaseErh.v — Moving-Base SBP Sub-Logarithmic Drift
 *   Closure of Full ERH and Quasi-ERH (Facade Module).
 *
 *  Re-exports the split moving-base ERH modules:
 *    - [P125d1_MovingBaseCore]: trajectory definitions, continuous cylinder
 *      link, [B_0 < 1] orientation-reversal symmetry, and beta-decay bound.
 *    - [P125d2_MovingBaseErhClosures]: Quasi-ERH and full ERH/RH/GRH/Dedekind
 *      strip closures under bounded value dial and sub-logarithmic base drift.
 *    - [P125d3_MovingBaseConverse]: converse proving [~ riemann_hypothesis]
 *      forces linear-in-[ln X] base drift (non-vacuity).
 *    - [P125d4_PrimeLineInterceptFilter]: prime-position number line intercept
 *      filter and prime-oscillation blow-up bridge (equivalent to
 *      [sublog_base_drift]; conditional ERH reduction with exact converse).
 *    - [P125d4b_PrimeCylinderConstraints]: unconditional prime-cylinder
 *      Mertens bound and canonical trajectory discharging Witness 1 for all
 *      [X >= 1] and Witness 2 for every [0 < L < 2 * D / Qr] (exact wall).
 *    - [P125d4c_HeterodyneAbsorptionBridge]: symmetric two-unequal-operand
 *      heterodyne absorption envelope ([P85d.sum_terms]) discharging Witness 1
 *      unconditionally and reducing Quasi-ERH / full ERH to
 *      [two_unequal_het_absorbs_beta].
 *    - [P125d5_MovingBaseUniversalWitness]: [P120.UniversalSolverBase] &
 *      [DomainAffineWitness] carriers for the moving-base filter, SBP complex
 *      norm/orientation invariance, constructive [<->] equivalence with
 *      [P120b.erh_prime_usb], conditional ERH + Hilbert-Polya closure, and
 *      [~ RH -> RegUnstable] converse.
 *    - [P125d6_HetAbsorptionUniversalSolver]: [P120.UniversalSolverBase] &
 *      [DomainAffineWitness] wrapper for [two_unequal_het_absorbs_beta],
 *      conditional Quasi-ERH / full ERH / Hilbert-Polya closures, and
 *      [~ RH -> RegUnstable] converse.
 *    - [P125d7_PrimeLarIntercept]: direct intersection of the prime-position
 *      line with the signed Least-Absolute-Remainder (LAR) Kuttaka line
 *      (continuous real LAR counterpart of [N13], discrete [P03d] packaging,
 *      exact bidirectional equivalence, unconditional Mertens wall at
 *      [2 * D / Qr + 1/2], conditional Quasi-ERH/ERH/HP closures, converse, and
 *      [P120] integer-quotient carrier [prime_lar_usb]).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From SBP Require Export P125d1_MovingBaseCore
                        P125d2_MovingBaseErhClosures
                        P125d3_MovingBaseConverse
                        P125d4_PrimeLineInterceptFilter
                        P125d4b_PrimeCylinderConstraints
                        P125d4c_HeterodyneAbsorptionBridge
                        P125d5_MovingBaseUniversalWitness
                        P125d6_HetAbsorptionUniversalSolver
                        P125d7_PrimeLarIntercept.
