(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P02c_PrimeStack.v — Unified Prime Base Stack Facade.
 *
 *  Re-exports the prime-native lifts of the core SBP stack:
 *    - [P02b_PrimePositionCylinder]: prime log-position cylinder & [S^2] spiral.
 *    - [P02c1_PrimeGrayLine]: indexed primes, prime Gray line, 1-bit step,
 *      MSB mirror, and mod-4 quadratic-character Gray LSB theorem.
 *    - [P02c2_PrimePolarCylinder]: discrete prime polar mirror cylinder,
 *      Gray polar 2-bit reciprocal, and continuous prime polar multiplication.
 *    - [P02c3_PrimeComplexSpiral]: single-word prime complex spiral, 1-bit
 *      Gray reciprocal, [embed_u > 1/2] placement, and full rebase coherence.
 *    - [P02c4_PrimeShtukaEntropy]: base-independent Shtuka entropy loss/cost
 *      bounds, mod-4 Gray-LSB parity partition, and Frobenius intercept.
 *
 *  Zero [P85+]/[P108+] imports, zero [Admitted], zero custom [Axiom],
 *  zero [Parameter], zero [vm_compute], zero [Classical].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From SBP Require Export P02b_PrimePositionCylinder
                        P02c1_PrimeGrayLine
                        P02c2_PrimePolarCylinder
                        P02c3_PrimeComplexSpiral
                        P02c4_PrimeShtukaEntropy.
