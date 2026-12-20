(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85e_EulerSieve.v — Backward-Compatible Re-Export Shim for [N09a_PrimeSieveLine].
 *
 *  All pure arithmetic prime-sieve & radial-tail machinery now lives at the
 *  lower [N09a_PrimeSieveLine] layer (zero P* imports).
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export N09a_PrimeSieveLine.

Notation is_prime_natb := N09a_PrimeSieveLine.is_prime_natb (only parsing).
Notation is_prime_natb_iff_Zprime := N09a_PrimeSieveLine.is_prime_natb_iff_Zprime (only parsing).
Notation primes_up_to := N09a_PrimeSieveLine.primes_up_to (only parsing).
Notation In_primes_up_to := N09a_PrimeSieveLine.In_primes_up_to (only parsing).
