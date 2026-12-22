(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N15_VonMangoldtLine.v — Pure 1D Von Mangoldt & Divisor-Log Domain-Switch Axis.

    Re-export facade for [N15_VonMangoldtLineCore] (Sections 1-3: real list
    sums [Rsum_l], computable smallest prime factor [spf], prime-power
    stripper [strip_factor], Von Mangoldt function [von_mangoldt], bounds,
    prime-power/coprime evaluation, and the fundamental domain-switch identity
    [sum_div_von_mangoldt]) and [N15_VonMangoldtLineChebyshev] (Sections 4-5:
    Chebyshev's linear upper/lower bounds for [chebyshev_psi] and Mertens'
    first theorem for [mertens_sum]).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From Stdlib Require Import Reals.
From SBP Require Export N15_VonMangoldtLineCore N15_VonMangoldtLineChebyshev.

(* Preserve qualified N15_VonMangoldtLine.<decl> resolution for downstream modules. *)
Notation ln_le_compat := N15_VonMangoldtLineCore.ln_le_compat (only parsing).
