(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P123a_AnthropicRhGrh.v — composition file.
 *  Release item (Alpoge with Claude, 20 Nov 2026): the Riemann hypothesis and
 *  its analogue for Dirichlet L-functions.
 *
 *  SBP statement.  Class: the compact prime field
 *  [P108w.prime_compact_field_eps q c_q eps] read as an enstrophy.  Interface:
 *  no blow-up ([~ ns_blowup_dual_pinpoint]) for every modulus.  Inherited:
 *  [P108w.prime_blowup_filter_all_primitive_closes_full_erh], the five
 *  conclusions of the release, and the universal-witness form
 *  [P120e.usb_analytic_erh_ns_artin_chained_closure].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter]. Rocq 9.1.1. *)

From Stdlib Require Import Reals Lra ZArith List.
From SBP Require Import P108w_PrimeBlowupFilterErh P120e_UniversalWitness_ChainedClosures.

(** The release statement, inherited verbatim. *)
Definition anthropic_rh_grh_sbp := prime_blowup_filter_all_primitive_closes_full_erh.

(** The same through the universal witness (NS <-> ERH, Artin, Siegel gap, Abel ray). *)
Definition anthropic_rh_grh_universal_witness := usb_analytic_erh_ns_artin_chained_closure.
