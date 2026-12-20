(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P201_IntegerMasterBridge.v — Top-Level Integer Master Bridge
 *
 *  Composes the five single-purpose [int_master] ([P02d_IntegerMaster])
 *  bridge modules:
 *    - [P201a_IntMasterRiemannABC]: P108 (Riemann) & P109 (ABC)
 *    - [P201b_IntMasterRoth]:       P110 (Roth)
 *    - [P201c_IntMasterMordell]:    P111 (Mordell-Shafarevich & FLT)
 *    - [P201d_IntMasterShimura]:    P112 (Shimura Modularity) & P113 corollaries
 *    - [P201e_IntMasterShtuka]:     P87y (Frobenius) & P114 (Absolute Shtuka)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From SBP Require Export P201a_IntMasterRiemannABC
                        P201b_IntMasterRoth
                        P201c_IntMasterMordell
                        P201d_IntMasterShimura
                        P201e_IntMasterShtuka.
