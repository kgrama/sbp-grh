(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P202a_ArakelovDivisor.v — Arakelov Divisor Bridge onto [P02b]
 *
 *  Re-exports [P00T_ArakelovDivisor] and bridges [P00S_ProjCylinder.pc_log_rho]
 *  to [P02b_PrimePositionCylinder.pp_rho] for prime-position cylinder divisors.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith List Reals.
Import ListNotations.
From SBP Require Import P00S_ProjCylinder P02b_PrimePositionCylinder.
From SBP Require Export P00T_ArakelovDivisor.

Open Scope R_scope.

(** Exact coincidence between [P00S.pc_log_rho] and [P02b.pp_rho] on every
    prime place. *)
Theorem ad_place_pp_rho_compat : forall lnB p,
  pc_log_rho lnB p = pp_rho lnB p.
Proof.
  intros lnB p. unfold pc_log_rho, pp_rho, pp_cyl; simpl. reflexivity.
Qed.

(** The principal Arakelov divisor's archimedean weight equals [- pp_rho lnB (fac_prod facs)]. *)
Theorem ad_principal_arch_pp_rho : forall lnB facs,
  ad_arch (ad_principal_list lnB facs) = - pp_rho lnB (fac_prod facs).
Proof.
  intros lnB facs. unfold ad_principal_list; simpl.
  rewrite ad_place_pp_rho_compat. reflexivity.
Qed.
