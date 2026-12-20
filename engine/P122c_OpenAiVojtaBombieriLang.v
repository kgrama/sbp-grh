(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P122c_OpenAiVojtaBombieriLang.v — composition file.
 *  Release item (OpenAI, 12 Dec 2026): effective truncated Vojta inequality,
 *  with Bombieri-Lang applications.
 *
 *  SBP statement.  Class: [P120d.vojta_usb h_can N_ram C0 eps].  Interface:
 *  [DomainAffineWitness] off the exceptional set.  Inherited:
 *  [P120d.usb_witness_closes_vojta_and_collapses] and the chain
 *  [P120e.usb_vojta_to_bombieri_lang_and_faltings_chain].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter]. Rocq 9.1.1. *)

From Stdlib Require Import Reals Lra.
From SBP Require Import P115c_VariantPinpoints P120_UniversalSolverWitness
                        P120d_UniversalWitness_AlpogeRemaining
                        P120e_UniversalWitness_ChainedClosures.

Open Scope R_scope.

Theorem openai_vojta_sbp :
  forall {Pt : Type} (on_X in_Z : Pt -> Prop) (h_can N_ram : Pt -> R),
    (forall eps : R, 0 < eps ->
       exists C0 : R,
         DomainAffineWitness (vojta_usb h_can N_ram C0 eps) (fun P => on_X P /\ ~ in_Z P)) ->
    vojta_pinpoint on_X in_Z h_can N_ram.
Proof. exact (proj1 usb_witness_closes_vojta_and_collapses). Qed.

(** Inherited collapses: abc, Roth, Ridout, Szpiro box, asymptotic Fermat. *)
Definition openai_vojta_inherited_collapses := proj2 usb_witness_closes_vojta_and_collapses.

(** Inherited chain: Bombieri-Lang heights and conjecture, effective Faltings. *)
Definition openai_vojta_inherited_bombieri_lang := usb_vojta_to_bombieri_lang_and_faltings_chain.
