(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P122d_OpenAiZilberPink.v — composition file.
 *  Release item (OpenAI, 12 Dec 2026): effective Zilber-Pink.
 *
 *  SBP statement.  Class: [P120c.height_ceiling_usb h_pt B].  Interface:
 *  [DomainAffineWitness] on the atypical points of each X.  Inherited:
 *  [P120d.usb_witness_closes_zilber_pink_heights_and_conjecture]; the
 *  unconditional carrier is the absolute-shtuka loss height of [P120e].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter]. Rocq 9.1.1. *)

From Stdlib Require Import Reals Lra List.
From SBP Require Import P115b_HigherAGPinpoints P120_UniversalSolverWitness
                        P120c_UniversalWitness_BombieriLangToMordell
                        P120d_UniversalWitness_AlpogeRemaining.

Open Scope R_scope.

Theorem openai_zilber_pink_sbp :
  forall {Pt : Type} (in_atypical : nat -> Pt -> Prop) (h_pt : Pt -> R)
         (is_proper_special : nat -> (Pt -> Prop) -> Prop),
    (forall X : nat, exists B : R,
       DomainAffineWitness (height_ceiling_usb h_pt B) (fun P => in_atypical X P)) ->
    zilber_pink_heights_pinpoint in_atypical h_pt /\
    ((forall X P, is_proper_special X (fun Q => Q = P)) ->
     (forall B : R, exists xs : list Pt, forall P : Pt, h_pt P <= B -> In P xs) ->
     zilber_pink_pinpoint in_atypical is_proper_special).
Proof. exact (@usb_witness_closes_zilber_pink_heights_and_conjecture). Qed.
