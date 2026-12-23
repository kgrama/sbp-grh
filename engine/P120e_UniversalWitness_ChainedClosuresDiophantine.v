(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P120e_UniversalWitness_ChainedClosuresDiophantine.v — Universal 4-Piece SBP
 *   Solver: Combinators & Diophantine / AG Chained Closures
 *
 *  Verifies:
 *    1. Generic [DomainAffineWitness] chaining combinators ([daw_pullback],
 *       [daw_monotone_tighten], [daw_add_product_chain], and height-ceiling helper);
 *    2. Vojta -> ABC Relative -> ABC Fields -> Effective ABC Cutoff -> Weierstrass
 *       Szpiro Sharp -> Weak Szpiro, plus Vojta -> Bombieri-Lang / Effective Faltings;
 *    3. Subspace -> Effective Ridout; Effective Mordell Sharp -> Effective Faltings
 *       & Sharp Mordell; Uniform Mordell Sharp -> Uniform Mordell Count -> Mordell
 *       Plane Curves; Zilber-Pink Heights -> Zilber-Pink Conjecture.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Rpower Lra Lia.
Import ListNotations.
From SBP Require Import N16_RadicalLine N32_TwoReadingsSolversLine
                        P00R_CylinderEquivalence P03e_HalfSpacePolyhedron
                        P109_ABC P109a_EffectiveABCCutoff
                        P110_Roth P110b_PiRothPrefixBridge P111_MordellShafarevich P113_DiophantineCorollaries
                        P115_ConjecturePinpoints P115a_ArithmeticPinpoints
                        P115b_HigherAGPinpoints P115c_VariantPinpoints
                        P116f_NDNavierStokesKuttakaCF
                        P202j_Alpoge41StructuralCollapse
                        P202n_FrontierCrossClosures
                        P120_UniversalSolverWitness
                        P120a_UniversalWitness_AbcAndArtin
                        P120c_UniversalWitness_BombieriLangToMordell
                        P120d_UniversalWitness_AlpogeRemaining.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GENERIC [DomainAffineWitness] CHAINING COMBINATORS                     *)
(** ========================================================================= *)

Theorem daw_pullback :
  forall (U : UniversalSolverBase) (adm1 : usb_dom U -> Prop)
         (Dom2 : Type) (f : Dom2 -> usb_dom U) (adm2 : Dom2 -> Prop),
  (forall y : Dom2, adm2 y -> adm1 (f y)) ->
  DomainAffineWitness U adm1 ->
  DomainAffineWitness
    (mk_std_usb Dom2 (fun y => usb_cyl U (f y))
                     (fun y => usb_P U (f y))
                     (fun y => usb_Q_den U (f y))
                     (fun y => usb_nondeg U (f y)))
    adm2.
Proof.
  intros U adm1 Dom2 f adm2 Hf W.
  constructor; intros y Hy; cbn [usb_P usb_Q_den mk_std_usb];
    [exact (daw_Q_pos U adm1 W (f y) (Hf y Hy)) | exact (daw_affine U adm1 W (f y) (Hf y Hy))].
Qed.

Theorem daw_monotone_tighten :
  forall (U1 U2 : UniversalSolverBase)
         (adm1 : usb_dom U1 -> Prop) (adm2 : usb_dom U2 -> Prop)
         (f : usb_dom U2 -> usb_dom U1),
  DomainAffineWitness U1 adm1 ->
  (forall y : usb_dom U2, adm2 y ->
     adm1 (f y) /\
     0 <= usb_P U2 y /\
     usb_P U2 y <= usb_P U1 (f y) /\
     usb_Q_den U1 (f y) <= usb_Q_den U2 y) ->
  DomainAffineWitness U2 adm2.
Proof.
  intros U1 U2 adm1 adm2 f W Hmon.
  apply daw_of_le; intros y Hy.
  destruct (Hmon y Hy) as [Hf [Hp2 [Hple Hqle]]].
  pose proof (daw_Q_pos U1 adm1 W (f y) Hf) as Hq1.
  destruct (usb_affine_witness_le U1 adm1 W (f y) Hf) as [_ [Hpq _]].
  repeat split; lra.
Qed.

Theorem daw_add_product_chain :
  forall (U1 U2 : UniversalSolverBase)
         (adm1 : usb_dom U1 -> Prop) (adm2 : usb_dom U2 -> Prop),
  DomainAffineWitness U1 adm1 ->
  DomainAffineWitness U2 adm2 ->
  DomainAffineWitness
    (mk_std_usb (usb_dom U1 * usb_dom U2)
       (fun '(x, y) => cyl_finite (fst (cyl_decode (usb_cyl U1 x)) + fst (cyl_decode (usb_cyl U2 y))) 0)
       (fun '(x, y) => usb_P U1 x + usb_P U2 y)
       (fun p => pos_guard (let '(x, y) := p in usb_Q_den U1 x + usb_Q_den U2 y))
       (pos_guard_nondeg (usb_dom U1 * usb_dom U2)
          (fun '(x, y) => usb_P U1 x + usb_P U2 y)
          (fun '(x, y) => usb_Q_den U1 x + usb_Q_den U2 y)))
    (fun '(x, y) => adm1 x /\ adm2 y).
Proof.
  intros U1 U2 adm1 adm2 W1 W2.
  constructor.
  - intros [x y] [Hx Hy]; cbn [usb_Q_den mk_std_usb]; apply pos_guard_pos.
  - intros [x y] [Hx Hy].
    pose proof (daw_Q_pos U1 adm1 W1 x Hx) as Hq1.
    pose proof (daw_Q_pos U2 adm2 W2 y Hy) as Hq2.
    destruct (usb_affine_witness_le U1 adm1 W1 x Hx) as [Habs1 _].
    destruct (usb_affine_witness_le U2 adm2 W2 y Hy) as [Habs2 _].
    cbn [usb_P usb_Q_den mk_std_usb].
    unfold kuttaka_rebase_is_affine.
    rewrite pos_guard_eq by lra.
    rewrite (Rabs_pos_eq (usb_Q_den U1 x + usb_Q_den U2 y) ltac:(lra)).
    pose proof (Rabs_triang (usb_P U1 x) (usb_P U2 y)) as Htri.
    destruct (Rle_lt_dec (Rabs (usb_P U1 x + usb_P U2 y)) (usb_Q_den U1 x + usb_Q_den U2 y));
      [reflexivity | lra].
Qed.

(** Shared [height_ceiling_usb] witness construction from a uniform height bound. *)
Lemma daw_height_ceiling_of_le :
  forall {Pt : Type} (adm : Pt -> Prop) (h_pt : Pt -> R) (B : R),
  (forall P : Pt, adm P -> h_pt P <= B) ->
  DomainAffineWitness (height_ceiling_usb h_pt B) adm.
Proof.
  intros Pt adm h_pt B Hbd.
  apply daw_of_le; intros P HP.
  pose proof (Hbd P HP) as Hle.
  cbn [usb_P usb_Q_den height_ceiling_usb mk_std_usb].
  rewrite pos_guard_eq by apply exp_pos.
  assert (Hexp : exp (h_pt P) <= exp B).
  { destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  repeat split; [left; apply exp_pos | apply exp_pos | exact Hexp].
Qed.

(** ========================================================================= *)
(** 2. VOJTA -> ABC RELATIVE -> ABC FIELDS -> CUTOFF -> WEIERSTRASS SZPIRO    *)
(**    & VOJTA -> BOMBIERI-LANG / EFFECTIVE FALTINGS CHAINS                   *)
(** ========================================================================= *)

Theorem usb_vojta_to_abc_relative_fields_chain :
  forall (deg : nat -> nat) (is_triple : nat -> nat -> Prop)
         (H_K R_K : nat -> nat -> R) (D_K : nat -> R),
  (forall eps : R, 0 < eps ->
     exists C0 : R,
       DomainAffineWitness
         (vojta_usb (fun '(K, t) => ln (H_K K t)) (fun '(K, t) => ln (R_K K t * D_K K)) C0 eps)
         (fun '(K, t) => is_triple K t /\ 0 < H_K K t /\ 1 <= R_K K t /\ 1 <= D_K K)) ->
  vojta_pinpoint
    (fun '(K, t) => is_triple K t /\ 0 < H_K K t /\ 1 <= R_K K t /\ 1 <= D_K K)
    (fun _ => False)
    (fun '(K, t) => ln (H_K K t))
    (fun '(K, t) => ln (R_K K t * D_K K)) /\
  abc_relative_pinpoint deg is_triple H_K R_K D_K /\
  (forall d : nat, (1 <= d)%nat -> forall eps : R, 0 < eps ->
     exists C0 : R, 0 < C0 /\
       DomainAffineWitness (abc_relative_usb H_K R_K D_K C0 eps)
         (fun '(K, t) => deg K = d /\ is_triple K t /\ 0 < H_K K t /\ 1 <= R_K K t /\ 1 <= D_K K)) /\
  (forall K : nat, (1 <= deg K)%nat -> 1 <= D_K K -> forall eps : R, 0 < eps ->
     exists C0 : R, 0 < C0 /\
       DomainAffineWitness (abc_fields_usb K H_K R_K C0 eps)
         (fun t => is_triple K t /\ 0 < H_K K t /\ 1 <= R_K K t)).
Proof.
  intros deg is_triple H_K R_K D_K Hwit.
  assert (Hvoj : vojta_pinpoint
                   (fun '(K, t) => is_triple K t /\ 0 < H_K K t /\ 1 <= R_K K t /\ 1 <= D_K K)
                   (fun _ => False)
                   (fun '(K, t) => ln (H_K K t))
                   (fun '(K, t) => ln (R_K K t * D_K K))).
  { apply (proj1 usb_witness_closes_vojta_and_collapses).
    intros eps Heps; destruct (Hwit eps Heps) as [C0 W].
    exists C0; constructor; intros [K t] [Hadm _];
      [exact (daw_Q_pos _ _ W (K, t) Hadm) | exact (daw_affine _ _ W (K, t) Hadm)]. }
  assert (Hrel : abc_relative_pinpoint deg is_triple H_K R_K D_K)
    by exact (vojta_implies_abc_relative deg is_triple H_K R_K D_K Hvoj).
  split; [exact Hvoj | split; [exact Hrel | split]].
  - intros d Hd eps Heps.
    destruct (proj1 (abc_relative_pinpoint_iff deg is_triple H_K R_K D_K) Hrel d Hd eps Heps)
      as [C0 [HC0 Hbd]].
    exists C0; split; [exact HC0 |].
    apply daw_of_le; intros [K t] [Hdeg [Htr [HH [HR HD]]]].
    pose proof (Hbd K t Hdeg Htr HH HR HD) as Hle.
    assert (HRD_pos : 0 < R_K K t * D_K K) by nra.
    assert (Hden_pos : 0 < C0 * Rpower (R_K K t * D_K K) (1 + eps))
      by (apply Rmult_lt_0_compat; [exact HC0 | unfold Rpower; apply exp_pos]).
    cbn [usb_P usb_Q_den abc_relative_usb mk_std_usb].
    rewrite pos_guard_eq by exact Hden_pos.
    repeat split; [lra | exact Hden_pos | exact Hle].
  - intros K Hdeg HD eps Heps.
    destruct (abc_relative_implies_abc_fields_at_field deg is_triple H_K R_K D_K K Hrel Hdeg HD eps Heps)
      as [C0 [HC0 Hpoly]].
    exists C0; split; [exact HC0 |].
    apply daw_of_le; intros t [Htr [HH HR]].
    pose proof (Hpoly t Htr HH HR) as Hp_in.
    unfold abc_fields_polyhedron in Hp_in.
    rewrite slope_polyhedron_2_Rpower_iff in Hp_in by lra.
    assert (Hden_pos : 0 < C0 * Rpower (R_K K t) (1 + eps))
      by (apply Rmult_lt_0_compat; [exact HC0 | unfold Rpower; apply exp_pos]).
    cbn [usb_P usb_Q_den abc_fields_usb mk_std_usb].
    rewrite pos_guard_eq by exact Hden_pos.
    repeat split; [lra | exact Hden_pos | exact Hp_in].
Qed.

Theorem usb_abc_witness_chains_to_cutoff_and_weierstrass_szpiro :
  (forall eps : R, 0 < eps ->
     exists K : R, 0 < K /\
       DomainAffineWitness (abc_rationals_usb K eps) (fun '(a, b, c) => abc_triple a b c)) ->
  abc_conjecture /\
  abc_polyhedron_pinpoint /\
  (forall eta : R, 0 < eta < 1 / 2 ->
     exists H0 : R, 0 <= H0 /\
       forall a b c : nat, abc_triple a b c ->
         H0 <= ln (INR c) ->
         (1 - eta) * ln (INR c) < ln (INR (rad (a * b * c)%nat))) /\
  (forall (is_ec : nat -> Prop) (A B : nat -> nat),
     (forall E, is_ec E ->
        (1 <= A E)%nat /\ (1 <= B E)%nat /\ Nat.gcd (4 * (A E) ^ 3) (27 * (B E) ^ 2) = 1%nat) ->
     let Delta := fun E => INR (weierstrass_disc_core (A E) (B E)) in
     let N_cond := fun E => INR (6 * rad (A E) * rad (B E) * rad (weierstrass_disc_core (A E) (B E))) in
     szpiro_sharp_pinpoint is_ec Delta N_cond /\
     (forall eps : R, 0 < eps ->
        exists C0 : R, 0 < C0 /\
          DomainAffineWitness (szpiro_sharp_usb Delta N_cond C0 eps)
            (fun E => is_ec E /\ 0 < Delta E /\ 1 <= N_cond E)) /\
     (forall eps eps' : R, 0 < eps -> eps <= eps' ->
        exists C0 : R, 0 < C0 /\
          forall E : nat, is_ec E -> 0 < Delta E -> 1 <= N_cond E ->
            Delta E <= C0 * Rpower (N_cond E) (6 + eps') /\
            exists u_D u_N, in_polyhedron (szpiro_sharp_polyhedron (Delta E) (N_cond E) C0 eps') [u_D; u_N])).
Proof.
  intro Hwit.
  destruct (usb_witness_closes_abc_rationals_and_cascades Hwit) as [Hpin [Habc [_ Hsz_gen]]].
  split; [exact Habc | split; [exact Hpin | split]].
  - exact (abc_conjecture_implies_effective_cutoff Habc).
  - intros is_ec A B Hec Delta N_cond.
    pose proof (abc_implies_weierstrass_szpiro_sharp is_ec A B Hec Habc) as Hsz.
    fold Delta N_cond in Hsz.
    split; [exact Hsz | split].
    + intros eps Heps.
      destruct (proj1 (szpiro_sharp_pinpoint_iff is_ec Delta N_cond) Hsz eps Heps) as [C0 [HC0 Hbd]].
      exists C0; split; [exact HC0 |].
      apply daw_of_le; intros E [HE [HD HN]].
      pose proof (Hbd E HE HD HN) as Hle.
      assert (Hden_pos : 0 < C0 * Rpower (N_cond E) (6 + eps))
        by (apply Rmult_lt_0_compat; [exact HC0 | unfold Rpower; apply exp_pos]).
      cbn [usb_P usb_Q_den szpiro_sharp_usb mk_std_usb].
      rewrite pos_guard_eq by exact Hden_pos.
      repeat split; [lra | exact Hden_pos | exact Hle].
    + intros eps eps' Heps Hle.
      destruct (Hsz eps Heps) as [C0 [HC0 Hpoly]].
      exact (szpiro_sharp_implies_szpiro_weak is_ec Delta N_cond eps eps' Heps Hle
               (ex_intro _ C0 (conj HC0 Hpoly))).
Qed.

Theorem usb_vojta_to_bombieri_lang_and_faltings_chain :
  (forall {Pt : Type} (is_gt : nat -> Prop) (on_X : nat -> Pt -> Prop)
          (is_proper : nat -> (Pt -> Prop) -> Prop)
          (h_pt h_can : Pt -> R) (N_ram : nat -> Pt -> R) (B_ram D_X : nat -> R),
     (forall X : nat, is_gt X ->
        exists (in_Z : Pt -> Prop), is_proper X in_Z /\
          (forall eps : R, 0 < eps ->
             exists C0 : R,
               DomainAffineWitness (vojta_usb h_can (N_ram X) C0 eps)
                 (fun P => on_X X P /\ ~ in_Z P)) /\
          (forall P, on_X X P -> ~ in_Z P -> N_ram X P <= B_ram X) /\
          (forall P, on_X X P -> ~ in_Z P -> h_pt P <= h_can P + D_X X)) ->
     bombieri_lang_heights_pinpoint is_gt on_X is_proper h_pt /\
     (forall X : nat, is_gt X ->
        exists (in_Z : Pt -> Prop) (B : R),
          is_proper X in_Z /\
          DomainAffineWitness (height_ceiling_usb h_pt B) (fun P => on_X X P /\ ~ in_Z P)) /\
     ((forall B : R, exists xs : list Pt, forall P : Pt, h_pt P <= B -> In P xs) ->
      bombieri_lang_pinpoint is_gt on_X is_proper)) /\
  (forall {Pt : Type} (genus : nat -> nat) (on_C : nat -> Pt -> Prop)
          (h_pt : Pt -> R) (N_ram : nat -> Pt -> R) (B_ram : nat -> R),
     (forall eps : R, 0 < eps ->
        exists C0 : R,
          DomainAffineWitness
            (vojta_usb (fun '(_, P) => h_pt P) (fun '(C, P) => N_ram C P) C0 eps)
            (fun '(C, P) => (2 <= genus C)%nat /\ on_C C P)) ->
     (forall C P, (2 <= genus C)%nat -> on_C C P -> N_ram C P <= B_ram C) ->
     (exists B_of : nat -> R,
        effective_faltings_pinpoint genus on_C h_pt B_of /\
        (forall C : nat, (2 <= genus C)%nat ->
           DomainAffineWitness (height_ceiling_usb h_pt (B_of C)) (fun P => on_C C P))) /\
     ((forall B : R, exists xs : list Pt, forall P : Pt, h_pt P <= B -> In P xs) ->
      forall C : nat, (2 <= genus C)%nat ->
        exists xs : list Pt, forall P : Pt, on_C C P -> In P xs)).
Proof.
  split.
  - intros Pt is_gt on_X is_proper h_pt h_can N_ram B_ram D_X Hvoj.
    assert (Hpre : forall X, is_gt X -> exists Zsub, is_proper X Zsub /\
       vojta_pinpoint (on_X X) Zsub h_can (N_ram X) /\
       (forall P, on_X X P -> ~ Zsub P -> N_ram X P <= B_ram X) /\
       (forall P, on_X X P -> ~ Zsub P -> h_pt P <= h_can P + D_X X)).
    { intros X HX. destruct (Hvoj X HX) as [Zsub [Hpr [Hw [Hnr Hhc]]]].
      exists Zsub; repeat split; try assumption.
      exact (proj1 usb_witness_closes_vojta_and_collapses Pt (on_X X) Zsub h_can (N_ram X) Hw). }
    destruct (vojta_implies_bombieri_lang is_gt on_X is_proper h_pt h_can N_ram B_ram D_X Hpre)
      as [Hht Hconj].
    split; [exact Hht | split; [| exact Hconj]].
    intros X HX.
    destruct (Hht X HX) as [in_Z [B [Hpr Hbnd]]].
    exists in_Z, B; split; [exact Hpr |].
    apply daw_height_ceiling_of_le; intros P [Hon HnZ].
    exact (proj1 (height_ceiling_polyhedron_feasible_iff (h_pt P) B) (Hbnd P Hon HnZ)).
  - intros Pt genus on_C h_pt N_ram B_ram Hwit Hnr.
    assert (Hvoj : vojta_pinpoint
                     (fun '(C, P) => (2 <= genus C)%nat /\ on_C C P)
                     (fun _ => False)
                     (fun '(_, P) => h_pt P)
                     (fun '(C, P) => N_ram C P)).
    { apply (proj1 usb_witness_closes_vojta_and_collapses).
      intros eps Heps; destruct (Hwit eps Heps) as [C0 W].
      exists C0; constructor; intros [C P] [Hadm _];
        [exact (daw_Q_pos _ _ W (C, P) Hadm) | exact (daw_affine _ _ W (C, P) Hadm)]. }
    destruct (vojta_implies_effective_faltings_and_finiteness genus on_C h_pt N_ram B_ram Hvoj Hnr)
      as [[B_of Hef] Hfin].
    split; [| exact Hfin].
    exists B_of; split; [exact Hef |].
    intros C HC.
    apply daw_height_ceiling_of_le; intros P HP.
    exact (proj1 (effective_faltings_pinpoint_iff_bound genus on_C h_pt B_of) Hef C HC P HP).
Qed.

(** ========================================================================= *)
(** 3. SUBSPACE -> RIDOUT, MORDELL -> FALTINGS / SHARP / UNIFORM & ZILBER-PINK*)
(** ========================================================================= *)

Theorem usb_subspace_to_ridout_chain :
  forall (alpha : R) (is_S_smooth : nat -> Prop) (C0_of : R -> R) (M_of : R -> nat),
  is_irrational alpha ->
  let is_lin_sub : ((Z * nat) -> Prop) -> Prop :=
    fun W => exists a b : Z, (a <> 0 \/ b <> 0)%Z /\
      forall p q, W (p, q) -> (a * p + b * Z.of_nat q = 0)%Z in
  let prod_L : (Z * nat) -> R := fun '(p, q) => INR q * Rabs (alpha - IZR p / INR q) in
  let norm_v : (Z * nat) -> R := fun '(_, q) => INR q in
  (forall eps : R, 0 < eps ->
     0 < C0_of eps /\
     exists subs : list ((Z * nat) -> Prop),
       Forall is_lin_sub subs /\ (length subs <= M_of eps)%nat /\
       DomainAffineWitness (subspace_usb prod_L norm_v (C0_of eps) eps)
         (fun x => (1 <= snd x)%nat /\ 0 < prod_L x /\ 1 <= norm_v x /\ ~ Exists (fun W => W x) subs)) ->
  subspace_pinpoint (fun pq : Z * nat => (1 <= snd pq)%nat) is_lin_sub prod_L norm_v C0_of M_of /\
  forall eps : R, 0 < eps ->
    exists C : R, 0 < C /\
      forall (p : Z) (q : nat),
        (1 <= q)%nat -> is_S_smooth q ->
        C / Rpower (INR q) (1 + eps) <= Rabs (alpha - IZR p / INR q) /\
        exists u_r u_q, in_polyhedron (ridout_polyhedron alpha p q C eps) [u_r; u_q].
Proof.
  intros alpha is_S_smooth C0_of M_of Hirr is_lin_sub prod_L norm_v Hwit.
  pose proof (usb_witness_closes_subspace (fun pq : Z * nat => (1 <= snd pq)%nat)
                is_lin_sub prod_L norm_v C0_of M_of Hwit) as Hsub.
  split; [exact Hsub |].
  exact (subspace_implies_ridout_effective alpha is_S_smooth C0_of M_of Hirr Hsub).
Qed.

Theorem usb_mordell_uniform_and_zp_chains :
  (forall {Pt : Type} (genus : nat -> nat) (on_C : nat -> Pt -> Prop)
          (h_pt : Pt -> R) (h_F c1_of c2_of : nat -> R),
     (forall g : nat, (2 <= g)%nat -> 0 < c1_of g) ->
     (forall C : nat, (2 <= genus C)%nat ->
        DomainAffineWitness
          (height_ceiling_usb h_pt (c1_of (genus C) * h_F C + c2_of (genus C)))
          (fun P => on_C C P)) ->
     effective_mordell_sharp_pinpoint genus on_C h_pt h_F c1_of c2_of /\
     effective_faltings_pinpoint genus on_C h_pt (fun C => c1_of (genus C) * h_F C + c2_of (genus C)) /\
     sharp_mordell_pinpoint genus on_C h_pt h_F) /\
  (forall (deg genus rk pt_count : nat -> nat),
     (forall C : nat, (4 <= deg C)%nat -> genus C = plane_curve_genus (deg C)) ->
     uniform_mordell_count_sharp_pinpoint genus rk pt_count ->
     uniform_mordell_count_pinpoint genus rk pt_count /\
     mordell_plane_curves_pinpoint deg rk pt_count) /\
  (forall {Pt : Type} (in_atypical : nat -> Pt -> Prop) (h_pt : Pt -> R)
          (is_proper_special : nat -> (Pt -> Prop) -> Prop),
     (forall X : nat,
        exists B : R,
          DomainAffineWitness (height_ceiling_usb h_pt B) (fun P => in_atypical X P)) ->
     zilber_pink_heights_pinpoint in_atypical h_pt /\
     ((forall X P, is_proper_special X (fun Q => Q = P)) ->
      (forall B : R, exists xs : list Pt, forall P : Pt, h_pt P <= B -> In P xs) ->
      zilber_pink_pinpoint in_atypical is_proper_special)).
Proof.
  split.
  - intros Pt genus on_C h_pt h_F c1_of c2_of Hc1 Hwit.
    destruct (usb_witness_closes_effective_mordell_and_faltings genus on_C h_pt h_F c1_of c2_of Hc1 Hwit)
      as [Hms Hflt].
    split; [exact Hms | split; [exact Hflt |]].
    apply (proj2 (sharp_mordell_pinpoint_iff genus on_C h_pt h_F)).
    pose proof (proj1 (effective_mordell_sharp_pinpoint_iff genus on_C h_pt h_F c1_of c2_of) Hms) as Hbd.
    intros g Hg; destruct (Hbd g Hg) as [Hc1g Hbnd].
    exists (c1_of g), (c2_of g), 0%nat; split; [exact Hc1g |].
    intros C HC; exists nil; split; [cbn [length]; lia |].
    intros P HP _; exact (Hbnd C HC P HP).
  - split.
    + intros deg genus rk pt_count Hgen Hsharp.
      pose proof (uniform_mordell_sharp_implies_uniform genus rk pt_count Hsharp) as Hunif.
      exact (conj Hunif (uniform_mordell_implies_plane_curves deg genus rk pt_count Hgen Hunif)).
    + exact @usb_witness_closes_zilber_pink_heights_and_conjecture.
Qed.
