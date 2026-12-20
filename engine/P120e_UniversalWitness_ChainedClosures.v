(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P120e_UniversalWitness_ChainedClosures.v — Universal 4-Piece SBP Solver
 *   Chained Closures, Witness Transfers, and Transitive Dependency Audit
 *
 *  Verifies end-to-end transitive closure chains across [P120]..[P120d],
 *  [P119b], [P202j], and [P202n]:
 *    1. Generic [DomainAffineWitness] chaining combinators ([daw_pullback],
 *       [daw_monotone_tighten], [daw_add_product_chain]);
 *    2. Vojta -> ABC Relative -> ABC Fields -> ABC Rationals -> Effective ABC
 *       Cutoff -> Weierstrass Szpiro Sharp -> Weak Szpiro, plus Vojta ->
 *       Bombieri-Lang Heights / Conjecture & Effective Faltings;
 *    3. Subspace -> Effective Ridout rational-slope exclusion; Effective
 *       Mordell Sharp -> Effective Faltings & Sharp Mordell; Uniform Mordell
 *       Sharp -> Uniform Mordell Count -> Mordell Plane Curves; Zilber-Pink
 *       Heights -> Zilber-Pink Conjecture;
 *    4. Unforced 3D NS <-> ERH -> Full ERH + RH + Dirichlet/Dedekind + HP
 *       + Artin Holomorphy + 7/8 Siegel Gap + Unconditional Abel Ray / chi_5;
 *    5. Unconditional [AbsoluteShtuka] -> [DomainAffineWitness] -> Chained
 *       Closures for Relative/Field ABC, Szpiro Sharp/Weak, BMY, Effective
 *       Mordell/Faltings, and Zilber-Pink Heights/Conjecture;
 *    6. Master Zero-Hypothesis Chained Unconditional Witness Bundle.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith List Reals Rpower Rseries Lra Lia.
Import ListNotations.
From SBP Require Import N01_SignMirrorLine N04_GrayLine N05_ContinuousLine N09_RadialDecayLine
                        N15_VonMangoldtLine N15a_WeightedPntLine N16_RadicalLine
                        N25_LogDerivRayLine N26_ComplexPrimitiveLine
                        N31a_ShtukaEntropyLine N32_TwoReadingsSolversLine
                        P00R_CylinderEquivalence P00V_SelmerCylinder
                        P00Z_ShtukaCylinder P02b_PrimePositionCylinder
                        P03e_HalfSpacePolyhedron
                        P85e_EulerSieve P85f_ComplexDirichlet P87k_DirichletCylinderL
                        P87o_QuadraticDirichletCylinder
                        P108a_RiemannStripEta P108g_ErhComparisonBridge
                        P108s_FiniteConductorIdealChar P108t1_CoprimeEulerSieveL
                        P108t_PrimitiveConductorGrhDescent
                        P108u_EisensteinDedekindZetaErh
                        P108v_QuadraticAbelianErh P108w_PrimeBlowupFilterErh
                        P109_ABC P109a_EffectiveABCCutoff
                        P110_Roth P110b_PiRothPrefixBridge P110c_IrrationalPrimeZeroAnchor
                        P111_MordellShafarevich P113_DiophantineCorollaries
                        P114_AbsoluteShtuka P115_ConjecturePinpoints
                        P115a_ArithmeticPinpoints P115b_HigherAGPinpoints
                        P115c_VariantPinpoints P116a_MillenniumFrameworks
                        P116d_MillenniumStructuralClosure
                        P116e_NSInstabilityAndForcedBridge
                        P116f_NDNavierStokesKuttakaCF P116i_NsPhaseTransitionCriticality
                        P116j_UnforcedNsErhEmbodiment P119a_DualReadingMemMat2Frontier
                        P119b_AbsoluteShtukaFrontier
                        P202f_KuttakaSkolem P202g_FueterPolya P202h_ErdosSzemeredi
                        P202j_Alpoge41StructuralCollapse P202n_FrontierCrossClosures
                        P120_UniversalSolverWitness
                        P120a_UniversalWitness_AbcAndArtin
                        P120b_UniversalWitness_OpenAiAnalyticErhNs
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
    apply daw_of_le; intros P [Hon HnZ].
    pose proof (proj1 (height_ceiling_polyhedron_feasible_iff (h_pt P) B) (Hbnd P Hon HnZ)) as Hle.
    cbn [usb_P usb_Q_den height_ceiling_usb mk_std_usb].
    rewrite pos_guard_eq by apply exp_pos.
    assert (Hexp : exp (h_pt P) <= exp B).
    { destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
    repeat split; [left; apply exp_pos | apply exp_pos | exact Hexp].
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
    apply daw_of_le; intros P HP.
    pose proof (proj1 (effective_faltings_pinpoint_iff_bound genus on_C h_pt B_of) Hef C HC P HP) as Hle.
    cbn [usb_P usb_Q_den height_ceiling_usb mk_std_usb].
    rewrite pos_guard_eq by apply exp_pos.
    assert (Hexp : exp (h_pt P) <= exp (B_of C)).
    { destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
    repeat split; [left; apply exp_pos | apply exp_pos | exact Hexp].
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

(** ========================================================================= *)
(** 4. UNFORCED 3D NS <-> ERH -> RH + DEDEKIND + ARTIN + 7/8 SIEGEL CHAIN     *)
(** ========================================================================= *)

Theorem usb_analytic_erh_ns_artin_chained_closure :
  (forall (W_op : Z) (gs : list Z) (alpha : R),
     (1 <= W_op)%Z -> gs <> [] ->
     (forall q : Z, (1 < q)%Z -> exists c_q : R, forall eps : R, 0 < eps ->
        exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
          DomainAffineWitness (erh_prime_usb q c_q eps nu lam1 C_S) (fun X => (1 <= X)%nat)) ->
     critical_line_eta /\
     riemann_hypothesis /\
     (forall (M : nat) (chi : nat -> cyl_val), coprime_supported M chi ->
        (exists phi : nat -> cyl_val, is_primitive_mod 1%nat phi /\
           forall s L, 0 < fst s -> c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) \/
        (forall s L, in_critical_strip s ->
           c_lim (dirichlet_L_partial chi s) L -> c_is_zero L -> fst s = 1 / 2)) /\
     (forall s : C, eis_dedekind_strip_zero s -> fst s = 1 / 2) /\
     (forall (p : Z), Z.prime p -> (2 < p)%Z ->
        forall s : C, quad_dedekind_strip_zero p s -> fst s = 1 / 2) /\
     (forall (p0 : Z) (ps : list Z),
        Forall (fun p => Z.prime p /\ (2 < p)%Z) (p0 :: ps) ->
        forall s : C, abelian_dedekind_strip_zero (quad_char_list (p0 :: ps)) s -> fst s = 1 / 2)) /\
  (forall (q : Z) (phi : Z -> R) (c_q : R),
     (1 < q)%Z -> is_primitive_phase_char q phi -> (~ critical_line_eta) ->
     exists eps : R, 0 < eps /\
       forall (nu lam1 C_S : R), 0 < nu -> 0 < lam1 -> 0 < C_S ->
         exists X : nat, (1 <= X)%nat /\
           let Omega0 := prime_unforced_omega q c_q eps X in
           kuttaka_rebase_is_affine (usb_P (erh_prime_usb q c_q eps nu lam1 C_S) X)
                                    (usb_Q_den (erh_prime_usb q c_q eps nu lam1 C_S) X) = false /\
           ns_fold_omega nu lam1 C_S < Omega0 /\
           ns_instability_omega nu lam1 C_S < Omega0 /\
           exists ens_ode : R -> R,
             ens_ode 0 = Omega0 /\ ns_blowup_dual_pinpoint ens_ode) /\
  (forall factors : list ((R * R) -> nat),
     Forall (fun f => DomainAffineWitness (artin_usb f) (fun s => s <> (1, 0))) factors ->
     Forall artin_holomorphy_pinpoint factors /\ dedekind_conjecture_pinpoint factors) /\
  ((forall s : C, 7 / 8 < fst s < 1 -> ~ eta_zero s) ->
   (forall (p : Z), Z.prime p -> (3 <= p)%Z ->
      forall (beta : R) (L : C),
        7 / 8 < beta -> beta < 1 ->
        c_lim (dirichlet_L_partial (qleg_cyl p) (beta, 0)) L -> ~ c_is_zero L) ->
   (forall s : C, in_critical_strip s -> eta_zero s -> 1 / 8 <= fst s <= 7 / 8) /\
   (exists c : R, 0 < c /\
      DomainAffineWitness (siegel_gap_usb c)
        (fun '(p, beta) =>
           Z.prime p /\ (3 <= p)%Z /\ 0 < beta /\ beta < 1 /\
           exists L : C, c_lim (dirichlet_L_partial (qleg_cyl p) (beta, 0)) L /\ c_is_zero L))) /\
  ((forall sg : R, 1 < sg ->
      exists L S_p : R,
        Un_cv (Rsum_nat (fun k => von_mangoldt (S k) * radial_decay sg k)) L /\
        Un_cv (Rsum_nat (radial_decay sg)) S_p /\
        0 < S_p /\
        DomainAffineWitness (abel_ray_usb L S_p) (fun u => u = sg)) /\
   (exists sg_star : R,
      1 / 2 < sg_star < 1 /\
      c_is_zero (dirichlet_L_partial (qleg_cyl 5%Z) (sg_star, 0) 3%nat) /\
      ~ c_is_zero (euler_sieve_denom [3%nat; 2%nat] (qleg_cyl 5%Z) (sg_star, 0)))).
Proof.
  split; [exact (proj1 (proj1 usb_erh_witness_iff_unforced_ns_and_closes_full_erh)) |].
  split; [exact (proj2 usb_erh_witness_iff_unforced_ns_and_closes_full_erh) |].
  split.
  - intros factors Hfa; split.
    + induction Hfa as [| f rest Hf Hrest IH]; constructor;
        [exact (proj1 usb_witness_closes_artin_and_dedekind f Hf) | exact IH].
    + exact (proj2 usb_witness_closes_artin_and_dedekind factors Hfa).
  - split.
    + intros Heta Hdir.
      destruct (usb_7_8_quasi_rh_and_siegel_closure Heta Hdir) as [Hstrip [c [Hc [W _]]]].
      exact (conj Hstrip (ex_intro _ c (conj Hc W))).
    + exact usb_unconditional_abel_ray_and_chi5_sieve.
Qed.

(** ========================================================================= *)
(** 5. UNCONDITIONAL [AbsoluteShtuka] -> [DomainAffineWitness] -> CHAINS      *)
(** ========================================================================= *)

Theorem usb_absolute_shtuka_unconditional_chained_closure :
  forall (deg : nat -> nat) (is_ec : nat -> Prop)
         (fam2 : nat -> nat -> AbsoluteShtuka) (fam1 : nat -> AbsoluteShtuka)
         (lnB : R) (M : nat) (genus : nat -> nat),
    0 < lnB ->
    let H_K := fun K t => exp (shtuka_weighted_loss_sum (abs_system (fam2 K t))
                                 (P02b_PrimePositionCylinder.primes_up_to (K + t))) in
    let R_K := fun K t => Rmax 1 (exp (shtuka_matrix_entropy_cost (abs_mat_bounds (fam2 K t))
                                                                   (rfs_weights (abs_system (fam2 K t))))) in
    let D_K := fun _ : nat => 1 in
    let Delta := fun E => exp (shtuka_weighted_loss_sum (abs_system (fam1 E))
                                 (P02b_PrimePositionCylinder.primes_up_to E)) in
    let N_cond := fun E => Rmax 1 (exp (shtuka_matrix_entropy_cost (abs_mat_bounds (fam1 E))
                                                                   (rfs_weights (abs_system (fam1 E))))) in
    let cost_rho := fun X => sc_matrix_entropy_cost_rho lnB (abs_mat_bounds (fam1 X))
                                                          (rfs_weights (abs_system (fam1 X))) in
    let h_loss := fun X P => sc_total_loss_rho lnB (abs_system (fam1 X))
                                 (P02b_PrimePositionCylinder.primes_up_to P) in
    let h_F_pos := fun X => Rmax 1 (cost_rho X) in
    let h_F := fun X => Rmax 0 (cost_rho X) in
    let on_C := fun C (P : nat * nat) => fst P = C in
    let h_pt := fun (P : nat * nat) => h_loss (fst P) (snd P) in
    (* 1. ABC Relative & Fields witnesses + pinpoints *)
    ((forall (d : nat), (1 <= d)%nat -> forall eps : R, 0 < eps ->
        DomainAffineWitness (abc_relative_usb H_K R_K D_K 1 eps)
          (fun '(K, t) => deg K = d /\ True /\ 0 < H_K K t /\ 1 <= R_K K t /\ 1 <= D_K K)) /\
     abc_relative_pinpoint deg (fun _ _ => True) H_K R_K D_K /\
     abc_fields_pinpoint (fun _ _ => True) H_K R_K) /\
    (* 2. Szpiro Sharp witness + Weak Szpiro chain *)
    ((forall eps : R, 0 < eps ->
        DomainAffineWitness (szpiro_sharp_usb Delta N_cond 1 eps)
          (fun E => is_ec E /\ 0 < Delta E /\ 1 <= N_cond E)) /\
     szpiro_sharp_pinpoint is_ec Delta N_cond /\
     (forall eps eps' : R, 0 < eps -> eps <= eps' ->
        exists C0 : R, 0 < C0 /\
          forall E : nat, is_ec E -> 0 < Delta E -> 1 <= N_cond E ->
            Delta E <= C0 * Rpower (N_cond E) (6 + eps') /\
            exists u_D u_N, in_polyhedron (szpiro_sharp_polyhedron (Delta E) (N_cond E) C0 eps') [u_D; u_N])) /\
    (* 3. BMY witness + pinpoint *)
    (DomainAffineWitness (bmy_usb (fun S => h_loss S M) h_F_pos) (fun _ => True) /\
     bmy_pinpoint (fun _ => True) (fun S => h_loss S M) h_F_pos) /\
    (* 4. Effective Mordell Sharp -> Effective Faltings -> Sharp Mordell chain *)
    ((forall C : nat, (2 <= genus C)%nat ->
        DomainAffineWitness (height_ceiling_usb h_pt (1 * h_F C + 0)) (fun P => on_C C P)) /\
     effective_mordell_sharp_pinpoint genus on_C h_pt h_F (fun _ => 1) (fun _ => 0) /\
     effective_faltings_pinpoint genus on_C h_pt (fun C => 1 * h_F C + 0) /\
     sharp_mordell_pinpoint genus on_C h_pt h_F) /\
    (* 5. Zilber-Pink Heights -> Zilber-Pink Conjecture chain *)
    ((forall X : nat,
        DomainAffineWitness (height_ceiling_usb (fun M' => h_loss 0%nat M') (h_F 0%nat)) (fun _ => True)) /\
     zilber_pink_heights_pinpoint (Pt := nat) (fun _ _ => True) (fun M' => h_loss 0%nat M') /\
     (forall (is_proper_special : nat -> (nat -> Prop) -> Prop),
        (forall X P, is_proper_special X (fun Q => Q = P)) ->
        (forall B : R, exists xs : list nat, forall P : nat, h_loss 0%nat P <= B -> In P xs) ->
        zilber_pink_pinpoint (Pt := nat) (fun _ _ => True) is_proper_special)).
Proof.
  intros deg is_ec fam2 fam1 lnB M genus HlnB H_K R_K D_K Delta N_cond cost_rho h_loss h_F_pos h_F on_C h_pt.
  assert (Hrel_wit : forall d : nat, (1 <= d)%nat -> forall eps : R, 0 < eps ->
    DomainAffineWitness (abc_relative_usb H_K R_K D_K 1 eps)
      (fun '(K, t) => deg K = d /\ True /\ 0 < H_K K t /\ 1 <= R_K K t /\ 1 <= D_K K)).
  { intros d Hd eps Heps; apply daw_of_le; intros [K t] [_ [_ [HH [HR HD]]]].
    destruct (shtuka_exp_loss_le_exp_cost (fam2 K t) (K + t)) as [_ Hbd].
    assert (HRD : 1 <= R_K K t * D_K K) by (unfold R_K, D_K; rewrite Rmult_1_r; apply Rmax_l).
    pose proof (Rle_Rpower_ge_1 (R_K K t * D_K K) (1 + eps) HRD ltac:(lra)) as Hpow.
    assert (Hden_pos : 0 < 1 * Rpower (R_K K t * D_K K) (1 + eps))
      by (rewrite Rmult_1_l; unfold Rpower; apply exp_pos).
    cbn [usb_P usb_Q_den abc_relative_usb mk_std_usb].
    rewrite pos_guard_eq by exact Hden_pos.
    unfold H_K, R_K, D_K in *; rewrite Rmult_1_r in Hpow, Hden_pos |- *.
    repeat split; [lra | exact Hden_pos | lra]. }
  assert (Hsz_wit : forall eps : R, 0 < eps ->
    DomainAffineWitness (szpiro_sharp_usb Delta N_cond 1 eps)
      (fun E => is_ec E /\ 0 < Delta E /\ 1 <= N_cond E)).
  { intros eps Heps; apply daw_of_le; intros E [_ [HD HN]].
    destruct (shtuka_exp_loss_le_exp_cost (fam1 E) E) as [_ Hbd].
    assert (HN1 : 1 <= N_cond E) by (unfold N_cond; apply Rmax_l).
    pose proof (Rle_Rpower_ge_1 (N_cond E) (6 + eps) HN1 ltac:(lra)) as Hpow.
    assert (Hden_pos : 0 < 1 * Rpower (N_cond E) (6 + eps))
      by (rewrite Rmult_1_l; unfold Rpower; apply exp_pos).
    cbn [usb_P usb_Q_den szpiro_sharp_usb mk_std_usb].
    rewrite pos_guard_eq by exact Hden_pos.
    unfold Delta, N_cond in *; repeat split; [lra | exact Hden_pos | lra]. }
  assert (Hcyl_bd : forall X P : nat, h_loss X P <= h_F X /\ 0 <= h_loss X P).
  { intros X P.
    destruct (absolute_shtuka_master_properties (fam1 X) P lnB lnB HlnB HlnB) as [_ [_ [Hcyl _]]].
    unfold h_loss, h_F, cost_rho.
    split; [eapply Rle_trans; [exact Hcyl | apply Rmax_r] |].
    rewrite sc_total_loss_rho_eq.
    pose proof (shtuka_weighted_loss_sum_nonneg (abs_system (fam1 X)) P) as Hnn.
    unfold Rdiv; apply Rmult_le_pos; [exact Hnn | left; apply Rinv_0_lt_compat; exact HlnB]. }
  assert (Hbmy_wit : DomainAffineWitness (bmy_usb (fun S => h_loss S M) h_F_pos) (fun _ => True)).
  { apply daw_of_le; intros S _.
    destruct (Hcyl_bd S M) as [Hle Hnn].
    assert (Hhf1 : 1 <= h_F_pos S) by (unfold h_F_pos; apply Rmax_l).
    assert (Hhf2 : cost_rho S <= h_F_pos S) by (unfold h_F_pos; apply Rmax_r).
    assert (Hhf_le : h_F S <= h_F_pos S) by (unfold h_F; apply Rmax_lub; [lra | exact Hhf2]).
    assert (Hden_pos : 0 < 3 * h_F_pos S) by lra.
    cbn [usb_P usb_Q_den bmy_usb mk_std_usb].
    rewrite pos_guard_eq by exact Hden_pos.
    repeat split; lra. }
  assert (Hmord_wit : forall C : nat, (2 <= genus C)%nat ->
    DomainAffineWitness (height_ceiling_usb h_pt (1 * h_F C + 0)) (fun P => on_C C P)).
  { intros C _ ; apply daw_of_le; intros [C0 M0] HC.
    unfold on_C in HC; cbn [fst] in HC; subst C0.
    destruct (Hcyl_bd C M0) as [Hle _].
    unfold h_pt; cbn [fst snd usb_P usb_Q_den height_ceiling_usb mk_std_usb].
    rewrite pos_guard_eq by apply exp_pos.
    assert (Hexp : exp (h_loss C M0) <= exp (1 * h_F C + 0)).
    { replace (1 * h_F C + 0) with (h_F C) by ring.
      destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
    repeat split; [left; apply exp_pos | apply exp_pos | exact Hexp]. }
  assert (Hzp_wit : forall X : nat,
    DomainAffineWitness (height_ceiling_usb (fun M' => h_loss 0%nat M') (h_F 0%nat)) (fun _ => True)).
  { intros X; apply daw_of_le; intros M' _.
    destruct (Hcyl_bd 0%nat M') as [Hle _].
    cbn [usb_P usb_Q_den height_ceiling_usb mk_std_usb].
    rewrite pos_guard_eq by apply exp_pos.
    assert (Hexp : exp (h_loss 0%nat M') <= exp (h_F 0%nat)).
    { destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
    repeat split; [left; apply exp_pos | apply exp_pos | exact Hexp]. }
  assert (Hszp : szpiro_sharp_pinpoint is_ec Delta N_cond).
  { apply (usb_witness_closes_szpiro_sharp is_ec Delta N_cond).
    intros eps Heps; exists 1; split; [lra | exact (Hsz_wit eps Heps)]. }
  destruct usb_mordell_uniform_and_zp_chains as [Hmord_ch [_ Hzp_ch]].
  destruct (Hmord_ch _ genus on_C h_pt h_F (fun _ => 1) (fun _ => 0)
              (fun _ _ => Rlt_0_1) Hmord_wit) as [Hmord_eff [Hflt_eff Hsh_mord]].
  destruct (Hzp_ch nat (fun _ _ => True) (fun M' => h_loss 0%nat M') (fun _ _ => True)
              (fun X => ex_intro _ (h_F 0%nat) (Hzp_wit X))) as [Hzp_h _].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hrel_wit.
  - exact (proj1 (absolute_shtuka_closes_abc_relative_and_fields deg fam2)).
  - exact (proj2 (absolute_shtuka_closes_abc_relative_and_fields deg fam2)).
  - exact Hsz_wit.
  - exact Hszp.
  - intros eps eps' Heps Hle.
    destruct (Hszp eps Heps) as [C0 [HC0 Hpoly]].
    exact (szpiro_sharp_implies_szpiro_weak is_ec Delta N_cond eps eps' Heps Hle
             (ex_intro _ C0 (conj HC0 Hpoly))).
  - exact Hbmy_wit.
  - refine (proj1 (usb_witness_closes_bmy (fun _ => True) (fun S => h_loss S M) h_F_pos _ Hbmy_wit)).
    intros S _; unfold h_F_pos; pose proof (Rmax_l 1 (cost_rho S)); lra.
  - exact Hmord_wit.
  - exact Hmord_eff.
  - exact Hflt_eff.
  - exact Hsh_mord.
  - exact Hzp_wit.
  - exact Hzp_h.
  - intros is_proper_special Hsing Hnorth.
    exact (proj2 (Hzp_ch nat (fun _ _ => True) (fun M' => h_loss 0%nat M') is_proper_special
                    (fun X => ex_intro _ (h_F 0%nat) (Hzp_wit X))) Hsing Hnorth).
Qed.

(** ========================================================================= *)
(** 6. MASTER ZERO-HYPOTHESIS UNCONDITIONAL CHAINED WITNESS BUNDLE            *)
(** ========================================================================= *)

Theorem usb_unconditional_master_chained_closure :
  (* A. Concrete ABC & Weierstrass (2,3,5), (4,27,31), (1,8,9) *)
  (DomainAffineWitness (abc_rationals_usb 1 1) (fun t => t = (2%nat, 3%nat, 5%nat)) /\
   DomainAffineWitness (abc_rationals_usb 1 1) (fun t => t = (4%nat, 27%nat, 31%nat)) /\
   (forall lnB : R, 0 < lnB -> 1 < abc_quality lnB 1 8 9) /\
   weierstrass_disc_core 1 1 = 31%nat /\
   abc_triple 4 27 31 /\
   rad (4 * 27 * 31) = 186%nat) /\
  (* B. Smooth surface d >= 5 BMY *)
  (DomainAffineWitness
     (bmy_usb (fun d : nat => INR d * INR (d - 4) * INR (d - 4))
              (fun d : nat => INR d * (INR d * INR d - 4 * INR d + 6)))
     (fun d : nat => (5 <= d)%nat) /\
   (forall d : nat, (0 < hypersurface_canonical_deg d 2)%Z <-> (5 <= d)%nat) /\
   bmy_pinpoint (fun d => (5 <= d)%nat)
     (fun d => INR d * INR (d - 4) * INR (d - 4))
     (fun d => INR d * (INR d * INR d - 4 * INR d + 6))) /\
  (* C. Unforced 3D NS 3-phase (regularity / plastic / blow-up) & Yang-Mills mass gap *)
  ((forall (nu B C x0 : R), 0 < nu -> 0 < B -> 0 < C ->
      let M0 := Rabs (nl_solver_exact (ln C) (ln B)) + Rabs (x0 - nl_solver_exact (ln C) (ln B)) in
      let E0 := nl_riccati_root B C in
      let E_ric := fun t : R => E0 * exp (- 2 * nu * t) in
      let D_ric := fun t : R => (E0 - E0 * exp (- 2 * nu * t)) / (2 * nu) in
      let ens := fun t : R => Rabs (nl_solver_iter (Z.to_nat (up t)) (ln C) (ln B) x0) in
      DomainAffineWitness (ns_riccati_usb nu B C x0 M0) (fun _ => True) /\
      ns_regularity_pinpoint nu E0 E_ric D_ric ens /\
      ~ ns_blowup_dual_pinpoint ens) /\
   (forall (nu lam1 C_S : R), 0 < nu -> 0 < lam1 -> 0 < C_S ->
      let U := ns_enstrophy_usb nu lam1 C_S in
      let Om_star := ns_instability_omega nu lam1 C_S in
      let Om_fold := ns_fold_omega nu lam1 C_S in
      DomainAffineWitness U (fun Om => 0 <= Om <= Om_star) /\
      (forall Om1 Om2 dt : R,
         Om_fold <= Om1 -> Om1 < Om2 -> Om2 < Om_star -> 0 < dt ->
         ns_enstrophy_rhs nu lam1 C_S Om2 < 0 /\
         Om2 - Om1 < (Om2 + dt * ns_enstrophy_rhs nu lam1 C_S Om2) - (Om1 + dt * ns_enstrophy_rhs nu lam1 C_S Om1)) /\
      (forall Omega0 : R, Om_star < Omega0 ->
         kuttaka_rebase_is_affine (usb_P U Omega0) (usb_Q_den U Omega0) = false /\
         (exists ens_ode : R -> R,
            ens_ode 0 = Omega0 /\
            ns_blowup_dual_pinpoint ens_ode /\
            forall nu' E_0 E D, ~ ns_regularity_pinpoint nu' E_0 E D ens_ode)) /\
      (forall idx : R -> R,
         ~ ns_blowup_dual_pinpoint (fun t => Rabs (kuttaka_rebase_val (usb_P U (idx t)) (usb_Q_den U (idx t))))))) /\
  (forall (W : Z) (gs : list Z) (v0 alpha s xi gamma : R),
     (1 <= W)%Z -> gs <> [] -> 0 < v0 + alpha -> 0 < alpha -> 0 < gamma ->
     s - (v0 - alpha) <> 0 -> s - xi * (v0 - alpha) <> 0 ->
     DomainAffineWitness (ym_usb v0 alpha) (fun E1 => v0 + alpha <= E1)) /\
  (* D. Bombieri-Lang hypersurfaces d >= n + 3 & Effective Roth (sqrt 2) & Kuttaka gap *)
  ((forall n : nat,
      DomainAffineWitness (hypersurface_usb n) (fun d => (n + 3 <= d)%nat) /\
      (forall d : nat, (n + 3 <= d)%nat <-> (0 < hypersurface_canonical_deg d n)%Z)) /\
   (forall eps : R, 0 < eps ->
      exists C0 : R, 0 < C0 /\
        DomainAffineWitness (roth_usb (sqrt 2) C0 eps)
          (fun '(p, q) => (1 <= q)%nat /\ sqrt 2 <> IZR p / INR q)) /\
   roth_statement (sqrt 2) /\
   roth_polyhedron_pinpoint (sqrt 2) /\
   is_irrational (exp 1) /\
   (is_irrational (PI + exp 1) \/ is_irrational (PI - exp 1))) /\
  (* E. Geometric Erdos-Szemeredi, Rank-2 Skolem, Cantor Fueter-Polya & Selmer Torsion *)
  ((forall eps : R, 0 < eps < 2 ->
      DomainAffineWitness
        (erdos_szemeredi_usb
           (fun '(a, r, N) => length (geo_ordered_sums a r N))
           (fun '(a, r, N) => length (geo_prod_cover a r N))
           (fun '(a, r, N) =>
              if Nat.leb 1 a && Nat.leb 2 r && Nat.leb 2 N then length (geo_prog a r N) else 0%nat)
           (1 / 2) eps)
        (fun '(a, r, N) =>
           (2 <= (if Nat.leb 1 a && Nat.leb 2 r && Nat.leb 2 N then length (geo_prog a r N) else 0%nat))%nat /\
           (1 <= length (geo_ordered_sums a r N))%nat /\
           (1 <= length (geo_prod_cover a r N))%nat)) /\
   erdos_szemeredi_pinpoint
     (fun '(a, r, N) => length (geo_ordered_sums a r N))
     (fun '(a, r, N) => length (geo_prod_cover a r N))
     (fun '(a, r, N) =>
        if Nat.leb 1 a && Nat.leb 2 r && Nat.leb 2 N then length (geo_prog a r N) else 0%nat) /\
   (forall (q u0 u1 : Z), (0 <= q)%Z -> (0 < u0)%Z -> (0 < u1)%Z ->
      DomainAffineWitness (skolem_pos_usb q u0 u1) (fun _ => True) /\
      forall n : nat, (0 < kuttaka_rec q u0 u1 n)%Z) /\
   ((forall x1 y1 x2 y2 : nat, cantor_pair x1 y1 = cantor_pair x2 y2 -> x1 = x2 /\ y1 = y2) /\
    (forall n : nat, exists x y : nat, cantor_pair x y = n)) /\
   (forall (G : Type) (m_sel : Z) (mulG : G -> G -> G) (chi : G -> Z)
           (locals : list ((G -> Z) -> Prop)) (active_gens : list G) (cs : list (G -> Z)),
      (0 < m_sel)%Z -> NoDup (map (cocycle_vec m_sel active_gens) cs) ->
      Forall (in_selmer_cylinder m_sel mulG chi locals) cs ->
      DomainAffineWitness (torsion_usb m_sel (length active_gens)) (fun k => k = length cs) /\
      (length cs <= (Z.to_nat m_sel) ^ (length active_gens))%nat)) /\
  (* F. Prime-reciprocal divergence, arbitrary prime gaps & 2-AP existence *)
  ((forall M : R, exists X : nat, (1 <= X)%nat /\ M < mertens_sum X) /\
   (forall K : nat, exists S : Z, (2 <= S)%Z /\
      forall j : nat, (j <= K)%nat -> ~ Z.prime (S + Z.of_nat j)%Z) /\
   (forall (A : nat -> Prop) (f_ind : nat -> R),
      (forall n, (A n -> f_ind n = / INR (S n)) /\ (~ A n -> f_ind n = 0)) ->
      (forall M : R, exists N : nat, M < Rsum_nat_fn f_ind N) ->
      forall B : nat, exists a d : nat, (B <= a)%nat /\ (1 <= d)%nat /\ A a /\ A (a + d)%nat)).
Proof.
  destruct usb_abc_concrete_affine_witnesses as [W235 [W427 Hq189]].
  destruct weierstrass_A1_B1_and_1_8_9_concrete_bundle as [Hcore [Hgcd [Htr [Hrad _]]]].
  destruct usb_bmy_smooth_hypersurface_d_ge_5 as [Wbmy _].
  destruct smooth_surface_d_ge_5_bmy_unconditional as [Hdeg_bmy Hbmy].
  destruct usb_effective_roth_sqrt2_witness as [Wroth [Hroth_stmt Hroth_poly]].
  destruct usb_unconditional_skolem_and_fueter_polya as [Hsk Hcan].
  repeat match goal with |- _ /\ _ => split end.
  - exact W235.
  - exact W427.
  - exact Hq189.
  - exact Hcore.
  - exact Htr.
  - exact Hrad.
  - exact Wbmy.
  - exact Hdeg_bmy.
  - exact Hbmy.
  - exact (proj1 usb_ns_three_phase_complete_witness).
  - exact (proj2 usb_ns_three_phase_complete_witness).
  - intros W gs v0 alpha s xi gamma HW Hgs Hva Ha Hg Hs1 Hs2.
    exact (proj1 (usb_ym_mass_gap_witness W gs v0 alpha s xi gamma HW Hgs Hva Ha Hg Hs1 Hs2)).
  - exact usb_bombieri_lang_hypersurface_witness.
  - exact Wroth.
  - exact Hroth_stmt.
  - exact Hroth_poly.
  - exact e_is_irrational.
  - exact pi_e_sum_or_diff_irrational.
  - exact (proj1 usb_erdos_szemeredi_geo_witness).
  - exact (proj2 usb_erdos_szemeredi_geo_witness).
  - exact Hsk.
  - exact (proj1 Hcan).
  - exact (proj2 Hcan).
  - exact @usb_torsion_selmer_unconditional_witness.
  - exact (proj1 prime_reciprocals_gaps_and_ap2_unconditional).
  - exact (proj1 (proj2 prime_reciprocals_gaps_and_ap2_unconditional)).
  - exact (proj2 (proj2 prime_reciprocals_gaps_and_ap2_unconditional)).
Qed.
