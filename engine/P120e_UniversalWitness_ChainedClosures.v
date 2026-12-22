(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P120e_UniversalWitness_ChainedClosures.v — Universal 4-Piece SBP Solver
 *   Chained Closures, Witness Transfers, and Transitive Dependency Audit
 *
 *  Re-export facade for:
 *    - [P120e_UniversalWitness_ChainedClosuresDiophantine]: generic
 *      [DomainAffineWitness] chaining combinators and Diophantine / AG closure
 *      chains (Vojta -> ABC / Szpiro / Bombieri-Lang / Faltings, Subspace ->
 *      Ridout, Mordell / Uniform Mordell / Zilber-Pink).
 *    - [P120e_UniversalWitness_ChainedClosuresAnalyticAndMaster]: analytic
 *      ERH/NS/Artin/Siegel chain, unconditional [AbsoluteShtuka] chained
 *      closure, and master zero-hypothesis unconditional bundle.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith List Reals Rpower Rseries.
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
From SBP Require Export P120e_UniversalWitness_ChainedClosuresDiophantine
                        P120e_UniversalWitness_ChainedClosuresAnalyticAndMaster.

Open Scope R_scope.

(* Preserve canonical Theorem declarations for card anchors and assumption audit. *)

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
Proof. exact P120e_UniversalWitness_ChainedClosuresDiophantine.daw_pullback. Qed.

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
Proof. exact P120e_UniversalWitness_ChainedClosuresDiophantine.daw_monotone_tighten. Qed.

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
Proof. exact P120e_UniversalWitness_ChainedClosuresDiophantine.daw_add_product_chain. Qed.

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
Proof. exact P120e_UniversalWitness_ChainedClosuresDiophantine.usb_vojta_to_abc_relative_fields_chain. Qed.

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
Proof. exact P120e_UniversalWitness_ChainedClosuresDiophantine.usb_abc_witness_chains_to_cutoff_and_weierstrass_szpiro. Qed.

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
Proof. exact P120e_UniversalWitness_ChainedClosuresDiophantine.usb_vojta_to_bombieri_lang_and_faltings_chain. Qed.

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
Proof. exact P120e_UniversalWitness_ChainedClosuresDiophantine.usb_subspace_to_ridout_chain. Qed.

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
Proof. exact P120e_UniversalWitness_ChainedClosuresDiophantine.usb_mordell_uniform_and_zp_chains. Qed.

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
Proof. exact P120e_UniversalWitness_ChainedClosuresAnalyticAndMaster.usb_analytic_erh_ns_artin_chained_closure. Qed.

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
Proof. exact P120e_UniversalWitness_ChainedClosuresAnalyticAndMaster.usb_absolute_shtuka_unconditional_chained_closure. Qed.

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
Proof. exact P120e_UniversalWitness_ChainedClosuresAnalyticAndMaster.usb_unconditional_master_chained_closure. Qed.
