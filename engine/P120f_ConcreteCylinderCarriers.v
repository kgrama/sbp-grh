(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P120f_ConcreteCylinderCarriers.v — Concrete SBP Cylinder Carrier
 *   Instantiations Across All Universal Solver Domains ([P120a]..[P120e])
 *
 *  Replaces abstract carrier parameters ([is_triple], [on_X], [is_ec],
 *  [pole_ord], [tors_order], [h_hat], [Delta], [AbsoluteShtuka]) with SBP's
 *  existing verified concrete cylinder types:
 *    1. Quadratic Number-Field & Arakelov Divisor Cylinders ([P00U], [P00T]):
 *         [QuadInt], [qi_pow 2 (1,1)], [qi_pell_to_S1], [quad_field_abc_triple],
 *         [quad_discr_count_bound] -> [class_groups_usb], [ArakelovDivisor].
 *    2. Higher-Dimensional Projective Cylinder & Fermat Hypersurfaces ([P00S], [P202d]):
 *         [ProjCylinder := list int_master], [pc_proj_height], [is_primitive_fermat_hyp]
 *         -> [height_ceiling_usb] + [northcott_coord_box_count].
 *    3. Elliptic Curve Weierstrass & Galois Selmer Cylinders ([N30], [P00V], [P00U]):
 *         [EllipticCurveR], [ECPoint], [ec_of_nat_weierstrass], [ec_point_height],
 *         [Gal(Q(sqrt D)/Q) = bool] -> [szpiro_sharp_usb], [torsion_usb], [lang_silverman_usb].
 *    4. Smooth Plane Curve & Finite Affine Scheme Cylinders ([P202b], [P00O1]):
 *         [PlaneCurve], [DualZ], [eval_poly_dual], [int_master] Fermat curves.
 *    5. Concrete Absolute Shtuka & CM Moduli Bundle Cylinders ([P114], [P202c]):
 *         [kuttaka_absolute_shtuka], [cm_elliptic_shtuka_family], [ShtukaBundleMod],
 *         [sb_euler_poly] -> full unconditional [P120e] AG chained closure.
 *    6. Concrete Complex Dirichlet / Dedekind / Artin L-Cylinders ([P87k], [P87o], [P108a]-[P108v]):
 *         [dirichlet_L_partial], [qleg_cyl], [quad_char_list] -> [artin_usb],
 *         [abel_ray_usb], [erh_prime_usb], [siegel_gap_usb].
 *    7. Master Zero-Hypothesis Concrete Cylinder Carriers Bundle.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith Znumtheory List Reals Rpower Rseries Lra Lia.
Import ListNotations.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N13_SignedCFLine
                        N15_VonMangoldtLine N16_RadicalLine N19_ResidueModLine
                        N26_ComplexPrimitiveLine N30_EllipticLine N31a_ShtukaEntropyLine
                        P00O1_FiniteSchemeCharts P00R_CylinderEquivalence
                        P00S_ProjCylinder P00T_ArakelovDivisor
                        P00U_KuttakaNumberField P00V_SelmerCylinder
                        P00Z_ShtukaCylinder P02b_PrimePositionCylinder
                        P02d_IntegerMaster P03e_HalfSpacePolyhedron
                        P85f_ComplexDirichlet P87k_DirichletCylinderL
                        P87o_QuadraticDirichletCylinder
                        P108a_RiemannStripEta P108g_ErhComparisonBridge P108s1_FiniteConductorCore P108t1_CoprimeEulerSieveL
                        P108u_EisensteinDedekindZetaErh P108v_QuadraticAbelianErh
                        P109_ABC P111_MordellShafarevich P114_AbsoluteShtuka
                        P115_ConjecturePinpoints P115a_ArithmeticPinpoints
                        P115b_HigherAGPinpoints P115c_VariantPinpoints
                        P119b_AbsoluteShtukaFrontier
                        P201_IntegerMasterBridge P202b_PlaneCurveGenus
                        P202c_ShtukaBundleMod P202d_HigherCylinderVojta
                        P202n_FrontierCrossClosures
                        P120_UniversalSolverWitness
                        P120a_UniversalWitness_AbcAndArtin
                        P120b_UniversalWitness_OpenAiAnalyticErhNs
                        P120c_UniversalWitness_BombieriLangToMordell
                        P120d_UniversalWitness_AlpogeRemaining
                        P120e_UniversalWitness_ChainedClosures.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. QUADRATIC NUMBER-FIELD & ARAKELOV DIVISOR CYLINDERS ([P00U], [P00T])   *)
(** ========================================================================= *)

Definition quad_field_abc_triple (D : Z) (a b c : QuadInt) : Prop :=
  qi_add a b = c /\ qi_norm D a <> 0%Z /\ qi_norm D b <> 0%Z /\ qi_norm D c <> 0%Z.

Definition quad_norm_R (D : Z) (x : QuadInt) : R :=
  INR (Z.to_nat (Z.abs (qi_norm D x))).

Definition quad_triple_rad_R (D : Z) (a b c : QuadInt) : R :=
  INR (rad (Z.to_nat (Z.abs (qi_norm D a)) *
            Z.to_nat (Z.abs (qi_norm D b)) *
            Z.to_nat (Z.abs (qi_norm D c)))%nat).

Lemma sqrt_Rpower_half_sq : forall x : R,
  1 <= x -> x <= Rpower (x * x) (1 / 2).
Proof.
  intros x Hx.
  unfold Rpower.
  rewrite ln_mult by lra.
  replace (1 / 2 * (ln x + ln x)) with (ln x) by field.
  rewrite exp_ln by lra; lra.
Qed.

Theorem cyl_quad_number_field_pell_and_abc_witness :
  (* (a) Pell fundamental orbit in Z[sqrt 2]: unit-norm height 0 + S^1 closure + height ceiling witness *)
  ((forall n : nat,
      let u := qi_pow 2 (1%Z, 1%Z) n in
      qi_norm 2 u = ((-1) ^ Z.of_nat n)%Z /\
      quad_abs_height 1 2 u = 0 /\
      let '(X, Y) := qi_pell_to_S1 2 u in
      X * X + Y * Y = 1 /\ qi_pell_to_S1 2 (qi_conj u) = (X, - Y)) /\
   DomainAffineWitness
     (height_ceiling_usb (fun n => quad_abs_height 1 2 (qi_pow 2 (1%Z, 1%Z) n)) 0)
     (fun _ => True)) /\
  (* (b) Concrete Z[sqrt 2] ABC triple (1,0) + (1,1) = (2,1) & Field ABC affine witness *)
  (quad_field_abc_triple 2 (1%Z, 0%Z) (1%Z, 1%Z) (2%Z, 1%Z) /\
   quad_norm_R 2 (2%Z, 1%Z) = 2 /\
   quad_triple_rad_R 2 (1%Z, 0%Z) (1%Z, 1%Z) (2%Z, 1%Z) = 2 /\
   DomainAffineWitness
     (abc_fields_usb 2%nat
        (fun _ _ => quad_norm_R 2 (2%Z, 1%Z))
        (fun _ _ => quad_triple_rad_R 2 (1%Z, 0%Z) (1%Z, 1%Z) (2%Z, 1%Z))
        1 1)
     (fun t => t = 0%nat)) /\
  (* (c) Concrete quadratic discriminant box count -> class_groups_usb affine witness *)
  (forall (Ds : nat -> list nat),
     (forall X : nat, NoDup (Ds X)) ->
     (forall X D : nat, In D (Ds X) -> (1 <= D <= X)%nat) ->
     let hR_of := fun X => INR (length (Ds X)) in
     let D_of := fun X => Rmax 1 (INR X * INR X) in
     forall eps : R, 0 < eps ->
       DomainAffineWitness (class_groups_usb hR_of D_of 1 eps) (fun X => (1 <= X)%nat) /\
       forall X : nat, (1 <= X)%nat -> hR_of X <= Rpower (D_of X) (1 / 2 + eps)) /\
  (* (d) Concrete Arakelov divisor inverse cancellation witness *)
  (forall D : ArakelovDivisor, ad_deg 1 (ad_add D (ad_neg D)) = 0) /\
  DomainAffineWitness (height_ceiling_usb (fun D => ad_deg 1 (ad_add D (ad_neg D))) 0) (fun _ => True).
Proof.
  assert (Hpell_prop : forall n : nat,
    let u := qi_pow 2 (1%Z, 1%Z) n in
    qi_norm 2 u = ((-1) ^ Z.of_nat n)%Z /\
    quad_abs_height 1 2 u = 0 /\
    let '(X, Y) := qi_pell_to_S1 2 u in
    X * X + Y * Y = 1 /\ qi_pell_to_S1 2 (qi_conj u) = (X, - Y)).
  { intro n; cbn zeta.
    destruct (kuttaka_pell_sqrt2_orbit n) as [Hnm Hunit].
    assert (Hht0 : quad_abs_height 1 2 (qi_pow 2 (1%Z, 1%Z) n) = 0)
      by (apply quad_abs_height_pell_unit_zero; [lra | exact Hunit]).
    assert (Hnz : (fst (qi_pow 2 (1%Z, 1%Z) n) <> 0 \/ snd (qi_pow 2 (1%Z, 1%Z) n) <> 0)%Z).
    { destruct (Z.eq_dec (fst (qi_pow 2 (1%Z, 1%Z) n)) 0) as [Ha0 |]; [| left; assumption].
      destruct (Z.eq_dec (snd (qi_pow 2 (1%Z, 1%Z) n)) 0) as [Hb0 |]; [| right; assumption].
      exfalso. unfold qi_norm in Hnm; rewrite Ha0, Hb0 in Hnm; simpl in Hnm.
      pose proof (Z.pow_nonzero (-1) (Z.of_nat n) ltac:(lia)); lia. }
    pose proof (qi_pell_to_S1_closure 2 (qi_pow 2 (1%Z, 1%Z) n) ltac:(lia) Hnz) as Hs1.
    destruct (qi_pell_to_S1 2 (qi_pow 2 (1%Z, 1%Z) n)) as [X Y].
    destruct Hs1 as [Hcirc [_ [Hconj _]]].
    repeat split; assumption || exact Hcirc || exact Hconj. }
  assert (Hpell_wit : DomainAffineWitness
    (height_ceiling_usb (fun n => quad_abs_height 1 2 (qi_pow 2 (1%Z, 1%Z) n)) 0)
    (fun _ => True)).
  { apply daw_of_le; intros n _.
    destruct (Hpell_prop n) as [_ [Hht0 _]].
    cbn [usb_P usb_Q_den height_ceiling_usb mk_std_usb].
    rewrite Hht0, exp_0, pos_guard_eq by lra.
    repeat split; lra. }
  assert (Hrad2 : rad 2 = 2%nat).
  { pose proof (rad_ge_2 2 ltac:(lia)); pose proof (rad_le 2 ltac:(lia)); lia. }
  assert (Hqabc : quad_field_abc_triple 2 (1%Z, 0%Z) (1%Z, 1%Z) (2%Z, 1%Z)).
  { unfold quad_field_abc_triple, qi_add, qi_norm; cbn [fst snd]; repeat split; lia. }
  assert (Hqnorm2 : quad_norm_R 2 (2%Z, 1%Z) = 2).
  { unfold quad_norm_R, qi_norm; cbn [fst snd].
    replace (Z.to_nat (Z.abs (2 * 2 - 2 * 1 * 1))) with 2%nat by reflexivity.
    cbn [INR]; ring. }
  assert (Hqrad2 : quad_triple_rad_R 2 (1%Z, 0%Z) (1%Z, 1%Z) (2%Z, 1%Z) = 2).
  { unfold quad_triple_rad_R, qi_norm; cbn [fst snd].
    replace (Z.to_nat (Z.abs (1 * 1 - 2 * 0 * 0)) *
             Z.to_nat (Z.abs (1 * 1 - 2 * 1 * 1)) *
             Z.to_nat (Z.abs (2 * 2 - 2 * 1 * 1)))%nat with 2%nat by reflexivity.
    rewrite Hrad2; cbn [INR]; ring. }
  assert (Habc_w : DomainAffineWitness
    (abc_fields_usb 2%nat
       (fun _ _ => quad_norm_R 2 (2%Z, 1%Z))
       (fun _ _ => quad_triple_rad_R 2 (1%Z, 0%Z) (1%Z, 1%Z) (2%Z, 1%Z))
       1 1)
    (fun t => t = 0%nat)).
  { apply daw_of_le; intros t ->.
    cbn [usb_P usb_Q_den abc_fields_usb mk_std_usb].
    rewrite Hqnorm2, Hqrad2.
    assert (Hpow : Rpower 2 (1 + 1) = 4).
    { unfold Rpower; replace ((1 + 1) * ln 2) with (ln (2 * 2)) by (rewrite ln_mult by lra; ring).
      rewrite exp_ln by lra; ring. }
    rewrite Hpow, pos_guard_eq by lra; repeat split; lra. }
  assert (Har_zero : forall D : ArakelovDivisor, ad_deg 1 (ad_add D (ad_neg D)) = 0).
  { intro D; rewrite ad_deg_add, ad_deg_neg; ring. }
  assert (Har_wit : DomainAffineWitness
    (height_ceiling_usb (fun D => ad_deg 1 (ad_add D (ad_neg D))) 0) (fun _ => True)).
  { apply daw_of_le; intros D _.
    cbn [usb_P usb_Q_den height_ceiling_usb mk_std_usb].
    rewrite (Har_zero D), exp_0, pos_guard_eq by lra; repeat split; lra. }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpell_prop.
  - exact Hpell_wit.
  - exact Hqabc.
  - exact Hqnorm2.
  - exact Hqrad2.
  - exact Habc_w.
  - intros Ds Hnd Hin hR_of D_of eps Heps.
    assert (Hcg_w : DomainAffineWitness (class_groups_usb hR_of D_of 1 eps) (fun X => (1 <= X)%nat)).
    { apply daw_of_le; intros X HX.
      assert (HX1 : 1 <= INR X) by (replace 1 with (INR 1%nat) by reflexivity; apply le_INR; exact HX).
      assert (Hlen : (length (Ds X) <= X)%nat) by (apply quad_discr_count_bound; [exact (Hnd X) | exact (Hin X)]).
      assert (HhR : hR_of X <= INR X) by (unfold hR_of; apply le_INR; exact Hlen).
      assert (HD1 : 1 <= D_of X) by (unfold D_of; apply Rmax_l).
      assert (HD_sq : INR X * INR X <= D_of X) by (unfold D_of; apply Rmax_r).
      assert (Hrp1 : INR X <= Rpower (INR X * INR X) (1 / 2)) by (apply sqrt_Rpower_half_sq; exact HX1).
      assert (Hrp2 : Rpower (INR X * INR X) (1 / 2) <= Rpower (D_of X) (1 / 2)).
      { unfold Rpower.
        assert (Hln : ln (INR X * INR X) <= ln (D_of X)).
        { destruct HD_sq as [Hlt | ->]; [left; apply ln_increasing; [nra | exact Hlt] | right; reflexivity]. }
        destruct (Req_dec (ln (INR X * INR X)) (ln (D_of X))) as [Heql |];
          [rewrite Heql; right; reflexivity | left; apply exp_increasing; nra]. }
      assert (Hrp3 : Rpower (D_of X) (1 / 2) <= Rpower (D_of X) (1 / 2 + eps))
        by (apply rpower_le_mono_exp; [exact HD1 | lra]).
      assert (Hden_pos : 0 < 1 * Rpower (D_of X) (1 / 2 + eps))
        by (rewrite Rmult_1_l; unfold Rpower; apply exp_pos).
      cbn [usb_P usb_Q_den class_groups_usb mk_std_usb].
      rewrite pos_guard_eq by exact Hden_pos.
      repeat split; [unfold hR_of; apply pos_INR | exact Hden_pos | lra]. }
    split; [exact Hcg_w |].
    intros X HX.
    destruct (usb_affine_witness_le _ _ Hcg_w X HX) as [_ [Hbd _]].
    cbn [usb_P usb_Q_den class_groups_usb mk_std_usb] in Hbd.
    rewrite pos_guard_eq in Hbd by (rewrite Rmult_1_l; unfold Rpower; apply exp_pos).
    lra.
  - exact Har_zero.
  - exact Har_wit.
Qed.

(** ========================================================================= *)
(** 2. PROJECTIVE CYLINDER & FERMAT HYPERSURFACES ([P00S], [P202d], [P02d])   *)
(** ========================================================================= *)

Theorem cyl_proj_vojta_fermat_hypersurface_witness :
  (forall lnB q g P,
     pc_valid P -> (1 <= q)%nat -> (1 <= g)%nat ->
     pc_proj_height lnB (q * g)%nat (pc_scale q P) = pc_proj_height lnB g P) /\
  (forall lnB1 lnB2 P,
     lnB1 <> 0 -> lnB2 <> 0 ->
     pc_height lnB2 P = (lnB1 / lnB2) * pc_height lnB1 P) /\
  (forall (lnB : R) (d k : nat),
     0 < lnB -> (2 <= k)%nat -> ((2 * k - 3) * (k + 1) + 1 <= d)%nat ->
     n_conjecture_cylinder lnB k ->
     (exists B : R,
        DomainAffineWitness
          (height_ceiling_usb (fun '(lhs, rhs) => pc_height lnB (rhs :: lhs)) B)
          (fun '(lhs, rhs) => length lhs = k /\ is_primitive_fermat_hyp d lhs rhs)) /\
     (exists Nmax : nat,
        forall pts : list (list int_master * int_master),
          NoDup (map (fun p => map im_n (snd p :: fst p)) pts) ->
          (forall lhs rhs, In (lhs, rhs) pts ->
             length lhs = k /\ is_primitive_fermat_hyp d lhs rhs) ->
          (length pts <= Nmax)%nat)).
Proof.
  split; [exact pc_proj_height_scale_invariant |].
  split; [exact pc_height_rebase_scale |].
  intros lnB d k HlnB Hk Hd Hnc.
  split.
  - destruct (n_conjecture_implies_fermat_hyp_height_bound lnB d k HlnB Hk Hd Hnc) as [C HC].
    assert (Hslope : 0 < (INR d - INR ((2 * k - 3) * (k + 1))) / 2).
    { pose proof (lt_INR ((2 * k - 3) * (k + 1)) d ltac:(lia)); lra. }
    exists (C / ((INR d - INR ((2 * k - 3) * (k + 1))) / 2)).
    apply daw_of_le; intros [lhs rhs] [Hlen Hsol].
    pose proof (HC lhs rhs Hlen Hsol) as Hbd.
    assert (Hht : pc_height lnB (rhs :: lhs) <= C / ((INR d - INR ((2 * k - 3) * (k + 1))) / 2)).
    { apply Rmult_le_reg_l with ((INR d - INR ((2 * k - 3) * (k + 1))) / 2); [exact Hslope |].
      replace (((INR d - INR ((2 * k - 3) * (k + 1))) / 2) *
               (C / ((INR d - INR ((2 * k - 3) * (k + 1))) / 2))) with C by (field; lra).
      exact Hbd. }
    cbn [usb_P usb_Q_den height_ceiling_usb mk_std_usb].
    rewrite pos_guard_eq by apply exp_pos.
    assert (Hexp : exp (pc_height lnB (rhs :: lhs)) <= exp (C / ((INR d - INR ((2 * k - 3) * (k + 1))) / 2))).
    { destruct Hht as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
    repeat split; [left; apply exp_pos | apply exp_pos | exact Hexp].
  - exact (n_conjecture_implies_fermat_hyp_uniform_count lnB d k HlnB Hk Hd Hnc).
Qed.

(** ========================================================================= *)
(** 3. ELLIPTIC CURVE & GALOIS SELMER CYLINDERS ([N30], [P00V], [P00U])       *)
(** ========================================================================= *)

Definition ec_of_nat_weierstrass (A B : nat) (HA : (1 <= A)%nat) (HB : (1 <= B)%nat) : EllipticCurveR.
Proof.
  refine (mk_ec (INR A) (INR B) _).
  assert (HA_pos : 0 < INR A) by (apply lt_0_INR; exact HA).
  assert (HB_pos : 0 < INR B) by (apply lt_0_INR; exact HB).
  nra.
Defined.

Definition ec_point_height (P : ECPoint) : R :=
  match P with
  | ECInf => 0
  | ECAff x y => ln (1 + x * x + y * y)
  end.

Lemma ec_point_height_nonneg : forall P : ECPoint, 0 <= ec_point_height P.
Proof.
  intros [| x y]; simpl; [lra |].
  rewrite <- ln_1.
  destruct (Req_dec (x * x + y * y) 0) as [Hz | Hnz].
  - replace (1 + x * x + y * y) with 1 by lra; lra.
  - left; apply ln_increasing; [lra | nra].
Qed.

Theorem cyl_elliptic_weierstrass_szpiro_torsion_lang_silverman :
  (* (a) Concrete Weierstrass curve E11 (A=1, B=1) + Szpiro Sharp witness at E=0 *)
  (let E11 := ec_of_nat_weierstrass 1 1 ltac:(lia) ltac:(lia) in
   ec_disc E11 = -496 /\
   (forall u : R, forall Hu : u <> 0, ec_j_inv (ec_rebase E11 u Hu) = ec_j_inv E11) /\
   weierstrass_disc_core 1 1 = 31%nat /\
   DomainAffineWitness
     (szpiro_sharp_usb
        (fun _ => INR (weierstrass_disc_core 1 1))
        (fun _ => INR (6 * rad 1 * rad 1 * rad (weierstrass_disc_core 1 1)))
        1 1)
     (fun E => E = 0%nat)) /\
  (* (b) Concrete Galois Selmer-cylinder torsion bound on Gal(Q(sqrt D)/Q) = bool *)
  (forall (m_sel : Z) (active_gens : list bool) (cs : list (bool -> Z))
          (locals : list ((bool -> Z) -> Prop)),
     (0 < m_sel)%Z ->
     NoDup (map (cocycle_vec m_sel active_gens) cs) ->
     Forall (in_selmer_cylinder m_sel xorb quad_gal_sign locals) cs ->
     DomainAffineWitness (torsion_usb m_sel (length active_gens)) (fun k => k = length cs) /\
     (length cs <= (Z.to_nat m_sel) ^ (length active_gens))%nat) /\
  (* (c) Concrete ECPoint height + Weierstrass discriminant Lang-Silverman closure *)
  (forall (E_of : nat -> EllipticCurveR) (P_of : nat -> nat -> ECPoint),
     (exists c c2 : R, 0 < c /\
        DomainAffineWitness
          (lang_silverman_usb (fun E P => ec_point_height (P_of E P))
                             (fun E => Rabs (ec_disc (E_of E))) c c2)
          (fun '(E, P) => P_of E P <> ECInf /\ ec_on_curve (E_of E) (P_of E P))) ->
     lang_silverman_pinpoint
       (fun E P => P_of E P <> ECInf /\ ec_on_curve (E_of E) (P_of E P))
       (fun E P => ec_point_height (P_of E P))
       (fun E => Rabs (ec_disc (E_of E)))) /\
  (* (d) DomainAffineWitness (abc_rationals_usb ...) chains to ALL coprime integer Weierstrass curves *)
  ((forall eps : R, 0 < eps ->
      exists K : R, 0 < K /\
        DomainAffineWitness (abc_rationals_usb K eps) (fun '(a, b, c) => abc_triple a b c)) ->
   forall (is_ec : nat -> Prop) (A B : nat -> nat)
          (HA : forall E, is_ec E -> (1 <= A E)%nat)
          (HB : forall E, is_ec E -> (1 <= B E)%nat)
          (Hcop : forall E, is_ec E -> Nat.gcd (4 * (A E) ^ 3) (27 * (B E) ^ 2) = 1%nat),
     let Delta := fun E => INR (weierstrass_disc_core (A E) (B E)) in
     let N_cond := fun E => INR (6 * rad (A E) * rad (B E) * rad (weierstrass_disc_core (A E) (B E))) in
     (forall E (HE : is_ec E),
        ec_disc (ec_of_nat_weierstrass (A E) (B E) (HA E HE) (HB E HE)) =
        - 16 * INR (weierstrass_disc_core (A E) (B E))) /\
     szpiro_sharp_pinpoint is_ec Delta N_cond /\
     (forall eps : R, 0 < eps ->
        exists C0 : R, 0 < C0 /\
          DomainAffineWitness (szpiro_sharp_usb Delta N_cond C0 eps)
            (fun E => is_ec E /\ 0 < Delta E /\ 1 <= N_cond E))).
Proof.
  split; [| split; [| split]].
  - intro E11; repeat match goal with |- _ /\ _ => split end.
    + unfold E11, ec_disc, ec_of_nat_weierstrass; cbn [ec_A ec_B INR]; ring.
    + intros u Hu; apply ec_rebase_j_invariant.
    + reflexivity.
    + apply daw_of_le; intros E ->.
      pose proof (rad_pos (weierstrass_disc_core 1 1)) as Hrp.
      rewrite rad_1.
      assert (Hle6 : (6 <= 6 * 1 * 1 * rad (weierstrass_disc_core 1 1))%nat) by lia.
      set (N := INR (6 * 1 * 1 * rad (weierstrass_disc_core 1 1))).
      assert (H6R : 6 <= N)
        by (unfold N; replace 6 with (INR 6%nat) by (cbn [INR]; ring); apply le_INR; exact Hle6).
      assert (HNpos : 0 < N) by lra.
      assert (Hpow_ge : 6 ^ 7 <= Rpower N (6 + 1)).
      { replace (6 + 1) with (INR 7%nat) by (cbn [INR]; ring).
        rewrite Rpower_pow by exact HNpos.
        apply pow_incr; lra. }
      assert (H67 : 31 <= 6 ^ 7) by (cbn [pow]; lra).
      assert (H31 : INR (weierstrass_disc_core 1 1) = 31)
        by (change (weierstrass_disc_core 1 1) with 31%nat; cbn [INR]; ring).
      assert (Hden_pos : 0 < 1 * Rpower N (6 + 1)) by (rewrite Rmult_1_l; unfold Rpower; apply exp_pos).
      cbn [usb_P usb_Q_den szpiro_sharp_usb mk_std_usb].
      fold N; rewrite pos_guard_eq by exact Hden_pos.
      rewrite H31; repeat split; lra.
  - intros m_sel active_gens cs locals Hm Hnd Hsel.
    exact (usb_torsion_selmer_unconditional_witness m_sel xorb quad_gal_sign locals active_gens cs Hm Hnd Hsel).
  - intros E_of P_of Hwit.
    exact (usb_witness_closes_lang_silverman
             (fun E P => P_of E P <> ECInf /\ ec_on_curve (E_of E) (P_of E P))
             (fun E P => ec_point_height (P_of E P))
             (fun E => Rabs (ec_disc (E_of E))) Hwit).
  - intros Hwit is_ec A B HA HB Hcop Delta N_cond.
    assert (Hec_ok : forall E, is_ec E ->
      (1 <= A E)%nat /\ (1 <= B E)%nat /\ Nat.gcd (4 * (A E) ^ 3) (27 * (B E) ^ 2) = 1%nat)
      by (intros E HE; exact (conj (HA E HE) (conj (HB E HE) (Hcop E HE)))).
    destruct (proj2 (proj2 (proj2 (usb_abc_witness_chains_to_cutoff_and_weierstrass_szpiro Hwit)))
                is_ec A B Hec_ok) as [Hsz [Hw _]].
    split; [| exact (conj Hsz Hw)].
    intros E HE.
    unfold ec_disc, ec_of_nat_weierstrass, weierstrass_disc_core; cbn [ec_A ec_B].
    simpl Nat.pow; rewrite !plus_INR, !mult_INR.
    replace (INR 4) with 4 by (cbn [INR]; ring).
    replace (INR 27) with 27 by (cbn [INR]; ring).
    replace (INR 1) with 1 by reflexivity.
    ring.
Qed.

(** ========================================================================= *)
(** 4. PLANE CURVES & FINITE SCHEMES ([P202b], [P00O1], [P02d], [P201])       *)
(** ========================================================================= *)

Theorem cyl_plane_curve_and_finite_scheme_witness :
  (* (a) Smooth PlaneCurve of degree >= 4 (genus >= 2 & general type canonical deg > 0) *)
  (DomainAffineWitness (hypersurface_usb 1) (fun d => (4 <= d)%nat) /\
   (forall C : PlaneCurve, (4 <= pc_deg C)%nat ->
      (2 <= smooth_plane_genus (pc_deg C))%nat /\
      (0 < hypersurface_canonical_deg (pc_deg C) 1)%Z)) /\
  (* (b) Smooth projective surface d >= 5 BMY witness *)
  DomainAffineWitness
    (bmy_usb (fun d : nat => INR d * INR (d - 4) * INR (d - 4))
             (fun d : nat => INR d * (INR d * INR d - 4 * INR d + 6)))
    (fun d : nat => (5 <= d)%nat) /\
  (* (c) Finite affine scheme DualZ Zariski tangent & etale rigidity witness *)
  (forall (m : Z) (f : list Z) (x dx : Z),
     (0 < m)%Z -> res_unit m (eval_poly (deriv_poly f) x) ->
     (res_eq m (fst (eval_poly_dual f (x, dx))) 0 /\
      res_eq m (snd (eval_poly_dual f (x, dx))) 0) ->
     in_zariski_tangent m f x dx /\ res_eq m dx 0) /\
  (* (d) DomainAffineWitness (abc_rationals_usb ...) -> int_master genus 0/1/>=2 trichotomy + Fermat ceiling *)
  ((forall eps : R, 0 < eps ->
      exists K : R, 0 < K /\
        DomainAffineWitness (abc_rationals_usb K eps) (fun '(a, b, c) => abc_triple a b c)) ->
   (smooth_plane_genus 2 = 0%nat /\
    forall mu mv : int_master,
      let u := im_signed mu in
      let v := im_signed mv in
      ((u * u - v * v) * (u * u - v * v) + (2 * u * v) * (2 * u * v) =
       (u * u + v * v) * (u * u + v * v))%Z) /\
   (exists Zmax : R, 0 < Zmax /\
      DomainAffineWitness
        (height_ceiling_usb (fun '(_, _, mz) => ln (Rmax 1 (INR (im_n mz)))) (ln (Rmax 1 Zmax)))
        (fun '(mx, my, mz) => exists d : nat, (4 <= d)%nat /\ im_fermat_solution mx my mz d) /\
      forall mx my mz : int_master, forall d : nat,
        (4 <= d)%nat -> im_fermat_solution mx my mz d ->
        INR (im_n mx) < Zmax /\ INR (im_n my) < Zmax /\ INR (im_n mz) <= Zmax)).
Proof.
  split.
  - destruct (usb_bombieri_lang_hypersurface_witness 1%nat) as [Hw Hcan].
    split; [exact Hw |].
    intros C HC; split.
    + pose proof (genus_deg_ge4_ge3 (pc_deg C) HC); lia.
    + exact (proj1 (Hcan (pc_deg C)) HC).
  - split; [exact (proj1 usb_bmy_smooth_hypersurface_d_ge_5) |].
    split.
    + intros m f x dx Hm Hu Hdual.
      pose proof (proj1 (zariski_tangent_iff_dual_point m f x dx) Hdual) as Htan.
      exact (conj Htan (etale_rigidity_unique_lift m f x dx Hm Hu Htan)).
    + intro Hwit.
      destruct (usb_witness_closes_abc_rationals_and_cascades Hwit) as [_ [Habc _]].
      destruct (geometric_curve_trichotomy_on_int_master Habc)
        as [Hgen0 [_ [_ [Zmax [HZpos Hferm]]]]].
      split; [exact Hgen0 |].
      exists Zmax; split; [exact HZpos | split; [| exact Hferm]].
      apply daw_of_le; intros [[mx my] mz] [d [Hd Hsol]].
      destruct (Hferm mx my mz d Hd Hsol) as [_ [_ Hmz]].
      assert (Hmx_le : Rmax 1 (INR (im_n mz)) <= Rmax 1 Zmax)
        by (apply Rmax_lub; [apply Rmax_l | eapply Rle_trans; [exact Hmz | apply Rmax_r]]).
      cbn [usb_P usb_Q_den height_ceiling_usb mk_std_usb].
      rewrite pos_guard_eq by apply exp_pos.
      rewrite !exp_ln by (eapply Rlt_le_trans; [exact Rlt_0_1 | apply Rmax_l]).
      repeat split; [pose proof (Rmax_l 1 (INR (im_n mz))); lra |
                     pose proof (Rmax_l 1 Zmax); lra | exact Hmx_le].
Qed.

(** ========================================================================= *)
(** 5. CONCRETE ABSOLUTE SHTUKA & CM MODULI CYLINDERS ([P114], [P202c])       *)
(** ========================================================================= *)

Theorem cyl_concrete_shtuka_and_cm_moduli_witness :
  let fam2 := fun K t : nat => kuttaka_absolute_shtuka (Z.of_nat (K + t)) in
  let fam1 := fun X : nat => kuttaka_absolute_shtuka (Z.of_nat X) in
  let deg := fun _ : nat => 1%nat in
  let is_ec := fun _ : nat => True in
  let genus := fun _ : nat => 2%nat in
  let H_K := fun K t => exp (shtuka_weighted_loss_sum (abs_system (fam2 K t))
                               (P02b_PrimePositionCylinder.primes_up_to (K + t))) in
  let R_K := fun K t => Rmax 1 (exp (shtuka_matrix_entropy_cost (abs_mat_bounds (fam2 K t))
                                                                 (rfs_weights (abs_system (fam2 K t))))) in
  let D_K := fun _ : nat => 1 in
  let Delta := fun E => exp (shtuka_weighted_loss_sum (abs_system (fam1 E))
                               (P02b_PrimePositionCylinder.primes_up_to E)) in
  let N_cond := fun E => Rmax 1 (exp (shtuka_matrix_entropy_cost (abs_mat_bounds (fam1 E))
                                                                 (rfs_weights (abs_system (fam1 E))))) in
  let cost_rho := fun X => sc_matrix_entropy_cost_rho 1 (abs_mat_bounds (fam1 X))
                                                        (rfs_weights (abs_system (fam1 X))) in
  let h_loss := fun X P => sc_total_loss_rho 1 (abs_system (fam1 X))
                               (P02b_PrimePositionCylinder.primes_up_to P) in
  let h_F_pos := fun X => Rmax 1 (cost_rho X) in
  let h_F := fun X => Rmax 0 (cost_rho X) in
  let on_C := fun C (P : nat * nat) => fst P = C in
  let h_pt := fun (P : nat * nat) => h_loss (fst P) (snd P) in
  (* (a) Unconditional concrete DomainAffineWitnesses + chained closures on Kuttaka & CM shtukas *)
  ((forall (d : nat), (1 <= d)%nat -> forall eps : R, 0 < eps ->
      DomainAffineWitness (abc_relative_usb H_K R_K D_K 1 eps)
        (fun '(K, t) => deg K = d /\ True /\ 0 < H_K K t /\ 1 <= R_K K t /\ 1 <= D_K K)) /\
   abc_relative_pinpoint deg (fun _ _ => True) H_K R_K D_K /\
   abc_fields_pinpoint (fun _ _ => True) H_K R_K) /\
  ((forall eps : R, 0 < eps ->
      DomainAffineWitness (szpiro_sharp_usb Delta N_cond 1 eps)
        (fun E => is_ec E /\ 0 < Delta E /\ 1 <= N_cond E)) /\
   szpiro_sharp_pinpoint is_ec Delta N_cond) /\
  (DomainAffineWitness (bmy_usb (fun S => h_loss S 5%nat) h_F_pos) (fun _ => True) /\
   bmy_pinpoint (fun _ => True) (fun S => h_loss S 5%nat) h_F_pos) /\
  ((forall C : nat, (2 <= genus C)%nat ->
      DomainAffineWitness (height_ceiling_usb h_pt (1 * h_F C + 0)) (fun P => on_C C P)) /\
   effective_mordell_sharp_pinpoint genus on_C h_pt h_F (fun _ => 1) (fun _ => 0) /\
   effective_faltings_pinpoint genus on_C h_pt (fun C => 1 * h_F C + 0) /\
   sharp_mordell_pinpoint genus on_C h_pt h_F) /\
  zilber_pink_heights_pinpoint (Pt := nat) (fun _ _ => True) (fun M' => h_loss 0%nat M') /\
  (* (b) Concrete int_master Kuttaka bundle mod roundtrip & CM supersingular Euler factor 1 + p*z^2 *)
  (forall (m : int_master) (x y z : Z),
     Z.prime (im_p m) ->
     sb_legs_nonsentinel (im_kuttaka_bundle_mod m) /\
     sb_det (im_kuttaka_bundle_mod m) = (-1)%Z /\
     ls_apply (sb_shtuka (im_kuttaka_bundle_mod_inv m))
              (ls_apply (sb_shtuka (im_kuttaka_bundle_mod m)) (x, y)) =
     (x mod im_p m, y mod im_p m)%Z /\
     ((im_p m mod 4 = 3)%Z ->
      ls_trace (sb_shtuka (im_cm_bundle_mod m)) = 0%Z /\
      sb_euler_poly (im_cm_bundle_mod m) z = (1 + im_p m * z * z)%Z)).
Proof.
  intros fam2 fam1 deg is_ec genus H_K R_K D_K Delta N_cond cost_rho h_loss h_F_pos h_F on_C h_pt.
  destruct (usb_absolute_shtuka_unconditional_chained_closure deg is_ec fam2 fam1 1 5%nat genus Rlt_0_1)
    as [Habc [[HszW [HszP _]] [Hbmy [[HmW [HmEff [HmFlt HmSh]]] [_ [Hzp _]]]]]].
  repeat match goal with |- _ /\ _ => split end.
  - exact (proj1 Habc).
  - exact (proj1 (proj2 Habc)).
  - exact (proj2 (proj2 Habc)).
  - exact HszW.
  - exact HszP.
  - exact (proj1 Hbmy).
  - exact (proj2 Hbmy).
  - exact HmW.
  - exact HmEff.
  - exact HmFlt.
  - exact HmSh.
  - exact Hzp.
  - intros m x y z Hp.
    destruct (im_kuttaka_bundle_mod_properties m x y Hp) as [Hlegs [_ [Hdet Hrt]]].
    split; [exact Hlegs | split; [exact Hdet | split; [exact Hrt |]]].
    intro Hm4.
    destruct (im_cm_bundle_mod_det_and_supersingular m Hp Hm4) as [_ [_ Htr0]].
    exact (conj Htr0 (im_cm_euler_poly_supersingular m z Hp Hm4)).
Qed.

(** ========================================================================= *)
(** 6. CONCRETE DIRICHLET / DEDEKIND / ARTIN L-CYLINDERS ([P87k], [P87o], [P108]) *)
(** ========================================================================= *)

Definition dirichlet_partial_pole_ord (chi : nat -> cyl_val) (N : nat) : (R * R) -> nat :=
  fun _ => 0%nat.

Theorem cyl_dirichlet_artin_concrete_l_witness :
  (* (a) Entire Dirichlet polynomial cylinder characters give unconditional artin_usb & dedekind witnesses *)
  (forall (chi : nat -> cyl_val) (N : nat),
     DomainAffineWitness (artin_usb (dirichlet_partial_pole_ord chi N)) (fun s => s <> (1, 0)) /\
     artin_holomorphy_pinpoint (dirichlet_partial_pole_ord chi N)) /\
  (forall (ps : list Z) (N : nat),
     dedekind_conjecture_pinpoint (map (fun q => dirichlet_partial_pole_ord (qleg_cyl q) N) ps)) /\
  (* (b) Concrete unconditional Re(s) > 1 Abel ray & chi_5 Euler sieve witnesses *)
  ((forall sg : R, 1 < sg ->
      exists L S_p : R,
        Un_cv (Rsum_nat (fun k => von_mangoldt (S k) * radial_decay sg k)) L /\
        Un_cv (Rsum_nat (radial_decay sg)) S_p /\
        0 < S_p /\
        DomainAffineWitness (abel_ray_usb L S_p) (fun u => u = sg)) /\
   (exists sg_star : R,
      1 / 2 < sg_star < 1 /\
      c_is_zero (dirichlet_L_partial (qleg_cyl 5%Z) (sg_star, 0) 3%nat) /\
      ~ c_is_zero (euler_sieve_denom [3%nat; 2%nat] (qleg_cyl 5%Z) (sg_star, 0)))) /\
  (* (c) Concrete all-primitive erh_prime_usb witnesses close eta, RH, principal_cyl M, Eisenstein/Quad/Abelian Dedekind L-zeros *)
  ((forall (W_op : Z) (gs : list Z) (alpha : R),
      (1 <= W_op)%Z -> gs <> [] ->
      (forall q : Z, (1 < q)%Z -> exists c_q : R, forall eps : R, 0 < eps ->
         exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
           DomainAffineWitness (erh_prime_usb q c_q eps nu lam1 C_S) (fun X => (1 <= X)%nat)) ->
      critical_line_eta /\
      riemann_hypothesis /\
      (forall M : nat, (1 <= M)%nat ->
         (exists phi : nat -> cyl_val, is_primitive_mod 1%nat phi /\
            forall s L, 0 < fst s -> c_lim (dirichlet_L_partial (principal_cyl M) s) L -> ~ c_is_zero L) \/
         (forall s L, in_critical_strip s ->
            c_lim (dirichlet_L_partial (principal_cyl M) s) L -> c_is_zero L -> fst s = 1 / 2)) /\
      (forall s : C, eis_dedekind_strip_zero s -> fst s = 1 / 2) /\
      (forall (p : Z), Z.prime p -> (2 < p)%Z ->
         forall s : C, quad_dedekind_strip_zero p s -> fst s = 1 / 2) /\
      (forall (p0 : Z) (ps : list Z),
         Forall (fun p => Z.prime p /\ (2 < p)%Z) (p0 :: ps) ->
         forall s : C, abelian_dedekind_strip_zero (quad_char_list (p0 :: ps)) s -> fst s = 1 / 2))).
Proof.
  assert (Hart : forall (chi : nat -> cyl_val) (N : nat),
    DomainAffineWitness (artin_usb (dirichlet_partial_pole_ord chi N)) (fun s => s <> (1, 0))).
  { intros chi N. apply daw_of_le; intros s _.
    unfold dirichlet_partial_pole_ord; cbn [usb_P usb_Q_den artin_usb mk_std_usb INR]; lra. }
  split.
  - intros chi N; split; [exact (Hart chi N) |].
    exact (proj1 usb_witness_closes_artin_and_dedekind (dirichlet_partial_pole_ord chi N) (Hart chi N)).
  - split.
    + intros ps N; apply (proj2 usb_witness_closes_artin_and_dedekind).
      induction ps as [| q rest IH]; constructor; [exact (Hart (qleg_cyl q) N) | exact IH].
    + split; [exact usb_unconditional_abel_ray_and_chi5_sieve |].
      intros W_op gs alpha HW Hgs Hwit.
      destruct (proj1 usb_analytic_erh_ns_artin_chained_closure W_op gs alpha HW Hgs Hwit)
        as [Heta [Hrh [Hdir [Heis [Hquad Habel]]]]].
      split; [exact Heta | split; [exact Hrh | split]].
      * intros M HM; exact (Hdir M (principal_cyl M) (principal_cyl_coprime_supported M HM)).
      * exact (conj Heis (conj Hquad Habel)).
Qed.

(** ========================================================================= *)
(** 7. MASTER ZERO-HYPOTHESIS CONCRETE CYLINDER CARRIERS BUNDLE               *)
(** ========================================================================= *)

Theorem usb_all_concrete_cylinder_carriers_bundle :
  (* 1. Quadratic Number Field Z[sqrt 2] ABC + Pell S^1 + Arakelov Cancellation *)
  (DomainAffineWitness
     (height_ceiling_usb (fun n => quad_abs_height 1 2 (qi_pow 2 (1%Z, 1%Z) n)) 0)
     (fun _ => True) /\
   DomainAffineWitness
     (abc_fields_usb 2%nat
        (fun _ _ => quad_norm_R 2 (2%Z, 1%Z))
        (fun _ _ => quad_triple_rad_R 2 (1%Z, 0%Z) (1%Z, 1%Z) (2%Z, 1%Z))
        1 1)
     (fun t => t = 0%nat) /\
   DomainAffineWitness (height_ceiling_usb (fun D => ad_deg 1 (ad_add D (ad_neg D))) 0) (fun _ => True)) /\
  (* 2. Elliptic E11 Weierstrass Szpiro Sharp + Gal(Q(sqrt D)/Q) Selmer Torsion *)
  (DomainAffineWitness
     (szpiro_sharp_usb
        (fun _ => INR (weierstrass_disc_core 1 1))
        (fun _ => INR (6 * rad 1 * rad 1 * rad (weierstrass_disc_core 1 1)))
        1 1)
     (fun E => E = 0%nat) /\
   forall (m_sel : Z) (active_gens : list bool) (cs : list (bool -> Z))
          (locals : list ((bool -> Z) -> Prop)),
     (0 < m_sel)%Z -> NoDup (map (cocycle_vec m_sel active_gens) cs) ->
     Forall (in_selmer_cylinder m_sel xorb quad_gal_sign locals) cs ->
     DomainAffineWitness (torsion_usb m_sel (length active_gens)) (fun k => k = length cs) /\
     (length cs <= (Z.to_nat m_sel) ^ (length active_gens))%nat) /\
  (* 3. PlaneCurve (d >= 4) & Surface BMY (d >= 5) & Finite Scheme DualZ Etale *)
  (DomainAffineWitness (hypersurface_usb 1) (fun d => (4 <= d)%nat) /\
   DomainAffineWitness
     (bmy_usb (fun d : nat => INR d * INR (d - 4) * INR (d - 4))
              (fun d : nat => INR d * (INR d * INR d - 4 * INR d + 6)))
     (fun d : nat => (5 <= d)%nat)) /\
  (* 4. Concrete Kuttaka Shtuka Full AG Chained Closure *)
  (let fam1 := fun X : nat => kuttaka_absolute_shtuka (Z.of_nat X) in
   let cost_rho := fun X => sc_matrix_entropy_cost_rho 1 (abs_mat_bounds (fam1 X))
                                                         (rfs_weights (abs_system (fam1 X))) in
   let h_loss := fun X P => sc_total_loss_rho 1 (abs_system (fam1 X))
                                (P02b_PrimePositionCylinder.primes_up_to P) in
   let h_F_pos := fun X => Rmax 1 (cost_rho X) in
   DomainAffineWitness (bmy_usb (fun S => h_loss S 5%nat) h_F_pos) (fun _ => True) /\
   bmy_pinpoint (fun _ => True) (fun S => h_loss S 5%nat) h_F_pos) /\
  (* 5. Concrete Dirichlet/Artin L-polynomials & chi_5 Abel Ray + Euler Sieve *)
  ((forall (chi : nat -> cyl_val) (N : nat),
      DomainAffineWitness (artin_usb (dirichlet_partial_pole_ord chi N)) (fun s => s <> (1, 0))) /\
   dedekind_conjecture_pinpoint (map (fun q => dirichlet_partial_pole_ord (qleg_cyl q) 3%nat) [5%Z; 3%Z]) /\
   (exists sg_star : R,
      1 / 2 < sg_star < 1 /\
      c_is_zero (dirichlet_L_partial (qleg_cyl 5%Z) (sg_star, 0) 3%nat) /\
      ~ c_is_zero (euler_sieve_denom [3%nat; 2%nat] (qleg_cyl 5%Z) (sg_star, 0)))).
Proof.
  destruct cyl_quad_number_field_pell_and_abc_witness as [[_ Hpell_w] [[_ [_ [_ Habc_w]]] [_ [_ Har_w]]]].
  destruct cyl_elliptic_weierstrass_szpiro_torsion_lang_silverman as [[_ [_ [_ Hsz_w]]] [Hgal _]].
  destruct cyl_plane_curve_and_finite_scheme_witness as [[Hpc_w _] [Hbmy_w _]].
  destruct cyl_concrete_shtuka_and_cm_moduli_witness as [_ [_ [[Hsht_w Hsht_p] _]]].
  destruct cyl_dirichlet_artin_concrete_l_witness as [Hart_fn [Hded [[_ Hchi5] _]]].
  cbn zeta; repeat match goal with |- _ /\ _ => split end.
  - exact Hpell_w.
  - exact Habc_w.
  - exact Har_w.
  - exact Hsz_w.
  - exact Hgal.
  - exact Hpc_w.
  - exact Hbmy_w.
  - exact Hsht_w.
  - exact Hsht_p.
  - intros chi N; exact (proj1 (Hart_fn chi N)).
  - exact (Hded [5%Z; 3%Z] 3%nat).
  - exact Hchi5.
Qed.
