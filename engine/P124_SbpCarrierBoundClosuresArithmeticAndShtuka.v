(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P124_SbpCarrierBoundClosuresArithmeticAndShtuka.v — Zero-Admit SBP Carrier
 *   Bound Closures for Class Groups, Finite-Scheme Faltings Cosets, Selmer
 *   Torsion, and Absolute-Shtuka Vojta / Bombieri-Lang / Zilber-Pink.
 *
 *  Discharges SBP concrete-carrier pinpoint closures directly from verified
 *  bounds in [P00V], [P114], [P119b], [P120c], [P120d], [P120e], [P120f],
 *  and [P203]:
 *    0. Elementary constructive list helpers ([nodup_seq_p124],
 *       [filter_length_le_p124]).
 *    1. Card #09: [cyl_quad_discr_closes_class_groups] &
 *       [cyl_canonical_quad_discr_class_groups_pinpoint].
 *    2. Card #12: [cyl_finite_scheme_closes_effective_faltings_cosets].
 *    3. Card #35: [cyl_selmer_closes_torsion_conjecture] &
 *       [cyl_galois_quad_selmer_torsion_pinpoint].
 *    4. Cards #06, #07, #08, #36, #39, #40:
 *       [usb_absolute_shtuka_closes_vojta_bl_and_zp] &
 *       [cyl_kuttaka_shtuka_closes_vojta_bl_and_zp].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith List Reals Lia Lra.
Import ListNotations.
From SBP Require Import N19_ResidueModLine N20_AffineCocycleLine
                        N31a_ShtukaEntropyLine
                        P00R_CylinderEquivalence P00U_KuttakaNumberField
                        P00V_SelmerCylinder P00Z_ShtukaCylinder
                        P02b_PrimePositionCylinder
                        P114_AbsoluteShtuka P119b_AbsoluteShtukaFrontier
                        P115a_ArithmeticPinpoints P115b_HigherAGPinpoints
                        P115c_VariantPinpoints
                        P120_UniversalSolverWitness
                        P120c_UniversalWitness_BombieriLangToMordell
                        P120d_UniversalWitness_AlpogeRemaining
                        P120e_UniversalWitness_ChainedClosures
                        P120f_ConcreteCylinderCarriers
                        P203_ExplicitCardClosures.

Open Scope R_scope.

(** ========================================================================= *)
(** 0. ELEMENTARY LIST HELPERS (CONSTRUCTIVE, ZERO AXIOMS)                    *)
(** ========================================================================= *)

Lemma nodup_seq_p124 : forall (len start : nat), NoDup (seq start len).
Proof.
  induction len as [| len IH]; intro start; simpl.
  - constructor.
  - constructor.
    + intro Hin; apply in_seq in Hin; lia.
    + apply IH.
Qed.

Lemma filter_length_le_p124 : forall {A : Type} (f : A -> bool) (xs : list A),
  (length (filter f xs) <= length xs)%nat.
Proof.
  intros A f xs; induction xs as [| x xr IH]; simpl; [lia |].
  destruct (f x); simpl; lia.
Qed.

(** ========================================================================= *)
(** 1. CARD #09: QUADRATIC DISCRIMINANT BOX CLOSES [class_groups_pinpoint]    *)
(** ========================================================================= *)

Theorem cyl_quad_discr_closes_class_groups :
  forall (Ds : nat -> list nat),
    (forall X : nat, NoDup (Ds X)) ->
    (forall X D : nat, In D (Ds X) -> (1 <= D <= X)%nat) ->
    let hR_of := fun X => INR (length (Ds X)) in
    let D_of := fun X => Rmax 1 (INR X * INR X) in
    (forall eps : R, 0 < eps ->
       DomainAffineWitness (class_groups_usb hR_of D_of 1 eps)
         (fun k => 0 < hR_of k /\ 1 <= D_of k)) /\
    class_groups_pinpoint hR_of D_of.
Proof.
  intros Ds Hnd Hin hR_of D_of.
  destruct cyl_quad_number_field_pell_and_abc_witness as [_ [_ [Hcg _]]].
  assert (Hpos_imp : forall k : nat, 0 < hR_of k -> (1 <= k)%nat).
  { intros [| k'] Hpos; [| lia].
    destruct (Ds 0%nat) as [| d dr] eqn:Hds0.
    - unfold hR_of in Hpos; rewrite Hds0 in Hpos; cbn [length INR] in Hpos; lra.
    - exfalso; assert (Hd : In d (Ds 0%nat)) by (rewrite Hds0; left; reflexivity).
      pose proof (Hin 0%nat d Hd); lia. }
  assert (Hwit : forall eps : R, 0 < eps ->
    DomainAffineWitness (class_groups_usb hR_of D_of 1 eps)
      (fun k => 0 < hR_of k /\ 1 <= D_of k)).
  { intros eps Heps.
    destruct (Hcg Ds Hnd Hin eps Heps) as [W _].
    constructor; intros k [HhR _];
      [exact (daw_Q_pos _ _ W k (Hpos_imp k HhR))
      | exact (daw_affine _ _ W k (Hpos_imp k HhR))]. }
  split; [exact Hwit |].
  refine (proj1 (usb_witness_closes_class_groups hR_of D_of _)).
  intros eps Heps; exists 1; split; [lra | exact (Hwit eps Heps)].
Qed.

Corollary cyl_canonical_quad_discr_class_groups_pinpoint :
  class_groups_pinpoint
    (fun X => INR (length (seq 1 X)))
    (fun X => Rmax 1 (INR X * INR X)).
Proof.
  refine (proj2 (cyl_quad_discr_closes_class_groups (fun X => seq 1 X) _ _)).
  - intro X; apply nodup_seq_p124.
  - intros X D Hin; apply in_seq in Hin; lia.
Qed.

(** ========================================================================= *)
(** 2. CARD #12: FINITE RESIDUE SCHEME CLOSES [effective_faltings_cosets]     *)
(** ========================================================================= *)

Theorem cyl_finite_scheme_closes_effective_faltings_cosets :
  forall (m : nat) (x_b gamma_b : nat -> nat -> bool),
    let on_X := fun X P : nat => (P < m)%nat /\ x_b X P = true in
    let in_X_cap_Gamma := fun X P : nat => on_X X P /\ gamma_b X P = true in
    contained_cosets_pinpoint on_X in_X_cap_Gamma (fun c P => P = c) (fun _ => m) /\
    effective_faltings_cosets_pinpoint in_X_cap_Gamma (fun c P => P = c) (fun _ => m).
Proof.
  intros m x_b gamma_b on_X in_X_cap_Gamma.
  assert (Hcont : contained_cosets_pinpoint on_X in_X_cap_Gamma (fun c P => P = c) (fun _ => m)).
  { intro X.
    exists (filter (fun c => x_b X c) (seq 0 m)).
    repeat split.
    - eapply Nat.le_trans; [apply filter_length_le_p124 | rewrite length_seq; lia].
    - apply Forall_forall; intros c Hc P ->.
      apply filter_In in Hc as [Hseq Hxb].
      apply in_seq in Hseq.
      split; [lia | exact Hxb].
    - intros P [[HPm Hxb] _].
      apply Exists_exists; exists P; split; [| reflexivity].
      apply filter_In; split; [apply in_seq; lia | exact Hxb]. }
  split; [exact Hcont |].
  intro X; destruct (Hcont X) as [cosets [Hlen [_ Hcov]]].
  exists cosets; exact (conj Hlen Hcov).
Qed.

(** ========================================================================= *)
(** 3. CARD #35: SELMER CYLINDER CLOSES [torsion_conjecture_pinpoint]         *)
(** ========================================================================= *)

Theorem cyl_selmer_closes_torsion_conjecture :
  forall {G : Type} (m_sel : Z) (mulG : G -> G -> G) (chi : G -> Z)
         (locals : list ((G -> Z) -> Prop))
         (gens_of : nat -> list G)
         (cs_of : nat -> nat -> list (G -> Z)),
    (0 < m_sel)%Z ->
    (forall d E : nat, (1 <= d)%nat ->
       NoDup (map (cocycle_vec m_sel (gens_of d)) (cs_of d E)) /\
       Forall (in_selmer_cylinder m_sel mulG chi locals) (cs_of d E)) ->
    torsion_conjecture_pinpoint (fun d E => length (cs_of d E)) /\
    (forall d E : nat, (1 <= d)%nat ->
       (length (cs_of d E) <= (Z.to_nat m_sel) ^ (length (gens_of d)))%nat).
Proof.
  intros G m_sel mulG chi locals gens_of cs_of Hm Hsel.
  assert (Hbd : forall d E : nat, (1 <= d)%nat ->
    (length (cs_of d E) <= (Z.to_nat m_sel) ^ (length (gens_of d)))%nat).
  { intros d E Hd.
    destruct (Hsel d E Hd) as [Hnd Hfa].
    exact (torsion_bounded_by_selmer_cylinder m_sel mulG chi locals (gens_of d) (cs_of d E) Hm Hnd Hfa). }
  split; [| exact Hbd].
  apply usb_witness_closes_torsion; intros d Hd.
  set (B := ((Z.to_nat m_sel) ^ (length (gens_of d)))%nat).
  assert (HB1 : (1 <= B)%nat).
  { unfold B.
    assert (Hm1 : (1 <= Z.to_nat m_sel)%nat) by lia.
    clear -Hm1; induction (length (gens_of d)) as [| r IH]; simpl; [lia | nia]. }
  assert (HBpos : 0 < INR B) by (apply lt_0_INR; lia).
  exists B; apply daw_of_le; intros E _.
  cbn [usb_P usb_Q_den mk_std_usb].
  rewrite pos_guard_eq by exact HBpos.
  repeat split; [apply pos_INR | exact HBpos | apply le_INR; exact (Hbd d E Hd)].
Qed.

Lemma quad_gal_sign_is_res_char_4 :
  is_res_char 4%Z xorb false quad_gal_sign.
Proof.
  split.
  - unfold quad_gal_sign; apply res_eq_refl.
  - intros [|] [|]; unfold quad_gal_sign; simpl; apply res_eq_refl.
Qed.

Corollary cyl_galois_quad_selmer_torsion_pinpoint :
  let c0 := fun _ : bool => 0%Z in
  let c1 := coboundary quad_gal_sign 1%Z in
  let cs_pair := [c0; c1] in
  Forall (in_selmer_cylinder 4%Z xorb quad_gal_sign []) cs_pair /\
  NoDup (map (cocycle_vec 4%Z [true]) cs_pair) /\
  torsion_conjecture_pinpoint (fun d _ => length (if Nat.leb 1 d then cs_pair else [])).
Proof.
  intros c0 c1 cs_pair.
  assert (Hfa : Forall (in_selmer_cylinder 4%Z xorb quad_gal_sign []) cs_pair).
  { unfold cs_pair.
    constructor; [split; [apply cocycle_zero; lia | constructor] |].
    constructor; [split; [eapply coboundary_is_1_cocycle; [lia | exact quad_gal_sign_is_res_char_4] | constructor] |].
    constructor. }
  assert (Hnd : NoDup (map (cocycle_vec 4%Z [true]) cs_pair)).
  { unfold cs_pair, c0, c1, coboundary, quad_gal_sign, cocycle_vec; simpl.
    constructor.
    - intros [Heq | []]; inversion Heq.
    - constructor; [intros [] | constructor]. }
  repeat split; [exact Hfa | exact Hnd |].
  refine (proj1 (cyl_selmer_closes_torsion_conjecture
                   4%Z xorb quad_gal_sign [] (fun _ => [true])
                   (fun d _ => if Nat.leb 1 d then cs_pair else [])
                   ltac:(lia) _)).
  intros d E Hd.
  destruct (Nat.leb_spec0 1 d); [exact (conj Hnd Hfa) | lia].
Qed.

(** ========================================================================= *)
(** 4. CARDS #06, #07, #08, #36, #39, #40: ABSOLUTE SHTUKA AG CLOSURES        *)
(** ========================================================================= *)

Definition shtuka_loss_pt (lnB : R) (fam : nat -> AbsoluteShtuka) (pt : nat * nat) : R :=
  sc_total_loss_rho lnB (abs_system (fam (fst pt)))
    (P02b_PrimePositionCylinder.primes_up_to (snd pt)).

Definition shtuka_cost_ceil (lnB : R) (fam : nat -> AbsoluteShtuka) (X : nat) : R :=
  Rmax 0 (sc_matrix_entropy_cost_rho lnB (abs_mat_bounds (fam X))
                                         (rfs_weights (abs_system (fam X)))).

Definition shtuka_proper_locus (X : nat) (Zsub : (nat * nat) -> Prop) : Prop :=
  Zsub (X, 0%nat) /\ ~ Zsub (X, 1%nat).

Definition shtuka_singleton_special (_ : nat) (Ssub : (nat * nat) -> Prop) : Prop :=
  exists p0 : nat * nat, forall Q : nat * nat, Ssub Q <-> Q = p0.

Lemma shtuka_loss_le_cost_ceil :
  forall (lnB : R) (fam : nat -> AbsoluteShtuka) (X P : nat),
    0 < lnB ->
    0 <= shtuka_loss_pt lnB fam (X, P) /\
    shtuka_loss_pt lnB fam (X, P) <= shtuka_cost_ceil lnB fam X.
Proof.
  intros lnB fam X P HlnB.
  unfold shtuka_loss_pt, shtuka_cost_ceil; cbn [fst snd].
  destruct (absolute_shtuka_master_properties (fam X) P lnB lnB HlnB HlnB) as [_ [_ [Hcyl _]]].
  split.
  - rewrite sc_total_loss_rho_eq.
    pose proof (shtuka_weighted_loss_sum_nonneg (abs_system (fam X)) P) as Hnn.
    unfold Rdiv; apply Rmult_le_pos; [exact Hnn | left; apply Rinv_0_lt_compat; exact HlnB].
  - eapply Rle_trans; [exact Hcyl | apply Rmax_r].
Qed.

Theorem usb_absolute_shtuka_closes_vojta_bl_and_zp :
  forall (lnB : R) (fam : nat -> AbsoluteShtuka) (M_max : nat),
    0 < lnB ->
    let h_pt := shtuka_loss_pt lnB fam in
    let N_cost := shtuka_cost_ceil lnB fam in
    let on_X_full := fun (X : nat) (pt : nat * nat) => fst pt = X in
    let on_X_cut := fun (X : nat) (pt : nat * nat) => fst pt = X /\ (snd pt <= M_max)%nat in
    let on_H_cut := fun (H : SmoothHypersurface) (pt : nat * nat) =>
      fst pt = (hs_deg H - hs_dim H)%nat /\ (snd pt <= M_max)%nat in
    let is_proper_H := fun (H : SmoothHypersurface) (Zsub : (nat * nat) -> Prop) =>
      shtuka_proper_locus (hs_deg H - hs_dim H)%nat Zsub in
    (* 1. Card #39: Vojta witness & pinpoint on every shtuka fiber X *)
    (forall X : nat,
       (forall eps : R, 0 < eps ->
          DomainAffineWitness
            (vojta_usb (fun P : nat => h_pt (X, P)) (fun _ : nat => N_cost X) 0 eps)
            (fun _ => True)) /\
       vojta_pinpoint (fun _ : nat => True) (fun P : nat => P = 0%nat)
         (fun P : nat => h_pt (X, P)) (fun _ : nat => N_cost X)) /\
    (* 2. Card #07: Bombieri-Lang height bound across all unbounded fibers *)
    bombieri_lang_heights_pinpoint (fun _ => True) on_X_full shtuka_proper_locus h_pt /\
    (* 3. Card #36 & Card #06: Uniform Bombieri-Lang & Bombieri-Lang on prime-cutoff fibers *)
    uniform_bombieri_lang_pinpoint (fun X => (3 <= X)%nat) on_X_cut shtuka_proper_locus /\
    bombieri_lang_pinpoint (fun X => (3 <= X)%nat) on_X_cut shtuka_proper_locus /\
    (* 4. Card #08: Bombieri-Lang for smooth hypersurfaces of general type (d >= n + 3) *)
    bombieri_lang_hypersurface_pinpoint on_H_cut is_proper_H /\
    (* 5. Card #40: Zilber-Pink heights & full finite-special-cover pinpoint *)
    zilber_pink_heights_pinpoint on_X_cut h_pt /\
    zilber_pink_pinpoint on_X_cut shtuka_singleton_special.
Proof.
  intros lnB fam M_max HlnB h_pt N_cost on_X_full on_X_cut on_H_cut is_proper_H.
  assert (Hvoj_all : forall X : nat,
    (forall eps : R, 0 < eps ->
       DomainAffineWitness
         (vojta_usb (fun P : nat => h_pt (X, P)) (fun _ : nat => N_cost X) 0 eps)
         (fun _ => True)) /\
    vojta_pinpoint (fun _ : nat => True) (fun P : nat => P = 0%nat)
      (fun P : nat => h_pt (X, P)) (fun _ : nat => N_cost X)).
  { intros X.
    assert (Hw : forall eps : R, 0 < eps ->
      DomainAffineWitness
        (vojta_usb (fun P : nat => h_pt (X, P)) (fun _ : nat => N_cost X) 0 eps)
        (fun _ => True)).
    { intros eps Heps; apply daw_of_le; intros P _.
      destruct (shtuka_loss_le_cost_ceil lnB fam X P HlnB) as [_ Hle].
      change (shtuka_loss_pt lnB fam (X, P)) with (h_pt (X, P)) in Hle.
      change (shtuka_cost_ceil lnB fam X) with (N_cost X) in Hle.
      assert (HN0 : 0 <= N_cost X) by (unfold N_cost, shtuka_cost_ceil; apply Rmax_l).
      assert (Hsl : h_pt (X, P) <= (1 + eps) * N_cost X + 0) by nra.
      cbn [usb_P usb_Q_den vojta_usb mk_std_usb].
      rewrite pos_guard_eq by apply exp_pos.
      assert (Hexp : exp (h_pt (X, P)) <= exp ((1 + eps) * N_cost X + 0)).
      { destruct Hsl as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
      repeat split; [left; apply exp_pos | apply exp_pos | exact Hexp]. }
    split; [exact Hw |].
    apply (proj1 usb_witness_closes_vojta_and_collapses).
    intros eps Heps; exists 0.
    pose proof (Hw eps Heps) as W.
    constructor; intros P _; [exact (daw_Q_pos _ _ W P I) | exact (daw_affine _ _ W P I)]. }
  assert (Hbl_ht : bombieri_lang_heights_pinpoint (fun _ => True) on_X_full shtuka_proper_locus h_pt).
  { refine (proj1 (usb_witness_closes_bombieri_lang_heights_and_conjecture
                     (fun _ => True) on_X_full shtuka_proper_locus h_pt _)).
    intros X _.
    exists (fun pt => fst pt = X /\ snd pt = 0%nat), (N_cost X).
    split.
    - unfold shtuka_proper_locus; simpl; split; [exact (conj eq_refl eq_refl) | intros [_ H10]; lia].
    - apply daw_of_le; intros [X0 P0] [Hon _].
      unfold on_X_full in Hon; cbn [fst] in Hon; subst X0.
      destruct (shtuka_loss_le_cost_ceil lnB fam X P0 HlnB) as [_ Hle].
      change (shtuka_loss_pt lnB fam (X, P0)) with (h_pt (X, P0)) in Hle.
      change (shtuka_cost_ceil lnB fam X) with (N_cost X) in Hle.
      cbn [usb_P usb_Q_den height_ceiling_usb mk_std_usb].
      rewrite pos_guard_eq by apply exp_pos.
      assert (Hexp : exp (h_pt (X, P0)) <= exp (N_cost X)).
      { destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
      repeat split; [left; apply exp_pos | apply exp_pos | exact Hexp]. }
  assert (Hubl : uniform_bombieri_lang_pinpoint (fun X => (3 <= X)%nat) on_X_cut shtuka_proper_locus).
  { exists (S M_max).
    intros X _.
    exists (fun pt => fst pt = X /\ snd pt = 0%nat),
           (map (fun k => (X, k)) (seq 0 (S M_max))).
    split; [| split].
    - unfold shtuka_proper_locus; simpl; split; [exact (conj eq_refl eq_refl) | intros [_ H10]; lia].
    - rewrite length_map, length_seq; lia.
    - intros [X0 P0] [Hon Hcut] _; cbn [fst snd] in Hon, Hcut; subst X0.
      apply in_map_iff; exists P0; split; [reflexivity | apply in_seq; lia]. }
  assert (Hbl : bombieri_lang_pinpoint (fun X => (3 <= X)%nat) on_X_cut shtuka_proper_locus)
    by exact (uniform_bombieri_lang_implies_conjecture _ _ _ Hubl).
  assert (Hhyp : bombieri_lang_hypersurface_pinpoint on_H_cut is_proper_H).
  { apply (bombieri_lang_implies_hypersurface
             (fun X => (3 <= X)%nat) on_X_cut shtuka_proper_locus
             (fun H => (hs_deg H - hs_dim H)%nat) on_H_cut is_proper_H).
    - intros H Hgt; apply hypersurface_degree_threshold in Hgt; lia.
    - intros H P HP; exact HP.
    - intros H Zsub HZ; exact HZ.
    - exact Hbl. }
  assert (Hzp_w : forall X : nat,
    exists B : R, DomainAffineWitness (height_ceiling_usb h_pt B) (fun pt => on_X_cut X pt)).
  { intro X; exists (N_cost X); apply daw_of_le; intros [X0 P0] [Hon _].
    cbn [fst] in Hon; subst X0.
    destruct (shtuka_loss_le_cost_ceil lnB fam X P0 HlnB) as [_ Hle].
    change (shtuka_loss_pt lnB fam (X, P0)) with (h_pt (X, P0)) in Hle.
    change (shtuka_cost_ceil lnB fam X) with (N_cost X) in Hle.
    cbn [usb_P usb_Q_den height_ceiling_usb mk_std_usb].
    rewrite pos_guard_eq by apply exp_pos.
    assert (Hexp : exp (h_pt (X, P0)) <= exp (N_cost X)).
    { destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
    repeat split; [left; apply exp_pos | apply exp_pos | exact Hexp]. }
  assert (Hzp_h : zilber_pink_heights_pinpoint on_X_cut h_pt)
    by exact (proj1 (usb_witness_closes_zilber_pink_heights_and_conjecture
                       on_X_cut h_pt shtuka_singleton_special Hzp_w)).
  assert (Hzp_full : zilber_pink_pinpoint on_X_cut shtuka_singleton_special).
  { intro X.
    exists (map (fun k => fun Q : nat * nat => Q = (X, k)) (seq 0 (S M_max))).
    split.
    - apply Forall_forall; intros Ssub Hin.
      apply in_map_iff in Hin as [k [<- _]].
      exists (X, k); intro Q; tauto.
    - intros [X0 P0] [Hon Hcut]; cbn [fst snd] in Hon, Hcut; subst X0.
      apply Exists_exists; exists (fun Q : nat * nat => Q = (X, P0)); split; [| reflexivity].
      apply in_map_iff; exists P0; split; [reflexivity | apply in_seq; lia]. }
  repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

Corollary cyl_kuttaka_shtuka_closes_vojta_bl_and_zp :
  forall M_max : nat,
    let fam := fun X : nat => kuttaka_absolute_shtuka (Z.of_nat X) in
    let h_pt := shtuka_loss_pt 1 fam in
    let N_cost := shtuka_cost_ceil 1 fam in
    let on_X_full := fun (X : nat) (pt : nat * nat) => fst pt = X in
    let on_X_cut := fun (X : nat) (pt : nat * nat) => fst pt = X /\ (snd pt <= M_max)%nat in
    let on_H_cut := fun (H : SmoothHypersurface) (pt : nat * nat) =>
      fst pt = (hs_deg H - hs_dim H)%nat /\ (snd pt <= M_max)%nat in
    let is_proper_H := fun (H : SmoothHypersurface) (Zsub : (nat * nat) -> Prop) =>
      shtuka_proper_locus (hs_deg H - hs_dim H)%nat Zsub in
    (forall X : nat,
       vojta_pinpoint (fun _ : nat => True) (fun P : nat => P = 0%nat)
         (fun P : nat => h_pt (X, P)) (fun _ : nat => N_cost X)) /\
    bombieri_lang_heights_pinpoint (fun _ => True) on_X_full shtuka_proper_locus h_pt /\
    uniform_bombieri_lang_pinpoint (fun X => (3 <= X)%nat) on_X_cut shtuka_proper_locus /\
    bombieri_lang_pinpoint (fun X => (3 <= X)%nat) on_X_cut shtuka_proper_locus /\
    bombieri_lang_hypersurface_pinpoint on_H_cut is_proper_H /\
    zilber_pink_pinpoint on_X_cut shtuka_singleton_special.
Proof.
  intros M_max fam h_pt N_cost on_X_full on_X_cut on_H_cut is_proper_H.
  destruct (usb_absolute_shtuka_closes_vojta_bl_and_zp 1 fam M_max Rlt_0_1)
    as [Hv [Hbh [Hubl [Hbl [Hhyp [_ Hzp]]]]]].
  repeat match goal with |- _ /\ _ => split end; try assumption.
  intro X; exact (proj2 (Hv X)).
Qed.
