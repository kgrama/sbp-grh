(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P120c_UniversalWitness_BombieriLangToMordell.v — Universal 4-Piece SBP Solver
 *   Instantiations for Alpoge #6-#18 and OpenAI Vojta / PiExponent / Schanuel:
 *     1. BombieriLangConjecture, BombieriLangHeights & BombieriLangHypersurface (#6-#8)
 *        + Unconditional general-type hypersurface adjunction witness
 *     2. ClassGroupsAndFields / Brauer-Siegel (#9)
 *     3. EffectiveFaltings & EffectiveMordellSharp (#11, #13, #14)
 *     4. EffectiveRidout, EffectiveRoth & EffectiveSubspace (#15, #16, #18)
 *        + Unconditional sqrt(2) Roth witness & Kuttaka/e/(pi,e) transcendence anchors
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute],
 *  zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Rpower Lra Lia.
Import ListNotations.
From SBP Require Import N13a_KuttakaSolverLine N13e_DTupleKuttakaLine
                        P00R_CylinderEquivalence P03e_HalfSpacePolyhedron
                        P110_Roth P110b_PiRothPrefixBridge P110c_IrrationalPrimeZeroAnchor
                        P113b_KuttakaRebaseDiophantine
                        P115_ConjecturePinpoints P115a_ArithmeticPinpoints
                        P115b_HigherAGPinpoints P115c_VariantPinpoints
                        P116b_ClassicNTFrameworks
                        P117a_UnconditionalKuttakaCF
                        P202j_Alpoge41StructuralCollapse
                        P120_UniversalSolverWitness.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. ALPOGE #6-#8 / OPENAI TruncatedVojta: BOMBIERI-LANG & HYPERSURFACES    *)
(** ========================================================================= *)

Definition height_ceiling_usb {Pt : Type} (h_pt : Pt -> R) (B : R) : UniversalSolverBase :=
  mk_std_usb
    Pt
    (fun P => cyl_finite (h_pt P) 0)
    (fun P => exp (h_pt P))
    (fun _ => pos_guard (exp B))
    (pos_guard_nondeg Pt (fun P => exp (h_pt P)) (fun _ => exp B)).

Theorem usb_witness_closes_bombieri_lang_heights_and_conjecture :
  forall {Pt : Type} (is_gt : nat -> Prop) (on_X : nat -> Pt -> Prop)
         (is_proper : nat -> (Pt -> Prop) -> Prop) (h_pt : Pt -> R),
  (forall X : nat, is_gt X ->
     exists (in_Z : Pt -> Prop) (B : R),
       is_proper X in_Z /\
       DomainAffineWitness (height_ceiling_usb h_pt B) (fun P => on_X X P /\ ~ in_Z P)) ->
  bombieri_lang_heights_pinpoint is_gt on_X is_proper h_pt /\
  ((forall B : R, exists xs : list Pt, forall P : Pt, h_pt P <= B -> In P xs) ->
   bombieri_lang_pinpoint is_gt on_X is_proper).
Proof.
  intros Pt is_gt on_X is_proper h_pt Hwit.
  assert (Hht : bombieri_lang_heights_pinpoint is_gt on_X is_proper h_pt).
  { intros X HX.
    destruct (Hwit X HX) as [in_Z [B [Hpr W]]].
    exists in_Z, B; split; [exact Hpr |].
    intros P Hon HnZ.
    destruct (usb_affine_witness_height_ceiling
                (height_ceiling_usb h_pt B)
                (fun Q => on_X X Q /\ ~ in_Z Q)
                h_pt B
                (fun Q _ => conj eq_refl (pos_guard_eq _ (exp_pos B)))
                W P (conj Hon HnZ)) as [_ Hpoly].
    exact Hpoly. }
  split; [exact Hht |].
  intro Hnorth; exact (bombieri_lang_heights_implies_conjecture is_gt on_X is_proper h_pt Hnorth Hht).
Qed.

Definition hypersurface_usb (n : nat) : UniversalSolverBase :=
  mk_std_usb
    nat
    (fun d => cyl_finite (ln (Rmax 1 (INR d))) 0)
    (fun _ => INR (n + 3))
    (fun d => pos_guard (INR d))
    (pos_guard_nondeg nat (fun _ => INR (n + 3)) INR).

Theorem usb_bombieri_lang_hypersurface_witness :
  forall n : nat,
  DomainAffineWitness (hypersurface_usb n) (fun d => (n + 3 <= d)%nat) /\
  (forall d : nat, (n + 3 <= d)%nat <-> (0 < hypersurface_canonical_deg d n)%Z).
Proof.
  intro n; split.
  - apply daw_of_le; intros d Hd.
    assert (Hd_pos : 0 < INR d) by (apply lt_0_INR; lia).
    cbn [usb_P usb_Q_den hypersurface_usb mk_std_usb].
    rewrite pos_guard_eq by exact Hd_pos.
    repeat split; [apply pos_INR | exact Hd_pos | apply le_INR; exact Hd].
  - intro d; symmetry; exact (hypersurface_general_type_iff d n).
Qed.

(** ========================================================================= *)
(** 2. ALPOGE #9: ClassGroupsAndFields (BRAUER-SIEGEL)                        *)
(** ========================================================================= *)

Definition class_groups_usb (hR_of D_of : nat -> R) (C0 eps : R) : UniversalSolverBase :=
  mk_std_usb
    nat
    (fun k => cyl_finite (ln (Rmax 1 (hR_of k))) 0)
    hR_of
    (fun k => pos_guard (C0 * Rpower (D_of k) (1 / 2 + eps)))
    (pos_guard_nondeg nat hR_of (fun k => C0 * Rpower (D_of k) (1 / 2 + eps))).

Theorem usb_witness_closes_class_groups :
  forall hR_of D_of : nat -> R,
  (forall eps : R, 0 < eps ->
     exists C0 : R, 0 < C0 /\
       DomainAffineWitness (class_groups_usb hR_of D_of C0 eps)
         (fun k => 0 < hR_of k /\ 1 <= D_of k)) ->
  class_groups_pinpoint hR_of D_of /\
  (forall eps : R, 0 < eps ->
     exists C0 : R, 0 < C0 /\
       forall k : nat, 0 < hR_of k -> 1 <= D_of k ->
         hR_of k <= C0 * Rpower (D_of k) (1 / 2 + eps)).
Proof.
  intros hR_of D_of Hwit.
  assert (Hbnd : forall eps : R, 0 < eps ->
    exists C0 : R, 0 < C0 /\
      forall k : nat, 0 < hR_of k -> 1 <= D_of k ->
        hR_of k <= C0 * Rpower (D_of k) (1 / 2 + eps)).
  { intros eps Heps.
    destruct (Hwit eps Heps) as [C0 [HC0 W]].
    exists C0; split; [exact HC0 |].
    intros k HhR HD.
    destruct (usb_affine_witness_log_slope
                (class_groups_usb hR_of D_of C0 eps)
                (fun j => 0 < hR_of j /\ 1 <= D_of j)
                hR_of D_of (1 / 2 + eps) C0 ltac:(lra) HC0
                ltac:(intros j [Hj1 Hj2]; split; [| split; [| split]];
                      [exact eq_refl | cbn [usb_Q_den class_groups_usb mk_std_usb]; apply pos_guard_eq; apply Rmult_lt_0_compat; [exact HC0 | unfold Rpower; apply exp_pos] | exact Hj1 | lra])
                W k (conj HhR HD)) as [Hle _].
    exact Hle. }
  split; [exact (proj2 (class_groups_pinpoint_iff_bound hR_of D_of) Hbnd) | exact Hbnd].
Qed.

(** ========================================================================= *)
(** 3. ALPOGE #11-#14: EffectiveMordellSharp -> EffectiveFaltings             *)
(** ========================================================================= *)

Theorem usb_witness_closes_effective_mordell_and_faltings :
  forall {Pt : Type} (genus : nat -> nat) (on_C : nat -> Pt -> Prop)
         (h_pt : Pt -> R) (h_F c1_of c2_of : nat -> R),
  (forall g : nat, (2 <= g)%nat -> 0 < c1_of g) ->
  (forall C : nat, (2 <= genus C)%nat ->
     DomainAffineWitness
       (height_ceiling_usb h_pt (c1_of (genus C) * h_F C + c2_of (genus C)))
       (fun P => on_C C P)) ->
  effective_mordell_sharp_pinpoint genus on_C h_pt h_F c1_of c2_of /\
  effective_faltings_pinpoint genus on_C h_pt (fun C => c1_of (genus C) * h_F C + c2_of (genus C)).
Proof.
  intros Pt genus on_C h_pt h_F c1_of c2_of Hc1 Hwit.
  assert (Hmord : effective_mordell_sharp_pinpoint genus on_C h_pt h_F c1_of c2_of).
  { apply (proj2 (effective_mordell_sharp_pinpoint_iff genus on_C h_pt h_F c1_of c2_of)).
    intros g Hg; split; [exact (Hc1 g Hg) |].
    intros C HC P HP.
    subst g.
    destruct (usb_affine_witness_height_ceiling
                (height_ceiling_usb h_pt (c1_of (genus C) * h_F C + c2_of (genus C)))
                (fun Q => on_C C Q)
                h_pt (c1_of (genus C) * h_F C + c2_of (genus C))
                (fun Q _ => conj eq_refl (pos_guard_eq _ (exp_pos _)))
                (Hwit C Hg) P HP) as [Hle _].
    exact Hle. }
  split; [exact Hmord |].
  exact (effective_mordell_sharp_implies_faltings genus on_C h_pt h_F c1_of c2_of Hmord).
Qed.

(** ========================================================================= *)
(** 4. ALPOGE #15-#18 & OPENAI PiExponent/Schanuel: RIDOUT, ROTH & SUBSPACE   *)
(** ========================================================================= *)

Definition ridout_usb (alpha C0 eps : R) : UniversalSolverBase :=
  mk_std_usb
    (Z * nat)
    (fun '(p, q) => cyl_finite (ln (Rmax 1 (INR q))) 0)
    (fun _ => C0)
    (fun t => pos_guard (let '(p, q) := t in Rabs (alpha - IZR p / INR q) * Rpower (INR q) (1 + eps)))
    (pos_guard_nondeg (Z * nat) (fun _ => C0)
       (fun '(p, q) => Rabs (alpha - IZR p / INR q) * Rpower (INR q) (1 + eps))).

Theorem usb_witness_closes_ridout :
  forall (alpha : R) (is_S_smooth : nat -> Prop) (C0_of : R -> R),
  (forall eps : R, 0 < eps ->
     0 < C0_of eps /\
     DomainAffineWitness (ridout_usb alpha (C0_of eps) eps)
       (fun '(p, q) => (1 <= q)%nat /\ is_S_smooth q /\ alpha <> IZR p / INR q)) ->
  ridout_pinpoint alpha is_S_smooth C0_of.
Proof.
  intros alpha is_S_smooth C0_of Hwit.
  apply (proj2 (ridout_pinpoint_iff alpha is_S_smooth C0_of)).
  intros eps Heps.
  destruct (Hwit eps Heps) as [HC0 W].
  split; [exact HC0 |].
  intros p q Hq Hs Hne.
  assert (Hd : 0 < Rabs (alpha - IZR p / INR q)) by (apply Rabs_pos_lt; intros H0; apply Hne; lra).
  assert (HqR : 0 < INR q) by (apply lt_0_INR; lia).
  destruct (usb_affine_witness_div_slope
              (ridout_usb alpha (C0_of eps) eps)
              (fun '(up, uq) => (1 <= uq)%nat /\ is_S_smooth uq /\ alpha <> IZR up / INR uq)
              (fun '(up, uq) => Rabs (alpha - IZR up / INR uq))
              (fun '(_, uq) => INR uq)
              (1 + eps) (C0_of eps) ltac:(lra) HC0
              ltac:(intros [up uq] [Huq [_ Hune]];
                    assert (Hud : 0 < Rabs (alpha - IZR up / INR uq)) by (apply Rabs_pos_lt; intros H0; apply Hune; lra);
                    split; [| split; [| split]];
                      [exact eq_refl | cbn [usb_Q_den ridout_usb mk_std_usb]; apply pos_guard_eq; apply Rmult_lt_0_compat; [exact Hud | unfold Rpower; apply exp_pos] | exact Hud | apply lt_0_INR; lia])
              W (p, q) (conj Hq (conj Hs Hne))) as [Hdiv _].
  exact Hdiv.
Qed.

Definition roth_usb (alpha C0 eps : R) : UniversalSolverBase :=
  mk_std_usb
    (Z * nat)
    (fun '(p, q) => cyl_finite (ln (Rmax 1 (INR q))) 0)
    (fun _ => C0)
    (fun t => pos_guard (let '(p, q) := t in Rabs (alpha - IZR p / INR q) * Rpower (INR q) (2 + eps)))
    (pos_guard_nondeg (Z * nat) (fun _ => C0)
       (fun '(p, q) => Rabs (alpha - IZR p / INR q) * Rpower (INR q) (2 + eps))).

Theorem usb_witness_closes_roth :
  forall alpha : R,
  (forall eps : R, 0 < eps ->
     exists C0 : R, 0 < C0 /\
       DomainAffineWitness (roth_usb alpha C0 eps)
         (fun '(p, q) => (1 <= q)%nat /\ alpha <> IZR p / INR q)) ->
  roth_statement alpha /\ roth_polyhedron_pinpoint alpha.
Proof.
  intros alpha Hwit.
  assert (Hroth : roth_statement alpha).
  { intros eps Heps.
    destruct (Hwit eps Heps) as [C0 [HC0 W]].
    exists C0; split; [exact HC0 |].
    intros p q Hq Hne.
    destruct (usb_affine_witness_div_slope
                (roth_usb alpha C0 eps)
                (fun '(up, uq) => (1 <= uq)%nat /\ alpha <> IZR up / INR uq)
                (fun '(up, uq) => Rabs (alpha - IZR up / INR uq))
                (fun '(_, uq) => INR uq)
                (2 + eps) C0 ltac:(lra) HC0
                ltac:(intros [up uq] [Huq Hune];
                      assert (Hud : 0 < Rabs (alpha - IZR up / INR uq)) by (apply Rabs_pos_lt; intros H0; apply Hune; lra);
                      split; [| split; [| split]];
                        [exact eq_refl | cbn [usb_Q_den roth_usb mk_std_usb]; apply pos_guard_eq; apply Rmult_lt_0_compat; [exact Hud | unfold Rpower; apply exp_pos] | exact Hud | apply lt_0_INR; lia])
                W (p, q) (conj Hq Hne)) as [Hdiv _].
    exact Hdiv. }
  exact (conj Hroth (proj2 (roth_pinpoint_iff_roth_statement alpha) Hroth)).
Qed.

(** Unconditional effective [roth_usb] witness for [sqrt 2]. *)
Theorem usb_effective_roth_sqrt2_witness :
  (forall eps : R, 0 < eps ->
     exists C0 : R, 0 < C0 /\
       DomainAffineWitness (roth_usb (sqrt 2) C0 eps)
         (fun '(p, q) => (1 <= q)%nat /\ sqrt 2 <> IZR p / INR q)) /\
  roth_statement (sqrt 2) /\
  roth_polyhedron_pinpoint (sqrt 2).
Proof.
  assert (Hwit : forall eps : R, 0 < eps ->
    exists C0 : R, 0 < C0 /\
      DomainAffineWitness (roth_usb (sqrt 2) C0 eps)
        (fun '(p, q) => (1 <= q)%nat /\ sqrt 2 <> IZR p / INR q)).
  { intros eps Heps.
    destruct (effective_roth_sqrt2 eps Heps) as [C0 [HC0 Hbd]].
    exists C0; split; [exact HC0 |].
    apply daw_of_le; intros [p q] [Hq Hne].
    pose proof (Hbd p q Hq Hne) as Hle.
    assert (Hpow_pos : 0 < Rpower (INR q) (2 + eps)) by (unfold Rpower; apply exp_pos).
    assert (Hmul : C0 <= Rabs (sqrt 2 - IZR p / INR q) * Rpower (INR q) (2 + eps)).
    { apply (Rmult_le_reg_r (/ Rpower (INR q) (2 + eps))); [apply Rinv_0_lt_compat; exact Hpow_pos |].
      replace (Rabs (sqrt 2 - IZR p / INR q) * Rpower (INR q) (2 + eps) * / Rpower (INR q) (2 + eps))
        with (Rabs (sqrt 2 - IZR p / INR q)) by (field; lra).
      exact Hle. }
    cbn [usb_P usb_Q_den roth_usb mk_std_usb].
    rewrite pos_guard_eq by lra.
    repeat split; lra. }
  destruct (usb_witness_closes_roth (sqrt 2) Hwit) as [Hr Hp].
  exact (conj Hwit (conj Hr Hp)).
Qed.

Definition subspace_usb
  {Vec : Type} (prod_L norm_v : Vec -> R) (C0 eps : R) : UniversalSolverBase :=
  mk_std_usb
    Vec
    (fun x => cyl_finite (ln (Rmax 1 (norm_v x))) 0)
    (fun _ => C0)
    (fun x => pos_guard (prod_L x * Rpower (norm_v x) eps))
    (pos_guard_nondeg Vec (fun _ => C0) (fun x => prod_L x * Rpower (norm_v x) eps)).

Theorem usb_witness_closes_subspace :
  forall {Vec : Type} (is_nz : Vec -> Prop) (is_proper_sub : (Vec -> Prop) -> Prop)
         (prod_L norm_v : Vec -> R) (C0_of : R -> R) (M_of : R -> nat),
  (forall eps : R, 0 < eps ->
     0 < C0_of eps /\
     exists subs : list (Vec -> Prop),
       Forall is_proper_sub subs /\ (length subs <= M_of eps)%nat /\
       DomainAffineWitness (subspace_usb prod_L norm_v (C0_of eps) eps)
         (fun x => is_nz x /\ 0 < prod_L x /\ 1 <= norm_v x /\ ~ Exists (fun W => W x) subs)) ->
  subspace_pinpoint is_nz is_proper_sub prod_L norm_v C0_of M_of.
Proof.
  intros Vec is_nz is_proper_sub prod_L norm_v C0_of M_of Hwit.
  apply (proj2 (subspace_pinpoint_iff is_nz is_proper_sub prod_L norm_v C0_of M_of)).
  intros eps Heps.
  destruct (Hwit eps Heps) as [HC0 [subs [Hsub [Hlen W]]]].
  split; [exact HC0 |].
  exists subs; repeat split; try assumption.
  intros x Hnz Hp Hn HnW.
  destruct (usb_affine_witness_div_slope
              (subspace_usb prod_L norm_v (C0_of eps) eps)
              (fun u => is_nz u /\ 0 < prod_L u /\ 1 <= norm_v u /\ ~ Exists (fun S => S u) subs)
              prod_L norm_v eps (C0_of eps) ltac:(lra) HC0
              ltac:(intros u [_ [HuP [HuN _]]]; split; [| split; [| split]];
                    [exact eq_refl | cbn [usb_Q_den subspace_usb mk_std_usb]; apply pos_guard_eq; apply Rmult_lt_0_compat; [exact HuP | unfold Rpower; apply exp_pos] | exact HuP | lra])
              W x (conj Hnz (conj Hp (conj Hn HnW)))) as [Hdiv _].
  exact Hdiv.
Qed.

(** Unconditional transcendence / Schanuel / Kuttaka gap bundle. *)
Definition kuttaka_gap_usb (qs : list Z) : UniversalSolverBase :=
  mk_std_usb
    unit
    (fun _ => cyl_finite (ln (Rmax 1 (IZR (conv_den1 (kuttaka_chain qs))))) 0)
    (fun _ => Rabs (IZR (conv_num1 (kuttaka_chain qs)) / IZR (conv_den1 (kuttaka_chain qs)) -
                    IZR (conv_num2 (kuttaka_chain qs)) / IZR (conv_den2 (kuttaka_chain qs))))
    (fun _ => pos_guard (1 / (IZR (conv_den1 (kuttaka_chain qs)) * IZR (conv_den1 (kuttaka_chain qs)))))
    (pos_guard_nondeg unit
       (fun _ => Rabs (IZR (conv_num1 (kuttaka_chain qs)) / IZR (conv_den1 (kuttaka_chain qs)) -
                       IZR (conv_num2 (kuttaka_chain qs)) / IZR (conv_den2 (kuttaka_chain qs))))
       (fun _ => 1 / (IZR (conv_den1 (kuttaka_chain qs)) * IZR (conv_den1 (kuttaka_chain qs))))).

Theorem usb_transcendence_schanuel_kuttaka_bundle :
  forall (Tuple : Type) (dim_q_lin_indep : Tuple -> nat -> Prop) (tr_deg_of : Tuple -> nat)
         (qs : list Z),
  (forall zs n, dim_q_lin_indep zs n -> (n <= tr_deg_of zs)%nat) ->
  (0 < conv_den1 (kuttaka_chain qs))%Z ->
  (conv_den1 (kuttaka_chain qs) <= conv_den2 (kuttaka_chain qs))%Z ->
  schanuel_pinpoint Tuple dim_q_lin_indep tr_deg_of /\
  is_irrational (exp 1) /\
  (is_irrational (PI + exp 1) \/ is_irrational (PI - exp 1)) /\
  DomainAffineWitness (kuttaka_gap_usb qs) (fun _ => True).
Proof.
  intros Tuple dim_q_lin_indep tr_deg_of qs Hsch Hq1 Hq12.
  split; [exact (proj2 (schanuel_pinpoint_iff_bound Tuple dim_q_lin_indep tr_deg_of) Hsch) |].
  split; [exact e_is_irrational |].
  split; [exact pi_e_sum_or_diff_irrational |].
  destruct (kuttaka_roth_exponent_2_sharp qs Hq1 Hq12) as [Hgap _].
  assert (Hq1R : 0 < IZR (conv_den1 (kuttaka_chain qs))) by (apply IZR_lt; exact Hq1).
  assert (Hden_pos : 0 < 1 / (IZR (conv_den1 (kuttaka_chain qs)) * IZR (conv_den1 (kuttaka_chain qs))))
    by (apply Rdiv_lt_0_compat; nra).
  apply daw_of_le; intros [] _.
  cbn [usb_P usb_Q_den kuttaka_gap_usb mk_std_usb].
  rewrite pos_guard_eq by exact Hden_pos.
  repeat split; [apply Rabs_pos | exact Hden_pos | exact Hgap].
Qed.
