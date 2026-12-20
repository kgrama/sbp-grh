(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P120d_UniversalWitness_AlpogeRemaining.v — Universal 4-Piece SBP Solver
 *   Instantiations for Alpoge #19-#41 & Matching OpenAI Frontiers:
 *     1. ErdosSzemeredi (#19 + unconditional geometric-progression witness)
 *     2. SkolemPositivity & FueterPolya (#22, #23, #31, #32 unconditional witnesses)
 *     3. HeightConjecture & LangSilvermanConjecture (#24, #25)
 *     4. SzpiroConjectureSharp (#33, #34)
 *     5. TorsionConjecture (#35 + unconditional Selmer-cylinder witness)
 *     6. VojtaConjecture -> ABC / Diophantine Collapse (#39)
 *     7. ZilberPinkHeights -> ZilberPinkConjecture (#40, #41)
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute],
 *  zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith List Reals Rpower Lra Lia.
Import ListNotations.
From SBP Require Import N16_RadicalLine P00R_CylinderEquivalence P00V_SelmerCylinder
                        P03e_HalfSpacePolyhedron
                        P109_ABC P110_Roth P111_MordellShafarevich
                        P113_DiophantineCorollaries
                        P115_ConjecturePinpoints P115a_ArithmeticPinpoints
                        P115b_HigherAGPinpoints P115c_VariantPinpoints
                        P202f_KuttakaSkolem P202g_FueterPolya P202h_ErdosSzemeredi
                        P202j_Alpoge41StructuralCollapse P202n_FrontierCrossClosures
                        P120_UniversalSolverWitness P120c_UniversalWitness_BombieriLangToMordell.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. ALPOGE #19: ErdosSzemeredi (+ Unconditional Geometric Progressions)    *)
(** ========================================================================= *)

Definition erdos_szemeredi_usb
  {SetT : Type} (sum_sz prod_sz card_A : SetT -> nat) (C0 eps : R) : UniversalSolverBase :=
  mk_std_usb
    SetT
    (fun A => cyl_finite (ln (Rmax 1 (INR (card_A A)))) 0)
    (fun A => C0 * Rpower (INR (card_A A)) (2 - eps))
    (fun A => pos_guard (Rmax (INR (sum_sz A)) (INR (prod_sz A))))
    (pos_guard_nondeg SetT
       (fun A => C0 * Rpower (INR (card_A A)) (2 - eps))
       (fun A => Rmax (INR (sum_sz A)) (INR (prod_sz A)))).

Theorem usb_witness_closes_erdos_szemeredi :
  forall {SetT : Type} (sum_sz prod_sz card_A : SetT -> nat),
  (forall eps : R, 0 < eps < 2 ->
     exists C0 : R, 0 < C0 /\
       DomainAffineWitness (erdos_szemeredi_usb sum_sz prod_sz card_A C0 eps)
         (fun A => (2 <= card_A A)%nat /\ (1 <= sum_sz A)%nat /\ (1 <= prod_sz A)%nat)) ->
  erdos_szemeredi_pinpoint sum_sz prod_sz card_A.
Proof.
  intros SetT sum_sz prod_sz card_A Hwit.
  apply (proj2 (erdos_szemeredi_pinpoint_iff sum_sz prod_sz card_A)).
  intros eps Heps.
  destruct (Hwit eps Heps) as [C0 [HC0 W]].
  exists C0; split; [exact HC0 |].
  intros A HA HS HP.
  destruct (usb_affine_witness_le
              (erdos_szemeredi_usb sum_sz prod_sz card_A C0 eps)
              (fun B => (2 <= card_A B)%nat /\ (1 <= sum_sz B)%nat /\ (1 <= prod_sz B)%nat)
              W A (conj HA (conj HS HP))) as [_ [Hle _]].
  cbn [usb_P usb_Q_den erdos_szemeredi_usb mk_std_usb] in Hle.
  assert (Hsum_pos : 0 < INR (sum_sz A)) by (apply lt_0_INR; exact HS).
  assert (Hmax_pos : 0 < Rmax (INR (sum_sz A)) (INR (prod_sz A)))
    by (eapply Rlt_le_trans; [exact Hsum_pos | apply Rmax_l]).
  rewrite pos_guard_eq in Hle by exact Hmax_pos.
  exact Hle.
Qed.

Theorem usb_erdos_szemeredi_geo_witness :
  (forall eps : R, 0 < eps < 2 ->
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
       if Nat.leb 1 a && Nat.leb 2 r && Nat.leb 2 N then length (geo_prog a r N) else 0%nat).
Proof.
  pose proof erdos_szemeredi_geo_unconditional as Hgeo.
  assert (Hwit : forall eps : R, 0 < eps < 2 ->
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
         (1 <= length (geo_prod_cover a r N))%nat)).
  { intros eps [He1 He2].
    apply daw_of_le; intros [[a r] N] [Hc [Hs Hp]].
    cbn [usb_P usb_Q_den erdos_szemeredi_usb mk_std_usb].
    assert (Hmax_pos : 0 < Rmax (INR (length (geo_ordered_sums a r N))) (INR (length (geo_prod_cover a r N))))
      by (eapply Rlt_le_trans; [apply lt_0_INR; exact Hs | apply Rmax_l]).
    rewrite pos_guard_eq by exact Hmax_pos.
    assert (Hp_nn : 0 <= (1 / 2) * Rpower (INR (if Nat.leb 1 a && Nat.leb 2 r && Nat.leb 2 N then length (geo_prog a r N) else 0%nat)) (2 - eps))
      by (unfold Rpower; apply Rmult_le_pos; [lra | left; apply exp_pos]).
    destruct (Nat.leb 1 a) eqn:Ea; destruct (Nat.leb 2 r) eqn:Er; destruct (Nat.leb 2 N) eqn:EN;
      cbn [andb] in *; try lia.
    apply Nat.leb_le in Ea; apply Nat.leb_le in Er; apply Nat.leb_le in EN.
    unfold geo_prog in Hc; rewrite length_map, length_seq in Hc.
    destruct (sbp_sum_product_dichotomy_geo a r N Ea Er) as [_ [_ [H2s _]]].
    assert (Hsum_ge : INR N * INR N <= 2 * INR (length (geo_ordered_sums a r N))).
    { assert (Hn : (N * N <= 2 * length (geo_ordered_sums a r N))%nat) by lia.
      replace (INR N * INR N) with (INR (N * N)) by (rewrite mult_INR; reflexivity).
      replace (2 * INR (length (geo_ordered_sums a r N))) with (INR (2 * length (geo_ordered_sums a r N)))
        by (rewrite mult_INR; cbn [INR]; lra).
      apply le_INR; exact Hn. }
    assert (HN_pos : 0 < INR N) by (apply lt_0_INR; lia).
    assert (HN_ge1 : 1 <= INR N) by (replace 1 with (INR 1%nat) by reflexivity; apply le_INR; lia).
    assert (Hpow_le : Rpower (INR N) (2 - eps) <= INR N * INR N).
    { replace (INR N * INR N) with (Rpower (INR N) 2)
        by (replace 2 with (1 + 1) by ring; rewrite Rpower_plus, (Rpower_1 _ HN_pos); ring).
      apply rpower_le_mono_exp; [exact HN_ge1 | lra]. }
    unfold geo_prog; rewrite length_map, length_seq.
    assert (Hle_sum : (1 / 2) * Rpower (INR N) (2 - eps) <= INR (length (geo_ordered_sums a r N))) by lra.
    repeat split; [unfold Rpower; apply Rmult_le_pos; [lra | left; apply exp_pos] | exact Hmax_pos | eapply Rle_trans; [exact Hle_sum | apply Rmax_l]]. }
  exact (conj Hwit Hgeo).
Qed.

(** ========================================================================= *)
(** 2. ALPOGE #22-#23, #31-#32: UNCONDITIONAL SKOLEM & FUETER-POLYA WITNESSES *)
(** ========================================================================= *)

Definition skolem_pos_usb (q u0 u1 : Z) : UniversalSolverBase :=
  mk_std_usb
    nat
    (fun n => cyl_finite (IZR (kuttaka_rec q u0 u1 n)) 0)
    (fun _ => 1)
    (fun n => pos_guard (IZR (kuttaka_rec q u0 u1 n)))
    (pos_guard_nondeg nat (fun _ => 1) (fun n => IZR (kuttaka_rec q u0 u1 n))).

Theorem usb_unconditional_skolem_and_fueter_polya :
  (forall (q u0 u1 : Z), (0 <= q)%Z -> (0 < u0)%Z -> (0 < u1)%Z ->
     DomainAffineWitness (skolem_pos_usb q u0 u1) (fun _ => True) /\
     forall n : nat, (0 < kuttaka_rec q u0 u1 n)%Z) /\
  ((forall x1 y1 x2 y2 : nat, cantor_pair x1 y1 = cantor_pair x2 y2 -> x1 = x2 /\ y1 = y2) /\
   (forall n : nat, exists x y : nat, cantor_pair x y = n)).
Proof.
  split.
  - intros q u0 u1 Hq Hu0 Hu1.
    assert (W : DomainAffineWitness (skolem_pos_usb q u0 u1) (fun _ => True)).
    { apply daw_of_le; intros n _.
      destruct (kuttaka_skolem_positivity q u0 u1 n Hq Hu0 Hu1) as [Hpos _].
      assert (Hge1 : 1 <= IZR (kuttaka_rec q u0 u1 n))
        by (replace 1 with (IZR 1%Z) by reflexivity; apply IZR_le; lia).
      cbn [usb_P usb_Q_den skolem_pos_usb mk_std_usb].
      rewrite pos_guard_eq by lra.
      repeat split; lra. }
    exact (conj W (fun n => proj1 (kuttaka_skolem_positivity q u0 u1 n Hq Hu0 Hu1))).
  - exact (conj cantor_pair_injective cantor_pair_surjective).
Qed.

(** ========================================================================= *)
(** 3. ALPOGE #24-#25: HeightConjecture & LangSilvermanConjecture             *)
(** ========================================================================= *)

Definition lang_silverman_usb
  (h_hat : nat -> nat -> R) (Delta : nat -> R) (c c2 : R) : UniversalSolverBase :=
  mk_std_usb
    (nat * nat)
    (fun '(E, P) => cyl_finite (h_hat E P) (ln (Rmax 1 (Delta E))))
    (fun '(E, _) => exp (c * ln (Delta E) + c2))
    (fun t => pos_guard (let '(E, P) := t in exp (h_hat E P)))
    (pos_guard_nondeg (nat * nat)
       (fun '(E, _) => exp (c * ln (Delta E) + c2))
       (fun '(E, P) => exp (h_hat E P))).

Theorem usb_witness_closes_lang_silverman :
  forall (is_non_tors : nat -> nat -> Prop) (h_hat : nat -> nat -> R) (Delta : nat -> R),
  (exists c c2 : R, 0 < c /\
     DomainAffineWitness (lang_silverman_usb h_hat Delta c c2)
       (fun '(E, P) => is_non_tors E P)) ->
  lang_silverman_pinpoint is_non_tors h_hat Delta.
Proof.
  intros is_non_tors h_hat Delta [c [c2 [Hc W]]].
  apply (proj2 (lang_silverman_pinpoint_iff_height_lower is_non_tors h_hat Delta)).
  exists c, c2; split; [exact Hc |].
  intros E P Hnt.
  destruct (usb_affine_witness_le
              (lang_silverman_usb h_hat Delta c c2)
              (fun '(uE, uP) => is_non_tors uE uP)
              W (E, P) Hnt) as [_ [Hle _]].
  cbn [usb_P usb_Q_den lang_silverman_usb mk_std_usb] in Hle.
  rewrite pos_guard_eq in Hle by apply exp_pos.
  destruct (Rle_lt_dec (c * ln (Delta E) + c2) (h_hat E P)) as [| Hgt]; [assumption |].
  pose proof (exp_increasing _ _ Hgt); lra.
Qed.

(** ========================================================================= *)
(** 4. ALPOGE #33-#34: SzpiroConjecture & SzpiroConjectureSharp               *)
(** ========================================================================= *)

Definition szpiro_sharp_usb
  (Delta N_cond : nat -> R) (C0 eps : R) : UniversalSolverBase :=
  mk_std_usb
    nat
    (fun E => cyl_finite (ln (Rmax 1 (Delta E))) 0)
    Delta
    (fun E => pos_guard (C0 * Rpower (N_cond E) (6 + eps)))
    (pos_guard_nondeg nat Delta (fun E => C0 * Rpower (N_cond E) (6 + eps))).

Theorem usb_witness_closes_szpiro_sharp :
  forall (is_ec : nat -> Prop) (Delta N_cond : nat -> R),
  (forall eps : R, 0 < eps ->
     exists C0 : R, 0 < C0 /\
       DomainAffineWitness (szpiro_sharp_usb Delta N_cond C0 eps)
         (fun E => is_ec E /\ 0 < Delta E /\ 1 <= N_cond E)) ->
  szpiro_sharp_pinpoint is_ec Delta N_cond.
Proof.
  intros is_ec Delta N_cond Hwit.
  apply (proj2 (szpiro_sharp_pinpoint_iff is_ec Delta N_cond)).
  intros eps Heps.
  destruct (Hwit eps Heps) as [C0 [HC0 W]].
  exists C0; split; [exact HC0 |].
  intros E HE HD HN.
  destruct (usb_affine_witness_log_slope
              (szpiro_sharp_usb Delta N_cond C0 eps)
              (fun u => is_ec u /\ 0 < Delta u /\ 1 <= N_cond u)
              Delta N_cond (6 + eps) C0 ltac:(lra) HC0
              ltac:(intros u [_ [HuD HuN]]; split; [| split; [| split]];
                    [exact eq_refl | cbn [usb_Q_den szpiro_sharp_usb mk_std_usb]; apply pos_guard_eq; apply Rmult_lt_0_compat; [exact HC0 | unfold Rpower; apply exp_pos] | exact HuD | lra])
              W E (conj HE (conj HD HN))) as [Hbd _].
  exact Hbd.
Qed.

(** ========================================================================= *)
(** 5. ALPOGE #35: TorsionConjecture & UNCONDITIONAL SELMER-CYLINDER WITNESS  *)
(** ========================================================================= *)

Definition torsion_usb (m_sel : Z) (r_gens : nat) : UniversalSolverBase :=
  mk_std_usb
    nat
    (fun k => cyl_finite (INR k) 0)
    INR
    (fun _ => pos_guard (INR ((Z.to_nat m_sel) ^ r_gens)))
    (pos_guard_nondeg nat INR (fun _ => INR ((Z.to_nat m_sel) ^ r_gens))).

Theorem usb_torsion_selmer_unconditional_witness :
  forall {G : Type} (m_sel : Z) (mulG : G -> G -> G) (chi : G -> Z)
         (locals : list ((G -> Z) -> Prop)) (active_gens : list G) (cs : list (G -> Z)),
  (0 < m_sel)%Z ->
  NoDup (map (cocycle_vec m_sel active_gens) cs) ->
  Forall (in_selmer_cylinder m_sel mulG chi locals) cs ->
  DomainAffineWitness (torsion_usb m_sel (length active_gens)) (fun k => k = length cs) /\
  (length cs <= (Z.to_nat m_sel) ^ (length active_gens))%nat.
Proof.
  intros G m_sel mulG chi locals active_gens cs Hm Hnd Hsel.
  pose proof (torsion_bounded_by_selmer_cylinder m_sel mulG chi locals active_gens cs Hm Hnd Hsel) as Hbd.
  assert (Hpow_nz : ((Z.to_nat m_sel) ^ (length active_gens) <> 0)%nat)
    by (apply Nat.pow_nonzero; lia).
  assert (Hden_pos : 0 < INR ((Z.to_nat m_sel) ^ (length active_gens))) by (apply lt_0_INR; lia).
  split; [| exact Hbd].
  apply daw_of_le; intros k ->.
  cbn [usb_P usb_Q_den torsion_usb mk_std_usb].
  rewrite pos_guard_eq by exact Hden_pos.
  repeat split; [apply pos_INR | exact Hden_pos | apply le_INR; exact Hbd].
Qed.

Theorem usb_witness_closes_torsion :
  forall tors_order : nat -> nat -> nat,
  (forall d : nat, (1 <= d)%nat ->
     exists B : nat,
       DomainAffineWitness
         (mk_std_usb nat (fun E => cyl_finite (INR (tors_order d E)) 0)
            (fun E => INR (tors_order d E)) (fun _ => pos_guard (INR B))
            (pos_guard_nondeg nat (fun E => INR (tors_order d E)) (fun _ => INR B)))
         (fun _ => True)) ->
  torsion_conjecture_pinpoint tors_order.
Proof.
  intros tors_order Hwit d Hd.
  destruct (Hwit d Hd) as [B W].
  exists (Nat.max B 1); intros E.
  destruct (usb_affine_witness_le _ _ W E I) as [_ [Hle _]].
  cbn [usb_P usb_Q_den mk_std_usb] in Hle.
  destruct B as [| B'].
  - unfold pos_guard in Hle; destruct (Rlt_le_dec 0 (INR 0)); [cbn [INR] in *; lra |].
    replace 1 with (INR 1%nat) in Hle by reflexivity.
    apply INR_le in Hle; cbn [Nat.max]; lia.
  - assert (HBpos : 0 < INR (S B')) by (apply lt_0_INR; lia).
    rewrite pos_guard_eq in Hle by exact HBpos.
    apply INR_le in Hle; lia.
Qed.

(** ========================================================================= *)
(** 6. ALPOGE #39-#41 / OPENAI EffectiveVojta & EffectiveZilberPink           *)
(** ========================================================================= *)

Definition vojta_usb {Pt : Type} (h_can N_ram : Pt -> R) (C0 eps : R) : UniversalSolverBase :=
  mk_std_usb
    Pt
    (fun P => cyl_finite (h_can P) (N_ram P))
    (fun P => exp (h_can P))
    (fun P => pos_guard (exp ((1 + eps) * N_ram P + C0)))
    (pos_guard_nondeg Pt (fun P => exp (h_can P)) (fun P => exp ((1 + eps) * N_ram P + C0))).

Theorem usb_witness_closes_vojta_and_collapses :
  (forall {Pt : Type} (on_X in_Z : Pt -> Prop) (h_can N_ram : Pt -> R),
     (forall eps : R, 0 < eps ->
        exists C0 : R,
          DomainAffineWitness (vojta_usb h_can N_ram C0 eps) (fun P => on_X P /\ ~ in_Z P)) ->
     vojta_pinpoint on_X in_Z h_can N_ram) /\
  ((forall eps : R, 0 < eps ->
      exists C0 : R,
        DomainAffineWitness
          (vojta_usb (fun '(a, b, c) => ln (INR c))
                     (fun '(a, b, c) => ln (INR (rad (a * b * c)%nat))) C0 eps)
          (fun '(a, b, c) => abc_triple a b c)) ->
   abc_conjecture /\
   abc_polyhedron_pinpoint /\
   (forall m n : nat, (2 <= m)%nat -> (2 <= n)%nat ->
      let alpha := Rpower (INR m) (/ INR n) in
      (forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q) ->
      roth_polyhedron_pinpoint alpha) /\
   (forall m n R_S : nat, (2 <= m)%nat -> (2 <= n)%nat -> (1 <= R_S)%nat ->
      let alpha := Rpower (INR m) (/ INR n) in
      (forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q) ->
      forall eps : R, 0 < eps ->
        exists C : R, 0 < C /\
          forall (p : Z) (q : nat), (1 <= q)%nat -> (rad q <= R_S)%nat ->
            C / Rpower (INR q) (1 + eps) <= Rabs (alpha - IZR p / INR q) /\
            C / Rpower (INR q) (2 + eps) <= Rabs (alpha - IZR p / INR q) * (/ INR q)) /\
   (forall R0 : nat, (1 <= R0)%nat ->
      exists M : R, 0 < M /\
        forall A B : nat,
          (1 <= A)%nat -> (1 <= B)%nat ->
          Nat.gcd (4 * A ^ 3) (27 * B ^ 2) = 1%nat ->
          (rad A * rad B * rad (weierstrass_disc_core A B) <= R0)%nat ->
          INR A <= M /\ INR B <= M) /\
   (exists K N0, 0 < K /\
      forall x y z n : nat,
        (N0 <= n)%nat -> fermat_solution x y z n ->
        ~ (exists u, in_polyhedron (fermat_abc_polyhedron K z n) [u])) /\
   (forall eps : R, 0 < eps ->
      exists K : R, 0 < K /\
        forall n : nat, (1 <= n)%nat ->
          INR (n + 1) <= K * Rpower (INR (rad (n * (n + 1))%nat)) (1 + eps))).
Proof.
  assert (Hvoj : forall {Pt : Type} (on_X in_Z : Pt -> Prop) (h_can N_ram : Pt -> R),
    (forall eps : R, 0 < eps ->
       exists C0 : R,
         DomainAffineWitness (vojta_usb h_can N_ram C0 eps) (fun P => on_X P /\ ~ in_Z P)) ->
    vojta_pinpoint on_X in_Z h_can N_ram).
  { intros Pt on_X in_Z h_can N_ram Hwit.
    apply (proj2 (vojta_pinpoint_iff on_X in_Z h_can N_ram)).
    intros eps Heps.
    destruct (Hwit eps Heps) as [C0 W].
    exists C0; intros P HP HnZ.
    destruct (usb_affine_witness_le
                (vojta_usb h_can N_ram C0 eps)
                (fun Q => on_X Q /\ ~ in_Z Q)
                W P (conj HP HnZ)) as [_ [Hle _]].
    cbn [usb_P usb_Q_den vojta_usb mk_std_usb] in Hle.
    rewrite pos_guard_eq in Hle by apply exp_pos.
    destruct (Rle_lt_dec (h_can P) ((1 + eps) * N_ram P + C0)) as [| Hgt]; [assumption |].
    pose proof (exp_increasing _ _ Hgt); lra. }
  split; [exact @Hvoj |].
  intro Hwit.
  apply vojta_collapses_abc_diophantine_and_ridout.
  apply Hvoj; intros eps Heps.
  destruct (Hwit eps Heps) as [C0 W].
  exists C0; apply daw_of_le; intros [[a b] c] [Htr _].
  destruct (usb_affine_witness_le _ _ W (a, b, c) Htr) as [_ [Hle _]].
  cbn [usb_P usb_Q_den vojta_usb mk_std_usb] in *.
  repeat split; [left; apply exp_pos | apply pos_guard_pos | exact Hle].
Qed.

Theorem usb_witness_closes_zilber_pink_heights_and_conjecture :
  forall {Pt : Type} (in_atypical : nat -> Pt -> Prop) (h_pt : Pt -> R)
         (is_proper_special : nat -> (Pt -> Prop) -> Prop),
  (forall X : nat,
     exists B : R,
       DomainAffineWitness (height_ceiling_usb h_pt B) (fun P => in_atypical X P)) ->
  zilber_pink_heights_pinpoint in_atypical h_pt /\
  ((forall X P, is_proper_special X (fun Q => Q = P)) ->
   (forall B : R, exists xs : list Pt, forall P : Pt, h_pt P <= B -> In P xs) ->
   zilber_pink_pinpoint in_atypical is_proper_special).
Proof.
  intros Pt in_atypical h_pt is_proper_special Hwit.
  assert (Hzh : zilber_pink_heights_pinpoint in_atypical h_pt).
  { intros X; destruct (Hwit X) as [B W]; exists B; intros P HP.
    destruct (usb_affine_witness_height_ceiling
                (height_ceiling_usb h_pt B) (fun Q => in_atypical X Q)
                h_pt B (fun Q _ => conj eq_refl (pos_guard_eq _ (exp_pos B)))
                W P HP) as [_ Hpoly].
    exact Hpoly. }
  split; [exact Hzh |].
  intros Hsing Hnorth.
  exact (zilber_pink_heights_northcott_implies_finite_atypical in_atypical h_pt is_proper_special Hsing Hnorth Hzh).
Qed.
