(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P115c_VariantPinpoints.v — SBP Polyhedron & Single-Point Pinpoints for
 *   the 12 Remaining Catalog Variants + Unconditional Cross-Collapse:
 *     1. AbcInequalityFields      2. AbcInequalityRelative
 *     3. EffectiveRidout          4. EffectiveSubspace
 *     5. ErdosSzemeredi           6. SzpiroConjectureSharp
 *     7. EffectiveMordellSharp    8. SharpMordellConjecture
 *     9. UniformMordellCountSharp 10. UniformMordellCount
 *    11. MordellPlaneCurves      12. VojtaConjecture
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter]. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Rpower Lra Lia.
From SBP Require Import N16_RadicalLine P03e_HalfSpacePolyhedron P109_ABC
                        P115a_ArithmeticPinpoints P115b_HigherAGPinpoints.
Import ListNotations.
Open Scope R_scope.

(** 0. Shared P03e linear-slope polyhedron & log/Rpower bridges *)
Definition slope_polyhedron_2 (lhs rhs slope offset : R) : list HalfSpace :=
  [ mk_halfspace [1; - slope] offset; mk_halfspace [- 1; 0] (- lhs); mk_halfspace [0; 1] rhs ].
Ltac solve_hs := repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; nra |]); apply Forall_nil.
Ltac elim_hs3 Hp := inversion Hp as [| ? ? H1 Hp1]; subst; inversion Hp1 as [| ? ? H2 Hp2]; subst;
  inversion Hp2 as [| ? ? H3 _]; subst; unfold in_halfspace in H1, H2, H3; cbn [hs_normal hs_rhs rdot] in H1, H2, H3.
Lemma slope_polyhedron_2_feasible_iff : forall lhs rhs slope offset : R, 0 <= slope ->
  (exists u_1 u_2, in_polyhedron (slope_polyhedron_2 lhs rhs slope offset) [u_1; u_2]) <-> lhs <= slope * rhs + offset.
Proof.
  intros lhs rhs slope offset Hsl. split.
  - intros [u_1 [u_2 Hp]]. unfold in_polyhedron, slope_polyhedron_2 in Hp. elim_hs3 Hp. nra.
  - intros Hle. exists lhs, rhs. unfold in_polyhedron, slope_polyhedron_2. solve_hs.
Qed.
Lemma ln_nonneg_of_ge_1 : forall x : R, 1 <= x -> 0 <= ln x.
Proof. intros x [Hlt | <-]; [rewrite <- ln_1; left; apply ln_increasing; lra | rewrite ln_1; lra]. Qed.
Lemma log_slope_bound_iff_Rpower : forall X Y m C0 : R, 0 < X -> 0 < Y -> 0 < C0 ->
  (ln X <= m * ln Y + ln C0 <-> X <= C0 * Rpower Y m).
Proof.
  intros X Y m C0 HX HY HC. split; intros H.
  - rewrite <- (exp_ln X HX). replace (C0 * Rpower Y m) with (exp (m * ln Y + ln C0)) by (rewrite exp_plus, exp_ln by exact HC; unfold Rpower; ring).
    destruct H as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
  - assert (Hln : ln X <= ln (C0 * Rpower Y m)) by (destruct H as [Hlt | ->]; [left; apply ln_increasing; assumption | right; reflexivity]).
    rewrite ln_mult in Hln by (try exact HC; unfold Rpower; apply exp_pos). unfold Rpower in Hln. rewrite ln_exp in Hln. lra.
Qed.
Lemma log_lower_bound_iff_Rpower : forall M N m C0 : R, 0 < M -> 0 < N -> 0 < C0 ->
  (m * ln N + ln C0 <= ln M <-> C0 * Rpower N m <= M).
Proof.
  intros M N m C0 HM HN HC. split; intros H.
  - rewrite <- (exp_ln M HM). replace (C0 * Rpower N m) with (exp (m * ln N + ln C0)) by (rewrite exp_plus, exp_ln by exact HC; unfold Rpower; ring).
    destruct H as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
  - assert (Hln : ln (C0 * Rpower N m) <= ln M) by (destruct H as [Hlt | ->]; [left; apply ln_increasing; [unfold Rpower; apply Rmult_lt_0_compat; [exact HC | apply exp_pos] | exact Hlt] | right; reflexivity]).
    rewrite ln_mult in Hln by (try exact HC; unfold Rpower; apply exp_pos). unfold Rpower in Hln. rewrite ln_exp in Hln. lra.
Qed.

Lemma slope_polyhedron_2_Rpower_iff : forall X Y m C0 : R, 0 <= m -> 0 < X -> 0 < Y -> 0 < C0 ->
  (exists u_1 u_2, in_polyhedron (slope_polyhedron_2 (ln X) (ln Y) m (ln C0)) [u_1; u_2]) <-> X <= C0 * Rpower Y m.
Proof. intros X Y m C0 Hm HX HY HC. rewrite (slope_polyhedron_2_feasible_iff _ _ _ _ Hm). apply log_slope_bound_iff_Rpower; assumption. Qed.
Lemma slope_polyhedron_2_div_Rpower_iff : forall d Y m C0 : R, 0 <= m -> 0 < d -> 0 < Y -> 0 < C0 ->
  (exists u_1 u_2, in_polyhedron (slope_polyhedron_2 (ln (/ d)) (ln Y) m (- ln C0)) [u_1; u_2]) <-> C0 / Rpower Y m <= d.
Proof.
  intros d Y m C0 Hm Hd HY HC. rewrite (slope_polyhedron_2_feasible_iff _ _ _ _ Hm).
  replace (m * ln Y + - ln C0) with (m * ln Y + ln (/ C0)) by (rewrite ln_Rinv by exact HC; ring).
  rewrite (log_slope_bound_iff_Rpower (/ d) Y m (/ C0) (Rinv_0_lt_compat d Hd) HY (Rinv_0_lt_compat C0 HC)).
  set (E := Rpower Y m). assert (HE : 0 < E) by (unfold E, Rpower; apply exp_pos). split; intros H.
  - apply (Rmult_le_compat_l (C0 * d / E)) in H; [| unfold Rdiv; apply Rmult_le_pos; [nra | left; apply Rinv_0_lt_compat; exact HE]].
    replace (C0 * d / E * / d) with (C0 / E) in H by (field; lra). replace (C0 * d / E * (/ C0 * E)) with d in H by (field; lra). exact H.
  - apply (Rmult_le_compat_l (E / (C0 * d))) in H; [| unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; nra]].
    replace (E / (C0 * d) * (C0 / E)) with (/ d) in H by (field; lra). replace (E / (C0 * d) * d) with (/ C0 * E) in H by (field; lra). exact H.
Qed.
Lemma rpower_le_mono_exp : forall b x y : R, 1 <= b -> x <= y -> Rpower b x <= Rpower b y.
Proof.
  intros b x y Hb Hxy. unfold Rpower. pose proof (ln_nonneg_of_ge_1 b Hb) as Hln.
  destruct (Rle_lt_or_eq_dec _ _ (Rmult_le_pos (y - x) (ln b) ltac:(lra) Hln)) as [Hlt | Heq]; [left; apply exp_increasing; lra | right; f_equal; lra].
Qed.
Lemma count_ceiling_feasible_iff : forall a b : nat, (exists u, in_polyhedron (height_ceiling_polyhedron (INR a) (INR b)) [u]) <-> (a <= b)%nat.
Proof. intros a b. rewrite height_ceiling_polyhedron_feasible_iff. split; [apply INR_le | apply le_INR]. Qed.

(** 1-2. AbcInequalityFields & AbcInequalityRelative *)
Definition abc_fields_polyhedron (H_K R_K C0 eps : R) : list HalfSpace := slope_polyhedron_2 (ln H_K) (ln R_K) (1 + eps) (ln C0).
Definition abc_fields_pinpoint (is_triple : nat -> nat -> Prop) (H_K R_K : nat -> nat -> R) : Prop :=
  forall (K : nat) (eps : R), 0 < eps -> exists C0 : R, 0 < C0 /\
    forall t : nat, is_triple K t -> 0 < H_K K t -> 1 <= R_K K t -> exists u_h u_r, in_polyhedron (abc_fields_polyhedron (H_K K t) (R_K K t) C0 eps) [u_h; u_r].
Theorem abc_fields_pinpoint_iff : forall is_triple H_K R_K, abc_fields_pinpoint is_triple H_K R_K <->
  (forall (K : nat) (eps : R), 0 < eps -> exists C0 : R, 0 < C0 /\
     forall t : nat, is_triple K t -> 0 < H_K K t -> 1 <= R_K K t -> H_K K t <= C0 * Rpower (R_K K t) (1 + eps)).
Proof.
  intros is_triple H_K R_K. unfold abc_fields_pinpoint, abc_fields_polyhedron.
  split; intros H K eps Heps; destruct (H K eps Heps) as [C0 [HC Hbnd]]; exists C0; split; try exact HC; intros t Ht HH HR;
    [rewrite <- slope_polyhedron_2_Rpower_iff by lra | rewrite slope_polyhedron_2_Rpower_iff by lra]; exact (Hbnd t Ht HH HR).
Qed.

Definition abc_relative_polyhedron (H_K R_K D_K C0 eps : R) : list HalfSpace :=
  [ mk_halfspace [1; - (1 + eps); - (1 + eps)] (ln C0); mk_halfspace [- 1; 0; 0] (- ln H_K); mk_halfspace [0; 1; 0] (ln R_K); mk_halfspace [0; 0; 1] (ln D_K) ].
Lemma abc_relative_polyhedron_feasible_iff : forall H_K R_K D_K C0 eps : R, - 1 <= eps ->
  (exists u_h u_r u_d, in_polyhedron (abc_relative_polyhedron H_K R_K D_K C0 eps) [u_h; u_r; u_d]) <-> ln H_K <= (1 + eps) * (ln R_K + ln D_K) + ln C0.
Proof.
  intros H_K R_K D_K C0 eps Heps. split.
  - intros [u_h [u_r [u_d Hp]]]. unfold in_polyhedron, abc_relative_polyhedron in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst; inversion Hp1 as [| ? ? H2 Hp2]; subst; inversion Hp2 as [| ? ? H3 Hp3]; subst;
      inversion Hp3 as [| ? ? H4 _]; subst; unfold in_halfspace in H1, H2, H3, H4; cbn [hs_normal hs_rhs rdot] in H1, H2, H3, H4. nra.
  - intros Hle. exists (ln H_K), (ln R_K), (ln D_K). unfold in_polyhedron, abc_relative_polyhedron. solve_hs.
Qed.
Definition abc_relative_pinpoint (deg : nat -> nat) (is_triple : nat -> nat -> Prop) (H_K R_K : nat -> nat -> R) (D_K : nat -> R) : Prop :=
  forall d : nat, (1 <= d)%nat -> forall eps : R, 0 < eps -> exists C0 : R, 0 < C0 /\
    forall K t : nat, deg K = d -> is_triple K t -> 0 < H_K K t -> 1 <= R_K K t -> 1 <= D_K K ->
      exists u_h u_r u_d, in_polyhedron (abc_relative_polyhedron (H_K K t) (R_K K t) (D_K K) C0 eps) [u_h; u_r; u_d].
Theorem abc_relative_pinpoint_iff : forall deg is_triple H_K R_K D_K, abc_relative_pinpoint deg is_triple H_K R_K D_K <->
  (forall d : nat, (1 <= d)%nat -> forall eps : R, 0 < eps -> exists C0 : R, 0 < C0 /\
     forall K t : nat, deg K = d -> is_triple K t -> 0 < H_K K t -> 1 <= R_K K t -> 1 <= D_K K -> H_K K t <= C0 * Rpower (R_K K t * D_K K) (1 + eps)).
Proof.
  intros deg is_triple H_K R_K D_K. split; intros H d Hd eps Heps; destruct (H d Hd eps Heps) as [C0 [HC Hbnd]];
    exists C0; split; try exact HC; intros K t HK Ht HH HR HD.
  - pose proof (Hbnd K t HK Ht HH HR HD) as Hln. rewrite abc_relative_polyhedron_feasible_iff in Hln by lra.
    rewrite <- ln_mult in Hln by lra. rewrite <- log_slope_bound_iff_Rpower by nra. exact Hln.
  - rewrite abc_relative_polyhedron_feasible_iff by lra. rewrite <- ln_mult by lra.
    rewrite log_slope_bound_iff_Rpower by nra. exact (Hbnd K t HK Ht HH HR HD).
Qed.

(** 3-4. EffectiveRidout & EffectiveSubspace *)
Definition ridout_polyhedron (alpha : R) (p : Z) (q : nat) (C0 eps : R) : list HalfSpace :=
  slope_polyhedron_2 (ln (/ Rabs (alpha - IZR p / INR q))) (ln (INR q)) (1 + eps) (- ln C0).
Definition ridout_pinpoint (alpha : R) (is_S_smooth : nat -> Prop) (C0_of : R -> R) : Prop :=
  forall eps : R, 0 < eps -> 0 < C0_of eps /\ forall (p : Z) (q : nat), (1 <= q)%nat -> is_S_smooth q -> alpha <> IZR p / INR q ->
    exists u_err u_q, in_polyhedron (ridout_polyhedron alpha p q (C0_of eps) eps) [u_err; u_q].
Theorem ridout_pinpoint_iff : forall alpha is_S_smooth C0_of, ridout_pinpoint alpha is_S_smooth C0_of <->
  (forall eps : R, 0 < eps -> 0 < C0_of eps /\ forall (p : Z) (q : nat), (1 <= q)%nat -> is_S_smooth q -> alpha <> IZR p / INR q ->
     C0_of eps / Rpower (INR q) (1 + eps) <= Rabs (alpha - IZR p / INR q)).
Proof.
  intros alpha is_S_smooth C0_of. unfold ridout_pinpoint, ridout_polyhedron.
  split; intros H eps Heps; destruct (H eps Heps) as [HC Hbnd]; split; try exact HC; intros p q Hq Hs Hne;
    assert (Hd : 0 < Rabs (alpha - IZR p / INR q)) by (apply Rabs_pos_lt; intros H0; apply Hne; lra);
    assert (Hqpos : 0 < INR q) by (apply lt_0_INR; lia);
    [rewrite <- slope_polyhedron_2_div_Rpower_iff by lra | rewrite slope_polyhedron_2_div_Rpower_iff by lra]; exact (Hbnd p q Hq Hs Hne).
Qed.

Definition subspace_polyhedron (prod_forms norm_x C0 eps : R) : list HalfSpace :=
  slope_polyhedron_2 (ln (/ prod_forms)) (ln norm_x) eps (- ln C0).
Definition subspace_pinpoint {Vec : Type} (is_nz : Vec -> Prop) (is_proper_sub : (Vec -> Prop) -> Prop)
  (prod_L norm_v : Vec -> R) (C0_of : R -> R) (M_of : R -> nat) : Prop :=
  forall eps : R, 0 < eps -> 0 < C0_of eps /\ exists subs : list (Vec -> Prop), Forall is_proper_sub subs /\ (length subs <= M_of eps)%nat /\
    forall x : Vec, is_nz x -> 0 < prod_L x -> 1 <= norm_v x -> ~ Exists (fun W => W x) subs ->
      exists u_p u_n, in_polyhedron (subspace_polyhedron (prod_L x) (norm_v x) (C0_of eps) eps) [u_p; u_n].
Theorem subspace_pinpoint_iff : forall {Vec : Type} (is_nz : Vec -> Prop) (is_proper_sub : (Vec -> Prop) -> Prop) prod_L norm_v C0_of M_of,
  subspace_pinpoint is_nz is_proper_sub prod_L norm_v C0_of M_of <->
  (forall eps : R, 0 < eps -> 0 < C0_of eps /\ exists subs : list (Vec -> Prop), Forall is_proper_sub subs /\ (length subs <= M_of eps)%nat /\
     forall x : Vec, is_nz x -> 0 < prod_L x -> 1 <= norm_v x -> ~ Exists (fun W => W x) subs -> C0_of eps / Rpower (norm_v x) eps <= prod_L x).
Proof.
  intros Vec is_nz is_proper_sub prod_L norm_v C0_of M_of. unfold subspace_pinpoint, subspace_polyhedron.
  split; intros H eps Heps; destruct (H eps Heps) as [HC [subs [Hsub [Hlen Hbnd]]]];
    split; try exact HC; exists subs; repeat split; try assumption; intros x Hnz Hp Hn HnW;
    [rewrite <- slope_polyhedron_2_div_Rpower_iff by lra | rewrite slope_polyhedron_2_div_Rpower_iff by lra]; exact (Hbnd x Hnz Hp Hn HnW).
Qed.

(** 5-6. ErdosSzemeredi & SzpiroConjectureSharp *)
Definition erdos_szemeredi_polyhedron (sum_sz prod_sz N C0 eps : R) : list HalfSpace :=
  [ mk_halfspace [2 - eps; - 1] (- ln C0); mk_halfspace [- 1; 0] (- ln N); mk_halfspace [0; 1] (ln (Rmax sum_sz prod_sz)) ].
Lemma erdos_szemeredi_polyhedron_feasible_iff : forall sum_sz prod_sz N C0 eps : R, eps <= 2 ->
  (exists u_N u_M, in_polyhedron (erdos_szemeredi_polyhedron sum_sz prod_sz N C0 eps) [u_N; u_M]) <-> (2 - eps) * ln N + ln C0 <= ln (Rmax sum_sz prod_sz).
Proof.
  intros sum_sz prod_sz N C0 eps Heps. split.
  - intros [u_N [u_M Hp]]. unfold in_polyhedron, erdos_szemeredi_polyhedron in Hp. elim_hs3 Hp. nra.
  - intros Hle. exists (ln N), (ln (Rmax sum_sz prod_sz)). unfold in_polyhedron, erdos_szemeredi_polyhedron. solve_hs.
Qed.
Definition erdos_szemeredi_pinpoint {SetT : Type} (sum_sz prod_sz card_A : SetT -> nat) : Prop :=
  forall eps : R, 0 < eps < 2 -> exists C0 : R, 0 < C0 /\
    forall A : SetT, (2 <= card_A A)%nat -> (1 <= sum_sz A)%nat -> (1 <= prod_sz A)%nat ->
      exists u_N u_M, in_polyhedron (erdos_szemeredi_polyhedron (INR (sum_sz A)) (INR (prod_sz A)) (INR (card_A A)) C0 eps) [u_N; u_M].
Theorem erdos_szemeredi_pinpoint_iff : forall {SetT : Type} (sum_sz prod_sz card_A : SetT -> nat),
  erdos_szemeredi_pinpoint sum_sz prod_sz card_A <->
  (forall eps : R, 0 < eps < 2 -> exists C0 : R, 0 < C0 /\
     forall A : SetT, (2 <= card_A A)%nat -> (1 <= sum_sz A)%nat -> (1 <= prod_sz A)%nat -> C0 * Rpower (INR (card_A A)) (2 - eps) <= Rmax (INR (sum_sz A)) (INR (prod_sz A))).
Proof.
  intros SetT sum_sz prod_sz card_A. split; intros H eps Heps; destruct (H eps Heps) as [C0 [HC Hbnd]]; exists C0; split; try exact HC;
    intros A HA HS HP; assert (HN : 0 < INR (card_A A)) by (apply lt_0_INR; lia);
    assert (HM : 0 < Rmax (INR (sum_sz A)) (INR (prod_sz A))) by (apply Rlt_le_trans with (INR (sum_sz A)); [apply lt_0_INR; lia | apply Rmax_l]);
    [rewrite <- log_lower_bound_iff_Rpower by lra; rewrite <- erdos_szemeredi_polyhedron_feasible_iff by lra |
     rewrite erdos_szemeredi_polyhedron_feasible_iff by lra; rewrite log_lower_bound_iff_Rpower by lra]; exact (Hbnd A HA HS HP).
Qed.

Definition szpiro_sharp_polyhedron (Delta N_cond C0 eps : R) : list HalfSpace := slope_polyhedron_2 (ln Delta) (ln N_cond) (6 + eps) (ln C0).
Definition szpiro_sharp_pinpoint (is_ec : nat -> Prop) (Delta N_cond : nat -> R) : Prop :=
  forall eps : R, 0 < eps -> exists C0 : R, 0 < C0 /\ forall E : nat, is_ec E -> 0 < Delta E -> 1 <= N_cond E ->
    exists u_D u_N, in_polyhedron (szpiro_sharp_polyhedron (Delta E) (N_cond E) C0 eps) [u_D; u_N].
Theorem szpiro_sharp_pinpoint_iff : forall is_ec Delta N_cond, szpiro_sharp_pinpoint is_ec Delta N_cond <->
  (forall eps : R, 0 < eps -> exists C0 : R, 0 < C0 /\ forall E : nat, is_ec E -> 0 < Delta E -> 1 <= N_cond E -> Delta E <= C0 * Rpower (N_cond E) (6 + eps)).
Proof.
  intros is_ec Delta N_cond. unfold szpiro_sharp_pinpoint, szpiro_sharp_polyhedron.
  split; intros H eps Heps; destruct (H eps Heps) as [C0 [HC Hbnd]]; exists C0; split; try exact HC; intros E HE HD HN;
    [rewrite <- slope_polyhedron_2_Rpower_iff by lra | rewrite slope_polyhedron_2_Rpower_iff by lra]; exact (Hbnd E HE HD HN).
Qed.
Theorem szpiro_sharp_implies_szpiro_weak : forall (is_ec : nat -> Prop) (Delta N_cond : nat -> R) (eps eps' : R), 0 < eps -> eps <= eps' ->
  (exists C0 : R, 0 < C0 /\ forall E : nat, is_ec E -> 0 < Delta E -> 1 <= N_cond E -> exists u_D u_N, in_polyhedron (szpiro_sharp_polyhedron (Delta E) (N_cond E) C0 eps) [u_D; u_N]) ->
  exists C0 : R, 0 < C0 /\ forall E : nat, is_ec E -> 0 < Delta E -> 1 <= N_cond E ->
    Delta E <= C0 * Rpower (N_cond E) (6 + eps') /\ exists u_D u_N, in_polyhedron (szpiro_sharp_polyhedron (Delta E) (N_cond E) C0 eps') [u_D; u_N].
Proof.
  intros is_ec Delta N_cond eps eps' Heps Hle [C0 [HC Hbnd]]. unfold szpiro_sharp_polyhedron in *.
  exists C0. split; [exact HC |]. intros E HE HD HN.
  pose proof (Hbnd E HE HD HN) as Hpow. rewrite slope_polyhedron_2_Rpower_iff in Hpow by lra.
  assert (Hweak : Delta E <= C0 * Rpower (N_cond E) (6 + eps')) by (eapply Rle_trans; [exact Hpow | apply Rmult_le_compat_l; [lra | apply rpower_le_mono_exp; lra]]).
  split; [exact Hweak | rewrite slope_polyhedron_2_Rpower_iff by lra; exact Hweak].
Qed.

(** 7-11. Mordell Variants & Unconditional Hierarchy *)
Definition effective_mordell_sharp_polyhedron (hP hF c1 c2 : R) : list HalfSpace := slope_polyhedron_2 hP hF c1 c2.
Definition effective_mordell_sharp_pinpoint {Pt : Type} (genus : nat -> nat) (on_C : nat -> Pt -> Prop) (h_pt : Pt -> R) (h_F c1_of c2_of : nat -> R) : Prop :=
  forall g : nat, (2 <= g)%nat -> 0 < c1_of g /\ forall C : nat, genus C = g -> forall P : Pt, on_C C P ->
    exists u_h u_f, in_polyhedron (effective_mordell_sharp_polyhedron (h_pt P) (h_F C) (c1_of g) (c2_of g)) [u_h; u_f].
Theorem effective_mordell_sharp_pinpoint_iff : forall {Pt : Type} (genus : nat -> nat) (on_C : nat -> Pt -> Prop) h_pt h_F c1_of c2_of,
  effective_mordell_sharp_pinpoint genus on_C h_pt h_F c1_of c2_of <->
  (forall g : nat, (2 <= g)%nat -> 0 < c1_of g /\ forall C : nat, genus C = g -> forall P : Pt, on_C C P -> h_pt P <= c1_of g * h_F C + c2_of g).
Proof.
  intros Pt genus on_C h_pt h_F c1_of c2_of. unfold effective_mordell_sharp_pinpoint, effective_mordell_sharp_polyhedron.
  split; intros H g Hg; destruct (H g Hg) as [Hc1 Hbnd]; split; try exact Hc1; intros C HC P HP;
    [rewrite <- slope_polyhedron_2_feasible_iff by lra | rewrite slope_polyhedron_2_feasible_iff by lra]; exact (Hbnd C HC P HP).
Qed.

Definition sharp_mordell_polyhedron (hP hF kappa c2 : R) : list HalfSpace := slope_polyhedron_2 hP hF kappa c2.
Definition sharp_mordell_pinpoint {Pt : Type} (genus : nat -> nat) (on_C : nat -> Pt -> Prop) (h_pt : Pt -> R) (h_F : nat -> R) : Prop :=
  forall g : nat, (2 <= g)%nat -> exists (kappa c2 : R) (N0 : nat), 0 < kappa /\ forall C : nat, genus C = g ->
    exists exc : list Pt, (length exc <= N0)%nat /\ forall P : Pt, on_C C P -> ~ In P exc -> exists u_h u_f, in_polyhedron (sharp_mordell_polyhedron (h_pt P) (h_F C) kappa c2) [u_h; u_f].
Theorem sharp_mordell_pinpoint_iff : forall {Pt : Type} (genus : nat -> nat) (on_C : nat -> Pt -> Prop) h_pt h_F,
  sharp_mordell_pinpoint genus on_C h_pt h_F <->
  (forall g : nat, (2 <= g)%nat -> exists (kappa c2 : R) (N0 : nat), 0 < kappa /\ forall C : nat, genus C = g ->
     exists exc : list Pt, (length exc <= N0)%nat /\ forall P : Pt, on_C C P -> ~ In P exc -> h_pt P <= kappa * h_F C + c2).
Proof.
  intros Pt genus on_C h_pt h_F. unfold sharp_mordell_pinpoint, sharp_mordell_polyhedron.
  split; intros H g Hg; destruct (H g Hg) as [k [c2 [N0 [Hk Hbnd]]]]; exists k, c2, N0; split; try exact Hk;
    intros C HC; destruct (Hbnd C HC) as [exc [Hlen Hpt]]; exists exc; split; try exact Hlen; intros P HP Hn;
    [rewrite <- slope_polyhedron_2_feasible_iff by lra | rewrite slope_polyhedron_2_feasible_iff by lra]; exact (Hpt P HP Hn).
Qed.

Definition uniform_mordell_count_sharp_polyhedron (cnt rk : nat) (c_base : R) : list HalfSpace :=
  slope_polyhedron_2 (ln (INR cnt)) (1 + INR rk) (ln c_base) 0.
Definition uniform_mordell_count_sharp_pinpoint (genus rk pt_count : nat -> nat) : Prop :=
  forall g : nat, (2 <= g)%nat -> exists c_base : R, 1 <= c_base /\ forall C : nat, genus C = g -> (1 <= pt_count C)%nat ->
    exists u_N u_r, in_polyhedron (uniform_mordell_count_sharp_polyhedron (pt_count C) (rk C) c_base) [u_N; u_r].
Theorem uniform_mordell_count_sharp_pinpoint_iff : forall genus rk pt_count, uniform_mordell_count_sharp_pinpoint genus rk pt_count <->
  (forall g : nat, (2 <= g)%nat -> exists c_base : R, 1 <= c_base /\ forall C : nat, genus C = g -> (1 <= pt_count C)%nat -> INR (pt_count C) <= Rpower c_base (1 + INR (rk C))).
Proof.
  intros genus rk pt_count. unfold uniform_mordell_count_sharp_pinpoint, uniform_mordell_count_sharp_polyhedron.
  split; intros H g Hg; destruct (H g Hg) as [cb [Hcb Hbnd]]; exists cb; split; try exact Hcb;
    intros C HC Hcnt; pose proof (ln_nonneg_of_ge_1 cb Hcb) as Hln_cb; assert (Hpos : 0 < INR (pt_count C)) by (apply lt_0_INR; lia).
  - pose proof (Hbnd C HC Hcnt) as Hln. rewrite slope_polyhedron_2_feasible_iff in Hln by exact Hln_cb.
    rewrite <- (exp_ln _ Hpos). unfold Rpower. destruct Hln as [Hlt | Heq]; [left; apply exp_increasing; lra | right; f_equal; lra].
  - rewrite slope_polyhedron_2_feasible_iff by exact Hln_cb. pose proof (Hbnd C HC Hcnt) as Hle.
    assert (Hln : ln (INR (pt_count C)) <= ln (Rpower cb (1 + INR (rk C)))) by (destruct Hle as [Hlt | ->]; [left; apply ln_increasing; assumption | right; reflexivity]).
    unfold Rpower in Hln. rewrite ln_exp in Hln. lra.
Qed.

Definition uniform_mordell_count_polyhedron (cnt B : nat) : list HalfSpace := height_ceiling_polyhedron (INR cnt) (INR B).
Definition uniform_mordell_count_pinpoint (genus rk pt_count : nat -> nat) : Prop :=
  forall g Rmax : nat, (2 <= g)%nat -> exists B : nat, forall C : nat, genus C = g -> (rk C <= Rmax)%nat ->
    exists u, in_polyhedron (uniform_mordell_count_polyhedron (pt_count C) B) [u].
Theorem uniform_mordell_count_pinpoint_iff : forall genus rk pt_count, uniform_mordell_count_pinpoint genus rk pt_count <->
  (forall g Rmax : nat, (2 <= g)%nat -> exists B : nat, forall C : nat, genus C = g -> (rk C <= Rmax)%nat -> (pt_count C <= B)%nat).
Proof.
  intros genus rk pt_count. unfold uniform_mordell_count_pinpoint, uniform_mordell_count_polyhedron.
  split; intros H g Rmax Hg; destruct (H g Rmax Hg) as [B HB]; exists B; intros C HC Hrk;
    [rewrite <- count_ceiling_feasible_iff | rewrite count_ceiling_feasible_iff]; exact (HB C HC Hrk).
Qed.

Definition plane_curve_genus (d : nat) : nat := Nat.div ((d - 1) * (d - 2)) 2.
Lemma plane_curve_genus_ge_2 : forall d : nat, (4 <= d)%nat -> (2 <= plane_curve_genus d)%nat.
Proof. intros d Hd. unfold plane_curve_genus. apply Nat.div_le_lower_bound; [lia | nia]. Qed.
Definition mordell_plane_curves_polyhedron (cnt B : nat) : list HalfSpace := height_ceiling_polyhedron (INR cnt) (INR B).
Definition mordell_plane_curves_pinpoint (deg rk pt_count : nat -> nat) : Prop :=
  forall d Rmax : nat, (4 <= d)%nat -> exists B : nat, forall C : nat, deg C = d -> (rk C <= Rmax)%nat ->
    exists u, in_polyhedron (mordell_plane_curves_polyhedron (pt_count C) B) [u].
Theorem mordell_plane_curves_pinpoint_iff : forall deg rk pt_count, mordell_plane_curves_pinpoint deg rk pt_count <->
  (forall d Rmax : nat, (4 <= d)%nat -> exists B : nat, forall C : nat, deg C = d -> (rk C <= Rmax)%nat -> (pt_count C <= B)%nat).
Proof.
  intros deg rk pt_count. unfold mordell_plane_curves_pinpoint, mordell_plane_curves_polyhedron.
  split; intros H d Rmax Hd; destruct (H d Rmax Hd) as [B HB]; exists B; intros C HC Hrk;
    [rewrite <- count_ceiling_feasible_iff | rewrite count_ceiling_feasible_iff]; exact (HB C HC Hrk).
Qed.

Theorem uniform_mordell_sharp_implies_uniform : forall genus rk pt_count,
  uniform_mordell_count_sharp_pinpoint genus rk pt_count -> uniform_mordell_count_pinpoint genus rk pt_count.
Proof.
  intros genus rk pt_count Hsharp. rewrite uniform_mordell_count_pinpoint_iff. rewrite uniform_mordell_count_sharp_pinpoint_iff in Hsharp.
  intros g Rmax Hg. destruct (Hsharp g Hg) as [cb [Hcb Hc]]. set (M := Rpower cb (1 + INR Rmax)). destruct (archimed M) as [Hup _].
  exists (Nat.max 1 (Z.to_nat (up M))). intros C HC Hrk. destruct (le_lt_dec 1 (pt_count C)) as [Hpos | Hz]; [| lia].
  apply INR_le, Rle_trans with M.
  - apply Rle_trans with (Rpower cb (1 + INR (rk C))); [exact (Hc C HC Hpos) | apply rpower_le_mono_exp; [exact Hcb | pose proof (le_INR _ _ Hrk); lra]].
  - apply Rle_trans with (IZR (up M)); [lra |]. rewrite INR_IZR_INZ. apply IZR_le. lia.
Qed.

Theorem uniform_mordell_implies_plane_curves : forall deg genus rk pt_count,
  (forall C : nat, (4 <= deg C)%nat -> genus C = plane_curve_genus (deg C)) ->
  uniform_mordell_count_pinpoint genus rk pt_count -> mordell_plane_curves_pinpoint deg rk pt_count.
Proof.
  intros deg genus rk pt_count Hgen Hunif. rewrite mordell_plane_curves_pinpoint_iff. rewrite uniform_mordell_count_pinpoint_iff in Hunif.
  intros d Rmax Hd. destruct (Hunif (plane_curve_genus d) Rmax (plane_curve_genus_ge_2 d Hd)) as [B HB].
  exists B. intros C Hdeg Hrk. apply HB; [rewrite Hgen; [rewrite Hdeg; reflexivity | lia] | exact Hrk].
Qed.

(** 12. VojtaConjecture & Cross-Collapse to P03e ABC Polyhedron *)
Definition vojta_polyhedron (h N_ram C0 eps : R) : list HalfSpace := slope_polyhedron_2 h N_ram (1 + eps) C0.
Definition vojta_pinpoint {Pt : Type} (on_X in_Z : Pt -> Prop) (h_can N_ram : Pt -> R) : Prop :=
  forall eps : R, 0 < eps -> exists C0 : R, forall P : Pt, on_X P -> ~ in_Z P -> exists u_h u_N, in_polyhedron (vojta_polyhedron (h_can P) (N_ram P) C0 eps) [u_h; u_N].
Theorem vojta_pinpoint_iff : forall {Pt : Type} (on_X in_Z : Pt -> Prop) h_can N_ram, vojta_pinpoint on_X in_Z h_can N_ram <->
  (forall eps : R, 0 < eps -> exists C0 : R, forall P : Pt, on_X P -> ~ in_Z P -> h_can P <= (1 + eps) * N_ram P + C0).
Proof.
  intros Pt on_X in_Z h_can N_ram. unfold vojta_pinpoint, vojta_polyhedron.
  split; intros H eps Heps; destruct (H eps Heps) as [C0 HC0]; exists C0; intros P HP HnZ;
    [rewrite <- slope_polyhedron_2_feasible_iff by lra | rewrite slope_polyhedron_2_feasible_iff by lra]; exact (HC0 P HP HnZ).
Qed.
Theorem vojta_pinpoint_implies_abc_polyhedron_bound :
  vojta_pinpoint (fun '(a, b, c) => abc_triple a b c) (fun _ => False) (fun '(a, b, c) => ln (INR c)) (fun '(a, b, c) => ln (INR (rad (a * b * c)%nat))) ->
  (forall eps : R, 0 < eps -> exists K : R, 0 < K /\ forall a b c : nat, abc_triple a b c -> exists u_a u_b, in_polyhedron (abc_polyhedron_3 K eps a b c) [u_a; u_b]) /\ abc_conjecture.
Proof.
  intros Hvojta. rewrite vojta_pinpoint_iff in Hvojta.
  assert (Hpoly : forall eps : R, 0 < eps -> exists K : R, 0 < K /\ forall a b c : nat, abc_triple a b c -> exists u_a u_b, in_polyhedron (abc_polyhedron_3 K eps a b c) [u_a; u_b]).
  { intros eps Heps. destruct (Hvojta eps Heps) as [C0 HC0]. exists (exp C0). split; [apply exp_pos |].
    intros a b c Htr. rewrite abc_polyhedron_3_feasible_iff, ln_exp. exact (HC0 (a, b, c) Htr (fun H => H)). }
  split; [exact Hpoly |]. intros eps Heps. destruct (Hpoly eps Heps) as [K [HK Hp]]. exists K. split; [exact HK |].
  intros a b c Htr. pose proof (proj1 (abc_polyhedron_3_feasible_iff K eps a b c) (Hp a b c Htr)) as Hln. destruct Htr as [Ha [Hb [Hsum _]]].
  rewrite <- log_slope_bound_iff_Rpower by (try apply lt_0_INR; try apply rad_pos; lia || exact HK). exact Hln.
Qed.
