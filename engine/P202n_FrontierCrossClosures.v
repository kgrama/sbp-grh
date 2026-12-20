(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P202n_FrontierCrossClosures.v — Genuine Zero-Admit Cross-Closures,
 *   Converses & Unconditional Families Across SBP Open-Problem Pinpoints
 *
 *  Uses strictly existing SBP zero-admit machinery (no external mechanics,
 *  no vacuous unconstrained quantifiers, no choice axioms beyond [Classical]):
 *    1. ABC <-> effective log-radical cutoff converse + squarefree ABC +
 *       Weierstrass Szpiro Sharp + concrete [(A=1, B=1, Delta_core=31)] witness;
 *    2. Vojta -> Bombieri-Lang Heights -> Bombieri-Lang (via Northcott),
 *       Vojta -> Effective Faltings -> Curve Finiteness (via Northcott),
 *       Vojta -> ABC Relative;
 *    3. N-conjecture (k=2) & Relative ABC (d=1 over Q) -> full Diophantine stack;
 *    4. Subspace -> Ridout rational-slope exclusion & [ridout_polyhedron] witness;
 *    5. Unconditional closures: smooth surface [d >= 5] BMY ([P115b]),
 *       geometric-progression Erdos-Szemeredi ([P202h] -> [P115c]), Mertens
 *       prime-reciprocal divergence ([N15]), factorial arbitrary prime gaps,
 *       and infinite divergent-reciprocal-sum 2-AP existence ([k <= 2] Erdos AP).
 *
 *  Zero Admitted, zero custom Axiom, zero Parameter, zero vm_compute.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith Znumtheory List Lia Reals Rpower Lra Classical.
From SBP Require Import N12_QuadraticLine N15_VonMangoldtLine N15a_WeightedPntLine N16_RadicalLine
                        P02b_PrimePositionCylinder P03e_HalfSpacePolyhedron
                        P109_ABC P109a_EffectiveABCCutoff P110_Roth P110b_PiRothPrefixBridge
                        P111_MordellShafarevich P113_DiophantineCorollaries
                        P115_ConjecturePinpoints P115b_HigherAGPinpoints P115c_VariantPinpoints
                        P202d_HigherCylinderVojta P202e_SbpRidout P202h_ErdosSzemeredi
                        P202j_Alpoge41StructuralCollapse.
Import ListNotations.

Open Scope R_scope.

(* Section 1: ABC Log-Radical Cutoff Converse, Weierstrass Szpiro Sharp & (1,1,31) *)

Theorem abc_conjecture_implies_effective_cutoff :
  abc_conjecture ->
  forall eta : R, 0 < eta < 1 / 2 ->
    exists H0 : R, 0 <= H0 /\
      forall a b c : nat, abc_triple a b c ->
        H0 <= ln (INR c) ->
        (1 - eta) * ln (INR c) < ln (INR (rad (a * b * c)%nat)).
Proof.
  intros Habc eta [Heta0 Heta12].
  set (eps := eta / (2 - eta)).
  assert (Heps : 0 < eps) by (unfold eps; apply Rdiv_lt_0_compat; lra).
  destruct (Habc eps Heps) as [K [HK Hbd]].
  set (H0 := (2 / eta) * (Rmax 0 (ln K) + 1)).
  assert (HH0_nn : 0 <= H0).
  { unfold H0; apply Rmult_le_pos; [unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra] | pose proof (Rmax_l 0 (ln K)); lra]. }
  exists H0; split; [exact HH0_nn |].
  intros a b c Htr Hhi; pose proof (Hbd a b c Htr) as Hc_le.
  destruct Htr as [Ha [Hb [Hsum _]]].
  assert (Hc_pos : 0 < INR c) by (apply lt_0_INR; lia).
  assert (Hrad_pos : 0 < INR (rad (a * b * c)%nat)) by (apply lt_0_INR, rad_pos).
  assert (Hln_c : ln (INR c) <= ln K + (1 + eps) * ln (INR (rad (a * b * c)%nat))).
  { assert (Hln_le : ln (INR c) <= ln (K * Rpower (INR (rad (a * b * c)%nat)) (1 + eps)))
      by (destruct Hc_le as [Hlt | Heq]; [left; apply ln_increasing; [exact Hc_pos | exact Hlt] | rewrite Heq; right; reflexivity]).
    rewrite ln_mult in Hln_le by (try exact HK; unfold Rpower; apply exp_pos).
    unfold Rpower in Hln_le; rewrite ln_exp in Hln_le; exact Hln_le. }
  assert (Hone_plus : 1 + eps = / (1 - eta / 2)) by (unfold eps; field; lra).
  assert (Heta2_pos : 0 < 1 - eta / 2) by lra.
  assert (Hmul : (1 - eta / 2) * ln (INR c) <= (1 - eta / 2) * ln K + ln (INR (rad (a * b * c)%nat))).
  { apply Rle_trans with ((1 - eta / 2) * (ln K + (1 + eps) * ln (INR (rad (a * b * c)%nat))));
      [apply Rmult_le_compat_l; lra |].
    rewrite Hone_plus.
    replace ((1 - eta / 2) * (ln K + / (1 - eta / 2) * ln (INR (rad (a * b * c)%nat))))
      with ((1 - eta / 2) * ln K + ln (INR (rad (a * b * c)%nat))) by (field; lra).
    lra. }
  assert (Hmargin : (1 - eta) * ln (INR c) < (1 - eta / 2) * ln (INR c) - (1 - eta / 2) * ln K).
  { assert (HlnK_le : (1 - eta / 2) * ln K <= (eta / 2) * H0 - (1 - eta / 2)).
    { unfold H0; replace ((eta / 2) * ((2 / eta) * (Rmax 0 (ln K) + 1))) with (Rmax 0 (ln K) + 1) by (field; lra).
      pose proof (Rmax_r 0 (ln K)); pose proof (Rmax_l 0 (ln K)); nra. }
    assert (Hec_ge : (eta / 2) * H0 <= (eta / 2) * ln (INR c)) by nra. lra. }
  lra.
Qed.

Theorem abc_implies_weierstrass_szpiro_sharp :
  forall (is_ec : nat -> Prop) (A B : nat -> nat),
    (forall E, is_ec E ->
       (1 <= A E)%nat /\ (1 <= B E)%nat /\ Nat.gcd (4 * (A E) ^ 3) (27 * (B E) ^ 2) = 1%nat) ->
    abc_conjecture ->
    szpiro_sharp_pinpoint is_ec
      (fun E => INR (weierstrass_disc_core (A E) (B E)))
      (fun E => INR (6 * rad (A E) * rad (B E) * rad (weierstrass_disc_core (A E) (B E)))).
Proof.
  intros is_ec A B Hec Habc; rewrite szpiro_sharp_pinpoint_iff.
  intros eps Heps; destruct (abc_implies_szpiro_disc_height Habc eps Heps) as [K [HK Hbd]].
  exists K; split; [exact HK |].
  intros E HE _ Hcond; destruct (Hec E HE) as [HA [HB Hcop]].
  eapply Rle_trans; [exact (Hbd (A E) (B E) HA HB Hcop) |].
  apply Rmult_le_compat_l; [lra | apply rpower_le_mono_exp; [exact Hcond | lra]].
Qed.

Theorem weierstrass_A1_B1_and_1_8_9_concrete_bundle :
  weierstrass_disc_core 1 1 = 31%nat /\
  Nat.gcd (4 * 1 ^ 3) (27 * 1 ^ 2) = 1%nat /\
  abc_triple 4 27 31 /\
  rad (4 * 27 * 31) = 186%nat /\
  (forall lnB : R, 0 < lnB ->
     1 < abc_quality lnB 1 8 9 /\
     abc_quality lnB 2 3 5 < 1).
Proof.
  assert (Hp31 : Z.prime (Z.of_nat 31%nat)) by (apply is_prime_spf_iff_Zprime; reflexivity).
  assert (Hp2 : Z.prime (Z.of_nat 2%nat)) by (apply is_prime_spf_iff_Zprime; reflexivity).
  assert (Hp3 : Z.prime (Z.of_nat 3%nat)) by (apply is_prime_spf_iff_Zprime; reflexivity).
  assert (Hp5 : Z.prime (Z.of_nat 5%nat)) by (apply is_prime_spf_iff_Zprime; reflexivity).
  split; [reflexivity | split; [reflexivity | split; [unfold abc_triple; repeat split; lia || reflexivity | split]]].
  - replace (4 * 27 * 31)%nat with ((2 ^ 2 * 3 ^ 3) * 31 ^ 1)%nat by reflexivity.
    rewrite rad_coprime_mul; [| cbn; lia | cbn; lia | reflexivity].
    rewrite rad_coprime_mul; [| cbn; lia | cbn; lia | reflexivity].
    rewrite (rad_prime_pow 2 2 Hp2 ltac:(lia)), (rad_prime_pow 3 3 Hp3 ltac:(lia)),
            (rad_prime_pow 31 1 Hp31 ltac:(lia)); reflexivity.
  - intros lnB HlnB; split; [exact (abc_hit_1_8_9_quality_gt_1 lnB HlnB) |].
    apply (proj2 (abc_squarefree_quality_lt_1 lnB 2 3 5 HlnB
                    ltac:(unfold abc_triple; repeat split; lia || reflexivity)
                    ltac:(replace 2%nat with (2 ^ 1)%nat at 1 by reflexivity; exact (rad_prime_pow 2 1 Hp2 ltac:(lia)))
                    ltac:(replace 3%nat with (3 ^ 1)%nat at 1 by reflexivity; exact (rad_prime_pow 3 1 Hp3 ltac:(lia)))
                    ltac:(replace 5%nat with (5 ^ 1)%nat at 1 by reflexivity; exact (rad_prime_pow 5 1 Hp5 ltac:(lia))) ltac:(lia))).
Qed.

(* Section 2: Vojta -> Bombieri-Lang, Effective Faltings, Curve Finiteness, ABC Relative *)

Theorem vojta_implies_bombieri_lang :
  forall {Pt : Type} (is_gt : nat -> Prop) (on_X : nat -> Pt -> Prop)
         (is_proper : nat -> (Pt -> Prop) -> Prop)
         (h_pt h_can : Pt -> R) (N_ram : nat -> Pt -> R) (B_ram D_X : nat -> R),
    (forall X, is_gt X -> exists Zsub, is_proper X Zsub /\
       vojta_pinpoint (on_X X) Zsub h_can (N_ram X) /\
       (forall P, on_X X P -> ~ Zsub P -> N_ram X P <= B_ram X) /\
       (forall P, on_X X P -> ~ Zsub P -> h_pt P <= h_can P + D_X X)) ->
    bombieri_lang_heights_pinpoint is_gt on_X is_proper h_pt /\
    ((forall B : R, exists xs : list Pt, forall P : Pt, h_pt P <= B -> In P xs) ->
     bombieri_lang_pinpoint is_gt on_X is_proper).
Proof.
  intros Pt is_gt on_X is_proper h_pt h_can N_ram B_ram D_X Hvoj.
  assert (Hht : bombieri_lang_heights_pinpoint is_gt on_X is_proper h_pt).
  { intros X HX; destruct (Hvoj X HX) as [Zsub [Hpr [Hv [Hnr Hhc]]]].
    rewrite vojta_pinpoint_iff in Hv; destruct (Hv 1 ltac:(lra)) as [C0 HC0].
    exists Zsub, (2 * B_ram X + C0 + D_X X); split; [exact Hpr |].
    intros P Hon Hnz; apply (proj2 (height_ceiling_polyhedron_feasible_iff _ _)).
    pose proof (HC0 P Hon Hnz) as H1; pose proof (Hnr P Hon Hnz) as H2; pose proof (Hhc P Hon Hnz) as H3; lra. }
  split; [exact Hht |].
  intro Hnorth; exact (bombieri_lang_heights_implies_conjecture is_gt on_X is_proper h_pt Hnorth Hht).
Qed.

Theorem vojta_implies_effective_faltings_and_finiteness :
  forall {Pt : Type} (genus : nat -> nat) (on_C : nat -> Pt -> Prop)
         (h_pt : Pt -> R) (N_ram : nat -> Pt -> R) (B_ram : nat -> R),
    vojta_pinpoint
      (fun '(C, P) => (2 <= genus C)%nat /\ on_C C P)
      (fun _ => False)
      (fun '(_, P) => h_pt P)
      (fun '(C, P) => N_ram C P) ->
    (forall C P, (2 <= genus C)%nat -> on_C C P -> N_ram C P <= B_ram C) ->
    (exists B_of : nat -> R, effective_faltings_pinpoint genus on_C h_pt B_of) /\
    ((forall B : R, exists xs : list Pt, forall P : Pt, h_pt P <= B -> In P xs) ->
     forall C : nat, (2 <= genus C)%nat ->
       exists xs : list Pt, forall P : Pt, on_C C P -> In P xs).
Proof.
  intros Pt genus on_C h_pt N_ram B_ram Hvoj Hnr.
  rewrite vojta_pinpoint_iff in Hvoj; destruct (Hvoj 1 ltac:(lra)) as [C0 HC0].
  set (B_of := fun C : nat => 2 * B_ram C + C0).
  assert (Hef : effective_faltings_pinpoint genus on_C h_pt B_of).
  { apply (proj2 (effective_faltings_pinpoint_iff_bound genus on_C h_pt B_of)).
    intros C HC P HP; pose proof (HC0 (C, P) (conj HC HP) (fun F => F)) as H1.
    pose proof (Hnr C P HC HP) as H2; unfold B_of; lra. }
  split; [exists B_of; exact Hef |].
  intros Hnorth C HC; destruct (Hnorth (B_of C)) as [xs Hxs].
  exists xs; intros P HP; apply Hxs.
  exact (proj1 (effective_faltings_pinpoint_iff_bound genus on_C h_pt B_of) Hef C HC P HP).
Qed.

Theorem vojta_implies_abc_relative :
  forall (deg : nat -> nat) (is_triple : nat -> nat -> Prop)
         (H_K R_K : nat -> nat -> R) (D_K : nat -> R),
    vojta_pinpoint
      (fun '(K, t) => is_triple K t /\ 0 < H_K K t /\ 1 <= R_K K t /\ 1 <= D_K K)
      (fun _ => False)
      (fun '(K, t) => ln (H_K K t))
      (fun '(K, t) => ln (R_K K t * D_K K)) ->
    abc_relative_pinpoint deg is_triple H_K R_K D_K.
Proof.
  intros deg is_triple H_K R_K D_K Hvoj; rewrite vojta_pinpoint_iff in Hvoj.
  apply (proj2 (abc_relative_pinpoint_iff deg is_triple H_K R_K D_K)).
  intros d _ eps Heps; destruct (Hvoj eps Heps) as [C0 HC0].
  exists (exp C0); split; [apply exp_pos |].
  intros K t _ Htr HH HR HD.
  pose proof (HC0 (K, t) (conj Htr (conj HH (conj HR HD))) (fun F => F)) as Hln; cbn in Hln.
  rewrite <- (ln_exp C0) in Hln; rewrite log_slope_bound_iff_Rpower in Hln;
    [exact Hln | exact HH | nra | apply exp_pos].
Qed.

(* Section 3: N-Conjecture (k=2) & Relative ABC (Q) Collapse Full Diophantine Stack *)

Theorem n_conj_k2_and_rel_abc_Q_collapse_diophantine :
  (forall (lnB : R), 0 < lnB -> n_conjecture_cylinder lnB 2 ->
     abc_conjecture /\
     abc_polyhedron_pinpoint /\
     (forall m n R_S : nat, (2 <= m)%nat -> (2 <= n)%nat -> (1 <= R_S)%nat ->
        let alpha := Rpower (INR m) (/ INR n) in
        (forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q) ->
        forall eps : R, 0 < eps ->
          exists C : R, 0 < C /\
            forall (p : Z) (q : nat), (1 <= q)%nat -> (rad q <= R_S)%nat ->
              C / Rpower (INR q) (1 + eps) <= Rabs (alpha - IZR p / INR q)) /\
     (forall m n k : nat, (2 <= m)%nat -> (3 <= n)%nat -> 0 < INR k ->
        (forall (p : Z) (q : nat), (1 <= q)%nat -> Rpower (INR m) (/ INR n) <> IZR p / INR q) ->
        exists Qmax : R, 0 < Qmax /\
          forall p q : nat, (1 <= q)%nat -> Rabs (INR p ^ n - INR m * INR q ^ n) <= INR k -> INR q <= Qmax) /\
     (forall (is_ec : nat -> Prop) (A B : nat -> nat),
        (forall E, is_ec E -> (1 <= A E)%nat /\ (1 <= B E)%nat /\ Nat.gcd (4 * (A E) ^ 3) (27 * (B E) ^ 2) = 1%nat) ->
        szpiro_sharp_pinpoint is_ec (fun E => INR (weierstrass_disc_core (A E) (B E)))
          (fun E => INR (6 * rad (A E) * rad (B E) * rad (weierstrass_disc_core (A E) (B E)))))) /\
  (forall (H_K R_K : nat -> nat -> R),
     (forall a b c : nat, abc_triple a b c ->
        exists t : nat, H_K 1%nat t = INR c /\ R_K 1%nat t = INR (rad (a * b * c)%nat)) ->
     abc_relative_pinpoint (fun _ => 1%nat) (fun _ _ => True) H_K R_K (fun _ => 1) ->
     abc_conjecture /\ abc_polyhedron_pinpoint).
Proof.
  split.
  - intros lnB HlnB Hn2.
    pose proof (proj2 (abc_iff_cylinder_height_form lnB HlnB) (n_conjecture_k2_implies_abc_log lnB Hn2)) as Habc.
    pose proof (proj2 abc_pinpoint_iff_abc_conjecture Habc) as Hpin.
    split; [exact Habc | split; [exact Hpin | split; [| split]]].
    + intros m n R_S Hm Hn HRS alpha Hirr eps Heps.
      destruct (abc_implies_ridout_nth_root m n R_S Habc Hm Hn HRS Hirr eps Heps) as [C [HC Hbd]].
      exists C; split; [exact HC | intros p q Hq Hrq; exact (proj1 (Hbd p q Hq Hrq))].
    + intros m n k Hm Hn Hk Hirr.
      exact (proj1 (abc_pinpoint_discharges_thue_hall_fc Hpin) m n (INR k) Hm Hn Hk Hirr).
    + intros is_ec A B Hec; exact (abc_implies_weierstrass_szpiro_sharp is_ec A B Hec Habc).
  - intros H_K R_K Henc Hrel.
    rewrite abc_relative_pinpoint_iff in Hrel.
    assert (Habc : abc_conjecture).
    { intros eps Heps; destruct (Hrel 1%nat ltac:(lia) eps Heps) as [C0 [HC0 Hbd]].
      exists C0; split; [exact HC0 | intros a b c Htr].
      destruct (Henc a b c Htr) as [t [HtH HtR]].
      destruct Htr as [Ha [Hb [Hsum _]]].
      assert (Hc : 0 < INR c) by (apply lt_0_INR; lia).
      assert (Hr : 1 <= INR (rad (a * b * c)%nat))
        by (replace 1 with (INR 1) by reflexivity; apply le_INR, rad_pos).
      pose proof (Hbd 1%nat t eq_refl I ltac:(lra) ltac:(lra) ltac:(lra)) as Hle.
      rewrite HtH, HtR, Rmult_1_r in Hle; exact Hle. }
    exact (conj Habc (proj2 abc_pinpoint_iff_abc_conjecture Habc)).
Qed.

(* Section 4: Subspace -> Ridout Effective Rational-Slope Exclusion *)

Theorem subspace_implies_ridout_effective :
  forall (alpha : R) (is_S_smooth : nat -> Prop) (C0_of : R -> R) (M_of : R -> nat),
    is_irrational alpha ->
    let is_lin_sub : ((Z * nat) -> Prop) -> Prop :=
      fun W => exists a b : Z, (a <> 0 \/ b <> 0)%Z /\
        forall p q, W (p, q) -> (a * p + b * Z.of_nat q = 0)%Z in
    subspace_pinpoint (fun pq : Z * nat => (1 <= snd pq)%nat)
      is_lin_sub
      (fun '(p, q) => INR q * Rabs (alpha - IZR p / INR q))
      (fun '(_, q) => INR q) C0_of M_of ->
    forall eps : R, 0 < eps ->
      exists C : R, 0 < C /\
        forall (p : Z) (q : nat),
          (1 <= q)%nat -> is_S_smooth q ->
          C / Rpower (INR q) (1 + eps) <= Rabs (alpha - IZR p / INR q) /\
          exists u_r u_q, in_polyhedron (ridout_polyhedron alpha p q C eps) [u_r; u_q].
Proof.
  intros alpha is_S_smooth C0_of M_of Hirr is_lin_sub Hsub eps Heps.
  rewrite subspace_pinpoint_iff in Hsub.
  destruct (Hsub eps Heps) as [HC0 [subs [Hfor [_ Hout]]]].
  assert (Hexc : exists C_exc : R, 0 < C_exc /\
    forall (p : Z) (q : nat), (1 <= q)%nat -> Exists (fun W => W (p, q)) subs ->
      C_exc <= Rabs (alpha - IZR p / INR q)).
  { clear - Hfor Hirr is_lin_sub; revert Hfor; induction subs as [| W rest IH_sub]; intro Hfor.
    - exists 1; split; [lra | intros p q _ Hex; inversion Hex].
    - inversion Hfor as [| ? ? HW Hrest]; subst; destruct (IH_sub Hrest) as [Cr [HCr_pos IH]];
        destruct HW as [a [b [Hab HW]]].
      destruct (Z.eq_dec a 0) as [Ha0 | Hanz].
      + exists Cr; split; [exact HCr_pos | intros p q Hq Hex].
        inversion Hex as [? ? Hpw | ? ? Hpr]; subst; [| exact (IH p q Hq Hpr)].
        exfalso; pose proof (HW p q Hpw) as Heq; nia.
      + set (r_rat := - IZR b / IZR a).
        assert (Hrp : 0 < Rabs (alpha - r_rat)).
        { apply Rabs_pos_lt; intro Heq; assert (Ha_eq : alpha = - IZR b / IZR a) by (unfold r_rat in Heq; lra).
          destruct (classic (0 < a)%Z) as [Hpos | Hneg].
          - apply (Hirr (- b)%Z (Z.to_nat a) ltac:(lia)).
            rewrite opp_IZR, INR_IZR_INZ, Z2Nat.id by lia; exact Ha_eq.
          - apply (Hirr b (Z.to_nat (- a)) ltac:(lia)).
            rewrite INR_IZR_INZ, Z2Nat.id, opp_IZR by lia.
            replace (IZR b / - IZR a) with (- IZR b / IZR a) by (field; apply not_0_IZR; exact Hanz); exact Ha_eq. }
        exists (Rmin Cr (Rabs (alpha - r_rat))); split; [apply Rmin_pos; assumption |].
        intros p q Hq Hex; inversion Hex as [? ? Hpw | ? ? Hpr]; subst.
        * pose proof (HW p q Hpw) as HeqZ.
          assert (HeqR : IZR a * IZR p + IZR b * INR q = 0).
          { rewrite INR_IZR_INZ, <- !mult_IZR, <- plus_IZR, HeqZ; reflexivity. }
          assert (HqR : 0 < INR q) by (apply lt_0_INR; exact Hq).
          assert (HaR : IZR a <> 0) by (apply not_0_IZR; exact Hanz).
          assert (Hrat : IZR p / INR q = r_rat).
          { unfold r_rat; apply (Rmult_eq_reg_r (IZR a * INR q)); [| apply Rmult_integral_contrapositive_currified; lra].
            replace ((IZR p / INR q) * (IZR a * INR q)) with (IZR a * IZR p) by (field; lra).
            replace ((- IZR b / IZR a) * (IZR a * INR q)) with (- (IZR b * INR q)) by (field; lra). lra. }
          rewrite Hrat; apply Rmin_r.
        * eapply Rle_trans; [apply Rmin_l | exact (IH p q Hq Hpr)]. }
  destruct Hexc as [C_exc [HCexc Hexc_bd]].
  exists (Rmin (C0_of eps) C_exc); split; [apply Rmin_pos; assumption |].
  intros p q Hq Hsmo.
  assert (HqR : 0 < INR q) by (apply lt_0_INR; exact Hq).
  assert (Hq_ge1 : 1 <= INR q) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hq).
  assert (Hpow1 : 1 <= Rpower (INR q) (1 + eps)).
  { unfold Rpower; rewrite <- exp_0 at 1.
    assert (Hln : 0 <= ln (INR q)) by (apply ln_nonneg_of_ge_1; exact Hq_ge1).
    assert (Ha : 0 <= (1 + eps) * ln (INR q)) by nra.
    destruct Ha as [Hl | <-]; [left; apply exp_increasing; exact Hl | right; reflexivity]. }
  assert (Hbd : Rmin (C0_of eps) C_exc / Rpower (INR q) (1 + eps) <= Rabs (alpha - IZR p / INR q)).
  { destruct (classic (Exists (fun W => W (p, q)) subs)) as [Hin | Hnin].
    - pose proof (Hexc_bd p q Hq Hin) as Hc.
      eapply Rle_trans; [| exact Hc].
      apply Rle_trans with (C_exc / Rpower (INR q) (1 + eps)).
      + unfold Rdiv; apply Rmult_le_compat_r; [left; unfold Rpower; apply Rinv_0_lt_compat, exp_pos | apply Rmin_r].
      + apply (Rmult_le_reg_r (Rpower (INR q) (1 + eps))); [unfold Rpower; apply exp_pos |].
        unfold Rdiv; rewrite Rmult_assoc, Rinv_l by (unfold Rpower; apply Rgt_not_eq, exp_pos); nra.
    - assert (Hne : alpha <> IZR p / INR q) by exact (Hirr p q Hq).
      assert (Habs_pos : 0 < Rabs (alpha - IZR p / INR q)) by (apply Rabs_pos_lt; lra).
      pose proof (Hout (p, q) Hq ltac:(nra) Hq_ge1 Hnin) as Hsub_bd.
      assert (Hc0_bd : C0_of eps / Rpower (INR q) (1 + eps) <= Rabs (alpha - IZR p / INR q)).
      { apply (Rmult_le_reg_r (INR q)); [exact HqR |].
        replace (Rabs (alpha - IZR p / INR q) * INR q) with (INR q * Rabs (alpha - IZR p / INR q)) by ring.
        replace (C0_of eps / Rpower (INR q) (1 + eps) * INR q) with (C0_of eps / Rpower (INR q) eps);
          [exact Hsub_bd | rewrite Rpower_plus, (Rpower_1 _ HqR); field; unfold Rpower; split; try lra; apply Rgt_not_eq, exp_pos]. }
      eapply Rle_trans; [| exact Hc0_bd].
      unfold Rdiv; apply Rmult_le_compat_r; [left; unfold Rpower; apply Rinv_0_lt_compat, exp_pos | apply Rmin_l]. }
  split; [exact Hbd |].
  unfold ridout_polyhedron; rewrite slope_polyhedron_2_div_Rpower_iff;
    [exact Hbd | lra | apply Rabs_pos_lt; intro Heq; apply (Hirr p q Hq); lra | exact HqR | apply Rmin_pos; assumption].
Qed.

(* Section 5: Unconditional Closures (BMY d >= 5, Erdos-Szemeredi Geo, Mertens/Gaps/AP-2) *)

Theorem smooth_surface_d_ge_5_bmy_unconditional :
  (forall d : nat, (0 < hypersurface_canonical_deg d 2)%Z <-> (5 <= d)%nat) /\
  bmy_pinpoint (fun d => (5 <= d)%nat)
    (fun d => INR d * INR (d - 4) * INR (d - 4))
    (fun d => INR d * (INR d * INR d - 4 * INR d + 6)).
Proof.
  split; [intro d; exact (hypersurface_general_type_iff d 2%nat) |].
  apply (proj2 (bmy_pinpoint_iff_inequality _ _ _)).
  intros d Hd.
  replace (INR (d - 4)) with (INR d - 4)
    by (rewrite minus_INR by lia; replace (INR 4) with 4 by (cbn [INR]; ring); reflexivity).
  assert (HdR : 5 <= INR d) by (replace 5 with (INR 5) by (cbn [INR]; ring); apply le_INR; exact Hd).
  nra.
Qed.

Theorem erdos_szemeredi_geo_unconditional :
  erdos_szemeredi_pinpoint
    (fun '(a, r, N) => length (geo_ordered_sums a r N))
    (fun '(a, r, N) => length (geo_prod_cover a r N))
    (fun '(a, r, N) =>
       if Nat.leb 1 a && Nat.leb 2 r && Nat.leb 2 N then length (geo_prog a r N) else 0%nat).
Proof.
  apply (proj2 (erdos_szemeredi_pinpoint_iff _ _ _)).
  intros eps Heps; exists (1 / 2); split; [lra |].
  intros [[a r] N] Hcard Hsum Hprod.
  destruct (Nat.leb 1 a) eqn:Ea; destruct (Nat.leb 2 r) eqn:Er; destruct (Nat.leb 2 N) eqn:EN;
    rewrite ?Ea, ?Er, ?EN in *; cbn [andb] in *; try lia.
  apply Nat.leb_le in Ea; apply Nat.leb_le in Er; apply Nat.leb_le in EN.
  unfold geo_prog in Hcard; rewrite length_map, length_seq in Hcard.
  destruct (sbp_sum_product_dichotomy_geo a r N Ea Er) as [_ [_ [H2s _]]].
  assert (Hsum_ge : INR N * INR N <= 2 * INR (length (geo_ordered_sums a r N))).
  { assert (Hn : (N * N <= 2 * length (geo_ordered_sums a r N))%nat) by lia.
    replace (INR N * INR N) with (INR (N * N)) by (rewrite mult_INR; reflexivity).
    replace (2 * INR (length (geo_ordered_sums a r N))) with (INR (2 * length (geo_ordered_sums a r N)))
      by (rewrite mult_INR; cbn [INR]; lra).
    apply le_INR; exact Hn. }
  assert (HN_pos : 0 < INR N) by (apply lt_0_INR; lia).
  assert (HN_ge1 : 1 <= INR N) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (Hpow_le : Rpower (INR N) (2 - eps) <= INR N * INR N).
  { replace (INR N * INR N) with (Rpower (INR N) 2)
      by (replace 2 with (1 + 1) by ring; rewrite Rpower_plus, (Rpower_1 _ HN_pos); ring).
    apply rpower_le_mono_exp; [exact HN_ge1 | lra]. }
  eapply Rle_trans; [| apply Rmax_l].
  unfold geo_prog; rewrite length_map, length_seq. lra.
Qed.

Lemma Zdivide_fact_le : forall (d m : nat),
  (1 <= d <= m)%nat -> (Z.of_nat d | Zfact m)%Z.
Proof.
  intros d m [Hd Hm]; induction m as [| k IH]; [lia |].
  cbn [Zfact]; destruct (Nat.eq_dec d (S k)) as [-> | Hlt].
  - exists (Zfact k); ring.
  - destruct (IH ltac:(lia)) as [q Hq]; exists (Z.of_nat (S k) * q)%Z; rewrite Hq; ring.
Qed.

Theorem prime_reciprocals_gaps_and_ap2_unconditional :
  (forall M : R, exists X : nat, (1 <= X)%nat /\ M < mertens_sum X) /\
  (forall K : nat, exists S : Z, (2 <= S)%Z /\
     forall j : nat, (j <= K)%nat -> ~ Z.prime (S + Z.of_nat j)%Z) /\
  (forall (A : nat -> Prop) (f_ind : nat -> R),
     (forall n, (A n -> f_ind n = / INR (S n)) /\ (~ A n -> f_ind n = 0)) ->
     (forall M : R, exists N : nat, M < Rsum_nat_fn f_ind N) ->
     forall B : nat, exists a d : nat, (B <= a)%nat /\ (1 <= d)%nat /\ A a /\ A (a + d)%nat).
Proof.
  repeat split.
  - intro M; destruct (archimed (exp (M + 2))) as [Hu _].
    set (X := Z.to_nat (Z.max 1 (up (exp (M + 2))))).
    assert (HX1 : (1 <= X)%nat) by (unfold X; lia).
    assert (HX_gt : exp (M + 2) < INR X).
    { eapply Rlt_le_trans; [exact Hu | rewrite INR_IZR_INZ; apply IZR_le; unfold X; lia]. }
    pose proof (proj1 (mertens_first_theorem X HX1)) as Hm.
    assert (Hln : M + 2 < ln (INR X)).
    { rewrite <- (ln_exp (M + 2)); apply ln_increasing; [apply exp_pos | exact HX_gt]. }
    exists X; split; [exact HX1 | lra].
  - intro K; set (S_gap := (Zfact (K + 2) + 2)%Z).
    assert (Hfac_pos : (2 <= Zfact (K + 2))%Z).
    { replace (K + 2)%nat with (S (S K)) by lia; cbn [Zfact].
      assert (Hfk : (1 <= Zfact K)%Z) by (clear; induction K as [| k IH]; cbn [Zfact]; [lia | pose proof (Nat2Z.is_nonneg k); nia]).
      nia. }
    exists S_gap; split; [unfold S_gap; lia | intros j Hj [Hgt Hrel]].
    set (d := (j + 2)%nat).
    assert (Hd1 : (1 <= d <= K + 2)%nat) by (unfold d; lia).
    assert (Hdiv1 : (Z.of_nat d | Zfact (K + 2))%Z) by (apply Zdivide_fact_le; exact Hd1).
    assert (Hdiv2 : (Z.of_nat d | Z.of_nat d)%Z) by (exists 1%Z; ring).
    assert (HdivS : (Z.of_nat d | S_gap + Z.of_nat j)%Z).
    { unfold S_gap; replace (Zfact (K + 2) + 2 + Z.of_nat j)%Z with (Zfact (K + 2) + Z.of_nat d)%Z by (unfold d; lia).
      apply Z.divide_add_r; assumption. }
    exact (Hrel (Z.of_nat d) ltac:(unfold d, S_gap; lia) HdivS).
  - intros A f_ind Hfi Hdiv B.
    assert (Hex_ge : forall C : nat, exists n : nat, (C <= n)%nat /\ A n).
    { intro C; destruct (classic (exists n : nat, (C <= n)%nat /\ A n)) as [Hex | Hnex]; [exact Hex | exfalso].
      assert (Hconst : forall N, (C <= N)%nat -> Rsum_nat_fn f_ind N = Rsum_nat_fn f_ind C).
      { intros N HN; induction N as [| k IH]; [assert (C = 0%nat) by lia; subst; reflexivity |].
        destruct (le_lt_dec C k) as [Hck | Hgt]; [| assert (C = S k) by lia; subst; reflexivity].
        cbn [Rsum_nat_fn]; rewrite (IH Hck).
        assert (Hna : ~ A k) by (intro Ha; apply Hnex; exists k; split; assumption).
        rewrite (proj2 (Hfi k) Hna); ring. }
      destruct (Hdiv (Rsum_nat_fn f_ind C + 1)) as [N HN].
      destruct (le_lt_dec C N) as [Hle | Hlt].
      - rewrite (Hconst N Hle) in HN; lra.
      - assert (Hnn : forall n, 0 <= f_ind n).
        { intro n; destruct (classic (A n)) as [Ha | Hna];
            [rewrite (proj1 (Hfi n) Ha); left; apply Rinv_0_lt_compat, lt_0_INR; lia | rewrite (proj2 (Hfi n) Hna); lra]. }
        assert (Hmono : forall m1 m2, (m1 <= m2)%nat -> Rsum_nat_fn f_ind m1 <= Rsum_nat_fn f_ind m2).
        { intros m1 m2 Hm; induction m2 as [| k IH]; [assert (m1 = 0%nat) by lia; subst; lra |].
          destruct (le_lt_dec m1 k) as [Hle1 | Hgt1]; [cbn [Rsum_nat_fn]; specialize (IH Hle1); pose proof (Hnn k); lra | assert (m1 = S k) by lia; subst; lra]. }
        pose proof (Hmono N C ltac:(lia)); lra. }
    destruct (Hex_ge B) as [a [HaB HAa]].
    destruct (Hex_ge (S a)) as [b [Hba HAb]].
    exists a, (b - a)%nat; repeat split; try lia;
      [exact HAa | replace (a + (b - a))%nat with b by lia; exact HAb].
Qed.
