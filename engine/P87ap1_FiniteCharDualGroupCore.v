(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap1_FiniteCharDualGroupCore.v — Subgroup Dual Extension & U_q Dual Group
    (P87 composed analysis series, strictly below P108/P117).

    Provides:
      - [cos_sin_add_mod_2pi]: phase angle addition modulo 2*PI
      - [subgroup_dual_extend]: inductive extension of a subgroup dual list [D]
      - [U_q_dual_group]: full dual character list on [U_q (Z.to_nat q)]

    Zero admits, zero custom axioms, zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra.
From SBP Require Import N05_ContinuousLine N13_SignedCFLine N13a_KuttakaSolverLine
                        N15_VonMangoldtLine N17_SiegelPigeonholeLine
                        N19_ResidueModLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet P87d_EtaZeroMirror
                        P87an1_ComplexPrimitiveCylCore P87ao1a_FiniteComplexSums
                        P87ao2a_TwistedThetaCore
                        P87ap1a_UnitSubgroupExt.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. DUAL CHARACTER LIST EXTENSION STEP & SUBGROUP EXHAUSTION               *)
(** ========================================================================= *)

Lemma cos_sin_add_mod_2pi : forall a b c d : R,
  cos a = cos c -> sin a = sin c -> cos b = cos d -> sin b = sin d ->
  cos (a + b) = cos (c + d) /\ sin (a + b) = sin (c + d).
Proof.
  intros a b c d Hac Has Hbc Hbs.
  rewrite !cos_plus, !sin_plus, Hac, Has, Hbc, Hbs. split; reflexivity.
Qed.

Theorem subgroup_dual_extend : forall q H D g,
  (1 < q)%Z -> is_subgroup q H -> is_sub_dual (Z.to_nat q) H D ->
  In g (U_q (Z.to_nat q)) -> ~ In g H ->
  exists H' D',
    is_subgroup q H' /\
    is_sub_dual (Z.to_nat q) H' D' /\
    (length H < length H')%nat.
Proof.
  intros q H D g Hq HH HD Hg Hnot.
  set (q_n := Z.to_nat q) in *.
  assert (Hq2 : (2 <= q_n)%nat) by (unfold q_n; lia).
  destruct (subgroup_min_order q H g Hq HH Hg Hnot) as [d [Hd [Hind Hmin]]].
  destruct (coset_ext_subgroup_spec q H g d Hq HH Hg Hd Hind Hmin)
    as [HH' [Hlen' [Hincl [Hg' Hfind]]]].
  fold q_n in Hlen', Hfind, HH', Hincl, Hg'.
  set (H' := coset_ext_list q_n H g d) in *.
  set (D' := flat_map (fun f => map (fun j => ext_char q_n q H g d j f) (seq 0 d)) D).
  exists H', D'.
  destruct HD as [HlenD [HcharsD HorthoD]].
  assert (HlenD' : length D' = length H').
  { unfold D'. rewrite Hlen', <- HlenD.
    assert (Hlen_fm : forall fs : list (nat -> R),
      length (flat_map (fun f => map (fun j => ext_char q_n q H g d j f) (seq 0 d)) fs) =
      (d * length fs)%nat).
    { clear. induction fs as [| f fs IH]; [simpl; lia |].
      cbn [flat_map length]. rewrite length_app, length_map, length_seq, IH. ring. }
    exact (Hlen_fm D). }
  assert (HcharsD' : forall f', In f' D' -> is_sub_char q_n H' f').
  { intros f' Hf'. unfold D' in Hf'. apply in_flat_map in Hf'.
    destruct Hf' as [f [Hf Hjf]]. apply in_map_iff in Hjf.
    destruct Hjf as [j [<- Hj]]. apply in_seq in Hj.
    pose proof (HcharsD f Hf) as [Hf1 Hfmul].
    split.
    - unfold ext_char.
      destruct HH as [_ [_ [H1H _]]].
      destruct (Hfind 1%nat 0%nat H1H ltac:(lia)) as [Hk1 Hh1].
      simpl (pow_q q_n g 0) in Hk1, Hh1.
      rewrite (mul_q_1_r q_n 1%nat Hq2 (U_q_one q_n Hq2)) in Hk1, Hh1.
      assert (Hk1' : find_coset_k q_n q H g d 1%nat = 0%nat) by exact Hk1.
      assert (Hh1' : mul_q q_n 1%nat (inv_q q (pow_q q_n g 0%nat)) = 1%nat) by exact Hh1.
      rewrite Hk1', Hh1'. simpl INR. rewrite Rmult_0_l, Rplus_0_r. exact Hf1.
    - intros x y Hx Hy.
      unfold H', coset_ext_list in Hx, Hy.
      apply in_flat_map in Hx; destruct Hx as [k1 [Hk1 Hxk1]]; apply in_seq in Hk1.
      apply in_map_iff in Hxk1; destruct Hxk1 as [h1 [<- Hh1]].
      apply in_flat_map in Hy; destruct Hy as [k2 [Hk2 Hyk2]]; apply in_seq in Hk2.
      apply in_map_iff in Hyk2; destruct Hyk2 as [h2 [<- Hh2]].
      destruct (Hfind h1 k1 Hh1 ltac:(lia)) as [Fk1 Fh1].
      destruct (Hfind h2 k2 Hh2 ltac:(lia)) as [Fk2 Fh2].
      set (alpha := (f (pow_q q_n g d) + 2 * PI * INR j) / INR d).
      assert (Hx_val : ext_char q_n q H g d j f (mul_q q_n h1 (pow_q q_n g k1)) = f h1 + INR k1 * alpha)
        by (unfold ext_char; rewrite Fk1, Fh1; reflexivity).
      assert (Hy_val : ext_char q_n q H g d j f (mul_q q_n h2 (pow_q q_n g k2)) = f h2 + INR k2 * alpha)
        by (unfold ext_char; rewrite Fk2, Fh2; reflexivity).
      rewrite Hx_val, Hy_val.
      pose proof (coset_mul_reassoc q_n h1 k1 h2 k2 g Hq2 Hg) as Hpow_mul.
      assert (Hd_pos : 0 < INR d) by (apply lt_0_INR; lia).
      destruct HH as [_ [_ [_ [HmulH _]]]].
      destruct (le_lt_dec d (k1 + k2)) as [Hge | Hlt].
      + set (h3 := mul_q q_n (mul_q q_n h1 h2) (pow_q q_n g d)).
        set (k3 := (k1 + k2 - d)%nat).
        assert (Hh3 : In h3 H) by (apply HmulH; [apply HmulH; assumption | exact Hind]).
        assert (Hprod_rw : mul_q q_n (mul_q q_n h1 (pow_q q_n g k1)) (mul_q q_n h2 (pow_q q_n g k2)) =
                           mul_q q_n h3 (pow_q q_n g k3)).
        { rewrite Hpow_mul. unfold h3, k3. symmetry.
          rewrite (mul_q_assoc q_n (mul_q q_n h1 h2) (pow_q q_n g d) (pow_q q_n g (k1 + k2 - d)) Hq2).
          rewrite <- (pow_q_add q_n g d (k1 + k2 - d) Hq2 Hg).
          replace (d + (k1 + k2 - d))%nat with (k1 + k2)%nat by lia; reflexivity. }
        rewrite Hprod_rw.
        destruct (Hfind h3 k3 Hh3 ltac:(unfold k3; lia)) as [Fk3 Fh3].
        assert (Hxy_val : ext_char q_n q H g d j f (mul_q q_n h3 (pow_q q_n g k3)) = f h3 + INR k3 * alpha)
          by (unfold ext_char; rewrite Fk3, Fh3; reflexivity).
        rewrite Hxy_val.
        destruct (Hfmul (mul_q q_n h1 h2) (pow_q q_n g d) (HmulH _ _ Hh1 Hh2) Hind) as [Hc1 Hs1].
        destruct (Hfmul h1 h2 Hh1 Hh2) as [Hc2 Hs2].
        assert (Hfh3 : cos (f h3) = cos (f h1 + f h2 + f (pow_q q_n g d)) /\
                       sin (f h3) = sin (f h1 + f h2 + f (pow_q q_n g d))).
        { unfold h3; rewrite Hc1, Hs1; apply cos_sin_add_mod_2pi;
            [exact Hc2 | exact Hs2 | reflexivity | reflexivity]. }
        destruct (cos_sin_period_nat (f h3 + INR k3 * alpha) j) as [Hper_c Hper_s].
        rewrite <- Hper_c, <- Hper_s.
        replace (f h3 + INR k3 * alpha + INR j * (2 * PI))
          with (f h3 + (INR k3 * alpha + INR j * (2 * PI))) by ring.
        assert (Hk3_eq : INR k3 * alpha + INR j * (2 * PI) =
                         (INR k1 + INR k2) * alpha - f (pow_q q_n g d)).
        { unfold k3, alpha. rewrite minus_INR, plus_INR by lia. field; lra. }
        rewrite Hk3_eq.
        set (A := f h1 + f h2). set (B := f (pow_q q_n g d)).
        assert (HL : cos (f h3 + ((INR k1 + INR k2) * alpha - B)) = cos ((A + B) + ((INR k1 + INR k2) * alpha - B)) /\
                     sin (f h3 + ((INR k1 + INR k2) * alpha - B)) = sin ((A + B) + ((INR k1 + INR k2) * alpha - B)))
          by (apply cos_sin_add_mod_2pi; [exact (proj1 Hfh3) | exact (proj2 Hfh3) | reflexivity | reflexivity]).
        replace ((A + B) + ((INR k1 + INR k2) * alpha - B)) with (f h1 + INR k1 * alpha + (f h2 + INR k2 * alpha)) in HL
          by (unfold A, B; ring).
        exact HL.
      + rewrite Hpow_mul.
        destruct (Hfind (mul_q q_n h1 h2) (k1 + k2)%nat (HmulH _ _ Hh1 Hh2) Hlt) as [Fk3 Fh3].
        assert (Hxy_val : ext_char q_n q H g d j f (mul_q q_n (mul_q q_n h1 h2) (pow_q q_n g (k1 + k2))) =
                          f (mul_q q_n h1 h2) + INR (k1 + k2) * alpha)
          by (unfold ext_char; rewrite Fk3, Fh3; reflexivity).
        rewrite Hxy_val, plus_INR.
        replace (f (mul_q q_n h1 h2) + (INR k1 + INR k2) * alpha)
          with (f (mul_q q_n h1 h2) + (INR k1 * alpha + INR k2 * alpha)) by ring.
        replace (f h1 + INR k1 * alpha + (f h2 + INR k2 * alpha))
          with ((f h1 + f h2) + (INR k1 * alpha + INR k2 * alpha)) by ring.
        destruct (Hfmul h1 h2 Hh1 Hh2) as [Hc2 Hs2].
        apply cos_sin_add_mod_2pi; [exact Hc2 | exact Hs2 | reflexivity | reflexivity]. }
  assert (HorthoD' : forall x, In x H' ->
    c_sum_l (map (fun f' => (cos (f' x), sin (f' x))) D') =
    if Nat.eqb x 1%nat then (INR (length H'), 0) else c_zero).
  { intros x Hx. unfold H', coset_ext_list in Hx.
    apply in_flat_map in Hx; destruct Hx as [k [Hk Hxk]]; apply in_seq in Hk.
    apply in_map_iff in Hxk; destruct Hxk as [h [<- Hh]].
    destruct (Hfind h k Hh ltac:(lia)) as [Fk Fh].
    assert (Hval : forall f j,
      (cos (ext_char q_n q H g d j f (mul_q q_n h (pow_q q_n g k))),
       sin (ext_char q_n q H g d j f (mul_q q_n h (pow_q q_n g k)))) =
      c_mul (cos (f h + INR k * (f (pow_q q_n g d) / INR d)),
             sin (f h + INR k * (f (pow_q q_n g d) / INR d)))
            (e_q (Z.of_nat d) (Z.of_nat k * Z.of_nat j))).
    { intros f j. unfold ext_char. rewrite Fk, Fh.
      assert (Hd_pos : 0 < INR d) by (apply lt_0_INR; lia).
      replace (f h + INR k * ((f (pow_q q_n g d) + 2 * PI * INR j) / INR d))
        with ((f h + INR k * (f (pow_q q_n g d) / INR d)) +
              (2 * PI * IZR (Z.of_nat k * Z.of_nat j) / IZR (Z.of_nat d)))
        by (rewrite mult_IZR, <- !INR_IZR_INZ; field; lra).
      unfold e_q, c_mul; cbn [fst snd].
      set (A := f h + INR k * (f (pow_q q_n g d) / INR d)).
      set (B := 2 * PI * IZR (Z.of_nat k * Z.of_nat j) / IZR (Z.of_nat d)).
      rewrite (cos_plus A B), (sin_plus A B). f_equal; ring. }
    assert (Hmap_flat : forall {A B : Type} (F : A -> C) (G : B -> list A) (l : list B),
      c_sum_l (map F (flat_map G l)) =
      c_sum_l (map (fun b => c_sum_l (map F (G b))) l)).
    { clear. intros A B F G. induction l as [| b bs IH]; [reflexivity |].
      simpl. rewrite map_app, c_sum_l_app, IH. reflexivity. }
    unfold D'. rewrite Hmap_flat.
    transitivity
      (c_sum_l (map (fun f =>
        c_mul (cos (f h + INR k * (f (pow_q q_n g d) / INR d)),
               sin (f h + INR k * (f (pow_q q_n g d) / INR d)))
              (c_sum_l (map (fun j => e_q (Z.of_nat d) (Z.of_nat k * Z.of_nat j)) (seq 0 d)))) D)).
    { f_equal; apply map_ext; intros f.
      rewrite map_map, c_sum_l_scale_mul, map_map.
      f_equal; apply map_ext; intros j. apply Hval. }
    assert (Hseq_box : map (fun j => e_q (Z.of_nat d) (Z.of_nat k * Z.of_nat j)) (seq 0 d) =
                       map (fun a => e_q (Z.of_nat d) (Z.of_nat k * a)) (res_box (Z.of_nat d))).
    { unfold res_box. rewrite Nat2Z.id, map_map. reflexivity. }
    assert (Hbox_d : c_sum_l (map (fun j => e_q (Z.of_nat d) (Z.of_nat k * Z.of_nat j)) (seq 0 d)) =
                     if Nat.eqb k 0%nat then (INR d, 0) else c_zero).
    { rewrite Hseq_box, e_q_box_sum by lia.
      rewrite INR_IZR_INZ.
      destruct (Nat.eqb_spec k 0%nat) as [-> | Hknz].
      - change (Z.of_nat 0) with 0%Z. rewrite Z.mod_0_l by lia. reflexivity.
      - destruct (Z.eqb_spec (Z.of_nat k mod Z.of_nat d) 0%Z) as [Hz | Hnz]; [| reflexivity].
        rewrite Z.mod_small in Hz by lia. lia. }
    assert (Hk0_case :
      Nat.eqb (mul_q q_n h (pow_q q_n g k)) 1%nat = true -> k = 0%nat /\ h = 1%nat).
    { intros Heq1. apply Nat.eqb_eq in Heq1.
      pose proof (proj1 (proj2 (proj2 HH))) as H1H.
      assert (H1eq : 1%nat = mul_q q_n 1%nat (pow_q q_n g 0%nat))
        by (simpl; symmetry; apply mul_q_1_r; [exact Hq2 | apply U_q_one; exact Hq2]).
      rewrite H1eq in Heq1.
      destruct (coset_ext_unique q H g d h k 1%nat 0%nat Hq HH Hg Hmin Hh ltac:(lia) H1H ltac:(lia) Heq1)
        as [Hk0 Hh1]; split; assumption. }
    destruct (Nat.eqb_spec k 0%nat) as [-> | Hknz].
    - rewrite Hbox_d. simpl (Nat.eqb 0 0).
      simpl (pow_q q_n g 0). rewrite (mul_q_1_r q_n h Hq2 (proj1 (proj2 HH) h Hh)).
      assert (Hsum_d :
        c_sum_l (map (fun f => c_mul (cos (f h + INR 0 * (f (pow_q q_n g d) / INR d)),
                                      sin (f h + INR 0 * (f (pow_q q_n g d) / INR d)))
                                     (INR d, 0)) D) =
        c_scale (INR d) (c_sum_l (map (fun f => (cos (f h), sin (f h))) D))).
      { transitivity (c_sum_l (map (fun f => c_scale (INR d) (cos (f h), sin (f h))) D)).
        - f_equal; apply map_ext; intros f.
          simpl INR. replace (f h + 0 * (f (pow_q q_n g d) / INR d)) with (f h) by ring.
          unfold c_mul, c_scale; cbn [fst snd]; f_equal; ring.
        - exact (c_sum_l_scale (INR d) (fun f => (cos (f h), sin (f h))) D). }
      rewrite Hsum_d, (HorthoD h Hh).
      destruct (Nat.eqb_spec h 1%nat) as [-> | Hhne].
      + simpl (Nat.eqb 1 1). rewrite Hlen', mult_INR.
        unfold c_scale; cbn [fst snd]; f_equal; ring.
      + simpl (Nat.eqb h 1).
        unfold c_scale, c_zero; cbn [fst snd]; f_equal; ring.
    - rewrite Hbox_d. simpl (Nat.eqb k 0).
      assert (Hx_ne1 : Nat.eqb (mul_q q_n h (pow_q q_n g k)) 1%nat = false).
      { apply Nat.eqb_neq. intros Heq1.
        assert (Heq1b : Nat.eqb (mul_q q_n h (pow_q q_n g k)) 1%nat = true) by (apply Nat.eqb_eq; exact Heq1).
        destruct (Hk0_case Heq1b) as [Hk0 _]; contradiction. }
      rewrite Hx_ne1.
      assert (Hz_mul : forall a b : R, c_mul (a, b) c_zero = c_zero)
        by (intros a b; unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring).
      clear -Hknz Hz_mul. induction D as [| f fs IH]; [reflexivity |].
      simpl. rewrite Hz_mul, IH. unfold c_add, c_zero; cbn [fst snd]; f_equal; ring. }
  split; [exact HH' |].
  split; [split; [exact HlenD' | split; [exact HcharsD' | exact HorthoD']] |].
  rewrite Hlen'.
  pose proof (proj1 (proj2 (proj2 HH))) as H1H.
  assert (HposH : (1 <= length H)%nat) by (destruct H; [inversion H1H | simpl; lia]).
  nia.
Qed.

Theorem U_q_dual_group : forall q : Z,
  (1 < q)%Z ->
  exists D : list (nat -> R), is_sub_dual (Z.to_nat q) (U_q (Z.to_nat q)) D.
Proof.
  intros q Hq.
  set (q_n := Z.to_nat q).
  assert (Hq2 : (2 <= q_n)%nat) by (unfold q_n; lia).
  assert (Hind_step : forall n H D,
    is_subgroup q H -> is_sub_dual q_n H D ->
    (length (U_q q_n) - length H <= n)%nat ->
    exists D_full, is_sub_dual q_n (U_q q_n) D_full).
  { induction n as [| n IH]; intros H D HH HD Hgap.
    - assert (Hincl : incl H (U_q q_n)) by (intros x Hx; exact (proj1 (proj2 HH) x Hx)).
      assert (Hlen_le : (length H <= length (U_q q_n))%nat)
        by (apply NoDup_incl_length; [exact (proj1 HH) | exact Hincl]).
      assert (Hlen_eq : length H = length (U_q q_n)) by lia.
      assert (Hall : forall x, In x (U_q q_n) -> In x H).
      { intros x Hx.
        destruct (in_dec Nat.eq_dec x H) as [Hin | Hnin]; [exact Hin | exfalso].
        assert (Hincl' : incl (x :: H) (U_q q_n))
          by (intros y [-> | Hy]; [exact Hx | exact (Hincl y Hy)]).
        assert (Hnd' : NoDup (x :: H)) by (constructor; [exact Hnin | exact (proj1 HH)]).
        pose proof (NoDup_incl_length Hnd' Hincl') as Hge.
        simpl length in Hge; lia. }
      exists D. destruct HD as [HlenD [HcharsD HorthoD]].
      split; [exact (eq_trans HlenD Hlen_eq) |].
      split.
      + intros f0 Hf0. split; [exact (proj1 (HcharsD f0 Hf0)) |].
        intros x y Hx Hy. exact (proj2 (HcharsD f0 Hf0) x y (Hall x Hx) (Hall y Hy)).
      + intros x Hx. rewrite <- Hlen_eq. exact (HorthoD x (Hall x Hx)).
    - destruct (find (fun a => negb (mem_nat a H)) (U_q q_n)) as [g |] eqn:Efind.
      + pose proof (find_some _ _ Efind) as [Hg Hneg].
        apply Bool.negb_true_iff in Hneg.
        assert (Hnot : ~ In g H) by (intros Hin; apply mem_nat_iff in Hin; rewrite Hin in Hneg; discriminate).
        destruct (subgroup_dual_extend q H D g Hq HH HD Hg Hnot) as [H' [D' [HH' [HD' Hlt]]]].
        assert (Hincl' : incl H' (U_q q_n)) by (intros x Hx; exact (proj1 (proj2 HH') x Hx)).
        assert (Hlen_le' : (length H' <= length (U_q q_n))%nat)
          by (apply NoDup_incl_length; [exact (proj1 HH') | exact Hincl']).
        apply (IH H' D' HH' HD'); lia.
      + assert (Hall : forall x, In x (U_q q_n) -> In x H).
        { intros x Hx.
          destruct (mem_nat x H) eqn:Em; [apply mem_nat_iff; exact Em |].
          exfalso. pose proof (find_none _ _ Efind x Hx) as Hf.
          cbn beta in Hf. rewrite Em in Hf; discriminate. }
        assert (Hincl : incl H (U_q q_n)) by (intros x Hx; exact (proj1 (proj2 HH) x Hx)).
        assert (Hlen_eq : length H = length (U_q q_n))
          by (apply length_perm_nat; [exact (proj1 HH) | apply U_q_NoDup | intro x; split; [apply Hincl | apply Hall]]).
        exists D. destruct HD as [HlenD [HcharsD HorthoD]].
        split; [exact (eq_trans HlenD Hlen_eq) |].
        split.
        * intros f0 Hf0. split; [exact (proj1 (HcharsD f0 Hf0)) |].
          intros x y Hx Hy. exact (proj2 (HcharsD f0 Hf0) x y (Hall x Hx) (Hall y Hy)).
        * intros x Hx. rewrite <- Hlen_eq. exact (HorthoD x (Hall x Hx)). }
  assert (HH0 : is_subgroup q [1%nat]).
  { repeat split.
    - constructor; [intros Hin; inversion Hin | constructor].
    - intros x [<- | Hin]; [apply U_q_one; exact Hq2 | inversion Hin].
    - left; reflexivity.
    - intros x y [<- | Hx] [<- | Hy]; try contradiction.
      change (Z.to_nat q) with q_n.
      rewrite (mul_q_1_l q_n 1%nat Hq2 (U_q_one q_n Hq2)); left; reflexivity.
    - intros x [<- | Hx]; [| inversion Hx].
      assert (Hinv1 : inv_q q 1%nat = 1%nat).
      { destruct (inv_q_spec q 1%nat Hq (U_q_one q_n Hq2)) as [Hu Hm].
        fold q_n in Hu, Hm. rewrite (mul_q_1_l q_n (inv_q q 1%nat) Hq2 Hu) in Hm. exact Hm. }
      rewrite Hinv1; left; reflexivity. }
  assert (HD0 : is_sub_dual q_n [1%nat] [fun _ : nat => 0]).
  { split; [reflexivity | split].
    - intros f [<- | Hf]; [| inversion Hf].
      split; [rewrite cos_0, sin_0; split; reflexivity |].
      intros x y [<- | Hx] [<- | Hy]; try contradiction;
        rewrite Rplus_0_l, cos_0, sin_0; split; reflexivity.
    - intros x [<- | Hx]; [| inversion Hx].
      cbn [Nat.eqb map c_sum_l INR length]. unfold c_add, c_zero; cbn [fst snd]; rewrite cos_0, sin_0; f_equal; ring. }
  exact (Hind_step (length (U_q q_n) - length [1%nat])%nat [1%nat] [fun _ : nat => 0] HH0 HD0 ltac:(lia)).
Qed.
