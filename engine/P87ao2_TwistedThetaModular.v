(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ao2_TwistedThetaModular.v — Twisted Modular Transformation Laws
    for Even and Odd Primitive Dirichlet Characters
    (P87 composed analysis series, strictly below P108/P117).

    Re-exports [P87ao2a_TwistedThetaCore] and [P87ao2b_TwistedThetaBounds],
    and proves [theta0_modular] and [theta1_modular] via [P87b_PoissonTheta]
    and [P87ao1b_PrimitiveGaussSums].

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms,
    zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N11_GaussianLine
                        N15_VonMangoldtLine N19_ResidueModLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85h_PoissonPeriodize P85h1_HeatKernelC1
                        P87b_PoissonTheta P87ao1b_PrimitiveGaussSums.
From SBP Require Export P87ao2a_TwistedThetaCore P87ao2b_TwistedThetaBounds.
Import ListNotations.

Open Scope R_scope.

Lemma c_sum_from1_blocks_pos : forall (q : Z) (g : nat -> C) M,
  (1 < q)%Z -> (forall k, g (k * Z.to_nat q)%nat = c_zero) ->
  c_sum_from1 g (S M * Z.to_nat q)%nat =
  c_sum_l (map (fun m => c_sum_l (map (fun r => g (m * Z.to_nat q + Z.to_nat r)%nat) (res_box q)))
               (seq 0 (S M))).
Proof.
  intros q g M Hq Hper0. set (qn := Z.to_nat q).
  assert (Hqn_pos : (2 <= qn)%nat) by (unfold qn; lia).
  assert (Hblk : forall m,
    c_sum_l (map (fun j => g (S (m * qn) + j)%nat) (seq 0 qn)) =
    c_sum_l (map (fun r => g (m * qn + Z.to_nat r)%nat) (res_box q))).
  { intros m. destruct qn as [| qn'] eqn:Eqn; [lia |].
    assert (HL : c_sum_l (map (fun j => g (S (m * S qn') + j)%nat) (seq 0 (S qn'))) =
                 c_sum_l (map (fun j => g (m * S qn' + S j)%nat) (seq 0 qn'))).
    { rewrite seq_S, map_app, c_sum_l_app; cbn [map c_sum_l].
      rewrite Nat.add_0_l.
      replace (S (m * S qn') + qn')%nat with (S m * Z.to_nat q)%nat by lia.
      rewrite Hper0.
      assert (Heqz : forall z, c_add z (c_add c_zero c_zero) = z)
        by (intros [a b]; unfold c_add, c_zero; simpl; f_equal; ring).
      rewrite Heqz. f_equal. apply map_ext; intros j; f_equal; lia. }
    assert (HR : c_sum_l (map (fun r => g (m * S qn' + Z.to_nat r)%nat) (res_box q)) =
                 c_sum_l (map (fun j => g (m * S qn' + j)%nat) (seq 1 qn'))).
    { unfold res_box; change (Z.to_nat q) with qn; rewrite Eqn; rewrite map_map; cbn [seq map c_sum_l].
      replace (Z.to_nat (Z.of_nat 0)) with 0%nat by reflexivity.
      replace (m * S qn' + 0)%nat with (m * Z.to_nat q)%nat by (rewrite <- Eqn; unfold qn; lia).
      rewrite Hper0.
      assert (Hz0 : forall z, c_add c_zero z = z)
        by (intros [a b]; unfold c_add, c_zero; simpl; f_equal; ring).
      rewrite Hz0. f_equal. apply map_ext_in; intros j Hj.
      f_equal; apply in_seq in Hj; lia. }
    rewrite HL, HR.
    assert (Hsh : map (fun j => g (m * S qn' + j)%nat) (seq 1 qn') =
                  map (fun j => g (m * S qn' + S j)%nat) (seq 0 qn')).
    { rewrite <- seq_shift, map_map; reflexivity. }
    rewrite Hsh; reflexivity. }
  induction M as [| m IH].
  - cbn [seq map c_sum_l].
    replace (1 * qn)%nat with (0 + qn)%nat by lia.
    rewrite c_sum_from1_app.
    assert (Hc0 : c_sum_from1 g 0 = c_zero) by reflexivity.
    rewrite Hc0.
    assert (Hzl : forall l, c_add c_zero l = l)
      by (intros [a b]; unfold c_add, c_zero; simpl; f_equal; ring).
    assert (Hzr : forall a, c_add a c_zero = a)
      by (intros [a b]; unfold c_add, c_zero; simpl; f_equal; ring).
    rewrite Hzl, Hzr. exact (Hblk 0%nat).
  - replace (S (S m) * qn)%nat with (S m * qn + qn)%nat by lia.
    symmetry. rewrite seq_S, map_app, c_sum_l_app; cbn [map c_sum_l].
    rewrite Nat.add_0_l, c_sum_from1_app, IH.
    assert (Hzr : forall a, c_add a c_zero = a)
      by (intros [a b]; unfold c_add, c_zero; simpl; f_equal; ring).
    rewrite Hzr, Hblk; reflexivity.
Qed.

Lemma c_sum_from1_blocks_neg : forall (q : Z) (g : nat -> C) M,
  (1 < q)%Z ->
  c_sum_from1 g (M * Z.to_nat q)%nat =
  c_sum_l (map (fun m => c_sum_l (map (fun r => g (S m * Z.to_nat q - Z.to_nat r)%nat) (res_box q)))
               (seq 0 M)).
Proof.
  intros q g M Hq. set (qn := Z.to_nat q).
  induction M as [| m IH]; [reflexivity |].
  replace (S m * qn)%nat with (m * qn + qn)%nat by lia.
  rewrite c_sum_from1_app, IH, seq_S, map_app, c_sum_l_app; cbn [map c_sum_l].
  rewrite Nat.add_0_l.
  assert (Hz : forall a, c_add a c_zero = a)
    by (intros [a b]; unfold c_add, c_zero; simpl; f_equal; ring).
  rewrite Hz; f_equal.
  unfold res_box; change (Z.to_nat q) with qn; rewrite map_map.
  assert (Hrev : map (fun j => g (S m * qn - Z.to_nat (Z.of_nat j))%nat) (seq 0 qn) =
                 rev (map (fun j => g (S (m * qn) + j)%nat) (seq 0 qn))).
  { transitivity (map g (map (fun j => (S m * qn - Z.to_nat (Z.of_nat j))%nat) (seq 0 qn)));
      [rewrite map_map; reflexivity |].
    transitivity (map g (rev (map (fun j => (S (m * qn) + j)%nat) (seq 0 qn))));
      [| rewrite map_rev, map_map; reflexivity].
    f_equal.
    assert (Hseq_rev : forall a b, rev (seq a b) = map (fun k => a + b - 1 - k)%nat (seq 0 b)).
    { clear; intros a b; revert a; induction b as [| k IH]; intros a; [reflexivity |].
      rewrite seq_S, rev_app_distr; cbn [rev app seq map].
      f_equal; [lia | rewrite IH, <- seq_shift, map_map; apply map_ext; intros j; lia]. }
    assert (Hext_map : forall (f1 f2 : nat -> nat) l,
      (forall x, In x l -> f1 x = f2 x) -> map f1 l = map f2 l).
    { clear; intros f1 f2 l H; induction l as [| x xs IH]; simpl; [reflexivity |].
      rewrite H by (left; reflexivity); f_equal; apply IH; intros y Hy; apply H; right; exact Hy. }
    rewrite <- map_rev, Hseq_rev, map_map. apply Hext_map.
    intros j Hj; apply in_seq in Hj; rewrite Nat2Z.id; lia. }
  rewrite Hrev.
  assert (Hc_rev : forall l, c_sum_l (rev l) = c_sum_l l).
  { clear; induction l as [| x xs IH]; simpl; [reflexivity |].
    rewrite c_sum_l_app, IH; simpl.
    destruct x, (c_sum_l xs); unfold c_add, c_zero; simpl; f_equal; ring. }
  rewrite Hc_rev; reflexivity.
Qed.

Lemma phase_char_c_shift_q : forall q phi m z,
  is_phase_dirichlet_char q phi ->
  phase_char_c q phi (z + Z.of_nat m * q)%Z = phase_char_c q phi z /\
  phase_char_c q phi (Z.of_nat m * q - z)%Z = phase_char_c q phi (- z)%Z.
Proof.
  intros q phi m z Hc. pose proof (proj1 Hc) as Hq. split.
  - rewrite <- (phase_char_c_red q phi Hc (z + Z.of_nat m * q)%Z),
            <- (phase_char_c_red q phi Hc z).
    unfold res_red; rewrite Z.mod_add by lia; reflexivity.
  - rewrite <- (phase_char_c_red q phi Hc (Z.of_nat m * q - z)%Z),
            <- (phase_char_c_red q phi Hc (- z)%Z).
    unfold res_red; replace (Z.of_nat m * q - z)%Z with (- z + Z.of_nat m * q)%Z by ring;
      rewrite Z.mod_add by lia; reflexivity.
Qed.

Lemma c_scale_Rsum_pair : forall (f0 : nat -> R * R) n z,
  c_scale (Rsum_nat (fun k => fst (f0 k) + snd (f0 k)) n) z =
  c_add (c_sum_l (map (fun k => c_scale (fst (f0 k)) z) (seq 0 n)))
        (c_sum_l (map (fun k => c_scale (snd (f0 k)) z) (seq 0 n))).
Proof.
  intros f0 n z; induction n as [| k IH].
  - simpl. destruct z; unfold c_scale, c_add, c_zero; simpl; f_equal; ring.
  - cbn [Rsum_nat]; rewrite seq_S, !map_app, !c_sum_l_app; simpl.
    assert (HscR : forall a b, c_scale (a + b) z = c_add (c_scale a z) (c_scale b z))
      by (intros a b; destruct z; unfold c_scale, c_add; simpl; f_equal; ring).
    rewrite !HscR, IH.
    destruct (c_sum_l (map (fun j => c_scale (fst (f0 j)) z) (seq 0 k))),
             (c_sum_l (map (fun j => c_scale (snd (f0 j)) z) (seq 0 k))),
             (c_scale (fst (f0 k)) z), (c_scale (snd (f0 k)) z);
      unfold c_add; simpl; f_equal; ring.
Qed.

Theorem theta0_modular : forall q phi t,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  phase_char_re q phi (- 1)%Z = 1 -> 0 < t ->
  theta0_val q phi t =
    c_scale (/ sqrt t) (c_mul (eps0_chi q phi) (theta0_val q (fun n => - phi n) (/ t))).
Proof.
  intros q phi t Hq Hprim Heven Ht.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  assert (Hqt : 0 < IZR q * t) by nra.
  assert (Hinvt : 0 < / t) by (apply Rinv_0_lt_compat; exact Ht).
  set (qn := Z.to_nat q).
  assert (Hqn_eq : Z.of_nat qn = q) by (unfold qn; lia).
  assert (Hqn_pos : (2 <= qn)%nat) by (unfold qn; lia).
  set (S_LHS := c_sum_l (map (fun r => c_scale (F_heat (IZR q * t) Hqt (IZR r / IZR q))
                                               (phase_char_c q phi r)) (res_box q))).
  assert (HLHS_seq : c_lim (fun M => c_add (theta0_partial q phi t (S M * qn))
                                           (theta0_partial q phi t (M * qn))) S_LHS).
  { apply c_lim_ext with
      (u := fun M => c_sum_l (map (fun r => c_scale (gauss_shift_partial (IZR q * t) (IZR r / IZR q) M)
                                                     (phase_char_c q phi r)) (res_box q))).
    - intros M.
      assert (Hsplit : forall r, In r (res_box q) ->
        c_scale (gauss_shift_partial (IZR q * t) (IZR r / IZR q) M) (phase_char_c q phi r) =
        c_add (c_sum_l (map (fun m => c_scale (gauss_kernel (t / IZR q) (INR (m * qn + Z.to_nat r)))
                                              (phase_char_c q phi (Z.of_nat (m * qn + Z.to_nat r)))) (seq 0 (S M))))
              (c_sum_l (map (fun m => c_scale (gauss_kernel (t / IZR q) (INR (S m * qn - Z.to_nat r)))
                                              (phase_char_c q phi (Z.of_nat (S m * qn - Z.to_nat r)))) (seq 0 M)))).
      { intros r Hr.
        assert (Hr_rng : (0 <= r < q)%Z)
          by (unfold res_box in Hr; apply in_map_iff in Hr; destruct Hr as [nr [<- Hnr]]; apply in_seq in Hnr; lia).
        assert (Hplus : forall m,
          c_scale (gauss_kernel (IZR q * t) (IZR r / IZR q + INR m)) (phase_char_c q phi r) =
          c_scale (gauss_kernel (t / IZR q) (INR (m * qn + Z.to_nat r)))
                  (phase_char_c q phi (Z.of_nat (m * qn + Z.to_nat r)))).
        { intros m. replace (Z.of_nat (m * qn + Z.to_nat r)) with (r + Z.of_nat m * q)%Z by lia.
          rewrite (proj1 (phase_char_c_shift_q q phi m r (proj1 Hprim))).
          f_equal. unfold gauss_kernel. f_equal.
          rewrite plus_INR, mult_INR.
          replace (INR qn) with (IZR q) by (rewrite INR_IZR_INZ, Hqn_eq; reflexivity).
          replace (INR (Z.to_nat r)) with (IZR r) by (rewrite INR_IZR_INZ, Z2Nat.id by lia; reflexivity).
          field; lra. }
        assert (Hminus : forall m,
          c_scale (gauss_kernel (IZR q * t) (IZR r / IZR q - INR (S m))) (phase_char_c q phi r) =
          c_scale (gauss_kernel (t / IZR q) (INR (S m * qn - Z.to_nat r)))
                  (phase_char_c q phi (Z.of_nat (S m * qn - Z.to_nat r)))).
        { intros m. replace (Z.of_nat (S m * qn - Z.to_nat r)) with (Z.of_nat (S m) * q - r)%Z by lia.
          rewrite (proj2 (phase_char_c_shift_q q phi (S m) r (proj1 Hprim))),
                  (phase_char_c_neg q phi Hq Hprim r), Heven.
          replace (c_scale 1 (phase_char_c q phi r)) with (phase_char_c q phi r)
            by (destruct (phase_char_c q phi r); unfold c_scale; simpl; f_equal; ring).
          f_equal. unfold gauss_kernel. f_equal.
          rewrite minus_INR, mult_INR by lia.
          replace (INR qn) with (IZR q) by (rewrite INR_IZR_INZ, Hqn_eq; reflexivity).
          replace (INR (Z.to_nat r)) with (IZR r) by (rewrite INR_IZR_INZ, Z2Nat.id by lia; reflexivity).
          field; lra. }
        unfold gauss_shift_partial.
        replace (c_scale (gauss_kernel (IZR q * t) (IZR r / IZR q) + Rsum_nat (fun k => gauss_kernel (IZR q * t) (IZR r / IZR q + INR (S k)) + gauss_kernel (IZR q * t) (IZR r / IZR q - INR (S k))) M) (phase_char_c q phi r))
          with (c_add (c_scale (gauss_kernel (IZR q * t) (IZR r / IZR q)) (phase_char_c q phi r))
                      (c_scale (Rsum_nat (fun k => gauss_kernel (IZR q * t) (IZR r / IZR q + INR (S k)) + gauss_kernel (IZR q * t) (IZR r / IZR q - INR (S k))) M) (phase_char_c q phi r)))
          by (destruct (phase_char_c q phi r); unfold c_scale, c_add; simpl; f_equal; ring).
        rewrite (c_scale_Rsum_pair (fun k => (gauss_kernel (IZR q * t) (IZR r / IZR q + INR (S k)),
                                              gauss_kernel (IZR q * t) (IZR r / IZR q - INR (S k)))) M);
          cbn [fst snd].
        assert (Hp0 : c_sum_l (map (fun m => c_scale (gauss_kernel (t / IZR q) (INR (m * qn + Z.to_nat r)))
                                                    (phase_char_c q phi (Z.of_nat (m * qn + Z.to_nat r)))) (seq 0 (S M))) =
                      c_add (c_scale (gauss_kernel (IZR q * t) (IZR r / IZR q)) (phase_char_c q phi r))
                            (c_sum_l (map (fun k => c_scale (gauss_kernel (IZR q * t) (IZR r / IZR q + INR (S k)))
                                                            (phase_char_c q phi r)) (seq 0 M)))).
        { cbn [seq map c_sum_l]. f_equal.
          - specialize (Hplus 0%nat); cbn [Nat.mul Nat.add] in Hplus.
            replace (IZR r / IZR q + INR 0) with (IZR r / IZR q) in Hplus by (cbn [INR]; ring).
            symmetry; exact Hplus.
          - clear - Hplus; induction M as [| k IH]; [reflexivity |].
            rewrite !seq_S, !map_app, !c_sum_l_app; cbn [map c_sum_l]; rewrite !Nat.add_0_l, IH, Hplus; reflexivity. }
        assert (Hm_eq : c_sum_l (map (fun m => c_scale (gauss_kernel (t / IZR q) (INR (S m * qn - Z.to_nat r)))
                                                       (phase_char_c q phi (Z.of_nat (S m * qn - Z.to_nat r)))) (seq 0 M)) =
                        c_sum_l (map (fun k => c_scale (gauss_kernel (IZR q * t) (IZR r / IZR q - INR (S k)))
                                                       (phase_char_c q phi r)) (seq 0 M)))
          by (f_equal; apply map_ext; intros m; symmetry; apply Hminus).
        rewrite Hp0, Hm_eq.
        destruct (c_scale (gauss_kernel (IZR q * t) (IZR r / IZR q)) (phase_char_c q phi r)),
                 (c_sum_l (map (fun k => c_scale (gauss_kernel (IZR q * t) (IZR r / IZR q + INR (S k))) (phase_char_c q phi r)) (seq 0 M))),
                 (c_sum_l (map (fun k => c_scale (gauss_kernel (IZR q * t) (IZR r / IZR q - INR (S k))) (phase_char_c q phi r)) (seq 0 M)));
          unfold c_add; simpl; f_equal; ring. }
      transitivity (c_sum_l (map (fun r =>
        c_add (c_sum_l (map (fun m => c_scale (gauss_kernel (t / IZR q) (INR (m * qn + Z.to_nat r)))
                                              (phase_char_c q phi (Z.of_nat (m * qn + Z.to_nat r)))) (seq 0 (S M))))
              (c_sum_l (map (fun m => c_scale (gauss_kernel (t / IZR q) (INR (S m * qn - Z.to_nat r)))
                                              (phase_char_c q phi (Z.of_nat (S m * qn - Z.to_nat r)))) (seq 0 M)))) (res_box q)));
        [f_equal; apply map_ext_in; intros r Hr; apply Hsplit; exact Hr |].
      rewrite c_sum_l_add_ext. f_equal; rewrite c_sum_l_swap.
      * symmetry; apply c_sum_from1_blocks_pos; [exact Hq |].
        intros k; replace (Z.of_nat (k * Z.to_nat q)) with (Z.of_nat k * q)%Z by lia.
        rewrite <- (phase_char_c_red q phi (proj1 Hprim) (Z.of_nat k * q)%Z).
        unfold res_red; rewrite Z_mod_mult.
        unfold phase_char_c, phase_char_re, phase_char_im; rewrite Z.gcd_0_l, Z.abs_eq by lia.
        destruct (Z.eqb_spec q 1%Z); [lia | unfold c_scale, c_zero; simpl; f_equal; ring].
      * symmetry; apply c_sum_from1_blocks_neg; exact Hq.
    - apply c_lim_list_sum; intros r _.
      apply c_lim_scale_R_by_C, F_heat_spec. }
  assert (HLHS_eq : S_LHS = c_scale 2 (theta0_val q phi t)).
  { assert (Hsubseq : c_lim (fun M => c_add (theta0_partial q phi t (S M * qn))
                                            (theta0_partial q phi t (M * qn)))
                            (c_add (theta0_val q phi t) (theta0_val q phi t))).
    { destruct (theta0_val_spec q phi t Hq Ht) as [Hr0 Hi0].
      apply c_lim_add; split; intros eps Heps;
        [destruct (Hr0 eps Heps) as [N HN]; exists N; intros M HM; apply HN; nia
        | destruct (Hi0 eps Heps) as [N HN]; exists N; intros M HM; apply HN; nia
        | destruct (Hr0 eps Heps) as [N HN]; exists N; intros M HM; apply HN; nia
        | destruct (Hi0 eps Heps) as [N HN]; exists N; intros M HM; apply HN; nia]. }
    pose proof (c_lim_unique _ _ _ HLHS_seq Hsubseq) as Heq.
    rewrite Heq; destruct (theta0_val q phi t); unfold c_add, c_scale; simpl; f_equal; ring. }
  assert (HRHS_eq : S_LHS = c_scale (2 / sqrt (IZR q * t))
                                     (c_mul (tau_chi q phi) (theta0_val q (fun n => - phi n) (/ t)))).
  { apply (c_lim_unique (fun K => c_sum_l (map (fun r =>
      c_scale (/ sqrt (IZR q * t) * (1 + 2 * Rsum_nat (fun k =>
        cos (2 * PI * INR (S k) * (IZR r / IZR q)) * gauss_kernel (/ (IZR q * t)) (INR (S k))) K))
        (phase_char_c q phi r)) (res_box q)))).
    - apply c_lim_list_sum; intros r _.
      apply c_lim_scale_R_by_C, shifted_poisson_even.
    - apply c_lim_ext with
        (u := fun K => c_scale (2 / sqrt (IZR q * t))
                               (c_mul (tau_chi q phi) (theta0_partial q (fun n => - phi n) (/ t) K))).
      + intros K.
        assert (Hper0 : c_sum_l (map (phase_char_c q phi) (res_box q)) = c_zero).
        { destruct (nonprincipal_phase_period_sum_zero q phi (primitive_gt1_is_nonprincipal q phi Hq Hprim)) as [Hr Hi].
          rewrite c_sum_l_components; unfold phase_char_c; rewrite !map_map; cbn [fst snd];
            unfold c_zero; f_equal; assumption. }
        assert (Hk_sum : forall k,
          c_sum_l (map (fun r => c_scale (2 * cos (2 * PI * INR k * (IZR r / IZR q))) (phase_char_c q phi r)) (res_box q)) =
          c_scale 2 (c_mul (tau_chi q phi) (phase_char_c q (fun n => - phi n) (Z.of_nat k)))).
        { intros k.
          assert (Hterm_eq : forall r,
            c_scale (2 * cos (2 * PI * INR k * (IZR r / IZR q))) (phase_char_c q phi r) =
            c_add (c_mul (phase_char_c q phi r) (e_q q (Z.of_nat k * r)))
                  (c_mul (phase_char_c q phi r) (e_q q (- Z.of_nat k * r)))).
          { intros r. unfold e_q, c_scale, c_mul, c_add; cbn [fst snd].
            rewrite !mult_IZR, opp_IZR, <- INR_IZR_INZ.
            replace (2 * PI * (- INR k * IZR r) / IZR q) with (- (2 * PI * INR k * (IZR r / IZR q))) by (unfold Rdiv; ring).
            replace (2 * PI * (INR k * IZR r) / IZR q) with (2 * PI * INR k * (IZR r / IZR q)) by (unfold Rdiv; ring).
            rewrite cos_neg, sin_neg; destruct (phase_char_c q phi r); cbn [fst snd]; f_equal; ring. }
          transitivity (c_sum_l (map (fun r =>
            c_add (c_mul (phase_char_c q phi r) (e_q q (Z.of_nat k * r)))
                  (c_mul (phase_char_c q phi r) (e_q q (- Z.of_nat k * r)))) (res_box q)));
            [f_equal; apply map_ext; exact Hterm_eq |].
          rewrite c_sum_l_add_ext.
          change (c_sum_l (map (fun r => c_mul (phase_char_c q phi r) (e_q q (Z.of_nat k * r))) (res_box q)))
            with (gauss_sum q phi (Z.of_nat k)).
          change (c_sum_l (map (fun r => c_mul (phase_char_c q phi r) (e_q q (- Z.of_nat k * r))) (res_box q)))
            with (gauss_sum q phi (- Z.of_nat k)).
          rewrite !gauss_sum_separates, phase_char_c_neg, Heven, phase_char_c_conj by assumption.
          destruct (tau_chi q phi), (phase_char_c q phi (Z.of_nat k));
            unfold c_conj, c_scale, c_mul, c_add; simpl; f_equal; ring. }
        assert (Hsum_K :
          c_sum_l (map (fun r => c_scale (/ sqrt (IZR q * t) * (1 + 2 * Rsum_nat (fun k =>
            cos (2 * PI * INR (S k) * (IZR r / IZR q)) * gauss_kernel (/ (IZR q * t)) (INR (S k))) K))
            (phase_char_c q phi r)) (res_box q)) =
          c_scale (/ sqrt (IZR q * t))
            (c_add (c_sum_l (map (phase_char_c q phi) (res_box q)))
                   (c_sum_l (map (fun k => c_scale (gauss_kernel (/ (IZR q * t)) (INR (S k)))
                     (c_sum_l (map (fun r => c_scale (2 * cos (2 * PI * INR (S k) * (IZR r / IZR q))) (phase_char_c q phi r)) (res_box q))))
                     (seq 0 K))))).
        { induction K as [| k IHK].
          - simpl. rewrite c_sum_l_scale, Rmult_0_r, Rplus_0_r, Rmult_1_r.
            destruct (c_sum_l (map (phase_char_c q phi) (res_box q))); unfold c_scale, c_add, c_zero; simpl; f_equal; ring.
          - assert (Hstep : forall r,
              c_scale (/ sqrt (IZR q * t) * (1 + 2 * Rsum_nat (fun j => cos (2 * PI * INR (S j) * (IZR r / IZR q)) * gauss_kernel (/ (IZR q * t)) (INR (S j))) (S k))) (phase_char_c q phi r) =
              c_add (c_scale (/ sqrt (IZR q * t) * (1 + 2 * Rsum_nat (fun j => cos (2 * PI * INR (S j) * (IZR r / IZR q)) * gauss_kernel (/ (IZR q * t)) (INR (S j))) k)) (phase_char_c q phi r))
                    (c_scale (/ sqrt (IZR q * t)) (c_scale (gauss_kernel (/ (IZR q * t)) (INR (S k))) (c_scale (2 * cos (2 * PI * INR (S k) * (IZR r / IZR q))) (phase_char_c q phi r))))).
            { intros r; cbn [Rsum_nat]; destruct (phase_char_c q phi r); unfold c_scale, c_add; simpl; f_equal; ring. }
            transitivity (c_sum_l (map (fun r =>
              c_add (c_scale (/ sqrt (IZR q * t) * (1 + 2 * Rsum_nat (fun j => cos (2 * PI * INR (S j) * (IZR r / IZR q)) * gauss_kernel (/ (IZR q * t)) (INR (S j))) k)) (phase_char_c q phi r))
                    (c_scale (/ sqrt (IZR q * t)) (c_scale (gauss_kernel (/ (IZR q * t)) (INR (S k))) (c_scale (2 * cos (2 * PI * INR (S k) * (IZR r / IZR q))) (phase_char_c q phi r))))) (res_box q)));
              [f_equal; apply map_ext; exact Hstep |].
            rewrite c_sum_l_add_ext, IHK, seq_S, map_app, c_sum_l_app; simpl.
            rewrite !c_sum_l_scale, !c_scale_add.
            destruct (c_sum_l (map (phase_char_c q phi) (res_box q))),
                     (c_sum_l (map (fun j => c_scale (gauss_kernel (/ (IZR q * t)) (INR (S j)))
                       (c_sum_l (map (fun r => c_scale (2 * cos (2 * PI * INR (S j) * (IZR r / IZR q))) (phase_char_c q phi r)) (res_box q)))) (seq 0 k))),
                     (c_scale (gauss_kernel (/ (IZR q * t)) (INR (S k)))
                       (c_sum_l (map (fun r => c_scale (2 * cos (2 * PI * INR (S k) * (IZR r / IZR q))) (phase_char_c q phi r)) (res_box q))));
              unfold c_scale, c_add, c_zero; simpl; f_equal; ring. }
        rewrite Hsum_K, Hper0.
        replace (c_add c_zero
          (c_sum_l (map (fun k => c_scale (gauss_kernel (/ (IZR q * t)) (INR (S k)))
            (c_sum_l (map (fun r => c_scale (2 * cos (2 * PI * INR (S k) * (IZR r / IZR q))) (phase_char_c q phi r)) (res_box q)))) (seq 0 K))))
          with (c_sum_l (map (fun k => c_scale (gauss_kernel (/ (IZR q * t)) (INR (S k)))
            (c_sum_l (map (fun r => c_scale (2 * cos (2 * PI * INR (S k) * (IZR r / IZR q))) (phase_char_c q phi r)) (res_box q)))) (seq 0 K)))
          by (set (zz := c_sum_l (map (fun k => c_scale (gauss_kernel (/ (IZR q * t)) (INR (S k)))
                (c_sum_l (map (fun r => c_scale (2 * cos (2 * PI * INR (S k) * (IZR r / IZR q))) (phase_char_c q phi r)) (res_box q)))) (seq 0 K)));
              destruct zz; unfold c_add, c_zero; simpl; f_equal; ring).
        assert (Hbody :
          c_sum_l (map (fun k => c_scale (gauss_kernel (/ (IZR q * t)) (INR (S k)))
            (c_sum_l (map (fun r => c_scale (2 * cos (2 * PI * INR (S k) * (IZR r / IZR q))) (phase_char_c q phi r)) (res_box q)))) (seq 0 K)) =
          c_scale 2 (c_mul (tau_chi q phi) (theta0_partial q (fun n => - phi n) (/ t) K))).
        { clear - Hk_sum HqR Ht. induction K as [| k IH]; [simpl; destruct (tau_chi q phi); unfold c_scale, c_mul, c_zero; simpl; f_equal; ring |].
          rewrite seq_S, map_app, c_sum_l_app; cbn [map c_sum_l].
          rewrite Nat.add_0_l, IH, (Hk_sum (S k)).
          assert (Hg : gauss_kernel (/ (IZR q * t)) (INR (S k)) = gauss_kernel (/ t / IZR q) (INR (S k)))
            by (unfold gauss_kernel; f_equal; field; lra).
          rewrite Hg; unfold theta0_partial, c_sum_from1; cbn [c_sum].
          destruct (tau_chi q phi),
                   (c_sum (fun n => c_scale (gauss_kernel (/ t / IZR q) (INR (S n))) (phase_char_c q (fun n0 => - phi n0) (Z.of_nat (S n)))) k),
                   (phase_char_c q (fun n => - phi n) (Z.of_nat (S k)));
            unfold c_scale, c_mul, c_add, c_zero; simpl; f_equal; ring. }
        rewrite Hbody, c_scale_scale. f_equal; field; pose proof (sqrt_lt_R0 (IZR q * t) Hqt); lra.
      + apply c_lim_scale, c_lim_mul_l, theta0_val_spec; [exact Hq | exact Hinvt]. }
  rewrite HLHS_eq in HRHS_eq.
  unfold eps0_chi.
  assert (Hsq_eq : / sqrt (IZR q * t) = / sqrt t * / sqrt (IZR q)).
  { rewrite sqrt_mult by lra. field; split; apply Rgt_not_eq, sqrt_lt_R0; (exact Ht || exact HqR). }
  replace (c_scale (/ sqrt t) (c_mul (c_scale (/ sqrt (IZR q)) (tau_chi q phi)) (theta0_val q (fun n => - phi n) (/ t))))
    with (c_scale (/ sqrt (IZR q * t)) (c_mul (tau_chi q phi) (theta0_val q (fun n => - phi n) (/ t))))
    by (rewrite Hsq_eq; destruct (tau_chi q phi), (theta0_val q (fun n => - phi n) (/ t)); unfold c_scale, c_mul; simpl; f_equal; ring).
  destruct (theta0_val q phi t), (c_mul (tau_chi q phi) (theta0_val q (fun n => - phi n) (/ t)));
    unfold c_scale in *; cbn [fst snd] in *; injection HRHS_eq as H1 H2; f_equal;
    unfold Rdiv in H1, H2; lra.
Qed.

Theorem theta1_modular : forall q phi t,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  phase_char_re q phi (- 1)%Z = - 1 -> 0 < t ->
  theta1_val q phi t =
    c_scale (/ (t * sqrt t)) (c_mul (eps1_chi q phi) (theta1_val q (fun n => - phi n) (/ t))).
Proof.
  intros q phi t Hq Hprim Hodd Ht.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  assert (Hqt : 0 < IZR q * t) by nra.
  assert (Hinvt : 0 < / t) by (apply Rinv_0_lt_compat; exact Ht).
  set (qn := Z.to_nat q).
  assert (Hqn_eq : Z.of_nat qn = q) by (unfold qn; lia).
  assert (Hqn_pos : (2 <= qn)%nat) by (unfold qn; lia).
  set (S_LHS := c_sum_l (map (fun r => c_scale (F_heat_d1 (IZR q * t) Hqt (IZR r / IZR q))
                                               (phase_char_c q phi r)) (res_box q))).
  assert (Hr_abs : forall r, In r (res_box q) -> Rabs (IZR r / IZR q) < 1).
  { intros r Hr. unfold res_box in Hr; apply in_map_iff in Hr; destruct Hr as [nr [<- Hnr]]; apply in_seq in Hnr.
    pose proof (IZR_le 0 (Z.of_nat nr) ltac:(lia)); pose proof (IZR_lt (Z.of_nat nr) q ltac:(lia)).
    rewrite Rabs_pos_eq by (unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; exact HqR]).
    apply Rmult_lt_reg_r with (IZR q); [exact HqR |].
    replace (IZR (Z.of_nat nr) / IZR q * IZR q) with (IZR (Z.of_nat nr)) by (field; lra). lra. }
  assert (HLHS_seq : c_lim (fun M => c_scale (- 2 * PI * t)
                                      (c_add (theta1_partial q phi t (S M * qn))
                                             (theta1_partial q phi t (M * qn)))) S_LHS).
  { apply c_lim_ext with
      (u := fun M => c_sum_l (map (fun r => c_scale (gauss_shift_d1_partial (IZR q * t) (IZR r / IZR q) M)
                                                     (phase_char_c q phi r)) (res_box q))).
    - intros M.
      assert (Hsplit : forall r, In r (res_box q) ->
        c_scale (gauss_shift_d1_partial (IZR q * t) (IZR r / IZR q) M) (phase_char_c q phi r) =
        c_scale (- 2 * PI * t)
          (c_add (c_sum_l (map (fun m => c_scale (INR (m * qn + Z.to_nat r) * gauss_kernel (t / IZR q) (INR (m * qn + Z.to_nat r)))
                                                (phase_char_c q phi (Z.of_nat (m * qn + Z.to_nat r)))) (seq 0 (S M))))
                 (c_sum_l (map (fun m => c_scale (INR (S m * qn - Z.to_nat r) * gauss_kernel (t / IZR q) (INR (S m * qn - Z.to_nat r)))
                                                (phase_char_c q phi (Z.of_nat (S m * qn - Z.to_nat r)))) (seq 0 M))))).
      { intros r Hr.
        assert (Hr_rng : (0 <= r < q)%Z)
          by (unfold res_box in Hr; apply in_map_iff in Hr; destruct Hr as [nr [<- Hnr]]; apply in_seq in Hnr; lia).
        assert (Hplus : forall m,
          c_scale (gd1 (IZR q * t) (IZR r / IZR q + INR m)) (phase_char_c q phi r) =
          c_scale (- 2 * PI * t)
            (c_scale (INR (m * qn + Z.to_nat r) * gauss_kernel (t / IZR q) (INR (m * qn + Z.to_nat r)))
                     (phase_char_c q phi (Z.of_nat (m * qn + Z.to_nat r))))).
        { intros m. replace (Z.of_nat (m * qn + Z.to_nat r)) with (r + Z.of_nat m * q)%Z by lia.
          rewrite (proj1 (phase_char_c_shift_q q phi m r (proj1 Hprim))), c_scale_scale.
          f_equal. unfold gd1, gauss_kernel.
          rewrite plus_INR, mult_INR.
          replace (INR qn) with (IZR q) by (rewrite INR_IZR_INZ, Hqn_eq; reflexivity).
          replace (INR (Z.to_nat r)) with (IZR r) by (rewrite INR_IZR_INZ, Z2Nat.id by lia; reflexivity).
          assert (He : - PI * (IZR q * t) * (IZR r / IZR q + INR m) * (IZR r / IZR q + INR m) =
                       - PI * (t / IZR q) * (INR m * IZR q + IZR r) * (INR m * IZR q + IZR r)) by (field; lra).
          rewrite He; field; lra. }
        assert (Hminus : forall m,
          c_scale (gd1 (IZR q * t) (IZR r / IZR q - INR (S m))) (phase_char_c q phi r) =
          c_scale (- 2 * PI * t)
            (c_scale (INR (S m * qn - Z.to_nat r) * gauss_kernel (t / IZR q) (INR (S m * qn - Z.to_nat r)))
                     (phase_char_c q phi (Z.of_nat (S m * qn - Z.to_nat r))))).
        { intros m. replace (Z.of_nat (S m * qn - Z.to_nat r)) with (Z.of_nat (S m) * q - r)%Z by lia.
          rewrite (proj2 (phase_char_c_shift_q q phi (S m) r (proj1 Hprim))),
                  (phase_char_c_neg q phi Hq Hprim r), Hodd, !c_scale_scale.
          f_equal. unfold gd1, gauss_kernel.
          rewrite minus_INR, mult_INR by lia.
          replace (INR qn) with (IZR q) by (rewrite INR_IZR_INZ, Hqn_eq; reflexivity).
          replace (INR (Z.to_nat r)) with (IZR r) by (rewrite INR_IZR_INZ, Z2Nat.id by lia; reflexivity).
          assert (He : - PI * (IZR q * t) * (IZR r / IZR q - INR (S m)) * (IZR r / IZR q - INR (S m)) =
                       - PI * (t / IZR q) * (INR (S m) * IZR q - IZR r) * (INR (S m) * IZR q - IZR r)) by (field; lra).
          rewrite He; field; lra. }
        unfold gauss_shift_d1_partial.
        replace (c_scale (gd1 (IZR q * t) (IZR r / IZR q) + Rsum_nat (fun k => gd1 (IZR q * t) (IZR r / IZR q + INR (S k)) + gd1 (IZR q * t) (IZR r / IZR q - INR (S k))) M) (phase_char_c q phi r))
          with (c_add (c_scale (gd1 (IZR q * t) (IZR r / IZR q)) (phase_char_c q phi r))
                      (c_scale (Rsum_nat (fun k => gd1 (IZR q * t) (IZR r / IZR q + INR (S k)) + gd1 (IZR q * t) (IZR r / IZR q - INR (S k))) M) (phase_char_c q phi r)))
          by (destruct (phase_char_c q phi r); unfold c_scale, c_add; simpl; f_equal; ring).
        rewrite (c_scale_Rsum_pair (fun k => (gd1 (IZR q * t) (IZR r / IZR q + INR (S k)),
                                              gd1 (IZR q * t) (IZR r / IZR q - INR (S k)))) M);
          cbn [fst snd].
        assert (Hp0 : c_sum_l (map (fun m => c_scale (INR (m * qn + Z.to_nat r) * gauss_kernel (t / IZR q) (INR (m * qn + Z.to_nat r)))
                                                    (phase_char_c q phi (Z.of_nat (m * qn + Z.to_nat r)))) (seq 0 (S M))) =
                      c_add (c_scale (INR (Z.to_nat r) * gauss_kernel (t / IZR q) (INR (Z.to_nat r)))
                                     (phase_char_c q phi (Z.of_nat (Z.to_nat r))))
                            (c_sum_l (map (fun k => c_scale (INR (S k * qn + Z.to_nat r) * gauss_kernel (t / IZR q) (INR (S k * qn + Z.to_nat r)))
                                                            (phase_char_c q phi (Z.of_nat (S k * qn + Z.to_nat r)))) (seq 0 M)))).
        { cbn [seq map c_sum_l]. f_equal.
          clear; induction M as [| k IH]; [reflexivity | rewrite !seq_S, !map_app, !c_sum_l_app; cbn [map c_sum_l]; rewrite !Nat.add_0_l, IH; reflexivity]. }
        assert (H0eq : c_scale (gd1 (IZR q * t) (IZR r / IZR q)) (phase_char_c q phi r) =
                       c_scale (- 2 * PI * t) (c_scale (INR (Z.to_nat r) * gauss_kernel (t / IZR q) (INR (Z.to_nat r)))
                                                       (phase_char_c q phi (Z.of_nat (Z.to_nat r))))).
        { specialize (Hplus 0%nat). cbn [Nat.mul Nat.add] in Hplus.
          replace (IZR r / IZR q + INR 0) with (IZR r / IZR q) in Hplus by (cbn [INR]; ring). exact Hplus. }
        assert (Hp1 : c_sum_l (map (fun k => c_scale (gd1 (IZR q * t) (IZR r / IZR q + INR (S k))) (phase_char_c q phi r)) (seq 0 M)) =
                      c_scale (- 2 * PI * t) (c_sum_l (map (fun k => c_scale (INR (S k * qn + Z.to_nat r) * gauss_kernel (t / IZR q) (INR (S k * qn + Z.to_nat r)))
                                                                             (phase_char_c q phi (Z.of_nat (S k * qn + Z.to_nat r)))) (seq 0 M)))).
        { rewrite <- c_sum_l_scale; f_equal; apply map_ext; intros k; apply Hplus. }
        assert (Hm1 : c_sum_l (map (fun k => c_scale (gd1 (IZR q * t) (IZR r / IZR q - INR (S k))) (phase_char_c q phi r)) (seq 0 M)) =
                      c_scale (- 2 * PI * t) (c_sum_l (map (fun k => c_scale (INR (S k * qn - Z.to_nat r) * gauss_kernel (t / IZR q) (INR (S k * qn - Z.to_nat r)))
                                                                             (phase_char_c q phi (Z.of_nat (S k * qn - Z.to_nat r)))) (seq 0 M)))).
        { rewrite <- c_sum_l_scale; f_equal; apply map_ext; intros k; apply Hminus. }
        rewrite Hp0, H0eq, Hp1, Hm1, <- !c_scale_add. f_equal.
        destruct (c_scale (INR (Z.to_nat r) * gauss_kernel (t / IZR q) (INR (Z.to_nat r))) (phase_char_c q phi (Z.of_nat (Z.to_nat r)))),
                 (c_sum_l (map (fun k => c_scale (INR (S k * qn + Z.to_nat r) * gauss_kernel (t / IZR q) (INR (S k * qn + Z.to_nat r))) (phase_char_c q phi (Z.of_nat (S k * qn + Z.to_nat r)))) (seq 0 M))),
                 (c_sum_l (map (fun k => c_scale (INR (S k * qn - Z.to_nat r) * gauss_kernel (t / IZR q) (INR (S k * qn - Z.to_nat r))) (phase_char_c q phi (Z.of_nat (S k * qn - Z.to_nat r)))) (seq 0 M)));
          unfold c_add; simpl; f_equal; ring. }
      transitivity (c_sum_l (map (fun r =>
        c_scale (- 2 * PI * t)
          (c_add (c_sum_l (map (fun m => c_scale (INR (m * qn + Z.to_nat r) * gauss_kernel (t / IZR q) (INR (m * qn + Z.to_nat r)))
                                                (phase_char_c q phi (Z.of_nat (m * qn + Z.to_nat r)))) (seq 0 (S M))))
                 (c_sum_l (map (fun m => c_scale (INR (S m * qn - Z.to_nat r) * gauss_kernel (t / IZR q) (INR (S m * qn - Z.to_nat r)))
                                                (phase_char_c q phi (Z.of_nat (S m * qn - Z.to_nat r)))) (seq 0 M))))) (res_box q)));
        [f_equal; apply map_ext_in; intros r Hr; apply Hsplit; exact Hr |].
      rewrite c_sum_l_scale, c_sum_l_add_ext. do 2 f_equal; rewrite c_sum_l_swap.
      * symmetry; apply c_sum_from1_blocks_pos; [exact Hq |].
        intros k; replace (Z.of_nat (k * Z.to_nat q)) with (Z.of_nat k * q)%Z by lia.
        rewrite <- (phase_char_c_red q phi (proj1 Hprim) (Z.of_nat k * q)%Z).
        unfold res_red; rewrite Z_mod_mult.
        unfold phase_char_c, phase_char_re, phase_char_im; rewrite Z.gcd_0_l, Z.abs_eq by lia.
        destruct (Z.eqb_spec q 1%Z); [lia | unfold c_scale, c_zero; simpl; f_equal; ring].
      * symmetry; apply c_sum_from1_blocks_neg; exact Hq.
    - apply c_lim_list_sum; intros r Hr.
      apply c_lim_scale_R_by_C, F_heat_d1_spec; left; exact (Hr_abs r Hr). }
  assert (HLHS_eq : S_LHS = c_scale (- 4 * PI * t) (theta1_val q phi t)).
  { assert (Hsubseq : c_lim (fun M => c_scale (- 2 * PI * t)
                                      (c_add (theta1_partial q phi t (S M * qn))
                                             (theta1_partial q phi t (M * qn))))
                            (c_scale (- 2 * PI * t) (c_add (theta1_val q phi t) (theta1_val q phi t)))).
    { apply c_lim_scale.
      destruct (theta1_val_spec q phi t Hq Ht) as [Hr0 Hi0].
      apply c_lim_add; split; intros eps Heps;
        [destruct (Hr0 eps Heps) as [N HN]; exists N; intros M HM; apply HN; nia
        | destruct (Hi0 eps Heps) as [N HN]; exists N; intros M HM; apply HN; nia
        | destruct (Hr0 eps Heps) as [N HN]; exists N; intros M HM; apply HN; nia
        | destruct (Hi0 eps Heps) as [N HN]; exists N; intros M HM; apply HN; nia]. }
    pose proof (c_lim_unique _ _ _ HLHS_seq Hsubseq) as Heq.
    rewrite Heq; destruct (theta1_val q phi t); unfold c_add, c_scale; simpl; f_equal; ring. }
  assert (HRHS_eq : S_LHS = c_scale (- 4 * PI / sqrt (IZR q * t))
                                     (c_mul (c_mul (0, - 1) (tau_chi q phi)) (theta1_val q (fun n => - phi n) (/ t)))).
  { apply (c_lim_unique (fun K => c_sum_l (map (fun r =>
      c_scale (- 4 * PI / sqrt (IZR q * t) * Rsum_nat (fun k =>
        INR (S k) * sin (2 * PI * INR (S k) * (IZR r / IZR q)) * gauss_kernel (/ (IZR q * t)) (INR (S k))) K)
        (phase_char_c q phi r)) (res_box q)))).
    - apply c_lim_list_sum; intros r Hr.
      apply c_lim_scale_R_by_C, shifted_poisson_odd; exact (Hr_abs r Hr).
    - apply c_lim_ext with
        (u := fun K => c_scale (- 4 * PI / sqrt (IZR q * t))
                               (c_mul (c_mul (0, - 1) (tau_chi q phi)) (theta1_partial q (fun n => - phi n) (/ t) K))).
      + intros K.
        assert (Hk_sum : forall k,
          c_sum_l (map (fun r => c_scale (sin (2 * PI * INR k * (IZR r / IZR q))) (phase_char_c q phi r)) (res_box q)) =
          c_mul (c_mul (0, - 1) (tau_chi q phi)) (phase_char_c q (fun n => - phi n) (Z.of_nat k))).
        { intros k.
          assert (Hterm_eq : forall r,
            c_scale (2 * sin (2 * PI * INR k * (IZR r / IZR q))) (phase_char_c q phi r) =
            c_mul (0, - 1) (c_sub (c_mul (phase_char_c q phi r) (e_q q (Z.of_nat k * r)))
                                  (c_mul (phase_char_c q phi r) (e_q q (- Z.of_nat k * r))))).
          { intros r. unfold e_q, c_scale, c_mul, c_sub; cbn [fst snd].
            rewrite !mult_IZR, opp_IZR, <- INR_IZR_INZ.
            replace (2 * PI * (- INR k * IZR r) / IZR q) with (- (2 * PI * INR k * (IZR r / IZR q))) by (unfold Rdiv; ring).
            replace (2 * PI * (INR k * IZR r) / IZR q) with (2 * PI * INR k * (IZR r / IZR q)) by (unfold Rdiv; ring).
            rewrite cos_neg, sin_neg; destruct (phase_char_c q phi r); cbn [fst snd]; f_equal; ring. }
          assert (H2sum :
            c_sum_l (map (fun r => c_scale (2 * sin (2 * PI * INR k * (IZR r / IZR q))) (phase_char_c q phi r)) (res_box q)) =
            c_scale 2 (c_mul (c_mul (0, - 1) (tau_chi q phi)) (phase_char_c q (fun n => - phi n) (Z.of_nat k)))).
          { transitivity (c_sum_l (map (fun r =>
              c_mul (0, - 1) (c_sub (c_mul (phase_char_c q phi r) (e_q q (Z.of_nat k * r)))
                                    (c_mul (phase_char_c q phi r) (e_q q (- Z.of_nat k * r))))) (res_box q)));
              [f_equal; apply map_ext; exact Hterm_eq |].
            rewrite <- map_map, <- c_sum_l_scale_mul.
            assert (Hc_sub_sum : forall (f1 f2 : Z -> C) l,
              c_sum_l (map (fun r => c_sub (f1 r) (f2 r)) l) =
              c_sub (c_sum_l (map f1 l)) (c_sum_l (map f2 l))).
            { clear; intros f1 f2; induction l as [| x xs IH]; simpl;
                [unfold c_sub, c_zero; simpl; f_equal; ring
                | rewrite IH; destruct (f1 x), (f2 x), (c_sum_l (map f1 xs)), (c_sum_l (map f2 xs));
                  unfold c_sub, c_add; simpl; f_equal; ring]. }
            rewrite Hc_sub_sum.
            change (c_sum_l (map (fun r => c_mul (phase_char_c q phi r) (e_q q (Z.of_nat k * r))) (res_box q)))
              with (gauss_sum q phi (Z.of_nat k)).
            change (c_sum_l (map (fun r => c_mul (phase_char_c q phi r) (e_q q (- Z.of_nat k * r))) (res_box q)))
              with (gauss_sum q phi (- Z.of_nat k)).
            rewrite !gauss_sum_separates, phase_char_c_neg, Hodd, phase_char_c_conj by assumption.
            destruct (tau_chi q phi), (phase_char_c q phi (Z.of_nat k));
              unfold c_conj, c_scale, c_mul, c_sub; simpl; f_equal; ring. }
          assert (Hsc2 : c_sum_l (map (fun r => c_scale (2 * sin (2 * PI * INR k * (IZR r / IZR q))) (phase_char_c q phi r)) (res_box q)) =
                         c_scale 2 (c_sum_l (map (fun r => c_scale (sin (2 * PI * INR k * (IZR r / IZR q))) (phase_char_c q phi r)) (res_box q)))).
          { clear; induction (res_box q) as [| r rs IH]; simpl;
              [unfold c_scale, c_zero; simpl; f_equal; ring
              | rewrite IH; destruct (phase_char_c q phi r), (c_sum_l (map _ rs)); unfold c_scale, c_add; simpl; f_equal; ring]. }
          rewrite Hsc2 in H2sum.
          destruct (c_sum_l (map (fun r => c_scale (sin (2 * PI * INR k * (IZR r / IZR q))) (phase_char_c q phi r)) (res_box q))),
                   (c_mul (c_mul (0, - 1) (tau_chi q phi)) (phase_char_c q (fun n => - phi n) (Z.of_nat k)));
            unfold c_scale in H2sum; cbn [fst snd] in H2sum; injection H2sum as H1 H2; f_equal; lra. }
        assert (Hsum_K :
          c_sum_l (map (fun r => c_scale (- 4 * PI / sqrt (IZR q * t) * Rsum_nat (fun k =>
            INR (S k) * sin (2 * PI * INR (S k) * (IZR r / IZR q)) * gauss_kernel (/ (IZR q * t)) (INR (S k))) K)
            (phase_char_c q phi r)) (res_box q)) =
          c_scale (- 4 * PI / sqrt (IZR q * t))
            (c_sum_l (map (fun k => c_scale (INR (S k) * gauss_kernel (/ (IZR q * t)) (INR (S k)))
              (c_sum_l (map (fun r => c_scale (sin (2 * PI * INR (S k) * (IZR r / IZR q))) (phase_char_c q phi r)) (res_box q))))
              (seq 0 K)))).
        { induction K as [| k IHK].
          - simpl. rewrite c_sum_l_scale, Rmult_0_r; destruct (c_sum_l _); unfold c_scale, c_zero; simpl; f_equal; ring.
          - assert (Hstep : forall r,
              c_scale (- 4 * PI / sqrt (IZR q * t) * Rsum_nat (fun j => INR (S j) * sin (2 * PI * INR (S j) * (IZR r / IZR q)) * gauss_kernel (/ (IZR q * t)) (INR (S j))) (S k)) (phase_char_c q phi r) =
              c_add (c_scale (- 4 * PI / sqrt (IZR q * t) * Rsum_nat (fun j => INR (S j) * sin (2 * PI * INR (S j) * (IZR r / IZR q)) * gauss_kernel (/ (IZR q * t)) (INR (S j))) k) (phase_char_c q phi r))
                    (c_scale (- 4 * PI / sqrt (IZR q * t)) (c_scale (INR (S k) * gauss_kernel (/ (IZR q * t)) (INR (S k))) (c_scale (sin (2 * PI * INR (S k) * (IZR r / IZR q))) (phase_char_c q phi r))))).
            { intros r; cbn [Rsum_nat]; destruct (phase_char_c q phi r); unfold c_scale, c_add; simpl; f_equal; ring. }
            transitivity (c_sum_l (map (fun r =>
              c_add (c_scale (- 4 * PI / sqrt (IZR q * t) * Rsum_nat (fun j => INR (S j) * sin (2 * PI * INR (S j) * (IZR r / IZR q)) * gauss_kernel (/ (IZR q * t)) (INR (S j))) k) (phase_char_c q phi r))
                    (c_scale (- 4 * PI / sqrt (IZR q * t)) (c_scale (INR (S k) * gauss_kernel (/ (IZR q * t)) (INR (S k))) (c_scale (sin (2 * PI * INR (S k) * (IZR r / IZR q))) (phase_char_c q phi r))))) (res_box q)));
              [f_equal; apply map_ext; exact Hstep |].
            rewrite c_sum_l_add_ext, IHK, seq_S, map_app, c_sum_l_app; simpl.
            rewrite !c_sum_l_scale, !c_scale_add.
            assert (Hz : forall a, c_add a (c_scale (- 4 * PI / sqrt (IZR q * t)) c_zero) = a)
              by (intros [x y]; unfold c_add, c_scale, c_zero; simpl; f_equal; ring).
            rewrite Hz; reflexivity. }
        rewrite Hsum_K. f_equal. symmetry.
        clear - Hk_sum HqR Ht. induction K as [| k IH]; [simpl; destruct (c_mul (0, -1) (tau_chi q phi)); unfold c_mul, c_zero; simpl; f_equal; ring |].
        rewrite seq_S, map_app, c_sum_l_app; cbn [map c_sum_l].
        rewrite Nat.add_0_l, IH, (Hk_sum (S k)).
        assert (Hg : gauss_kernel (/ (IZR q * t)) (INR (S k)) = gauss_kernel (/ t / IZR q) (INR (S k)))
          by (unfold gauss_kernel; f_equal; field; lra).
        rewrite Hg; unfold theta1_partial, c_sum_from1; cbn [c_sum].
        destruct (c_mul (0, - 1) (tau_chi q phi)),
                 (c_sum (fun n => c_scale (INR (S n) * gauss_kernel (/ t / IZR q) (INR (S n))) (phase_char_c q (fun n0 => - phi n0) (Z.of_nat (S n)))) k),
                 (phase_char_c q (fun n => - phi n) (Z.of_nat (S k)));
          unfold c_scale, c_mul, c_add, c_zero; simpl; f_equal; ring.
      + apply c_lim_scale, c_lim_mul_l, theta1_val_spec; [exact Hq | exact Hinvt]. }
  rewrite HLHS_eq in HRHS_eq.
  unfold eps1_chi.
  assert (Hsq_eq : - 4 * PI / sqrt (IZR q * t) = (- 4 * PI * t) * (/ (t * sqrt t) * / sqrt (IZR q))).
  { rewrite sqrt_mult by lra. field; repeat split; try lra; apply Rgt_not_eq, sqrt_lt_R0; (exact Ht || exact HqR). }
  replace (c_scale (/ (t * sqrt t)) (c_mul (c_scale (/ sqrt (IZR q)) (c_mul (0, - 1) (tau_chi q phi))) (theta1_val q (fun n => - phi n) (/ t))))
    with (c_scale (/ (t * sqrt t) * / sqrt (IZR q)) (c_mul (c_mul (0, - 1) (tau_chi q phi)) (theta1_val q (fun n => - phi n) (/ t))))
    by (destruct (c_mul (0, - 1) (tau_chi q phi)), (theta1_val q (fun n => - phi n) (/ t)); unfold c_scale, c_mul; simpl; f_equal; ring).
  rewrite Hsq_eq in HRHS_eq.
  destruct (theta1_val q phi t), (c_mul (c_mul (0, - 1) (tau_chi q phi)) (theta1_val q (fun n => - phi n) (/ t)));
    unfold c_scale in *; cbn [fst snd] in *; injection HRHS_eq as H1 H2; f_equal;
    [apply (Rmult_eq_reg_l (- 4 * PI * t)); [unfold Rdiv in H1; lra | nra]
    | apply (Rmult_eq_reg_l (- 4 * PI * t)); [unfold Rdiv in H2; lra | nra]].
Qed.
