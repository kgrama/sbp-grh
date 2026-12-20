(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108s_FiniteConductorIdealChar.v — Primitive Conductor <-> Phase Character
 *   Bridge, Principal Zeta Reduction & [P108r] 7/8 Common Probe Synthesis.
 *
 *  Re-exports [N13f_KuttakaCoprimeLiftLine] and [P108s1_FiniteConductorCore],
 *  and proves:
 *    1. Exact equivalence between [is_primitive_mod f phi] (`1 < f`) and
 *       [N26.is_primitive_phase_char (Z.of_nat f) (cyl_to_phase f phi)] with
 *       identical [dirichlet_L_partial] partial sums, plus [is_primitive_mod 1 phi]
 *       reduction to [zeta_partial].
 *    2. [primitive_phase_char_conductor_and_probe_bridge]: finite-conductor
 *       descent + [P108r_SevenEighthsSaturationProbe] 7/8 closure & Siegel gap.
 *
 *  Zero Admitted, zero custom Axiom (only Stdlib Classical), zero Parameter, zero vm_compute.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith List Lia Reals Lra Classical.
From SBP Require Import N05_ContinuousLine N07_ComplexLine N19_ResidueModLine
                        N26_ComplexPrimitiveLine P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P85n1_PrimeAbelCancel
                        P87k_DirichletCylinderL P87ap_LandauRightHalfZeroFree
                        P87an1_ComplexPrimitiveCylCore
                        P108a_RiemannStripEta P108r_SevenEighthsSaturationProbe.
From SBP Require Export N13f_KuttakaCoprimeLiftLine P108s1_FiniteConductorCore.
Import ListNotations.

Open Scope R_scope.

(* ============================================================================
 * Section 1: Primitive Cylinder <-> Primitive Phase Character Bridge
 * ============================================================================ *)

Definition cyl_angle (v : cyl_val) : R :=
  match v with
  | cyl_zero => 0
  | cyl_finite _ th => th
  end.

Definition cyl_to_phase (f : nat) (phi : nat -> cyl_val) (z : Z) : R :=
  cyl_angle (phi (Z.to_nat (z mod Z.of_nat f))).

Lemma cyl_unit_or_zero_decode : forall v : cyl_val,
  cyl_is_unit_or_zero v ->
  cyl_decode v <> c_zero ->
  v = cyl_finite 0 (cyl_angle v) /\
  cyl_decode v = (ccx_re 0 1 0 (cyl_angle v), ccx_im 0 1 0 (cyl_angle v)).
Proof.
  intros [| r th] Hu Hnz; simpl in *.
  - exfalso. apply Hnz. reflexivity.
  - subst r. split; reflexivity.
Qed.

Lemma c_exp_cyl_0_mul_eval : forall t1 t2 : R,
  c_mul (ccx_re 0 1 0 t1, ccx_im 0 1 0 t1) (ccx_re 0 1 0 t2, ccx_im 0 1 0 t2) =
  (ccx_re 0 1 0 (t1 + t2), ccx_im 0 1 0 (t1 + t2)).
Proof.
  intros t1 t2.
  unfold ccx_re, ccx_im, cval_exp, c_mul; cbn [fst snd].
  replace ((0 - 0) / 1) with 0 by field.
  rewrite exp_0, !Rmult_1_l, cos_plus, sin_plus.
  f_equal; ring.
Qed.

Lemma primitive_mod_nonzero_on_units : forall f phi n,
  (1 <= f)%nat ->
  is_dirichlet_cyl f phi ->
  Nat.gcd n f = 1%nat ->
  cyl_decode (phi n) <> c_zero.
Proof.
  intros f phi n Hf Hphi Hgn.
  destruct (nat_mod_inv_spec f n Hf Hgn) as [Hnw _].
  set (w := nat_mod_inv f n) in *.
  assert (Heq1 : c_mul (cyl_decode (phi n)) (cyl_decode (phi w)) = (1, 0)).
  { rewrite <- cyl_mul_decode.
    rewrite <- (proj1 (cyl_equiv_iff_decode_eq _ _) (dchi_mul _ _ Hphi n w)).
    rewrite (proj1 (cyl_equiv_iff_decode_eq _ _) (dirichlet_cyl_mod_equiv f phi (n * w)%nat Hphi)).
    rewrite Hnw.
    rewrite <- (proj1 (cyl_equiv_iff_decode_eq _ _) (dirichlet_cyl_mod_equiv f phi 1%nat Hphi)).
    rewrite (proj1 (cyl_equiv_iff_decode_eq _ _) (dchi_one _ _ Hphi)).
    unfold cyl_decode; destruct (ccx_0_1_eval 0 0) as [Hr Hi]; rewrite Hr, Hi, exp_0, cos_0, sin_0; f_equal; ring. }
  intro Hz. rewrite Hz in Heq1.
  unfold c_mul, c_zero in Heq1; cbn [fst snd] in Heq1.
  apply (f_equal fst) in Heq1; cbn [fst] in Heq1; lra.
Qed.

Theorem is_primitive_mod_implies_primitive_phase_char : forall f phi,
  (1 < f)%nat ->
  is_primitive_mod f phi ->
  is_primitive_phase_char (Z.of_nat f) (cyl_to_phase f phi) /\
  (forall n : nat, cyl_decode (phase_char_cyl (Z.of_nat f) (cyl_to_phase f phi) n) = cyl_decode (phi n)) /\
  (forall s N, dirichlet_L_partial (phase_char_cyl (Z.of_nat f) (cyl_to_phase f phi)) s N = dirichlet_L_partial phi s N).
Proof.
  intros f phi Hf [Hcop Hprim].
  destruct Hcop as [Hphi Hsup].
  set (q := Z.of_nat f).
  set (theta := cyl_to_phase f phi).
  assert (Hq_pos : (0 < q)%Z) by (unfold q; lia).
  assert (Hmod_nn : forall z : Z, (0 <= z mod q)%Z).
  { intro z.
    match goal with
    | |- (0 <= ?X mod ?Q)%Z => destruct (Z.mod_pos_bound X Q Hq_pos) as [Hnn _]; exact Hnn
    end. }
  assert (Hphase : is_phase_dirichlet_char q theta).
  { split; [exact Hq_pos | split; [| split]].
    - intros n _. unfold theta, cyl_to_phase, res_red. fold q.
      rewrite Z.mod_mod by lia. split; reflexivity.
    - intros a b Ha Hb.
      unfold res_unit in Ha, Hb.
      set (na := Z.to_nat (a mod q)).
      set (nb := Z.to_nat (b mod q)).
      set (nab := Z.to_nat ((a * b)%Z mod q)).
      assert (Hna_g : Nat.gcd na f = 1%nat).
      { apply (proj2 (nat_gcd_1_iff_Z na f)). fold q.
        unfold na. rewrite Z2Nat.id by apply Hmod_nn.
        rewrite Z_gcd_mod_l by exact Hq_pos. exact Ha. }
      assert (Hnb_g : Nat.gcd nb f = 1%nat).
      { apply (proj2 (nat_gcd_1_iff_Z nb f)). fold q.
        unfold nb. rewrite Z2Nat.id by apply Hmod_nn.
        rewrite Z_gcd_mod_l by exact Hq_pos. exact Hb. }
      assert (Hnab_mod : nab = ((na * nb) mod f)%nat).
      { apply Nat2Z.inj. rewrite Nat2Z.inj_mod, Nat2Z.inj_mul.
        unfold nab, na, nb.
        rewrite !Z2Nat.id by apply Hmod_nn.
        fold q. apply Z.mul_mod; lia. }
      assert (Hnab_g : Nat.gcd nab f = 1%nat).
      { rewrite Hnab_mod, nat_gcd_mod_l by lia.
        apply (proj2 (nat_gcd_1_mul_iff na nb f)); split; assumption. }
      destruct (cyl_unit_or_zero_decode (phi na) (dchi_unit f phi Hphi na)
                  (primitive_mod_nonzero_on_units f phi na ltac:(lia) Hphi Hna_g)) as [_ Hdec_a].
      destruct (cyl_unit_or_zero_decode (phi nb) (dchi_unit f phi Hphi nb)
                  (primitive_mod_nonzero_on_units f phi nb ltac:(lia) Hphi Hnb_g)) as [_ Hdec_b].
      destruct (cyl_unit_or_zero_decode (phi nab) (dchi_unit f phi Hphi nab)
                  (primitive_mod_nonzero_on_units f phi nab ltac:(lia) Hphi Hnab_g)) as [_ Hdec_ab].
      assert (Hmul_dec : cyl_decode (phi nab) = c_mul (cyl_decode (phi na)) (cyl_decode (phi nb))).
      { rewrite Hnab_mod.
        rewrite <- (proj1 (cyl_equiv_iff_decode_eq _ _) (dirichlet_cyl_mod_equiv f phi (na * nb)%nat Hphi)).
        rewrite <- cyl_mul_decode.
        exact (proj1 (cyl_equiv_iff_decode_eq _ _) (dchi_mul _ _ Hphi na nb)). }
      rewrite Hdec_ab, Hdec_a, Hdec_b, c_exp_cyl_0_mul_eval in Hmul_dec.
      unfold theta, cyl_to_phase; fold q nab na nb.
      split; [exact (f_equal fst Hmul_dec) | exact (f_equal snd Hmul_dec)].
    - unfold theta, cyl_to_phase; fold q.
      rewrite (Z.mod_small 1%Z q ltac:(lia)).
      change (Z.to_nat 1) with 1%nat.
      destruct (cyl_unit_or_zero_decode (phi 1%nat) (dchi_unit f phi Hphi 1%nat)
                  (primitive_mod_nonzero_on_units f phi 1%nat ltac:(lia) Hphi (nat_gcd_1_l f))) as [_ Hdec1].
      assert (Hone : cyl_decode (phi 1%nat) = (1, 0)).
      { rewrite (proj1 (cyl_equiv_iff_decode_eq _ _) (dchi_one _ _ Hphi)).
        unfold cyl_decode; destruct (ccx_0_1_eval 0 0) as [Hr Hi]; rewrite Hr, Hi, exp_0, cos_0, sin_0; f_equal; ring. }
      rewrite Hdec1 in Hone.
      split; [exact (f_equal fst Hone) | exact (f_equal snd Hone)]. }
  assert (Hprim_phase : is_primitive_phase_char q theta).
  { split; [exact Hphase |].
    intros d Hd0 Hdq Hdiv.
    set (dn := Z.to_nat d).
    assert (Hdn1 : (1 <= dn)%nat) by (unfold dn; lia).
    assert (Hdn_lt : (dn < f)%nat) by (unfold dn, q in *; lia).
    assert (Hdn_div : Nat.divide dn f).
    { apply (proj2 (nat_divide_iff_Zdivide dn f)).
      unfold dn; rewrite Z2Nat.id by lia; exact Hdiv. }
    assert (Hnfac : ~ factors_through_mod f dn phi).
    { intro Hfac. apply Hprim in Hfac. lia. }
    unfold factors_through_mod in Hnfac.
    assert (Hnot_all : ~ (forall u : nat, Nat.gcd u f = 1%nat -> (u mod dn = 1 mod dn)%nat -> cyl_equiv (phi u) (cyl_finite 0 0))).
    { intro Hall. apply Hnfac. exact (conj Hdn1 (conj Hdn_div Hall)). }
    apply not_all_ex_not in Hnot_all as [u Hu].
    assert (Hu_g : Nat.gcd u f = 1%nat)
      by (destruct (classic (Nat.gcd u f = 1%nat)); [assumption | exfalso; apply Hu; intros; contradiction]).
    assert (Hu_m : (u mod dn = 1 mod dn)%nat)
      by (destruct (classic (u mod dn = 1 mod dn)%nat); [assumption | exfalso; apply Hu; intros; contradiction]).
    assert (Hu_ne : ~ cyl_equiv (phi u) (cyl_finite 0 0))
      by (intro Heq; apply Hu; intros; exact Heq).
    exists (Z.of_nat u).
    split; [unfold res_unit; fold q; apply (proj1 (nat_gcd_1_iff_Z u f)); exact Hu_g |].
    split.
    - unfold res_eq, res_red.
      replace d with (Z.of_nat dn) by (unfold dn; lia).
      change 1%Z with (Z.of_nat 1%nat).
      rewrite <- !Nat2Z.inj_mod. f_equal. exact Hu_m.
    - unfold theta, cyl_to_phase; fold q.
      set (u' := Z.to_nat (Z.of_nat u mod q)).
      assert (Hu'_eq : u' = (u mod f)%nat).
      { apply Nat2Z.inj. unfold u'. rewrite Z2Nat.id by apply Hmod_nn.
        rewrite Nat2Z.inj_mod. reflexivity. }
      assert (Hu'_g : Nat.gcd u' f = 1%nat) by (rewrite Hu'_eq, nat_gcd_mod_l by lia; exact Hu_g).
      destruct (cyl_unit_or_zero_decode (phi u') (dchi_unit f phi Hphi u')
                  (primitive_mod_nonzero_on_units f phi u' ltac:(lia) Hphi Hu'_g)) as [_ Hdec_u'].
      assert (Hdec_eq : cyl_decode (phi u') = cyl_decode (phi u)).
      { rewrite Hu'_eq.
        exact (proj1 (cyl_equiv_iff_decode_eq _ _) (cyl_equiv_sym _ _ (dirichlet_cyl_mod_equiv f phi u Hphi))). }
      assert (Hneq_pair : cyl_decode (phi u') <> (1, 0)).
      { intro Heq. apply Hu_ne. apply (proj2 (cyl_equiv_iff_decode_eq _ _)).
        rewrite <- Hdec_eq, Heq.
        unfold cyl_decode; destruct (ccx_0_1_eval 0 0) as [Hr Hi]; rewrite Hr, Hi, exp_0, cos_0, sin_0; f_equal; ring. }
      rewrite Hdec_u' in Hneq_pair.
      destruct (Req_EM_T (ccx_re 0 1 0 (cyl_angle (phi u'))) 1) as [Hr | Hr];
        [| left; exact Hr].
      right; intro Hi. apply Hneq_pair. rewrite Hr, Hi; reflexivity. }
  assert (Hdec_eq : forall n : nat, cyl_decode (phase_char_cyl q theta n) = cyl_decode (phi n)).
  { intro n. unfold phase_char_cyl.
    destruct (Z.eqb_spec (Z.gcd (Z.of_nat n) q) 1%Z) as [Hz | Hnz].
    - assert (Hnf : Nat.gcd n f = 1%nat) by (apply (proj2 (nat_gcd_1_iff_Z n f)); exact Hz).
      set (n' := Z.to_nat (Z.of_nat n mod q)).
      assert (Hn'_eq : n' = (n mod f)%nat).
      { apply Nat2Z.inj. unfold n'. rewrite Z2Nat.id by apply Hmod_nn.
        rewrite Nat2Z.inj_mod. reflexivity. }
      assert (Hn'_g : Nat.gcd n' f = 1%nat) by (rewrite Hn'_eq, nat_gcd_mod_l by lia; exact Hnf).
      destruct (cyl_unit_or_zero_decode (phi n') (dchi_unit f phi Hphi n')
                  (primitive_mod_nonzero_on_units f phi n' ltac:(lia) Hphi Hn'_g)) as [_ Hdec_n'].
      unfold theta, cyl_to_phase; fold q n'.
      change (cyl_decode (cyl_finite 0 (cyl_angle (phi n'))))
        with (ccx_re 0 1 0 (cyl_angle (phi n')), ccx_im 0 1 0 (cyl_angle (phi n'))).
      rewrite <- Hdec_n', Hn'_eq.
      exact (proj1 (cyl_equiv_iff_decode_eq _ _) (cyl_equiv_sym _ _ (dirichlet_cyl_mod_equiv f phi n Hphi))).
    - assert (Hne : Nat.gcd n f <> 1%nat)
        by (intro H1; apply Hnz; apply (proj1 (nat_gcd_1_iff_Z n f)); exact H1).
      rewrite (Hsup n Hne). reflexivity. }
  split; [exact Hprim_phase |].
  split; [exact Hdec_eq |].
  intros s N. unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1.
  induction N as [| k IH]; cbn [c_sum]; [reflexivity |].
  rewrite IH, Hdec_eq; reflexivity.
Qed.

Theorem is_primitive_mod_1_is_zeta : forall phi,
  is_primitive_mod 1%nat phi ->
  (forall n : nat, cyl_decode (phi n) = c_one) /\
  (forall s N, dirichlet_L_partial phi s N = zeta_partial s N).
Proof.
  intros phi [[Hphi _] _].
  assert (Hdec : forall n : nat, cyl_decode (phi n) = c_one).
  { assert (H1_eq : forall n : nat, cyl_equiv (phi n) (phi 1%nat)).
    { induction n as [| k IH].
      - eapply cyl_equiv_trans; [apply cyl_equiv_sym, (dchi_per _ _ Hphi 0%nat) |].
        replace (0 + 1)%nat with 1%nat by lia. apply cyl_equiv_refl.
      - eapply cyl_equiv_trans; [| exact IH].
        replace (S k) with (k + 1)%nat by lia. apply (dchi_per _ _ Hphi k). }
    intro n.
    rewrite (proj1 (cyl_equiv_iff_decode_eq _ _) (H1_eq n)).
    rewrite (proj1 (cyl_equiv_iff_decode_eq _ _) (dchi_one _ _ Hphi)).
    unfold cyl_decode; destruct (ccx_0_1_eval 0 0) as [Hr Hi]; rewrite Hr, Hi, exp_0, cos_0, sin_0;
      unfold c_one; f_equal; ring. }
  split; [exact Hdec |].
  intros s N. unfold dirichlet_L_partial, dirichlet_partial, zeta_partial, c_sum_from1.
  induction N as [| k IH]; cbn [c_sum]; [reflexivity |].
  rewrite IH, Hdec.
  f_equal; destruct (nat_cpow_neg (S k) s); unfold c_mul, c_one; cbn [fst snd]; f_equal; ring.
Qed.

(* ============================================================================
 * Section 2: Finite-Conductor + [P108r] 7/8 Common Probe Bridge
 * ============================================================================ *)

Theorem primitive_phase_char_conductor_and_probe_bridge :
  forall (q : Z) (phi : Z -> R) (c_q : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (exists (f : nat) (phi_prim : nat -> cyl_val),
       (1 <= f)%nat /\
       Nat.divide f (Z.to_nat q) /\
       is_primitive_mod f phi_prim /\
       (forall n : nat, cyl_equiv (phase_char_cyl q phi n)
                                  (cyl_mul (principal_cyl (Z.to_nat q) n) (phi_prim n)))) /\
    ((forall eps : R, 0 < eps ->
        exists C0 : R, 0 <= C0 /\
          forall X : nat, (1 <= X)%nat ->
            exp ((5 / 16) * ln (INR X)) *
            Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
            C0 * exp ((3 / 16 + eps) * ln (INR X))) ->
     (forall s L, 7 / 8 < fst s ->
        c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
     (forall s : C, 7 / 8 < fst s < 1 -> ~ eta_zero s) /\
     (forall s : C, in_critical_strip s -> eta_zero s -> 1 / 8 <= fst s <= 7 / 8) /\
     ((3 <= q)%Z ->
      forall (beta : R) (L : C),
        0 < beta -> beta < 1 ->
        c_lim (dirichlet_L_partial (phase_char_cyl q phi) (beta, 0)) L ->
        c_is_zero L ->
        (1 / 8) * ln 3 <= (1 - beta) * ln (IZR q))).
Proof.
  intros q phi c_q Hq Hprim.
  split.
  - assert (Hcop_supp : coprime_supported (Z.to_nat q) (phase_char_cyl q phi)).
    { split.
      - apply phase_char_cyl_is_dirichlet. destruct Hprim as [Hc _]. exact Hc.
      - intros n Hne. unfold phase_char_cyl.
        destruct (Z.eqb_spec (Z.gcd (Z.of_nat n) q) 1%Z) as [Hz | _]; [| reflexivity].
        exfalso. apply Hne.
        apply (proj2 (nat_gcd_1_iff_Z n (Z.to_nat q))).
        rewrite Z2Nat.id by lia. exact Hz. }
    destruct (exists_primitive_conductor_with_mask (Z.to_nat q) (phase_char_cyl q phi)
                ltac:(lia) Hcop_supp)
      as [f [phi_prim [Hf1 [Hf_div [Hfp [_ [_ Hdel]]]]]]].
    exists f, phi_prim. exact (conj Hf1 (conj Hf_div (conj Hfp Hdel))).
  - exact (oai_common_probe_budget_closes_quasi_rh_and_siegel q phi c_q Hq Hprim).
Qed.
