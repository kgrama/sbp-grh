(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ao_ComplexPrimitiveFunctionalEq.v — Unconditional Functional Equation
    & Critical-Strip Zero Mirror for ALL Complex Primitive Dirichlet L-Functions
    (P87 composed analysis series, strictly below P108/P117).

    Re-exports [P87ao1b_PrimitiveGaussSums], [P87ao2_TwistedThetaModular],
    and [P87ao3_TwistedMellinLambda], and proves:
      - [complex_primitive_L_functional_eq_zero_iff]:
          for ALL [(1 < q)%Z], EVERY complex primitive phase character
          [is_primitive_phase_char q phi], and EVERY [s] in the critical strip
          [0 < Re(s) < 1], [L(s, chi) = 0 <-> L(1 - conj(s), conj(chi)) = 0]
          (i.e. [L(1 - Re(s), - Im(s), conj(chi)) = 0]).
      - [complex_primitive_L_functional_mirror]:
          unconditional functional-mirror theorem.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms,
    zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp.
From SBP Require Import N01_SignMirrorLine N05_ContinuousLine N09_RadialDecayLine
                        N26_ComplexPrimitiveLine P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P85l1_GammaIntegral P85l2_GammaNonzero
                        P85m2_MellinEta P87c_PsiEtaModular P87d_EtaZeroMirror
                        P87k_DirichletCylinderL P87an1_ComplexPrimitiveCylCore.
From SBP Require Export P87ao1b_PrimitiveGaussSums P87ao2_TwistedThetaModular
                        P87ao3_TwistedMellinLambda.
Import ListNotations.

Open Scope R_scope.

Lemma s_mirror_eq : forall s : C,
  s_mirror s = (1 - fst s, - snd s).
Proof.
  intros [x y]; unfold s_mirror, u_not_sign; cbn [fst snd]; reflexivity.
Qed.

Theorem complex_primitive_L_functional_eq_zero_iff :
  forall (q : Z) (phi : Z -> R) (s L L' : C),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    in_critical_strip s ->
    c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L ->
    c_lim (dirichlet_L_partial (phase_char_cyl q (fun n => - phi n)) (1 - fst s, - snd s)) L' ->
    (c_is_zero L <-> c_is_zero L').
Proof.
  intros q phi [sg t] L L' Hq Hprim Hstrip HL HL'.
  unfold in_critical_strip, in_unit_open in Hstrip; cbn [fst snd] in Hstrip, HL'.
  pose proof (phase_char_conj_is_primitive q phi Hprim) as Hprim_conj.
  replace (1 - sg, - t) with (s_mirror (sg, t)) in HL' by (unfold s_mirror, u_not_sign; cbn [fst snd]; reflexivity).
  assert (Hsg_pos : 0 < fst (sg, t)) by (cbn [fst]; lra).
  assert (Hmir_pos : 0 < fst (s_mirror (sg, t)))
    by (unfold s_mirror, u_not_sign; cbn [fst]; lra).
  destruct (primitive_char_neg1_dichotomy q phi Hq Hprim) as [_ [Heven | Hodd]].
  - destruct (gamma_val_sig (s_half (sg, t)) ltac:(unfold s_half; cbn [fst]; lra)) as [G HG].
    destruct (gamma_val_sig (s_half (s_mirror (sg, t))) ltac:(unfold s_half, s_mirror, u_not_sign; cbn [fst]; lra))
      as [G' HG'].
    pose proof (gamma_nonzero (s_half (sg, t)) G ltac:(unfold s_half; cbn [fst]; lra) HG) as HG_nz.
    pose proof (gamma_nonzero (s_half (s_mirror (sg, t))) G' ltac:(unfold s_half, s_mirror, u_not_sign; cbn [fst]; lra) HG') as HG'_nz.
    pose proof (pi_q_cpow_neg_nonzero q (s_half (sg, t))) as Hpi_nz.
    pose proof (pi_q_cpow_neg_nonzero q (s_half (s_mirror (sg, t)))) as Hpi'_nz.
    pose proof (eps0_chi_nonzero q phi Hq Hprim) as Heps_nz.
    destruct (lambda0_exists q phi (sg, t) Hq Hprim) as [X HX].
    destruct (lambda0_exists q (fun n => - phi n) (s_mirror (sg, t)) Hq Hprim_conj) as [Y HY].
    assert (Hpar' : phase_char_re q (fun n => - phi n) (- 1)%Z = 1).
    { unfold phase_char_re in *; destruct (Z.eqb (Z.gcd (-1)%Z q) 1%Z) eqn:Egcd;
        [rewrite !ccx_unit_re, cos_neg in *; exact Heven | exact Heven]. }
    pose proof (mellin_theta0_identity q phi (sg, t) G L Hq Hprim Hsg_pos HG HL) as Hmel.
    pose proof (mellin_theta0_identity q (fun n => - phi n) (s_mirror (sg, t)) G' L' Hq Hprim_conj Hmir_pos HG' HL') as Hmel'.
    pose proof (mellin_theta0_eq_lambda0 q phi (sg, t) X Hq Hprim Heven HX) as Hlam.
    pose proof (mellin_theta0_eq_lambda0 q (fun n => - phi n) (s_mirror (sg, t)) Y Hq Hprim_conj Hpar' HY) as Hlam'.
    pose proof (c_improper_int_pos_unique _ _ _ Hlam Hmel) as HX_eq.
    pose proof (c_improper_int_pos_unique _ _ _ Hlam' Hmel') as HY_eq.
    pose proof (lambda0_functional_eq q phi (sg, t) X Y Hq Hprim Heven HX HY) as Hfeq.
    split; intros Hz; unfold c_is_zero in *.
    + subst L.
      assert (HX0 : X = c_zero)
        by (rewrite HX_eq; destruct (pi_q_cpow_neg q (s_half (sg, t))), G; unfold c_mul, c_zero; simpl; f_equal; ring).
      rewrite HX0 in Hfeq.
      assert (HY0 : Y = c_zero).
      { symmetry in Hfeq; destruct (proj1 (c_mul_zero_iff _ _) Hfeq) as [Hbad | Hy0];
          [contradiction | exact Hy0]. }
      rewrite HY0 in HY_eq; symmetry in HY_eq.
      destruct (proj1 (c_mul_zero_iff _ _) HY_eq) as [Hbad | Hgl]; [contradiction |].
      destruct (proj1 (c_mul_zero_iff _ _) Hgl) as [Hbad | Hl0]; [contradiction | exact Hl0].
    + subst L'.
      assert (HY0 : Y = c_zero)
        by (rewrite HY_eq; destruct (pi_q_cpow_neg q (s_half (s_mirror (sg, t)))), G'; unfold c_mul, c_zero; simpl; f_equal; ring).
      rewrite HY0 in Hfeq.
      assert (HX0 : X = c_zero)
        by (rewrite Hfeq; destruct (eps0_chi q phi); unfold c_mul, c_zero; simpl; f_equal; ring).
      rewrite HX0 in HX_eq; symmetry in HX_eq.
      destruct (proj1 (c_mul_zero_iff _ _) HX_eq) as [Hbad | Hgl]; [contradiction |].
      destruct (proj1 (c_mul_zero_iff _ _) Hgl) as [Hbad | Hl0]; [contradiction | exact Hl0].
  - destruct (gamma_val_sig (s_odd_half (sg, t)) ltac:(unfold s_odd_half; cbn [fst]; lra)) as [G HG].
    destruct (gamma_val_sig (s_odd_half (s_mirror (sg, t))) ltac:(unfold s_odd_half, s_mirror, u_not_sign; cbn [fst]; lra))
      as [G' HG'].
    pose proof (gamma_nonzero (s_odd_half (sg, t)) G ltac:(unfold s_odd_half; cbn [fst]; lra) HG) as HG_nz.
    pose proof (gamma_nonzero (s_odd_half (s_mirror (sg, t))) G' ltac:(unfold s_odd_half, s_mirror, u_not_sign; cbn [fst]; lra) HG') as HG'_nz.
    pose proof (pi_q_cpow_neg_nonzero q (s_odd_half (sg, t))) as Hpi_nz.
    pose proof (pi_q_cpow_neg_nonzero q (s_odd_half (s_mirror (sg, t)))) as Hpi'_nz.
    pose proof (eps1_chi_nonzero q phi Hq Hprim) as Heps_nz.
    destruct (lambda1_exists q phi (sg, t) Hq Hprim) as [X HX].
    destruct (lambda1_exists q (fun n => - phi n) (s_mirror (sg, t)) Hq Hprim_conj) as [Y HY].
    assert (Hpar' : phase_char_re q (fun n => - phi n) (- 1)%Z = - 1).
    { unfold phase_char_re in *; destruct (Z.eqb (Z.gcd (-1)%Z q) 1%Z) eqn:Egcd;
        [rewrite !ccx_unit_re, cos_neg in *; exact Hodd | exact Hodd]. }
    pose proof (mellin_theta1_identity q phi (sg, t) G L Hq Hprim Hsg_pos HG HL) as Hmel.
    pose proof (mellin_theta1_identity q (fun n => - phi n) (s_mirror (sg, t)) G' L' Hq Hprim_conj Hmir_pos HG' HL') as Hmel'.
    pose proof (mellin_theta1_eq_lambda1 q phi (sg, t) X Hq Hprim Hodd HX) as Hlam.
    pose proof (mellin_theta1_eq_lambda1 q (fun n => - phi n) (s_mirror (sg, t)) Y Hq Hprim_conj Hpar' HY) as Hlam'.
    pose proof (c_improper_int_pos_unique _ _ _ Hlam Hmel) as HX_eq.
    pose proof (c_improper_int_pos_unique _ _ _ Hlam' Hmel') as HY_eq.
    pose proof (lambda1_functional_eq q phi (sg, t) X Y Hq Hprim Hodd HX HY) as Hfeq.
    split; intros Hz; unfold c_is_zero in *.
    + subst L.
      assert (HX0 : X = c_zero)
        by (rewrite HX_eq; destruct (pi_q_cpow_neg q (s_odd_half (sg, t))), G; unfold c_mul, c_zero; simpl; f_equal; ring).
      rewrite HX0 in Hfeq.
      assert (HY0 : Y = c_zero).
      { symmetry in Hfeq; destruct (proj1 (c_mul_zero_iff _ _) Hfeq) as [Hbad | Hy0];
          [contradiction | exact Hy0]. }
      rewrite HY0 in HY_eq; symmetry in HY_eq.
      destruct (proj1 (c_mul_zero_iff _ _) HY_eq) as [Hbad | Hgl]; [contradiction |].
      destruct (proj1 (c_mul_zero_iff _ _) Hgl) as [Hbad | Hl0]; [contradiction | exact Hl0].
    + subst L'.
      assert (HY0 : Y = c_zero)
        by (rewrite HY_eq; destruct (pi_q_cpow_neg q (s_odd_half (s_mirror (sg, t)))), G'; unfold c_mul, c_zero; simpl; f_equal; ring).
      rewrite HY0 in Hfeq.
      assert (HX0 : X = c_zero)
        by (rewrite Hfeq; destruct (eps1_chi q phi); unfold c_mul, c_zero; simpl; f_equal; ring).
      rewrite HX0 in HX_eq; symmetry in HX_eq.
      destruct (proj1 (c_mul_zero_iff _ _) HX_eq) as [Hbad | Hgl]; [contradiction |].
      destruct (proj1 (c_mul_zero_iff _ _) Hgl) as [Hbad | Hl0]; [contradiction | exact Hl0].
Qed.

Theorem complex_primitive_L_functional_mirror :
  forall (q : Z) (phi : Z -> R) (s : C),
    (1 < q)%Z -> is_primitive_phase_char q phi ->
    in_critical_strip s ->
    c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) c_zero ->
    c_lim (dirichlet_L_partial (phase_char_cyl q (fun n => - phi n)) (1 - fst s, - snd s)) c_zero.
Proof.
  intros q phi s Hq Hprim Hstrip HL.
  assert (Hmir_pos : 0 < fst (1 - fst s, - snd s)).
  { unfold in_critical_strip, in_unit_open in Hstrip; cbn [fst]; lra. }
  destruct (complex_primitive_L_converges_re_pos q (fun n => - phi n) Hq
              (phase_char_conj_is_primitive q phi Hprim)) as [_ Hconv].
  destruct (Hconv (1 - fst s, - snd s) Hmir_pos) as [L' HL'].
  pose proof (proj1 (complex_primitive_L_functional_eq_zero_iff q phi s c_zero L' Hq Hprim Hstrip HL HL') eq_refl) as HL'0.
  unfold c_is_zero in HL'0; subst L'; exact HL'.
Qed.
