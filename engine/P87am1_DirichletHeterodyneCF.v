(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87am1_DirichletHeterodyneCF.v — Heterodyne CF Flip, Kuttaka 2x2 Identities,
    & Dirichlet Euler Factor Cayley/Ramanujan CF Convergence
    (Section 1 of P87am_DirichletRamanujanKuttaka).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp Ranalysis1 MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N12_QuadraticLine N13_SignedCFLine
                        P00R_CylinderEquivalence P02b_PrimePositionCylinder P03d_PrimeKuttakaCF
                        P85d_HeterodyneDifference P85e_EulerSieve P85f_ComplexDirichlet
                        P85l1_GammaIntegral
                        P87h_EulerPhasePositivity P87j_BoundaryNonVanishing
                        P87k_DirichletCylinderL P87n_DirichletStripCylinder
                        P87o_QuadraticDirichletCylinder P87s_KuttakaModularInversion
                        P87t_RamanujanCFError P87u_AllOddPrimePeriodZero
                        P87v_QuadraticL1NonZero P87ac_VonMangoldtHetCF
                        P87ae_EulerRamanujanKuttaka.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. HETERODYNE CF FLIP & KUTTAKA 2x2 MATRIX IDENTITIES                     *)
(** ========================================================================= *)

Theorem het_sum_from_diff_kuttaka_cf : forall psi,
  0 < psi ->
  het_sum_u psi = 1 / (2 + 1 / het_diff_u psi) /\
  het_sum_u psi = mat2_mobius (mat2_mul (kuttaka_mat (- 2)%Z) (kuttaka_mat 0%Z)) (het_diff_u psi) /\
  mat2_det (mat2_mul (kuttaka_mat (- 2)%Z) (kuttaka_mat 0%Z)) = 1%Z.
Proof.
  intros psi Hpsi.
  pose proof (exp_pos (- psi)) as Hepos.
  assert (Helt1 : exp (- psi) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  unfold het_sum_u, het_diff_u, mat2_mobius, mat2_mul, kuttaka_mat, mat2_det;
    cbn [m11 m12 m21 m22].
  replace (IZR (0 * 0 + 1 * 1)) with 1 by (simpl; ring).
  replace (IZR (0 * 1 + 1 * - 0)) with 0 by (simpl; ring).
  replace (IZR (1 * 0 + - (- 2) * 1)) with 2 by (simpl; ring).
  replace (IZR (1 * 1 + - (- 2) * - 0)) with 1 by (simpl; ring).
  split; [field; repeat split; lra | split; [field; repeat split; lra | ring]].
Qed.

Definition qleg_euler_denom (p : Z) (q : nat) (s : C) : C :=
  c_sub c_one (c_scale (IZR (qleg p (Z.of_nat q))) (nat_cpow_neg q s)).

Definition qleg_euler_factor (p : Z) (q : nat) (s : C) : C :=
  c_inv (qleg_euler_denom p q s).

Definition qleg_euler_partial (p : Z) (ps : list nat) (s : C) : C :=
  fold_right (fun q acc => c_mul (qleg_euler_factor p q s) acc) c_one ps.

Definition qleg_log_euler_partial (p : Z) (ps : list nat) (sg : R) : R :=
  fold_right
    (fun q acc =>
       let psi := sg * ln (INR q) in
       let term :=
         if Z.eqb (qleg p (Z.of_nat q)) 1%Z then
           let u := het_diff_u psi in ln ((1 + u) / (1 - u))
         else if Z.eqb (qleg p (Z.of_nat q)) (- 1)%Z then
           let w := het_sum_u psi in - ln ((1 + w) / (1 - w))
         else 0 in
       term + acc)
    0 ps.

Definition dirichlet_kuttaka_prod (p : Z) (ps : list nat) : mat2 :=
  fold_left (fun M q => mat2_mul M (kuttaka_mat (qleg p (Z.of_nat q) * Z.of_nat q)%Z)) ps mat2_id.

Lemma qleg_euler_denom_real_exact : forall p q sg,
  0 < sg -> (2 <= q)%nat ->
  let psi := sg * ln (INR q) in
  qleg_euler_denom p q (sg, 0) =
  (1 - IZR (qleg p (Z.of_nat q)) * exp (- psi), 0).
Proof.
  intros p q sg Hsg Hq psi.
  unfold qleg_euler_denom.
  rewrite nat_cpow_neg_real_exact.
  unfold c_sub, c_one, c_scale; cbn [fst snd].
  replace (- sg * ln (INR q)) with (- psi) by (unfold psi; ring).
  f_equal; ring.
Qed.

Theorem qleg_local_factor_cayley_cf : forall p q sg,
  0 < sg -> (2 <= q)%nat ->
  let psi := sg * ln (INR q) in
  (qleg p (Z.of_nat q) = 1%Z ->
     let u := het_diff_u psi in
     let C1 := ew_chain (fun _ => 1) (fun j => match j with O => 1 | _ => (1 - u) / (2 * u) end) 1 in
     fst (qleg_euler_factor p q (sg, 0)) = (1 + u) / (1 - u) /\
     fst (qleg_euler_factor p q (sg, 0)) = 1 + 1 / ((1 - u) / (2 * u)) /\
     rm12 C1 / rm22 C1 = fst (qleg_euler_factor p q (sg, 0))) /\
  (qleg p (Z.of_nat q) = (- 1)%Z ->
     let u := het_sum_u psi in
     let E_plus := fst (euler_factor q (sg, 0)) in
     fst (qleg_euler_factor p q (sg, 0)) = (1 - u) / (1 + u) /\
     fst (qleg_euler_factor p q (sg, 0)) = 1 / (1 + 2 * u / (1 - u)) /\
     fst (qleg_euler_factor p q (sg, 0)) = E_plus / (2 * E_plus - 1) /\
     fst (qleg_euler_factor p q (sg, 0)) = 1 / (2 - 1 / E_plus)).
Proof.
  intros p q sg Hsg Hq psi.
  assert (Hq2 : 2 <= INR q) by (replace 2 with (INR 2) by reflexivity; apply le_INR; exact Hq).
  assert (Hln : 0 < ln (INR q)) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hpsi : 0 < psi) by (unfold psi; nra).
  pose proof (exp_pos (- psi)) as Hepos.
  assert (Helt1 : exp (- psi) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  destruct (het_cayley_in_unit_open psi Hpsi) as [Hw0 [Hw1 [Hu0 Hu1]]].
  split.
  - intros Hleg u C1.
    assert (Hden : qleg_euler_denom p q (sg, 0) = (1 - exp (- psi), 0)).
    { rewrite qleg_euler_denom_real_exact by assumption. rewrite Hleg.
      fold psi; replace (IZR 1) with 1 by reflexivity. f_equal; ring. }
    assert (Hfst : fst (qleg_euler_factor p q (sg, 0)) = / (1 - exp (- psi))).
    { unfold qleg_euler_factor. rewrite Hden.
      unfold c_inv, c_norm2; cbn [fst snd]. field; lra. }
    assert (HC1 : rm12 C1 / rm22 C1 = 1 + 1 / ((1 - u) / (2 * u))).
    { unfold C1, ew_chain, rmat2_mul, ew_step_mat; cbn [rm11 rm12 rm21 rm22].
      fold u in Hu0, Hu1. field; lra. }
    rewrite Hfst, HC1. unfold u, het_diff_u.
    repeat split; field; repeat split; lra.
  - intros Hleg u E_plus.
    assert (Hden : qleg_euler_denom p q (sg, 0) = (1 + exp (- psi), 0)).
    { rewrite qleg_euler_denom_real_exact by assumption. rewrite Hleg.
      fold psi; replace (IZR (- 1)) with (- 1) by reflexivity. f_equal; ring. }
    assert (Hfst : fst (qleg_euler_factor p q (sg, 0)) = / (1 + exp (- psi))).
    { unfold qleg_euler_factor. rewrite Hden.
      unfold c_inv, c_norm2; cbn [fst snd]. field; lra. }
    assert (HEp : E_plus = / (1 - exp (- psi))).
    { unfold E_plus, euler_factor.
      rewrite nat_cpow_neg_real_exact.
      replace (- sg * ln (INR q)) with (- psi) by (unfold psi; ring).
      unfold c_inv, c_sub, c_one, c_norm2; cbn [fst snd]. field; lra. }
    rewrite Hfst, HEp. unfold u, het_sum_u.
    repeat split; field; repeat split; lra.
Qed.

Lemma qleg_euler_factor_real_exp_cayley : forall p q sg,
  0 < sg -> (2 <= q)%nat ->
  let psi := sg * ln (INR q) in
  let term :=
    if Z.eqb (qleg p (Z.of_nat q)) 1%Z then
      let u := het_diff_u psi in ln ((1 + u) / (1 - u))
    else if Z.eqb (qleg p (Z.of_nat q)) (- 1)%Z then
      let w := het_sum_u psi in - ln ((1 + w) / (1 - w))
    else 0 in
  snd (qleg_euler_factor p q (sg, 0)) = 0 /\
  0 < fst (qleg_euler_factor p q (sg, 0)) /\
  fst (qleg_euler_factor p q (sg, 0)) = exp term.
Proof.
  intros p q sg Hsg Hq psi term.
  assert (Hq2 : 2 <= INR q) by (replace 2 with (INR 2) by reflexivity; apply le_INR; exact Hq).
  assert (Hln : 0 < ln (INR q)) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hpsi : 0 < psi) by (unfold psi; nra).
  pose proof (exp_pos (- psi)) as Hepos.
  assert (Helt1 : exp (- psi) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  destruct (het_cayley_in_unit_open psi Hpsi) as [Hw0 [Hw1 [Hu0 Hu1]]].
  destruct (qleg_range p (Z.of_nat q)) as [Hleg | [Hleg | Hleg]];
    unfold term; rewrite Hleg; cbn [Z.eqb Pos.eqb].
  - assert (Hden : qleg_euler_denom p q (sg, 0) = (1 + exp (- psi), 0)).
    { rewrite qleg_euler_denom_real_exact by assumption. rewrite Hleg.
      fold psi; replace (IZR (- 1)) with (- 1) by reflexivity. f_equal; ring. }
    unfold qleg_euler_factor; rewrite Hden.
    set (w := het_sum_u psi). fold w in Hw0, Hw1.
    assert (Hpos_w : 0 < (1 + w) / (1 - w)) by (apply Rdiv_lt_0_compat; lra).
    assert (Hpos_inv : 0 < / (1 + exp (- psi))) by (apply Rinv_0_lt_compat; lra).
    assert (Hfst_eq : fst (c_inv (1 + exp (- psi), 0)) = / (1 + exp (- psi)))
      by (unfold c_inv, c_norm2; cbn [fst snd]; field; lra).
    split; [unfold c_inv, c_norm2; cbn [fst snd]; field; lra |].
    split; [rewrite Hfst_eq; exact Hpos_inv |].
    rewrite Hfst_eq.
    assert (Heq_exp : exp (- ln ((1 + w) / (1 - w))) = / (1 + exp (- psi))).
    { rewrite exp_Ropp, exp_ln by exact Hpos_w. unfold w, het_sum_u. field; lra. }
    symmetry; exact Heq_exp.
  - assert (Hden : qleg_euler_denom p q (sg, 0) = (1, 0)).
    { rewrite qleg_euler_denom_real_exact by assumption. rewrite Hleg.
      fold psi; replace (IZR 0) with 0 by reflexivity. f_equal; ring. }
    unfold qleg_euler_factor; rewrite Hden; unfold c_inv, c_norm2; cbn [fst snd].
    rewrite exp_0.
    split; [field | split; [apply Rdiv_lt_0_compat; lra | field]].
  - assert (Hden : qleg_euler_denom p q (sg, 0) = (1 - exp (- psi), 0)).
    { rewrite qleg_euler_denom_real_exact by assumption. rewrite Hleg.
      fold psi; replace (IZR 1) with 1 by reflexivity. f_equal; ring. }
    unfold qleg_euler_factor; rewrite Hden.
    set (u := het_diff_u psi). fold u in Hu0, Hu1.
    assert (Hpos_u : 0 < (1 + u) / (1 - u)) by (apply Rdiv_lt_0_compat; lra).
    assert (Hpos_inv : 0 < / (1 - exp (- psi))) by (apply Rinv_0_lt_compat; lra).
    assert (Hfst_eq : fst (c_inv (1 - exp (- psi), 0)) = / (1 - exp (- psi)))
      by (unfold c_inv, c_norm2; cbn [fst snd]; field; lra).
    split; [unfold c_inv, c_norm2; cbn [fst snd]; field; lra |].
    split; [rewrite Hfst_eq; exact Hpos_inv |].
    rewrite Hfst_eq.
    assert (Heq_exp : exp (ln ((1 + u) / (1 - u))) = / (1 - exp (- psi))).
    { rewrite exp_ln by exact Hpos_u. unfold u, het_diff_u. field; lra. }
    symmetry; exact Heq_exp.
Qed.

Lemma qleg_euler_partial_real_eq_exp_cayley : forall p ps sg,
  Forall (fun q => (2 <= q)%nat) ps -> 0 < sg ->
  snd (qleg_euler_partial p ps (sg, 0)) = 0 /\
  0 < fst (qleg_euler_partial p ps (sg, 0)) /\
  fst (qleg_euler_partial p ps (sg, 0)) = exp (qleg_log_euler_partial p ps sg).
Proof.
  intros p ps sg Hps Hsg.
  induction Hps as [| q rest Hq Hrest IH].
  - cbn [qleg_euler_partial qleg_log_euler_partial fold_right].
    unfold c_one; cbn [fst snd]. rewrite exp_0. repeat split; lra.
  - destruct IH as [Hr_im [Hr_pos Hr_exp]].
    destruct (qleg_euler_factor_real_exp_cayley p q sg Hsg Hq) as [Hf_im [Hf_pos Hf_exp]].
    cbv zeta in Hf_exp.
    change (qleg_euler_partial p (q :: rest) (sg, 0))
      with (c_mul (qleg_euler_factor p q (sg, 0)) (qleg_euler_partial p rest (sg, 0))).
    change (qleg_log_euler_partial p (q :: rest) sg)
      with ((if (qleg p (Z.of_nat q) =? 1)%Z then
               ln ((1 + het_diff_u (sg * ln (INR q))) / (1 - het_diff_u (sg * ln (INR q))))
             else if (qleg p (Z.of_nat q) =? - 1)%Z then
               - ln ((1 + het_sum_u (sg * ln (INR q))) / (1 - het_sum_u (sg * ln (INR q))))
             else 0) + qleg_log_euler_partial p rest sg).
    unfold c_mul; cbn [fst snd].
    rewrite Hf_im, Hr_im.
    replace (fst (qleg_euler_factor p q (sg, 0)) * fst (qleg_euler_partial p rest (sg, 0)) - 0 * 0)
      with (fst (qleg_euler_factor p q (sg, 0)) * fst (qleg_euler_partial p rest (sg, 0))) by ring.
    replace (fst (qleg_euler_factor p q (sg, 0)) * 0 + 0 * fst (qleg_euler_partial p rest (sg, 0)))
      with 0 by ring.
    rewrite exp_plus, <- Hf_exp, <- Hr_exp.
    split; [ring | split; [nra | reflexivity]].
Qed.

Lemma dirichlet_kuttaka_det_aux : forall p ps M,
  mat2_det (fold_left (fun A q => mat2_mul A (kuttaka_mat (qleg p (Z.of_nat q) * Z.of_nat q)%Z)) ps M) =
  (mat2_det M * (- 1) ^ Z.of_nat (length ps))%Z.
Proof.
  intros p. induction ps as [| q rest IH]; intros M; cbn [fold_left length].
  - rewrite Z.pow_0_r; ring.
  - rewrite IH, mat2_det_mul, kuttaka_mat_det.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

Theorem dirichlet_kuttaka_det : forall p ps,
  mat2_det (dirichlet_kuttaka_prod p ps) = ((- 1) ^ Z.of_nat (length ps))%Z.
Proof.
  intros p ps. unfold dirichlet_kuttaka_prod.
  rewrite dirichlet_kuttaka_det_aux.
  unfold mat2_id, mat2_det; cbn [m11 m12 m21 m22]. ring.
Qed.

Theorem qleg_euler_partial_mobius_cf_converges : forall p (P : nat) sg,
  0 < sg -> (2 <= P)%nat ->
  let ps_desc := P85e_EulerSieve.primes_up_to P in
  let ps_asc  := P02b_PrimePositionCylinder.primes_up_to P in
  let L_chi   := qleg_log_euler_partial p ps_desc sg in
  fst (qleg_euler_partial p ps_desc (sg, 0)) = exp L_chi /\
  0 < fst (qleg_euler_partial p ps_desc (sg, 0)) /\
  Un_cv (ram_exp_mobius L_chi) (fst (qleg_euler_partial p ps_desc (sg, 0))) /\
  (forall q, (2 <= q)%nat ->
     (exists L1, 0 <= L1 /\
        Un_cv (fun k => gcf_p (ram_ln_a (het_diff_u (sg * ln (INR q)))) ram_ln_b k /
                        gcf_q (ram_ln_a (het_diff_u (sg * ln (INR q)))) ram_ln_b k) L1) /\
     (exists L2, 0 <= L2 /\
        Un_cv (fun k => gcf_p (ram_ln_a (het_sum_u (sg * ln (INR q)))) ram_ln_b k /
                        gcf_q (ram_ln_a (het_sum_u (sg * ln (INR q)))) ram_ln_b k) L2)) /\
  mat2_det (dirichlet_kuttaka_prod p ps_asc) = ((- 1) ^ Z.of_nat (length ps_asc))%Z.
Proof.
  intros p P sg Hsg HP ps_desc ps_asc L_chi.
  destruct (qleg_euler_partial_real_eq_exp_cayley p ps_desc sg (primes_up_to_ge_2 P) Hsg)
    as [_ [Hpos Hexp]].
  fold L_chi in Hexp.
  split; [exact Hexp |].
  split; [exact Hpos |].
  split; [rewrite Hexp; apply ram_exp_mobius_cv_exp |].
  split.
  - intros q Hq.
    assert (Hq2 : 2 <= INR q) by (replace 2 with (INR 2) by reflexivity; apply le_INR; exact Hq).
    assert (Hln : 0 < ln (INR q)) by (rewrite <- ln_1; apply ln_increasing; lra).
    assert (Hpsi : 0 < sg * ln (INR q)) by nra.
    destruct (het_cayley_in_unit_open (sg * ln (INR q)) Hpsi) as [Hw0 [Hw1 [Hu0 Hu1]]].
    split; apply ramanujan_ln_cf_converges; rewrite Rabs_pos_eq by lra; lra.
  - apply dirichlet_kuttaka_det.
Qed.
