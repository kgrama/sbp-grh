(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87d_EtaZeroMirror.v — Functional Equation & Mirror Symmetry of Eta Zeros
    in the Critical Strip (P87 composed analysis series).

    Pure composition of `P85f_ComplexDirichlet`, `P85l1_GammaIntegral`,
    `P85l2_GammaNonzero`, `P85m2_MellinEta`, and `P87c_PsiEtaModular` on the
    SBP continuous cylinder:
      1. `eta_xi_functional_eq`: for all `0 < Re(s) < 1`,
           `PI^(-s/2) * Gamma(s/2) * eta(s) = (1 - 2^(1-s)) * xi(s)`.
      2. `eta_zero_iff_xi_zero`: for all `0 < Re(s) < 1`,
           `eta(s) = 0 <-> xi(s) = 0` (using `pi_cpow_neg_half_nonzero`,
           `gamma_nonzero`, and `eta_factor_nonzero_strip`).
      3. `eta_zero_s_mirror_iff`: for all `0 < Re(s) < 1`,
           `eta(s) = 0 <-> eta(1 - s) = 0` (from `xi_mirror_sym`).
      4. `eta_zero_mirror_iff`: for all `0 < sg < 1` and all `t : R`,
           `eta(sg, t) = 0 <-> eta(u_not_sign sg, t) = 0`
         (composing `s |-> 1 - s` with complex conjugation).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp.
From SBP Require Import N01_SignMirrorLine N05_ContinuousLine N08_SentinelLine
                        P85f_ComplexDirichlet P85l1_GammaIntegral P85l2_GammaNonzero
                        P85m2_MellinEta P87c_PsiEtaModular.

Open Scope R_scope.

Lemma c_mul_zero_iff : forall z w,
  c_mul z w = c_zero <-> z = c_zero \/ w = c_zero.
Proof.
  intros [a b] [c d]. split.
  - intros H.
    assert (Hn : c_norm2 (c_mul (a, b) (c, d)) = 0)
      by (rewrite H; unfold c_norm2, c_zero; simpl; ring).
    rewrite c_norm2_mul in Hn.
    destruct (Rmult_integral _ _ Hn) as [H1 | H2]; unfold c_norm2 in *; simpl in *.
    + left; unfold c_zero; f_equal; nra.
    + right; unfold c_zero; f_equal; nra.
  - intros [H | H]; rewrite H; unfold c_mul, c_zero; simpl; f_equal; ring.
Qed.

Lemma eta_factor_nonzero_strip : forall s,
  0 < fst s < 1 -> eta_factor s <> c_zero.
Proof.
  intros [sg t] [Hsg0 Hsg1]; cbn [fst snd] in *.
  intros Heq.
  assert (H2eq : c_scale 2 (nat_cpow_neg 2%nat (sg, t)) = c_one).
  { unfold eta_factor in Heq.
    destruct (c_scale 2 (nat_cpow_neg 2%nat (sg, t))) as [a b].
    unfold c_sub, c_one, c_zero in *; simpl in Heq.
    inversion Heq. f_equal; lra. }
  assert (Habs1 : c_abs (c_scale 2 (nat_cpow_neg 2%nat (sg, t))) = 1).
  { rewrite H2eq. unfold c_abs, c_norm2, c_one; simpl.
    replace (1 * 1 + 0 * 0) with 1 by ring. apply sqrt_1. }
  assert (Habs2 : c_abs (c_scale 2 (nat_cpow_neg 2%nat (sg, t))) = 2 * exp (- sg * ln 2)).
  { pose proof (c_exp_cyl_abs (- sg * ln (INR 2)) (- t * ln (INR 2))) as Ha.
    change (c_exp_cyl (- sg * ln (INR 2)) (- t * ln (INR 2))) with (nat_cpow_neg 2%nat (sg, t)) in Ha.
    replace (INR 2) with 2 in Ha by (simpl; ring).
    destruct (nat_cpow_neg 2%nat (sg, t)) as [a b].
    unfold c_abs, c_norm2, c_scale in *; simpl in *.
    replace (2 * a * (2 * a) + 2 * b * (2 * b)) with ((2 * 2) * (a * a + b * b)) by ring.
    rewrite sqrt_mult, sqrt_square, Ha by nra. reflexivity. }
  assert (Hgt1 : 1 < 2 * exp (- sg * ln 2)).
  { assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
    rewrite <- (exp_ln 2) at 1 by lra.
    rewrite <- exp_plus, <- exp_0. apply exp_increasing. nra. }
  lra.
Qed.

(** Core critical-strip functional equation:
    `PI^(-s/2) * Gamma(s/2) * eta(s) = (1 - 2^(1-s)) * xi(s)`. *)
Theorem eta_xi_functional_eq : forall s G E X,
  0 < fst s < 1 ->
  c_improper_int_pos (gamma_integrand (s_half s)) G ->
  c_lim (eta_partial s) E ->
  xi_spec s X ->
  c_mul (pi_cpow_neg_half s) (c_mul G E) = c_mul (eta_factor s) X.
Proof.
  intros s G E X [Hx0 Hx1] HG HE HX.
  exact (c_improper_int_pos_unique _ _ _
           (mellin_eta_identity s G E Hx0 HG HE)
           (mellin_psi_eta_eq_xi s X (conj Hx0 Hx1) HX)).
Qed.

(** Equivalence of zeros in the critical strip: `eta(s) = 0 <-> xi(s) = 0`. *)
Theorem eta_zero_iff_xi_zero : forall s X,
  0 < fst s < 1 ->
  xi_spec s X ->
  (exists E : C, c_lim (eta_partial s) E /\ c_is_zero E) <-> c_is_zero X.
Proof.
  intros s X Hs HX.
  destruct (gamma_val_sig (s_half s) ltac:(unfold s_half; cbn [fst]; lra)) as [G HG].
  pose proof (pi_cpow_neg_half_nonzero s) as Hpi_nz.
  pose proof (gamma_nonzero (s_half s) G ltac:(unfold s_half; cbn [fst]; lra) HG) as HG_nz.
  pose proof (eta_factor_nonzero_strip s Hs) as Hf_nz.
  split.
  - intros [E [HE HE0]]. unfold c_is_zero in *.
    pose proof (eta_xi_functional_eq s G E X Hs HG HE HX) as Hfeq.
    rewrite HE0 in Hfeq.
    assert (Hz : c_mul (eta_factor s) X = c_zero).
    { rewrite <- Hfeq. destruct (pi_cpow_neg_half s), G; unfold c_mul, c_zero; simpl; f_equal; ring. }
    destruct (proj1 (c_mul_zero_iff _ _) Hz) as [H1 | H2]; [contradiction | exact H2].
  - intros HX0. unfold c_is_zero in *.
    destruct (eta_converges_re_pos s (proj1 Hs)) as [E HE].
    exists E. split; [exact HE |].
    pose proof (eta_xi_functional_eq s G E X Hs HG HE HX) as Hfeq.
    rewrite HX0 in Hfeq.
    assert (Hz : c_mul (pi_cpow_neg_half s) (c_mul G E) = c_zero).
    { rewrite Hfeq. destruct (eta_factor s); unfold c_mul, c_zero; simpl; f_equal; ring. }
    destruct (proj1 (c_mul_zero_iff _ _) Hz) as [H1 | H2]; [contradiction |].
    destruct (proj1 (c_mul_zero_iff _ _) H2) as [H3 | H4]; [contradiction | exact H4].
Qed.

(** `s |-> 1 - s` symmetry of eta zeros in `0 < Re(s) < 1`. *)
Theorem eta_zero_s_mirror_iff : forall s,
  0 < fst s < 1 ->
  ((exists E : C, c_lim (eta_partial s) E /\ c_is_zero E) <->
   (exists E : C, c_lim (eta_partial (s_mirror s)) E /\ c_is_zero E)).
Proof.
  intros s Hs.
  destruct (xi_exists s) as [X HX].
  pose proof (xi_mirror_sym s X HX) as HXm.
  assert (Hsm : 0 < fst (s_mirror s) < 1) by (unfold s_mirror, u_not_sign; cbn [fst]; lra).
  rewrite (eta_zero_iff_xi_zero s X Hs HX).
  rewrite (eta_zero_iff_xi_zero (s_mirror s) X Hsm HXm).
  reflexivity.
Qed.

Lemma eta_partial_conj_eq : forall s N,
  c_conj (eta_partial s N) = eta_partial (c_conj s) N.
Proof.
  intros s N. unfold eta_partial, c_sum_from1.
  induction N as [| k IH]; cbn [c_sum].
  - unfold c_conj, c_zero; simpl; f_equal; ring.
  - rewrite <- IH.
    destruct (c_sum (fun k0 => c_scale (pow (- 1) (S k0 - 1)) (nat_cpow_neg (S k0) s)) k) as [a b].
    rewrite <- (nat_cpow_neg_conj (S k) s).
    destruct (nat_cpow_neg (S k) s) as [x y].
    unfold c_conj, c_add, c_scale; simpl; f_equal; ring.
Qed.

Lemma eta_zero_conj_dir : forall s,
  (exists E : C, c_lim (eta_partial s) E /\ c_is_zero E) ->
  (exists E : C, c_lim (eta_partial (c_conj s)) E /\ c_is_zero E).
Proof.
  intros s [E [[Hre Him] Hz]].
  unfold c_is_zero, c_zero in Hz; subst E; simpl in Hre, Him.
  exists c_zero. split; [| reflexivity].
  split; simpl; intros eps Heps.
  - destruct (Hre eps Heps) as [N HN]. exists N. intros n Hn.
    rewrite <- eta_partial_conj_eq. unfold c_conj; simpl. apply HN; exact Hn.
  - destruct (Him eps Heps) as [N HN]. exists N. intros n Hn.
    rewrite <- eta_partial_conj_eq. unfold c_conj; simpl.
    unfold R_dist in *. specialize (HN n Hn).
    replace (- snd (eta_partial s n) - 0) with (- (snd (eta_partial s n) - 0)) by ring.
    rewrite Rabs_Ropp. exact HN.
Qed.

(** Row 3 Main Theorem: mirror symmetry of zeros across the critical line `Re(s) = 1/2`!
    For every `(sg, t)` in the critical strip `0 < sg < 1`:
      `eta(sg, t) = 0 <-> eta(u_not_sign sg, t) = 0`. *)
Theorem eta_zero_mirror_iff : forall sg t,
  0 < sg < 1 ->
  ((exists E : C, c_lim (eta_partial (sg, t)) E /\ c_is_zero E) <->
   (exists E : C, c_lim (eta_partial (u_not_sign sg, t)) E /\ c_is_zero E)).
Proof.
  intros sg t Hsg.
  assert (Hconj_m : c_conj (s_mirror (sg, t)) = (u_not_sign sg, t))
    by (unfold c_conj, s_mirror; cbn [fst snd]; f_equal; ring).
  split; intros H.
  - apply (proj1 (eta_zero_s_mirror_iff (sg, t) Hsg)) in H.
    apply eta_zero_conj_dir in H. rewrite Hconj_m in H. exact H.
  - assert (Hsg' : 0 < u_not_sign sg < 1) by (unfold u_not_sign; lra).
    apply (proj1 (eta_zero_s_mirror_iff (u_not_sign sg, t) Hsg')) in H.
    apply eta_zero_conj_dir in H.
    replace (c_conj (s_mirror (u_not_sign sg, t))) with (sg, t) in H
      by (unfold c_conj, s_mirror, u_not_sign; cbn [fst snd]; f_equal; ring).
    exact H.
Qed.

Theorem eta_zero_half_plane_implies_critical_line :
  (forall sg t, 1 / 2 < sg < 1 ->
     ~ (exists E : C, c_lim (eta_partial (sg, t)) E /\ c_is_zero E)) ->
  forall sg t, 0 < sg < 1 ->
    (exists E : C, c_lim (eta_partial (sg, t)) E /\ c_is_zero E) ->
    sg = u_sign_mirror.
Proof.
  intros Hright sg t Hstrip Hzero.
  destruct (Rtotal_order sg (1 / 2)) as [Hlt | [Heq | Hgt]].
  - exfalso.
    apply (Hright (u_not_sign sg) t).
    + unfold u_not_sign; lra.
    + exact (proj1 (eta_zero_mirror_iff sg t Hstrip) Hzero).
  - unfold u_sign_mirror; exact Heq.
  - exfalso. apply (Hright sg t ltac:(lra)); exact Hzero.
Qed.
