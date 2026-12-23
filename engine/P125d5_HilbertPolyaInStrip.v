(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d5_HilbertPolyaInStrip.v — Strip Hilbert-Polya Operator Bridged to
 *   P108k and Embedded onto the Idele Norm Line (N23).
 *
 *  Extends [P108h.cf_kuttaka_op] and [P108n.cayley_S1] into the full strip
 *  [(0, 1) x R], embeds the off-line defect onto [N23_IdeleNormLine], and
 *  bridges directly into [P108k_HilbertPolyaLandauOpenAi]:
 *    1. [hp_strip_unconditional_realization] &
 *       [cayley_S1_strip_mirror_and_trichotomy]: skew-Hermitian strip operator
 *       [hp_strip_op := cf_kuttaka_op + i * gamma] with mirror adjoint,
 *       [|gamma| < 1/2], reciprocal Cayley norm law, and trichotomy around 1.
 *    2. [strip_idele] & [hp_strip_idele_bridge]: maps [gamma] to
 *       [N23.idele_log_norm], the strip mirror [s -> 1 - s] to [idele_inv],
 *       and [idele_norm = 1] to [|cayley_S1|^2 = 1], invariant modulo
 *       principal ideles.
 *    3. [hp_strip_quasi_rh_7_8_idele_defect] & [hp_strip_idele_p108k_iff_rh]:
 *       reuses [P108k.openai_quasi_rh_bounds_hilbert_polya_defect] and
 *       [P108k.riemann_hypothesis_iff_per_zero_cf_kuttaka_op] directly.
 *    4. [hp_strip_mirror_inversion_and_non_collapse]: unconditional mirror
 *       inversion laws ([s -> 1 - s] negates [gamma] and [idele_log_norm],
 *       inverts [idele_norm] and [|cayley_S1|^2], characterizes self-dominance
 *       around [1/2]) plus an explicit off-line strip witness ([1/2 < sg < 1])
 *       satisfying both reciprocal unit-product laws while staying off [S^1].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute],
 *  zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith List Reals Lra.
From SBP Require Import N05_ContinuousLine N23_IdeleNormLine
                        P85f1_ComplexSeriesCore P87ad1_GraySpectralPinpoint
                        P108a_RiemannStripEta
                        P108h_CfKuttakaSpectralOp
                        P108k_HilbertPolyaLandauOpenAi
                        P108n_HilbertPolyaCircleClosure.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. STRIP OPERATOR & CAYLEY MIRROR TRICHOTOMY                              *)
(** ========================================================================= *)

Definition hp_strip_op (W : Z) (alpha gamma : R) (V : Z -> R)
    (f : Z -> C) (g : Z) : C :=
  c_add (cf_kuttaka_op W alpha V f g) (c_mul (0, gamma) (f g)).

Definition hp_strip_lam (s : C) : C :=
  (snd s, u_sign_mirror - fst s).

Theorem hp_strip_unconditional_realization :
  forall (W : Z) (gs : list Z) (alpha : R) (s : C),
    (1 <= W)%Z ->
    gs <> [] ->
    in_critical_strip s ->
    let V := fun _ : Z => snd s - alpha in
    let gamma := u_sign_mirror - fst s in
    let fp : Z -> C := fun _ => (1, 0) in
    is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
    (forall g, hp_strip_op W alpha gamma V fp g = c_mul (hp_strip_lam s) (fp g)) /\
    (forall g, hp_strip_op W alpha (- gamma) V fp g =
                 c_mul (hp_strip_lam (1 - fst s, snd s)) (fp g)) /\
    Rabs gamma < 1 / 2 /\
    (gamma = 0 <-> fst s = 1 / 2).
Proof.
  intros W gs alpha [sg t] _ _ [H0 H1] V gamma fp.
  cbn [fst snd] in *.
  repeat split.
  - apply cf_kuttaka_op_hermitian.
  - intro g; unfold hp_strip_op, cf_kuttaka_op, gray_mirror_op, hp_strip_lam,
                    V, gamma, fp, c_add, c_scale, c_mul, u_sign_mirror.
    apply injective_projections; cbn [fst snd]; field.
  - intro g; unfold hp_strip_op, cf_kuttaka_op, gray_mirror_op, hp_strip_lam,
                    V, gamma, fp, c_add, c_scale, c_mul, u_sign_mirror.
    apply injective_projections; cbn [fst snd]; field.
  - unfold gamma, u_sign_mirror; apply Rabs_def1; lra.
  - unfold gamma, u_sign_mirror; lra.
  - unfold gamma, u_sign_mirror; lra.
Qed.

Theorem cayley_S1_strip_mirror_and_trichotomy :
  forall s : C,
    in_critical_strip s ->
    c_norm2 (cayley_S1 (hp_strip_lam (1 - fst s, snd s))) *
      c_norm2 (cayley_S1 (hp_strip_lam s)) = 1 /\
    (fst s < 1 / 2 <-> c_norm2 (cayley_S1 (hp_strip_lam s)) < 1) /\
    (fst s = 1 / 2 <-> c_norm2 (cayley_S1 (hp_strip_lam s)) = 1) /\
    (1 / 2 < fst s <-> 1 < c_norm2 (cayley_S1 (hp_strip_lam s))).
Proof.
  intros [sg t] [H0 H1]; cbn [fst snd] in *.
  assert (Hmir : in_critical_strip (1 - sg, t))
    by (unfold in_critical_strip, in_unit_open; cbn [fst snd]; lra).
  unfold hp_strip_lam; cbn [fst snd].
  rewrite (cayley_S1_norm2_eq (t, u_sign_mirror - (1 - sg)))
    by (exact (cayley_S1_den_pos_strip (1 - sg, t) Hmir)).
  rewrite (cayley_S1_norm2_eq (t, u_sign_mirror - sg))
    by (exact (cayley_S1_den_pos_strip (sg, t) (conj H0 H1))).
  unfold cayley_S1_norm2, cayley_S1_num, cayley_S1_den, c_norm2, u_sign_mirror;
    cbn [fst snd].
  set (num := t * t + (1 / 2 - sg - 1) * (1 / 2 - sg - 1)).
  set (den := t * t + (1 / 2 - sg + 1) * (1 / 2 - sg + 1)).
  assert (Hden_pos : 0 < den) by (unfold den; nra).
  assert (Hnum_pos : 0 < num) by (unfold num; nra).
  assert (Hcancel : num / den * den = num) by (field; lra).
  assert (Hmir_eq :
    (t * t + (1 / 2 - (1 - sg) - 1) * (1 / 2 - (1 - sg) - 1)) /
    (t * t + (1 / 2 - (1 - sg) + 1) * (1 / 2 - (1 - sg) + 1)) = den / num).
  { unfold num, den, Rdiv; f_equal; [field | f_equal; field]. }
  rewrite Hmir_eq.
  split; [field; split; lra |].
  split; [| split].
  - split; intro H.
    + apply (Rmult_lt_reg_r den); [exact Hden_pos |].
      rewrite Hcancel; unfold num, den; nra.
    + apply (Rmult_lt_compat_r den) in H; [| exact Hden_pos].
      rewrite Hcancel in H; unfold num, den in H; nra.
  - split; intro H.
    + subst sg; unfold num, den; field; nra.
    + apply (Rmult_eq_compat_r den) in H.
      rewrite Hcancel in H; unfold num, den in H; nra.
  - split; intro H.
    + apply (Rmult_lt_reg_r den); [exact Hden_pos |].
      rewrite Hcancel; unfold num, den; nra.
    + apply (Rmult_lt_compat_r den) in H; [| exact Hden_pos].
      rewrite Hcancel in H; unfold num, den in H; nra.
Qed.

Theorem hp_strip_substrip_iff_gamma :
  forall (beta : R) (s : C),
    1 / 2 <= beta < 1 ->
    ((1 - beta <= fst s <= beta) <-> Rabs (u_sign_mirror - fst s) <= beta - 1 / 2).
Proof.
  intros beta s _.
  split.
  - intro H; unfold u_sign_mirror; apply Rabs_le; lra.
  - intro H; unfold u_sign_mirror, Rabs in H; destruct (Rcase_abs (1 / 2 - fst s)); lra.
Qed.

(** ========================================================================= *)
(** 2. IDELE NORM LINE EMBEDDING (N23_IdeleNormLine)                          *)
(** ========================================================================= *)

Definition strip_idele (s : C) : finite_idele :=
  mk_idele [] (u_sign_mirror - fst s).

Theorem hp_strip_idele_bridge :
  forall s : C,
    in_critical_strip s ->
    idele_log_norm (strip_idele s) = u_sign_mirror - fst s /\
    idele_log_norm (strip_idele (1 - fst s, snd s)) =
      idele_log_norm (idele_inv (strip_idele s)) /\
    idele_norm (strip_idele (1 - fst s, snd s)) * idele_norm (strip_idele s) = 1 /\
    (idele_norm (strip_idele s) = 1 <-> c_norm2 (cayley_S1 (hp_strip_lam s)) = 1) /\
    (idele_quot_eq (strip_idele s) idele_one <-> fst s = 1 / 2) /\
    (forall xs : list (nat * Z),
       idele_quot_eq (idele_mul (strip_idele s) (idele_principal xs)) (strip_idele s)).
Proof.
  intros s Hs.
  assert (Hlog : idele_log_norm (strip_idele s) = u_sign_mirror - fst s).
  { unfold idele_log_norm, strip_idele; cbn [id_arch id_fin idele_fin_log]; ring. }
  assert (Hmir_log : idele_log_norm (strip_idele (1 - fst s, snd s)) =
                     idele_log_norm (idele_inv (strip_idele s))).
  { rewrite idele_log_norm_inv, Hlog.
    unfold idele_log_norm, strip_idele, u_sign_mirror; cbn [id_arch id_fin fst idele_fin_log].
    field. }
  repeat split.
  - exact Hlog.
  - exact Hmir_log.
  - unfold idele_norm. rewrite Hmir_log, idele_log_norm_inv, <- exp_plus.
    replace (- idele_log_norm (strip_idele s) + idele_log_norm (strip_idele s)) with 0 by ring.
    apply exp_0.
  - intro Hn1.
    apply (proj1 (idele_norm_eq_1_iff (strip_idele s))) in Hn1.
    rewrite Hlog in Hn1.
    apply (proj1 (proj1 (proj2 (proj2 (cayley_S1_strip_mirror_and_trichotomy s Hs))))).
    unfold u_sign_mirror in Hn1; lra.
  - intro Hc1.
    apply (proj2 (idele_norm_eq_1_iff (strip_idele s))).
    rewrite Hlog.
    pose proof (proj2 (proj1 (proj2 (proj2 (cayley_S1_strip_mirror_and_trichotomy s Hs)))) Hc1).
    unfold u_sign_mirror; lra.
  - intro Hq. unfold idele_quot_eq in Hq.
    rewrite Hlog, (proj1 idele_log_norm_one) in Hq.
    unfold u_sign_mirror in Hq; lra.
  - intro Hhalf. unfold idele_quot_eq.
    rewrite Hlog, (proj1 idele_log_norm_one).
    unfold u_sign_mirror; lra.
  - intro xs. unfold idele_quot_eq.
    rewrite idele_log_norm_mul, (proj1 (idele_principal_collapses_to_intercept xs)); ring.
Qed.

(** ========================================================================= *)
(** 3. P108k BRIDGE (7/8 DEFECT BOUND & UNIFIED 4-WAY EQUIVALENCE)            *)
(** ========================================================================= *)

Theorem hp_strip_quasi_rh_7_8_idele_defect :
  (forall s : C, 7 / 8 < fst s < 1 -> ~ eta_zero s) ->
  forall s : C, in_critical_strip s -> eta_zero s ->
    Rabs (idele_log_norm (strip_idele s)) <= 3 / 8.
Proof.
  intros H78 s Hs Hz.
  rewrite (proj1 (hp_strip_idele_bridge s Hs)), Rabs_minus_sym.
  exact (proj1 openai_quasi_rh_bounds_hilbert_polya_defect H78 s Hs Hz).
Qed.

Theorem hp_strip_idele_p108k_iff_rh :
  forall (W : Z) (gs : list Z) (alpha : R),
    (1 <= W)%Z ->
    gs <> [] ->
    let P_idele :=
      forall s : C, in_critical_strip s -> eta_zero s ->
        idele_norm (strip_idele s) = 1 in
    let P_cayley :=
      forall s : C, in_critical_strip s -> eta_zero s ->
        c_norm2 (cayley_S1 (hp_strip_lam s)) = 1 in
    let P_op :=
      forall s : C, in_critical_strip s -> eta_zero s ->
        exists (V : Z -> R) (f : Z -> C) (lam : C),
          is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
          (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
          0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\
          snd lam = 0 /\
          s = (u_sign_mirror, fst lam) in
    (riemann_hypothesis <-> P_idele) /\
    (P_idele <-> P_cayley) /\
    (P_cayley <-> P_op).
Proof.
  intros W gs alpha HW Hne P_idele P_cayley P_op.
  assert (Hrh_id : riemann_hypothesis <-> P_idele).
  { split.
    - intros Hrh s Hs Hz.
      apply (proj2 (idele_norm_eq_1_iff (strip_idele s))).
      rewrite (proj1 (hp_strip_idele_bridge s Hs)).
      pose proof (Hrh s Hs Hz). unfold u_sign_mirror in *; lra.
    - intros Hid s Hs Hz.
      pose proof (proj1 (idele_norm_eq_1_iff (strip_idele s)) (Hid s Hs Hz)) as H0.
      rewrite (proj1 (hp_strip_idele_bridge s Hs)) in H0.
      unfold u_sign_mirror in *; lra. }
  assert (Hid_cay : P_idele <-> P_cayley).
  { split; intros H s Hs Hz;
      [exact (proj1 (proj1 (proj2 (proj2 (proj2 (hp_strip_idele_bridge s Hs))))) (H s Hs Hz))
      |exact (proj2 (proj1 (proj2 (proj2 (proj2 (hp_strip_idele_bridge s Hs))))) (H s Hs Hz))]. }
  assert (Hcay_op : P_cayley <-> P_op).
  { pose proof (riemann_hypothesis_iff_per_zero_cf_kuttaka_op W gs alpha HW Hne) as Hk.
    tauto. }
  exact (conj Hrh_id (conj Hid_cay Hcay_op)).
Qed.

(** ========================================================================= *)
(** 4. HILBERT-POLYA MIRROR INVERSION & NON-COLLAPSE WITNESS                  *)
(** ========================================================================= *)

Lemma exp_le_iff : forall a b : R, exp a <= exp b <-> a <= b.
Proof.
  intros a b; split.
  - intro H; destruct (Rle_lt_dec a b) as [Hle | Hgt]; [exact Hle |].
    pose proof (exp_increasing b a Hgt); lra.
  - intros [Hlt | ->]; [left; apply exp_increasing; exact Hlt | lra].
Qed.

Theorem hp_strip_mirror_inversion_and_non_collapse :
  (forall s : C, in_critical_strip s ->
     let s_mir := (1 - fst s, snd s) in
     in_critical_strip s_mir /\
     snd (hp_strip_lam s_mir) = - snd (hp_strip_lam s) /\
     idele_log_norm (strip_idele s_mir) = - idele_log_norm (strip_idele s) /\
     idele_norm (strip_idele s_mir) = / idele_norm (strip_idele s) /\
     c_norm2 (cayley_S1 (hp_strip_lam s_mir)) = / c_norm2 (cayley_S1 (hp_strip_lam s)) /\
     (idele_norm (strip_idele s) <= idele_norm (strip_idele s_mir) <-> 1 / 2 <= fst s) /\
     (c_norm2 (cayley_S1 (hp_strip_lam s)) <= c_norm2 (cayley_S1 (hp_strip_lam s_mir)) <-> fst s <= 1 / 2) /\
     (idele_norm (strip_idele s) = idele_norm (strip_idele s_mir) <-> fst s = 1 / 2) /\
     (c_norm2 (cayley_S1 (hp_strip_lam s)) = c_norm2 (cayley_S1 (hp_strip_lam s_mir)) <-> fst s = 1 / 2)) /\
  (forall (W : Z) (gs : list Z) (alpha sg t : R),
     (1 <= W)%Z -> gs <> [] -> 1 / 2 < sg < 1 ->
     let s := (sg, t) in
     let s_mir := (1 - sg, t) in
     let V := fun _ : Z => t - alpha in
     let gamma := u_sign_mirror - sg in
     let fp : Z -> C := fun _ => (1, 0) in
     in_critical_strip s /\
     in_critical_strip s_mir /\
     (forall g, hp_strip_op W alpha gamma V fp g = c_mul (hp_strip_lam s) (fp g)) /\
     (forall g, hp_strip_op W alpha (- gamma) V fp g = c_mul (hp_strip_lam s_mir) (fp g)) /\
     idele_norm (strip_idele s_mir) * idele_norm (strip_idele s) = 1 /\
     c_norm2 (cayley_S1 (hp_strip_lam s_mir)) * c_norm2 (cayley_S1 (hp_strip_lam s)) = 1 /\
     idele_norm (strip_idele s) < 1 /\ 1 < idele_norm (strip_idele s_mir) /\
     c_norm2 (cayley_S1 (hp_strip_lam s_mir)) < 1 /\ 1 < c_norm2 (cayley_S1 (hp_strip_lam s))).
Proof.
  split.
  - intros s Hs s_mir.
    assert (Hmir : in_critical_strip s_mir)
      by (destruct Hs as [H0 H1]; unfold in_critical_strip, in_unit_open, s_mir; cbn [fst snd]; lra).
    destruct (hp_strip_idele_bridge s Hs) as [Hlog [Hmir_log [Hprod_id _]]].
    rewrite idele_log_norm_inv in Hmir_log.
    destruct (cayley_S1_strip_mirror_and_trichotomy s Hs) as [Hprod_c [Hlt_c [Heq_c Hgt_c]]].
    fold s_mir in Hmir_log, Hprod_id, Hprod_c.
    assert (Hid_pos : 0 < idele_norm (strip_idele s)) by (unfold idele_norm; apply exp_pos).
    assert (Hc_nn : 0 <= c_norm2 (cayley_S1 (hp_strip_lam s)))
      by (unfold c_norm2; pose proof (Rle_0_sqr (fst (cayley_S1 (hp_strip_lam s))));
          pose proof (Rle_0_sqr (snd (cayley_S1 (hp_strip_lam s)))); unfold Rsqr in *; nra).
    assert (Hc_pos : 0 < c_norm2 (cayley_S1 (hp_strip_lam s)))
      by (destruct Hc_nn as [Hp | Hz]; [exact Hp | rewrite <- Hz in Hprod_c; lra]).
    assert (Hcm_nn : 0 <= c_norm2 (cayley_S1 (hp_strip_lam s_mir)))
      by (unfold c_norm2; pose proof (Rle_0_sqr (fst (cayley_S1 (hp_strip_lam s_mir))));
          pose proof (Rle_0_sqr (snd (cayley_S1 (hp_strip_lam s_mir)))); unfold Rsqr in *; nra).
    assert (Hcm_pos : 0 < c_norm2 (cayley_S1 (hp_strip_lam s_mir)))
      by (destruct Hcm_nn as [Hp | Hz]; [exact Hp | rewrite <- Hz in Hprod_c; lra]).
    split; [exact Hmir |].
    split; [unfold hp_strip_lam, s_mir, u_sign_mirror; cbn [fst snd]; field |].
    split; [exact Hmir_log |].
    split.
    + apply (Rmult_eq_reg_r (idele_norm (strip_idele s))); [| lra].
      rewrite Hprod_id, Rinv_l by lra; reflexivity.
    + split.
      * apply (Rmult_eq_reg_r (c_norm2 (cayley_S1 (hp_strip_lam s)))); [| lra].
        rewrite Hprod_c, Rinv_l by lra; reflexivity.
      * split.
        -- unfold idele_norm; rewrite exp_le_iff, Hmir_log, Hlog; unfold u_sign_mirror; lra.
        -- split.
           ++ split; intro H.
              ** destruct (Rle_lt_dec (fst s) (1 / 2)) as [Hle | Hgt]; [exact Hle |].
                 pose proof (proj1 Hgt_c Hgt) as Hc1; nra.
              ** destruct H as [Hlt | Heq].
                 --- pose proof (proj1 Hlt_c Hlt) as Hc1; nra.
                 --- pose proof (proj1 Heq_c Heq) as Hc1; rewrite Hc1 in Hprod_c; nra.
           ++ split.
              ** unfold idele_norm; split; intro H.
                 --- assert (H1 : idele_log_norm (strip_idele s) <= idele_log_norm (strip_idele s_mir))
                       by (apply (proj1 (exp_le_iff _ _)); lra).
                     assert (H2 : idele_log_norm (strip_idele s_mir) <= idele_log_norm (strip_idele s))
                       by (apply (proj1 (exp_le_iff _ _)); lra).
                     rewrite Hmir_log, Hlog in H1, H2; unfold u_sign_mirror in H1, H2; lra.
                 --- rewrite Hmir_log, Hlog; f_equal; unfold u_sign_mirror; lra.
              ** split; intro H.
                 --- destruct (Rtotal_order (fst s) (1 / 2)) as [Hlt | [Heq | Hgt]].
                     +++ pose proof (proj1 Hlt_c Hlt) as Hc1; nra.
                     +++ exact Heq.
                     +++ pose proof (proj1 Hgt_c Hgt) as Hc1; nra.
                 --- pose proof (proj1 Heq_c H) as Hc1; rewrite Hc1 in Hprod_c; nra.
  - intros W gs alpha sg t HW Hgs Hsg s s_mir V gamma fp.
    assert (Hs : in_critical_strip s)
      by (unfold in_critical_strip, in_unit_open, s; cbn [fst snd]; lra).
    assert (Hmir : in_critical_strip s_mir)
      by (unfold in_critical_strip, in_unit_open, s_mir; cbn [fst snd]; lra).
    destruct (hp_strip_unconditional_realization W gs alpha s HW Hgs Hs)
      as [_ [Heig1 [Heig2 _]]].
    destruct (hp_strip_idele_bridge s Hs) as [Hlog [_ [Hprod_id _]]].
    destruct (cayley_S1_strip_mirror_and_trichotomy s Hs) as [Hprod_c [_ [_ Hgt_c]]].
    change (1 - fst s, snd s) with s_mir in Hprod_id, Hprod_c.
    assert (Hid_pos : 0 < idele_norm (strip_idele s)) by (unfold idele_norm; apply exp_pos).
    assert (Hid_lt1 : idele_norm (strip_idele s) < 1).
    { unfold idele_norm; rewrite Hlog, <- exp_0.
      apply exp_increasing; unfold u_sign_mirror, s; cbn [fst]; lra. }
    assert (Hgt1_c : 1 < c_norm2 (cayley_S1 (hp_strip_lam s)))
      by (apply (proj1 Hgt_c); unfold s; cbn [fst]; lra).
    split; [exact Hs |].
    split; [exact Hmir |].
    split; [exact Heig1 |].
    split; [exact Heig2 |].
    split; [exact Hprod_id |].
    split; [exact Hprod_c |].
    assert (Hmid_pos : 0 < idele_norm (strip_idele s_mir)) by (unfold idele_norm; apply exp_pos).
    assert (Hcm_nn : 0 <= c_norm2 (cayley_S1 (hp_strip_lam s_mir)))
      by (unfold c_norm2; pose proof (Rle_0_sqr (fst (cayley_S1 (hp_strip_lam s_mir))));
          pose proof (Rle_0_sqr (snd (cayley_S1 (hp_strip_lam s_mir)))); unfold Rsqr in *; nra).
    split; [exact Hid_lt1 |].
    split; [nra |].
    split; [nra | exact Hgt1_c].
Qed.
