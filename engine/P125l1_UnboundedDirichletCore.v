(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125l1_UnboundedDirichletCore.v — Constructive Infinite-Series Evaluators,
 *   Uniform-in-[t] Tail Bounds, and Global Continuity on [R] for [L(sigma + i*t, chi)].
 *
 *  Part 1 of the unbounded wavy-plane FFT suite ([P125l1]–[P125l4]).
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical] imports.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia Rseries SeqProp Ranalysis1 MVT RiemannInt.
From SBP Require Import N05_ContinuousLine
                        N07_ComplexLine
                        N09_RadialDecayLine
                        P00P_SbpLogHeights
                        P00R_CylinderEquivalence
                        P85f_ComplexDirichlet
                        P87k_DirichletCylinderL
                        P125j_ZetaSubstitutedDirichletL
                        P125k_ComplexFftWavyPlane.
Import ListNotations.

Open Scope R_scope.

Lemma CV_const : forall c : R, Un_cv (fun _ => c) c.
Proof.
  intros c eps Heps; exists 0%nat; intros n _.
  unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; [exact Heps | reflexivity].
Qed.

(** ========================================================================= *)
(** 1. CONSTRUCTIVE INFINITE-SERIES EVALUATORS, UNIFORM TAIL & CONTINUITY     *)
(** ========================================================================= *)

Lemma Un_cv_exists_to_sig : forall u,
  (exists L : R, Un_cv u L) -> { L : R | Un_cv u L }.
Proof.
  intros u Hex.
  assert (Hc : Cauchy_crit u) by (destruct Hex as [L HL]; exact (CV_Cauchy u (exist _ L HL))).
  exact (R_complete u Hc).
Qed.

Lemma c_lim_exists_to_sig : forall u,
  (exists L : C, c_lim u L) -> { L : C | c_lim u L }.
Proof.
  intros u Hex.
  assert (Hr : exists Lr : R, Un_cv (fun n => fst (u n)) Lr)
    by (destruct Hex as [[Lr Li] [H1 _]]; exists Lr; exact H1).
  assert (Hi : exists Li : R, Un_cv (fun n => snd (u n)) Li)
    by (destruct Hex as [[Lr Li] [_ H2]]; exists Li; exact H2).
  destruct (Un_cv_exists_to_sig _ Hr) as [Lr HLr].
  destruct (Un_cv_exists_to_sig _ Hi) as [Li HLi].
  exists (Lr, Li); exact (conj HLr HLi).
Qed.

Definition dirichlet_L_val (M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (t : R) : C :=
  proj1_sig (c_lim_exists_to_sig _ (dirichlet_L_converges_re_gt_1 M chi (sg, t) Hchi Hsg)).

Lemma dirichlet_L_val_spec : forall M chi Hchi sg Hsg t,
  c_lim (dirichlet_L_partial chi (sg, t)) (dirichlet_L_val M chi Hchi sg Hsg t).
Proof.
  intros; exact (proj2_sig (c_lim_exists_to_sig _ (dirichlet_L_converges_re_gt_1 M chi (sg, t) Hchi Hsg))).
Qed.

Definition pseries_val (sg : R) (Hsg : 1 < sg) : R :=
  proj1_sig (Un_cv_exists_to_sig _ (pseries_converges_gt_1 sg Hsg)).

Lemma pseries_val_spec : forall sg Hsg,
  Un_cv (Rsum_nat (radial_decay sg)) (pseries_val sg Hsg).
Proof.
  intros; exact (proj2_sig (Un_cv_exists_to_sig _ (pseries_converges_gt_1 sg Hsg))).
Qed.

Lemma dirichlet_L_parseval_term_conv : forall M chi,
  is_dirichlet_cyl M chi ->
  forall sg, 1 < sg ->
  exists E : R, Un_cv (Rsum_nat (fun k => c_norm2 (cyl_decode (chi (S k))) * radial_decay (2 * sg) k)) E.
Proof.
  intros M chi Hchi sg Hsg.
  apply Rsum_nat_converges_of_pseries_dom with (B := 1) (sg := 2 * sg); [lra | lra |].
  intro k.
  pose proof (cyl_unit_or_zero_abs_le_1 (chi (S k)) (dchi_unit M chi Hchi (S k))) as Ha.
  pose proof (c_abs_nonneg (cyl_decode (chi (S k)))) as Hnn.
  pose proof (radial_decay_nonneg (2 * sg) k) as Hr.
  rewrite <- c_abs_sq, Rabs_pos_eq by (apply Rmult_le_pos; nra).
  assert (Hsq : c_abs (cyl_decode (chi (S k))) * c_abs (cyl_decode (chi (S k))) <= 1) by nra.
  nra.
Qed.

Definition dirichlet_L_parseval_energy (M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) : R :=
  proj1_sig (Un_cv_exists_to_sig _ (dirichlet_L_parseval_term_conv M chi Hchi sg Hsg)).

Lemma dirichlet_L_parseval_energy_spec : forall M chi Hchi sg Hsg,
  Un_cv (Rsum_nat (fun k => c_norm2 (cyl_decode (chi (S k))) * radial_decay (2 * sg) k))
        (dirichlet_L_parseval_energy M chi Hchi sg Hsg).
Proof.
  intros; exact (proj2_sig (Un_cv_exists_to_sig _ (dirichlet_L_parseval_term_conv M chi Hchi sg Hsg))).
Qed.

Lemma c_norm2_lim : forall u L,
  c_lim u L -> Un_cv (fun n => c_norm2 (u n)) (c_norm2 L).
Proof.
  intros u [a b] [Hr Hi].
  unfold c_norm2; cbn [fst snd] in *.
  exact (CV_plus _ _ _ _ (CV_mult _ _ _ _ Hr Hr) (CV_mult _ _ _ _ Hi Hi)).
Qed.

Lemma Un_cv_le_const : forall u L B,
  Un_cv u L ->
  (exists N0, forall n, (N0 <= n)%nat -> u n <= B) ->
  L <= B.
Proof.
  intros u L B Hu [N0 HN0].
  destruct (Rle_or_lt L B) as [Hle | Hgt]; [exact Hle |].
  exfalso.
  destruct (Hu ((L - B) / 2) ltac:(lra)) as [N1 HN1].
  set (n := Nat.max N0 N1).
  pose proof (HN0 n (Nat.le_max_l _ _)).
  pose proof (HN1 n (Nat.le_max_r _ _)) as Hd.
  unfold R_dist in Hd.
  assert (L - u n < (L - B) / 2)
    by (rewrite Rabs_minus_sym in Hd; eapply Rle_lt_trans; [apply Rle_abs | exact Hd]).
  lra.
Qed.

Lemma c_lim_dist_le : forall u L z B,
  c_lim u L ->
  0 <= B ->
  (exists N0, forall n, (N0 <= n)%nat -> c_abs (c_sub (u n) z) <= B) ->
  c_abs (c_sub L z) <= B.
Proof.
  intros u L z B [Hr Hi] HB [N0 HN0].
  assert (Hsub : c_lim (fun n => c_sub (u n) z) (c_sub L z)).
  { unfold c_lim, c_sub; cbn [fst snd]; split;
      [exact (CV_minus _ _ _ _ Hr (CV_const (fst z))) |
       exact (CV_minus _ _ _ _ Hi (CV_const (snd z)))]. }
  assert (Hsq : c_norm2 (c_sub L z) <= B * B).
  { apply Un_cv_le_const with (u := fun n => c_norm2 (c_sub (u n) z)).
    - exact (c_norm2_lim _ _ Hsub).
    - exists N0; intros n Hn.
      pose proof (HN0 n Hn) as Hbd.
      pose proof (c_abs_nonneg (c_sub (u n) z)).
      rewrite <- c_abs_sq; nra. }
  unfold c_abs.
  rewrite <- (sqrt_square B HB).
  apply sqrt_le_1_alt; exact Hsq.
Qed.

Lemma c_lim_sub : forall u v L M,
  c_lim u L -> c_lim v M -> c_lim (fun n => c_sub (u n) (v n)) (c_sub L M).
Proof.
  intros u v L M [Hr1 Hi1] [Hr2 Hi2]; unfold c_lim, c_sub; cbn [fst snd]; split;
    [exact (CV_minus _ _ _ _ Hr1 Hr2) | exact (CV_minus _ _ _ _ Hi1 Hi2)].
Qed.

Lemma Rsum_nat_mono_le : forall f N K,
  (forall k, 0 <= f k) -> (N <= K)%nat -> Rsum_nat f N <= Rsum_nat f K.
Proof.
  intros f N K Hf Hle.
  induction K as [| k IH]; [assert (N = 0%nat) by lia; subst; lra |].
  destruct (le_lt_dec N k); [cbn [Rsum_nat]; pose proof (Hf k); pose proof (IH ltac:(lia)); lra |
                             assert (N = S k) by lia; subst; lra].
Qed.

Lemma dirichlet_L_diff_partial_bound : forall M chi sg N K t,
  is_dirichlet_cyl M chi ->
  (N <= K)%nat ->
  c_abs (c_sub (dirichlet_L_partial chi (sg, t) K)
               (dirichlet_L_partial chi (sg, t) N)) <=
  Rsum_nat (radial_decay sg) K - Rsum_nat (radial_decay sg) N.
Proof.
  intros M chi sg N K t Hchi HNK.
  induction K as [| k IH]; [assert (N = 0%nat) by lia; subst;
    replace (c_sub (dirichlet_L_partial chi (sg, t) 0%nat) (dirichlet_L_partial chi (sg, t) 0%nat)) with c_zero
      by (destruct (dirichlet_L_partial chi (sg, t) 0%nat); unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring);
    unfold c_abs, c_norm2, c_zero; cbn [fst snd];
    replace (0 * 0 + 0 * 0) with 0 by ring; rewrite sqrt_0; lra |].
  destruct (le_lt_dec N k) as [Hle | Hgt].
  - pose proof (IH Hle) as Hih.
    assert (Hstep : c_sub (dirichlet_L_partial chi (sg, t) (S k))
                          (dirichlet_L_partial chi (sg, t) N) =
                    c_add (c_sub (dirichlet_L_partial chi (sg, t) k)
                                 (dirichlet_L_partial chi (sg, t) N))
                          (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t)))).
    { unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1; cbn [c_sum].
      destruct (c_sum (fun j => c_mul (cyl_decode (chi (S j))) (nat_cpow_neg (S j) (sg, t))) k),
               (c_sum (fun j => c_mul (cyl_decode (chi (S j))) (nat_cpow_neg (S j) (sg, t))) N),
               (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t)));
        unfold c_sub, c_add; cbn [fst snd]; f_equal; ring. }
    rewrite Hstep.
    apply Rle_trans with
      (c_abs (c_sub (dirichlet_L_partial chi (sg, t) k) (dirichlet_L_partial chi (sg, t) N)) +
       c_abs (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))));
      [apply c_abs_triang |].
    rewrite c_abs_mul, nat_cpow_neg_abs; cbn [fst].
    pose proof (cyl_unit_or_zero_abs_le_1 (chi (S k)) (dchi_unit M chi Hchi (S k))) as Hu.
    pose proof (exp_pos (- sg * ln (INR (S k)))).
    change (exp (- sg * ln (INR (S k)))) with (radial_decay sg k) in *.
    cbn [Rsum_nat]; nra.
  - assert (N = S k) by lia; subst N.
    replace (c_sub (dirichlet_L_partial chi (sg, t) (S k)) (dirichlet_L_partial chi (sg, t) (S k))) with c_zero
      by (destruct (dirichlet_L_partial chi (sg, t) (S k)); unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
    unfold c_abs, c_norm2, c_zero; cbn [fst snd];
    replace (0 * 0 + 0 * 0) with 0 by ring; rewrite sqrt_0; lra.
Qed.

Theorem dirichlet_L_uniform_tail : forall M chi Hchi sg Hsg,
  (forall (t : R) (N : nat),
    c_abs (c_sub (dirichlet_L_val M chi Hchi sg Hsg t)
                 (dirichlet_L_partial chi (sg, t) N)) <=
    pseries_val sg Hsg - Rsum_nat (radial_decay sg) N) /\
  (forall eps : R, 0 < eps ->
    exists N0 : nat, forall (N : nat), (N0 <= N)%nat -> forall t : R,
      c_abs (c_sub (dirichlet_L_val M chi Hchi sg Hsg t)
                   (dirichlet_L_partial chi (sg, t) N)) < eps).
Proof.
  intros M chi Hchi sg Hsg.
  assert (Htail : forall t N,
    c_abs (c_sub (dirichlet_L_val M chi Hchi sg Hsg t)
                 (dirichlet_L_partial chi (sg, t) N)) <=
    pseries_val sg Hsg - Rsum_nat (radial_decay sg) N).
  { intros t N.
    set (B := pseries_val sg Hsg - Rsum_nat (radial_decay sg) N).
    assert (Hp_ge : forall K, Rsum_nat (radial_decay sg) K <= pseries_val sg Hsg).
    { intro K.
      assert (Hlim : Un_cv (fun m => Rsum_nat (radial_decay sg) m - Rsum_nat (radial_decay sg) K)
                           (pseries_val sg Hsg - Rsum_nat (radial_decay sg) K))
        by exact (CV_minus _ _ _ _ (pseries_val_spec sg Hsg) (CV_const _)).
      assert (Hnn : 0 <= pseries_val sg Hsg - Rsum_nat (radial_decay sg) K).
      { destruct (Rle_or_lt 0 (pseries_val sg Hsg - Rsum_nat (radial_decay sg) K)); [lra |].
        exfalso. set (d := Rsum_nat (radial_decay sg) K - pseries_val sg Hsg).
        destruct (Hlim (d / 2) ltac:(unfold d; lra)) as [N1 HN1].
        pose proof (HN1 (Nat.max K N1) (Nat.le_max_r _ _)) as Hd; unfold R_dist in Hd.
        pose proof (Rsum_nat_mono_le (radial_decay sg) K (Nat.max K N1)
                      (radial_decay_nonneg sg) (Nat.le_max_l _ _)).
        assert (Rabs (Rsum_nat (radial_decay sg) (Nat.max K N1) - Rsum_nat (radial_decay sg) K -
                      (pseries_val sg Hsg - Rsum_nat (radial_decay sg) K)) < d / 2) by exact Hd.
        pose proof (Rle_abs (Rsum_nat (radial_decay sg) (Nat.max K N1) - Rsum_nat (radial_decay sg) K -
                             (pseries_val sg Hsg - Rsum_nat (radial_decay sg) K))).
        unfold d in *; lra. }
      lra. }
    assert (HB : 0 <= B) by (unfold B; pose proof (Hp_ge N); lra).
    apply (c_lim_dist_le (dirichlet_L_partial chi (sg, t))
             (dirichlet_L_val M chi Hchi sg Hsg t)
             (dirichlet_L_partial chi (sg, t) N) B
             (dirichlet_L_val_spec M chi Hchi sg Hsg t) HB).
    exists N; intros K HK.
    eapply Rle_trans; [exact (dirichlet_L_diff_partial_bound M chi sg N K t Hchi HK) |].
    unfold B; pose proof (Hp_ge K); lra. }
  split; [exact Htail |].
  intros eps Heps.
  destruct (pseries_val_spec sg Hsg eps Heps) as [N0 HN0].
  exists N0; intros N HN t.
  apply Rle_lt_trans with (pseries_val sg Hsg - Rsum_nat (radial_decay sg) N); [apply Htail |].
  pose proof (HN0 N HN) as Hd; unfold R_dist in Hd.
  rewrite Rabs_minus_sym in Hd; eapply Rle_lt_trans; [apply Rle_abs | exact Hd].
Qed.

Lemma dirichlet_L_uniform_bound : forall M chi Hchi sg Hsg,
  (forall (t : R) (N : nat), c_abs (dirichlet_L_partial chi (sg, t) N) <= pseries_val sg Hsg) /\
  (forall t : R, c_abs (dirichlet_L_val M chi Hchi sg Hsg t) <= pseries_val sg Hsg).
Proof.
  intros M chi Hchi sg Hsg.
  assert (H0 : forall t, dirichlet_L_partial chi (sg, t) 0%nat = c_zero) by reflexivity.
  assert (Hpart : forall t N, c_abs (dirichlet_L_partial chi (sg, t) N) <= pseries_val sg Hsg).
  { intros t N.
    pose proof (dirichlet_L_diff_partial_bound M chi sg 0%nat N t Hchi (Nat.le_0_l N)) as Hd.
    rewrite H0 in Hd.
    replace (c_sub (dirichlet_L_partial chi (sg, t) N) c_zero)
      with (dirichlet_L_partial chi (sg, t) N) in Hd
      by (destruct (dirichlet_L_partial chi (sg, t) N); unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
    cbn [Rsum_nat] in Hd.
    pose proof (proj1 (dirichlet_L_uniform_tail M chi Hchi sg Hsg) t N) as Ht.
    assert (Hnn : 0 <= c_abs (c_sub (dirichlet_L_val M chi Hchi sg Hsg t)
                                    (dirichlet_L_partial chi (sg, t) N))) by apply c_abs_nonneg.
    lra. }
  split; [exact Hpart |].
  intro t.
  pose proof (proj1 (dirichlet_L_uniform_tail M chi Hchi sg Hsg) t 0%nat) as Ht.
  rewrite H0 in Ht; cbn [Rsum_nat] in Ht.
  replace (c_sub (dirichlet_L_val M chi Hchi sg Hsg t) c_zero)
    with (dirichlet_L_val M chi Hchi sg Hsg t) in Ht
    by (destruct (dirichlet_L_val M chi Hchi sg Hsg t); unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
  lra.
Qed.

Lemma continuity_pt_lin_sin : forall a x, continuity_pt (fun t => sin (a * t)) x.
Proof.
  intros a x.
  apply (continuity_pt_comp (fun t => a * t) sin x).
  - apply derivable_continuous_pt; exists a.
    intros e He; exists (mkposreal 1 ltac:(lra)); intros h Hh _.
    replace ((a * (x + h) - a * x) / h - a) with 0 by (field; exact Hh).
    rewrite Rabs_R0; exact He.
  - apply derivable_continuous_pt; eexists; apply derivable_pt_lim_sin.
Qed.

Lemma continuity_pt_lin_cos : forall a x, continuity_pt (fun t => cos (a * t)) x.
Proof.
  intros a x.
  apply (continuity_pt_comp (fun t => a * t) cos x).
  - apply derivable_continuous_pt; exists a.
    intros e He; exists (mkposreal 1 ltac:(lra)); intros h Hh _.
    replace ((a * (x + h) - a * x) / h - a) with 0 by (field; exact Hh).
    rewrite Rabs_R0; exact He.
  - apply derivable_continuous_pt; eexists; apply derivable_pt_lim_cos.
Qed.

Lemma continuity_pt_eq : forall f g x,
  (forall t, f t = g t) -> continuity_pt g x -> continuity_pt f x.
Proof.
  intros f g x Heq Hg eps Heps.
  destruct (Hg eps Heps) as [d [Hd Hc]]; exists d; split; [exact Hd |].
  intros y Hy; rewrite !Heq; exact (Hc y Hy).
Qed.

Lemma nat_cpow_neg_eval : forall n sg t,
  nat_cpow_neg n (sg, t) =
  (exp (- sg * ln (INR n)) * cos (- ln (INR n) * t),
   exp (- sg * ln (INR n)) * sin (- ln (INR n) * t)).
Proof.
  intros n sg t; unfold nat_cpow_neg; rewrite c_exp_cyl_eval; cbn [fst snd].
  replace (- t * ln (INR n)) with (- ln (INR n) * t) by ring; reflexivity.
Qed.

Lemma dirichlet_L_partial_continuous : forall chi sg N,
  continuity (fun t => fst (dirichlet_L_partial chi (sg, t) N)) /\
  continuity (fun t => snd (dirichlet_L_partial chi (sg, t) N)).
Proof.
  intros chi sg N.
  induction N as [| k [IHr IHi]].
  - split; intro x; apply continuity_pt_const; unfold constant; intros; reflexivity.
  - assert (Ht : continuity (fun t => fst (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t)))) /\
                 continuity (fun t => snd (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))))).
    { destruct (cyl_decode (chi (S k))) as [ca cb]; split; intro x.
      - apply (continuity_pt_eq _ (fun t =>
          ca * (exp (- sg * ln (INR (S k))) * cos (- ln (INR (S k)) * t)) -
          cb * (exp (- sg * ln (INR (S k))) * sin (- ln (INR (S k)) * t))) x).
        + intro t; rewrite nat_cpow_neg_eval; unfold c_mul; cbn [fst snd]; ring.
        + apply continuity_pt_minus;
            [apply continuity_pt_scal; apply continuity_pt_scal; apply continuity_pt_lin_cos |
             apply continuity_pt_scal; apply continuity_pt_scal; apply continuity_pt_lin_sin].
      - apply (continuity_pt_eq _ (fun t =>
          ca * (exp (- sg * ln (INR (S k))) * sin (- ln (INR (S k)) * t)) +
          cb * (exp (- sg * ln (INR (S k))) * cos (- ln (INR (S k)) * t))) x).
        + intro t; rewrite nat_cpow_neg_eval; unfold c_mul; cbn [fst snd]; ring.
        + apply continuity_pt_plus;
            [apply continuity_pt_scal; apply continuity_pt_scal; apply continuity_pt_lin_sin |
             apply continuity_pt_scal; apply continuity_pt_scal; apply continuity_pt_lin_cos]. }
    destruct Ht as [Htr Hti]; split; intro x;
      unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1; cbn [c_sum];
      unfold c_add; cbn [fst snd];
      [exact (continuity_pt_plus _ _ x (IHr x) (Htr x)) |
       exact (continuity_pt_plus _ _ x (IHi x) (Hti x))].
Qed.

Theorem dirichlet_L_val_continuous : forall M chi Hchi sg Hsg,
  continuity (fun t => fst (dirichlet_L_val M chi Hchi sg Hsg t)) /\
  continuity (fun t => snd (dirichlet_L_val M chi Hchi sg Hsg t)) /\
  continuity (fun t => c_norm2 (dirichlet_L_val M chi Hchi sg Hsg t)).
Proof.
  intros M chi Hchi sg Hsg.
  assert (Hunif_cont : forall (f : R -> R) (fn : nat -> R -> R),
    (forall n, continuity (fn n)) ->
    (forall eps, 0 < eps -> exists N0, forall t, Rabs (f t - fn N0 t) < eps) ->
    continuity f).
  { intros f fn Hcn Hunif x eps Heps.
    destruct (Hunif (eps / 3) ltac:(lra)) as [N0 HN0].
    destruct (Hcn N0 x (eps / 3) ltac:(lra)) as [d [Hd Hcd]].
    exists d; split; [exact Hd |].
    intros y [Hdx Hy].
    specialize (Hcd y (conj Hdx Hy)).
    pose proof (HN0 x) as Hx0; pose proof (HN0 y) as Hy0.
    simpl in *; unfold Rdist in *.
    replace (f y - f x) with ((f y - fn N0 y) + (fn N0 y - fn N0 x) + (fn N0 x - f x)) by ring.
    apply Rle_lt_trans with (Rabs ((f y - fn N0 y) + (fn N0 y - fn N0 x)) + Rabs (fn N0 x - f x));
      [apply Rabs_triang |].
    apply Rle_lt_trans with (Rabs (f y - fn N0 y) + Rabs (fn N0 y - fn N0 x) + Rabs (fn N0 x - f x));
      [pose proof (Rabs_triang (f y - fn N0 y) (fn N0 y - fn N0 x)); lra |].
    rewrite (Rabs_minus_sym (fn N0 x) (f x)); lra. }
  assert (Hre : continuity (fun t => fst (dirichlet_L_val M chi Hchi sg Hsg t))).
  { apply (Hunif_cont _ (fun N t => fst (dirichlet_L_partial chi (sg, t) N))).
    - intro N; exact (proj1 (dirichlet_L_partial_continuous chi sg N)).
    - intros eps Heps.
      destruct (proj2 (dirichlet_L_uniform_tail M chi Hchi sg Hsg) eps Heps) as [N0 HN0].
      exists N0; intro t.
      apply Rle_lt_trans with (c_abs (c_sub (dirichlet_L_val M chi Hchi sg Hsg t)
                                            (dirichlet_L_partial chi (sg, t) N0)));
        [exact (proj1 (c_abs_components (c_sub (dirichlet_L_val M chi Hchi sg Hsg t)
                                               (dirichlet_L_partial chi (sg, t) N0)))) | exact (HN0 N0 (le_n N0) t)]. }
  assert (Him : continuity (fun t => snd (dirichlet_L_val M chi Hchi sg Hsg t))).
  { apply (Hunif_cont _ (fun N t => snd (dirichlet_L_partial chi (sg, t) N))).
    - intro N; exact (proj2 (dirichlet_L_partial_continuous chi sg N)).
    - intros eps Heps.
      destruct (proj2 (dirichlet_L_uniform_tail M chi Hchi sg Hsg) eps Heps) as [N0 HN0].
      exists N0; intro t.
      apply Rle_lt_trans with (c_abs (c_sub (dirichlet_L_val M chi Hchi sg Hsg t)
                                            (dirichlet_L_partial chi (sg, t) N0)));
        [exact (proj1 (proj2 (c_abs_components (c_sub (dirichlet_L_val M chi Hchi sg Hsg t)
                                                      (dirichlet_L_partial chi (sg, t) N0))))) | exact (HN0 N0 (le_n N0) t)]. }
  split; [exact Hre | split; [exact Him |]].
  intro x; unfold c_norm2.
  apply continuity_pt_plus; [apply continuity_pt_mult; apply Hre | apply continuity_pt_mult; apply Him].
Qed.

Lemma Rsum_nat_ext : forall f g K,
  (forall k, (k < K)%nat -> f k = g k) ->
  Rsum_nat f K = Rsum_nat g K.
Proof.
  intros f g K; induction K as [| k IH]; intro H; cbn [Rsum_nat]; [reflexivity |].
  rewrite (IH (fun j Hj => H j ltac:(lia))), (H k ltac:(lia)); reflexivity.
Qed.

Lemma Rsum_nat_add : forall f g K,
  Rsum_nat (fun k => f k + g k) K = Rsum_nat f K + Rsum_nat g K.
Proof.
  intros f g K; induction K as [| k IH]; cbn [Rsum_nat]; [ring | rewrite IH; ring].
Qed.

Lemma Rsum_nat_scale : forall c f K,
  Rsum_nat (fun k => c * f k) K = c * Rsum_nat f K.
Proof.
  intros c f K; induction K as [| k IH]; cbn [Rsum_nat]; [ring | rewrite IH; ring].
Qed.

Lemma c_norm2_c_sum_expand : forall f K,
  c_norm2 (c_sum f K) =
  Rsum_nat (fun n => c_norm2 (f n)) K +
  Rsum_nat (fun m => Rsum_nat (fun n => if Nat.eqb m n then 0 else fst (c_mul (f m) (c_conj (f n)))) K) K.
Proof.
  intros f K.
  assert (Hprod : c_mul (c_sum f K) (c_conj (c_sum f K)) =
    c_sum (fun m => c_sum (fun n => c_mul (f m) (c_conj (f n))) K) K).
  { rewrite c_sum_conj, <- c_sum_mul_r.
    apply c_sum_ext; intros m _.
    rewrite <- c_sum_mul_l; reflexivity. }
  apply (f_equal fst) in Hprod.
  rewrite c_mul_conj_self in Hprod; cbn [fst] in Hprod.
  rewrite (proj1 (c_sum_components _ K)) in Hprod.
  rewrite Hprod.
  assert (Hsplit : forall K0,
    Rsum_nat (fun m => fst (c_sum (fun n => c_mul (f m) (c_conj (f n))) K)) K0 =
    Rsum_nat (fun m => Rsum_nat (fun n => fst (c_mul (f m) (c_conj (f n)))) K) K0)
    by (intro K0; apply Rsum_nat_ext; intros m _; exact (proj1 (c_sum_components _ K))).
  rewrite Hsplit.
  assert (Hdiag : forall m K0,
    Rsum_nat (fun n => fst (c_mul (f m) (c_conj (f n)))) K0 =
    (if Nat.ltb m K0 then c_norm2 (f m) else 0) +
    Rsum_nat (fun n => if Nat.eqb m n then 0 else fst (c_mul (f m) (c_conj (f n)))) K0).
  { intros m K0; induction K0 as [| k IH]; cbn [Rsum_nat]; [destruct (Nat.ltb_spec m 0); [lia | ring] |].
    rewrite IH.
    destruct (Nat.eqb_spec m k) as [-> | Hne].
    - replace (Nat.ltb k k) with false by (symmetry; apply Nat.ltb_irrefl).
      replace (Nat.ltb k (S k)) with true by (symmetry; apply Nat.ltb_lt; lia).
      rewrite c_mul_conj_self; cbn [fst]; ring.
    - destruct (Nat.ltb_spec m k); destruct (Nat.ltb_spec m (S k)); try lia; ring. }
  rewrite (Rsum_nat_ext _ (fun m =>
    c_norm2 (f m) +
    Rsum_nat (fun n => if Nat.eqb m n then 0 else fst (c_mul (f m) (c_conj (f n)))) K) K).
  - exact (Rsum_nat_add _ _ K).
  - intros m Hm; rewrite Hdiag, (proj2 (Nat.ltb_lt m K) Hm); reflexivity.
Qed.

Lemma continuity_Rsum_nat : forall (f : nat -> R -> R) K,
  (forall k, (k < K)%nat -> continuity (f k)) ->
  continuity (fun t => Rsum_nat (fun k => f k t) K).
Proof.
  intros f K; induction K as [| k IH]; intro Hf; intro x; cbn [Rsum_nat].
  - apply continuity_pt_const; unfold constant; intros; reflexivity.
  - exact (continuity_pt_plus _ _ x (IH (fun j Hj => Hf j ltac:(lia)) x) (Hf k ltac:(lia) x)).
Qed.

Lemma continuity_c_mul_exp : forall (f : R -> C) w,
  continuity (fun t => fst (f t)) ->
  continuity (fun t => snd (f t)) ->
  continuity (fun t => fst (c_mul (f t) (c_exp_cyl 0 (w * t)))) /\
  continuity (fun t => snd (c_mul (f t) (c_exp_cyl 0 (w * t)))).
Proof.
  intros f w Hfr Hfi; split; intro x.
  - apply (continuity_pt_eq _ (fun t => fst (f t) * cos (w * t) - snd (f t) * sin (w * t)) x).
    + intro t; rewrite c_exp_cyl_eval, exp_0, !Rmult_1_l; unfold c_mul; cbn [fst snd]; ring.
    + exact (continuity_pt_minus _ _ x
        (continuity_pt_mult _ _ x (Hfr x) (continuity_pt_lin_cos w x))
        (continuity_pt_mult _ _ x (Hfi x) (continuity_pt_lin_sin w x))).
  - apply (continuity_pt_eq _ (fun t => fst (f t) * sin (w * t) + snd (f t) * cos (w * t)) x).
    + intro t; rewrite c_exp_cyl_eval, exp_0, !Rmult_1_l; unfold c_mul; cbn [fst snd]; ring.
    + exact (continuity_pt_plus _ _ x
        (continuity_pt_mult _ _ x (Hfr x) (continuity_pt_lin_sin w x))
        (continuity_pt_mult _ _ x (Hfi x) (continuity_pt_lin_cos w x))).
Qed.

Lemma continuity_dirichlet_term : forall (c : C) (n : nat) (sg : R),
  continuity (fun t => fst (c_mul c (nat_cpow_neg n (sg, t)))) /\
  continuity (fun t => snd (c_mul c (nat_cpow_neg n (sg, t)))).
Proof.
  intros [ca cb] n sg; split; intro x.
  - apply (continuity_pt_eq _ (fun t =>
      ca * (exp (- sg * ln (INR n)) * cos (- ln (INR n) * t)) -
      cb * (exp (- sg * ln (INR n)) * sin (- ln (INR n) * t))) x).
    + intro t; rewrite nat_cpow_neg_eval; unfold c_mul; cbn [fst snd]; ring.
    + apply continuity_pt_minus;
        [apply continuity_pt_scal; apply continuity_pt_scal; apply continuity_pt_lin_cos |
         apply continuity_pt_scal; apply continuity_pt_scal; apply continuity_pt_lin_sin].
  - apply (continuity_pt_eq _ (fun t =>
      ca * (exp (- sg * ln (INR n)) * sin (- ln (INR n) * t)) +
      cb * (exp (- sg * ln (INR n)) * cos (- ln (INR n) * t))) x).
    + intro t; rewrite nat_cpow_neg_eval; unfold c_mul; cbn [fst snd]; ring.
    + apply continuity_pt_plus;
        [apply continuity_pt_scal; apply continuity_pt_scal; apply continuity_pt_lin_sin |
         apply continuity_pt_scal; apply continuity_pt_scal; apply continuity_pt_lin_cos].
Qed.

Lemma continuity_c_mul_conj : forall (f g : R -> C),
  continuity (fun t => fst (f t)) -> continuity (fun t => snd (f t)) ->
  continuity (fun t => fst (g t)) -> continuity (fun t => snd (g t)) ->
  continuity (fun t => fst (c_mul (f t) (c_conj (g t)))).
Proof.
  intros f g Hfr Hfi Hgr Hgi x.
  apply (continuity_pt_eq _ (fun t => fst (f t) * fst (g t) + snd (f t) * snd (g t)) x).
  - intro t; unfold c_mul, c_conj; cbn [fst snd]; ring.
  - exact (continuity_pt_plus _ _ x
      (continuity_pt_mult _ _ x (Hfr x) (Hgr x))
      (continuity_pt_mult _ _ x (Hfi x) (Hgi x))).
Qed.

