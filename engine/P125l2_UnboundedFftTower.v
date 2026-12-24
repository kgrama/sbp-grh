(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125l2_UnboundedFftTower.v — Unbounded Dyadic Cooley-Tukey FFT Tower
 *   ([L -> inf], [N_L = 2^(2L)], [dt_L = 2^(-L)], [T_L = 2^L]) on [L(sigma + i*t, chi)].
 *
 *  Part 2 of the unbounded wavy-plane FFT suite ([P125l1]–[P125l4]).
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical] imports.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia Rseries SeqProp Ranalysis1 MVT.
From SBP Require Import N05_ContinuousLine
                        N07_ComplexLine
                        N09_RadialDecayLine
                        P00P_SbpLogHeights
                        P00R_CylinderEquivalence
                        P85f_ComplexDirichlet
                        P87k_DirichletCylinderL
                        P125k_ComplexFftWavyPlane
                        P125l1_UnboundedDirichletCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 2. UNBOUNDED DYADIC COOLEY-TUKEY FFT TOWER (L -> inf, N = 2^(2L))         *)
(** ========================================================================= *)

Lemma sin_le_id_nonneg : forall u, 0 <= u -> sin u <= u.
Proof.
  intros u [Hpos | <-]; [| rewrite sin_0; lra].
  assert (Hder : forall x, derivable_pt_lim (fun t => t - sin t) x (1 - cos x))
    by (intro x; apply derivable_pt_lim_minus; [apply derivable_pt_lim_id | apply derivable_pt_lim_sin]).
  assert (Hpr : forall x, derivable_pt (fun t => t - sin t) x)
    by (intro x; exists (1 - cos x); exact (Hder x)).
  destruct (MVT_cor1 (fun t => t - sin t) 0 u Hpr Hpos) as [c [Hc _]].
  rewrite (derive_pt_eq_0 _ c _ (Hpr c) (Hder c)), sin_0 in Hc.
  pose proof (COS_bound c); nra.
Qed.

Lemma cos_ge_quad_nonneg : forall u, 0 <= u -> 1 - u * u / 2 <= cos u.
Proof.
  intros u [Hpos | <-]; [| rewrite cos_0; lra].
  assert (Hder : forall x, derivable_pt_lim (fun t => cos t - (1 - t * t / 2)) x (x - sin x)).
  { intro x.
    replace (x - sin x) with (- sin x - (- x)) by ring.
    apply derivable_pt_lim_minus; [apply derivable_pt_lim_cos |].
    intros eps Heps; exists (mkposreal (2 * eps) ltac:(lra)); intros h Hh Hhd.
    replace (((1 - (x + h) * (x + h) / 2) - (1 - x * x / 2)) / h - - x) with (- h / 2) by (field; exact Hh).
    replace (- h / 2) with (- (h * / 2)) by field.
    rewrite Rabs_Ropp, Rabs_mult, (Rabs_pos_eq (/ 2)) by lra; simpl in Hhd; lra. }
  assert (Hpr : forall x, derivable_pt (fun t => cos t - (1 - t * t / 2)) x)
    by (intro x; exists (x - sin x); exact (Hder x)).
  destruct (MVT_cor1 (fun t => cos t - (1 - t * t / 2)) 0 u Hpr Hpos) as [c [Hc [Hc0 _]]].
  rewrite (derive_pt_eq_0 _ c _ (Hpr c) (Hder c)), cos_0 in Hc.
  pose proof (sin_le_id_nonneg c (Rlt_le _ _ Hc0)); nra.
Qed.

Lemma sin_ge_half_on_unit : forall th,
  Rabs th <= 1 -> Rabs th / 2 <= Rabs (sin th).
Proof.
  assert (Hpos_case : forall u, 0 <= u <= 1 -> u / 2 <= sin u).
  { intros u [[Hpos | <-] Hu1]; [| rewrite sin_0; lra].
    assert (Hder : forall x, derivable_pt_lim (fun t => sin t - t / 2) x (cos x - 1 / 2)).
    { intro x; apply derivable_pt_lim_minus; [apply derivable_pt_lim_sin |].
      intros eps Heps; exists (mkposreal 1 ltac:(lra)); intros h Hh _.
      replace (((x + h) / 2 - x / 2) / h - 1 / 2) with 0 by (field; exact Hh).
      rewrite Rabs_R0; exact Heps. }
    assert (Hpr' : forall x, derivable_pt (fun t => sin t - t / 2) x)
      by (intro x; exists (cos x - 1 / 2); exact (Hder x)).
    destruct (MVT_cor1 (fun t => sin t - t / 2) 0 u Hpr' Hpos) as [c [Hc [Hc0 Hcu]]].
    rewrite (derive_pt_eq_0 _ c _ (Hpr' c) (Hder c)), sin_0 in Hc.
    pose proof (cos_ge_quad_nonneg c (Rlt_le _ _ Hc0)); nra. }
  intros th Hth.
  destruct (Rle_or_lt 0 th) as [Hnn | Hneg].
  - rewrite (Rabs_pos_eq th Hnn) in *.
    pose proof (Hpos_case th (conj Hnn Hth)).
    rewrite Rabs_pos_eq by lra; exact H.
  - assert (Hu : 0 <= - th <= 1) by (rewrite Rabs_left in Hth by exact Hneg; lra).
    rewrite (Rabs_left th Hneg).
    pose proof (Hpos_case (- th) Hu) as Hp.
    rewrite sin_neg in Hp.
    rewrite Rabs_left1 by lra; exact Hp.
Qed.

Lemma c_abs_one_minus_exp_ge : forall th,
  Rabs th <= 1 -> Rabs th / 2 <= c_abs (c_sub c_one (c_exp_cyl 0 th)).
Proof.
  intros th Hth.
  apply Rle_trans with (Rabs (sin th)); [exact (sin_ge_half_on_unit th Hth) |].
  rewrite c_exp_cyl_eval, exp_0, !Rmult_1_l.
  replace (Rabs (sin th)) with (Rabs (snd (c_sub c_one (cos th, sin th))))
    by (unfold c_sub, c_one; cbn [snd]; replace (0 - sin th) with (- sin th) by ring; apply Rabs_Ropp).
  exact (proj1 (proj2 (c_abs_components _))).
Qed.

Lemma c_sum_exp_geom : forall th N,
  c_mul (c_sub c_one (c_exp_cyl 0 th)) (c_sum (fun j => c_exp_cyl 0 (INR j * th)) N) =
  c_sub c_one (c_exp_cyl 0 (INR N * th)).
Proof.
  intros th N; induction N as [| k IH].
  - cbn [c_sum INR]; replace (0 * th) with 0 by ring.
    rewrite (c_exp_cyl_eval 0 0), exp_0, cos_0, sin_0; destruct (c_exp_cyl 0 th); unfold c_mul, c_sub, c_one, c_zero; cbn [fst snd]; f_equal; ring.
  - cbn [c_sum].
    assert (Hdist : forall a b c, c_mul a (c_add b c) = c_add (c_mul a b) (c_mul a c))
      by (intros [a1 a2] [b1 b2] [c1 c2]; unfold c_mul, c_add; cbn [fst snd]; f_equal; ring).
    rewrite Hdist, IH.
    assert (Hstep : c_mul (c_exp_cyl 0 th) (c_exp_cyl 0 (INR k * th)) =
                    c_exp_cyl 0 (INR (S k) * th)).
    { rewrite <- c_exp_cyl_add; f_equal; [unfold cline_add; ring | rewrite S_INR; ring]. }
    assert (Hmul_sub : forall a b c, c_mul (c_sub a b) c = c_sub (c_mul a c) (c_mul b c))
      by (intros [a1 a2] [b1 b2] [c1 c2]; unfold c_mul, c_sub; cbn [fst snd]; f_equal; ring).
    rewrite Hmul_sub, Hstep.
    replace (c_mul c_one (c_exp_cyl 0 (INR k * th))) with (c_exp_cyl 0 (INR k * th))
      by (destruct (c_exp_cyl 0 (INR k * th)); unfold c_mul, c_one; cbn [fst snd]; f_equal; ring).
    destruct (c_exp_cyl 0 (INR k * th)), (c_exp_cyl 0 (INR (S k) * th));
      unfold c_add, c_sub, c_one; cbn [fst snd]; f_equal; ring.
Qed.

Definition dyadic_N (L : nat) : nat := Nat.pow 2 (2 * L).
Definition dyadic_dt (L : nat) : R := / INR (Nat.pow 2 L).

Lemma nat_lt_pow2 : forall L : nat, (L < Nat.pow 2 L)%nat.
Proof.
  induction L as [| k IH]; cbn [Nat.pow]; lia.
Qed.

Lemma dyadic_T_ge_INR : forall L : nat, INR L <= INR (Nat.pow 2 L).
Proof.
  intro L; apply le_INR; pose proof (nat_lt_pow2 L); lia.
Qed.

Lemma dyadic_fft_mode_avg_cv_0 : forall w : R,
  w <> 0 ->
  c_lim (fun L => c_scale (/ INR (dyadic_N L))
                    (c_sum (fun j => c_exp_cyl 0 (w * INR j * dyadic_dt L)) (dyadic_N L)))
        c_zero.
Proof.
  intros w Hw.
  assert (Hbd : forall L : nat,
    Rabs (w * dyadic_dt L) <= 1 ->
    c_abs (c_scale (/ INR (dyadic_N L))
            (c_sum (fun j => c_exp_cyl 0 (w * INR j * dyadic_dt L)) (dyadic_N L))) <=
    4 / (Rabs w * INR (Nat.pow 2 L))).
  { intros L Hsmall.
    set (th := w * dyadic_dt L).
    assert (HT_pos : 0 < INR (Nat.pow 2 L)) by (apply lt_0_INR; pose proof (nat_lt_pow2 L); lia).
    assert (HN_eq : INR (dyadic_N L) = INR (Nat.pow 2 L) * INR (Nat.pow 2 L)).
    { unfold dyadic_N; replace (2 * L)%nat with (L + L)%nat by lia; rewrite Nat.pow_add_r, mult_INR; reflexivity. }
    assert (HN_pos : 0 < INR (dyadic_N L)) by (rewrite HN_eq; nra).
    assert (Hgeom := c_sum_exp_geom th (dyadic_N L)).
    assert (Hsum_eq : c_sum (fun j => c_exp_cyl 0 (w * INR j * dyadic_dt L)) (dyadic_N L) =
                      c_sum (fun j => c_exp_cyl 0 (INR j * th)) (dyadic_N L))
      by (apply c_sum_ext; intros j _; f_equal; unfold th; ring).
    rewrite Hsum_eq.
    apply (f_equal c_abs) in Hgeom; rewrite c_abs_mul in Hgeom.
    assert (Hrhs : c_abs (c_sub c_one (c_exp_cyl 0 (INR (dyadic_N L) * th))) <= 2).
    { apply Rle_trans with (c_abs c_one + c_abs (c_exp_cyl 0 (INR (dyadic_N L) * th))).
      - replace (c_sub c_one (c_exp_cyl 0 (INR (dyadic_N L) * th)))
          with (c_add c_one (c_scale (-1) (c_exp_cyl 0 (INR (dyadic_N L) * th))))
          by (destruct (c_exp_cyl 0 (INR (dyadic_N L) * th)); unfold c_sub, c_add, c_scale; cbn [fst snd]; f_equal; ring).
        eapply Rle_trans; [apply c_abs_triang |].
        assert (Hsc : c_abs (c_scale (-1) (c_exp_cyl 0 (INR (dyadic_N L) * th))) =
                      c_abs (c_exp_cyl 0 (INR (dyadic_N L) * th))).
        { destruct (c_exp_cyl 0 (INR (dyadic_N L) * th)) as [a b]; unfold c_abs, c_norm2, c_scale; cbn [fst snd]; f_equal; ring. }
        rewrite Hsc; lra.
      - rewrite c_exp_cyl_abs, exp_0.
        unfold c_abs, c_norm2, c_one; cbn [fst snd]; replace (1 * 1 + 0 * 0) with 1 by ring; rewrite sqrt_1; lra. }
    assert (Hlow := c_abs_one_minus_exp_ge th Hsmall).
    assert (Hth_abs : Rabs th = Rabs w / INR (Nat.pow 2 L)).
    { unfold th, dyadic_dt, Rdiv; rewrite Rabs_mult, (Rabs_pos_eq (/ INR (Nat.pow 2 L))) by (left; apply Rinv_0_lt_compat; exact HT_pos); ring. }
    assert (Hsum_bd : c_abs (c_sum (fun j => c_exp_cyl 0 (INR j * th)) (dyadic_N L)) <=
                      4 * INR (Nat.pow 2 L) / Rabs w).
    { pose proof (c_abs_nonneg (c_sum (fun j => c_exp_cyl 0 (INR j * th)) (dyadic_N L))).
      assert (Hw_pos : 0 < Rabs w) by (apply Rabs_pos_lt; exact Hw).
      assert (Hmul : Rabs w / INR (Nat.pow 2 L) / 2 *
                     c_abs (c_sum (fun j => c_exp_cyl 0 (INR j * th)) (dyadic_N L)) <= 2)
        by (rewrite <- Hth_abs; nra).
      apply Rmult_le_reg_l with (Rabs w / INR (Nat.pow 2 L) / 2); [apply Rdiv_lt_0_compat; [apply Rdiv_lt_0_compat; lra | lra] |].
      replace (Rabs w / INR (Nat.pow 2 L) / 2 * (4 * INR (Nat.pow 2 L) / Rabs w)) with 2 by (field; split; lra).
      exact Hmul. }
    assert (Hsc_abs : forall c z, 0 <= c -> c_abs (c_scale c z) = c * c_abs z).
    { intros c [a b] Hc; unfold c_abs, c_norm2, c_scale; cbn [fst snd].
      replace (c * a * (c * a) + c * b * (c * b)) with ((c * c) * (a * a + b * b)) by ring.
      rewrite sqrt_mult by nra; rewrite sqrt_square by exact Hc; reflexivity. }
    rewrite Hsc_abs by (left; apply Rinv_0_lt_compat; exact HN_pos).
    apply Rle_trans with (/ INR (dyadic_N L) * (4 * INR (Nat.pow 2 L) / Rabs w));
      [apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; exact HN_pos | exact Hsum_bd] |].
    rewrite HN_eq; right; field; split; [lra | apply Rabs_no_R0; exact Hw]. }
  assert (Habs_cv : Un_cv (fun L => c_abs (c_scale (/ INR (dyadic_N L))
    (c_sum (fun j => c_exp_cyl 0 (w * INR j * dyadic_dt L)) (dyadic_N L)))) 0).
  { intros eps Heps.
    assert (Hw_pos : 0 < Rabs w) by (apply Rabs_pos_lt; exact Hw).
    set (B := Rmax (Rabs w) (4 / (Rabs w * eps)) + 1).
    exists (Z.to_nat (Z.max 0 (up B))). intros L HL.
    assert (HT_gt : B < INR (Nat.pow 2 L)).
    { apply Rlt_le_trans with (IZR (up B)); [exact (proj1 (archimed B)) |].
      apply Rle_trans with (IZR (Z.max 0 (up B))); [apply IZR_le; lia |].
      apply Rle_trans with (INR L); [rewrite INR_IZR_INZ; apply IZR_le; rewrite <- (Z2Nat.id (Z.max 0 (up B))) by lia; lia |].
      exact (dyadic_T_ge_INR L). }
    assert (HT_pos : 0 < INR (Nat.pow 2 L)) by (apply lt_0_INR; pose proof (nat_lt_pow2 L); lia).
    assert (Hsmall : Rabs (w * dyadic_dt L) <= 1).
    { unfold dyadic_dt; rewrite Rabs_mult, (Rabs_pos_eq (/ INR (Nat.pow 2 L))) by (left; apply Rinv_0_lt_compat; exact HT_pos).
      assert (Rabs w <= INR (Nat.pow 2 L)) by (unfold B in HT_gt; pose proof (Rmax_l (Rabs w) (4 / (Rabs w * eps))); lra).
      apply Rmult_le_reg_r with (INR (Nat.pow 2 L)); [exact HT_pos |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra; exact H. }
    unfold R_dist; rewrite Rminus_0_r, Rabs_pos_eq by apply c_abs_nonneg.
    apply Rle_lt_trans with (4 / (Rabs w * INR (Nat.pow 2 L))); [exact (Hbd L Hsmall) |].
    assert (4 / (Rabs w * eps) < INR (Nat.pow 2 L)) by (unfold B in HT_gt; pose proof (Rmax_r (Rabs w) (4 / (Rabs w * eps))); lra).
    apply Rmult_lt_reg_r with (Rabs w * INR (Nat.pow 2 L)); [nra |].
    unfold Rdiv; replace (4 * / (Rabs w * INR (Nat.pow 2 L)) * (Rabs w * INR (Nat.pow 2 L))) with 4 by (field; nra).
    assert (H4 : 4 < eps * Rabs w * INR (Nat.pow 2 L)).
    { apply Rmult_lt_compat_l with (r := Rabs w * eps) in H; [| nra].
      replace (Rabs w * eps * (4 / (Rabs w * eps))) with 4 in H by (field; split; lra).
      replace (eps * Rabs w * INR (Nat.pow 2 L)) with (Rabs w * eps * INR (Nat.pow 2 L)) by ring.
      exact H. }
    replace (eps * (Rabs w * INR (Nat.pow 2 L))) with (eps * Rabs w * INR (Nat.pow 2 L)) by ring.
    exact H4. }
  split; intros eps Heps; destruct (Habs_cv eps Heps) as [N HN]; exists N; intros L HL;
    specialize (HN L HL); unfold R_dist in *; cbn [fst snd] in *;
    rewrite Rminus_0_r in *; rewrite Rabs_pos_eq in HN by apply c_abs_nonneg;
    [exact (Rle_lt_trans _ _ _ (proj1 (c_abs_components _)) HN) |
     exact (Rle_lt_trans _ _ _ (proj1 (proj2 (c_abs_components _))) HN)].
Qed.

Definition dyadic_fft_mod_bin0 (M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (w : R) (L : nat) : C :=
  let N := dyadic_N L in
  let dt := dyadic_dt L in
  let xs := map (fun j => c_mul (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))
                                (c_exp_cyl 0 (w * INR j * dt))) (seq 0 N) in
  c_scale (/ INR N) (nth 0%nat (fft_radix2 (2 * L) xs) c_zero).

Lemma dyadic_fft_bin0_eq_avg : forall M chi Hchi sg Hsg w L,
  dyadic_fft_mod_bin0 M chi Hchi sg Hsg w L =
  c_scale (/ INR (dyadic_N L))
    (c_sum (fun j => c_mul (dirichlet_L_val M chi Hchi sg Hsg (INR j * dyadic_dt L))
                           (c_exp_cyl 0 (w * INR j * dyadic_dt L))) (dyadic_N L)).
Proof.
  intros M chi Hchi sg Hsg w L; unfold dyadic_fft_mod_bin0.
  set (N := dyadic_N L); set (dt := dyadic_dt L).
  set (xs := map (fun j => c_mul (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))
                                 (c_exp_cyl 0 (w * INR j * dt))) (seq 0 N)).
  assert (Hlen : length xs = Nat.pow 2 (2 * L)) by (unfold xs, N, dyadic_N; rewrite length_map, length_seq; reflexivity).
  assert (HN : (1 <= N)%nat) by (unfold N, dyadic_N; pose proof (nat_lt_pow2 (2 * L)); lia).
  rewrite (fft_radix2_eq_dft (2 * L) xs Hlen).
  rewrite (nth_dft N xs 0%nat Hlen ltac:(lia)).
  f_equal; unfold dft_bin; apply c_sum_ext; intros j Hj.
  unfold xs; rewrite nth_map_seq by exact Hj.
  replace (0 * j)%nat with 0%nat by lia; change (Z.of_nat 0%nat) with 0%Z; rewrite omega_0.
  set (z := c_mul (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt)) (c_exp_cyl 0 (w * INR j * dt))).
  destruct z as [za zb]; unfold c_mul, c_one; cbn [fst snd]; f_equal; ring.
Qed.

Theorem unbounded_fft_tower_extract_L : forall M chi Hchi sg Hsg,
  (forall m : nat, (1 <= m)%nat ->
    c_lim (dyadic_fft_mod_bin0 M chi Hchi sg Hsg (ln (INR m)))
          (c_mul (cyl_decode (chi m)) (nat_cpow_neg m (sg, 0)))) /\
  (forall w : R, (forall n : nat, (1 <= n)%nat -> w <> ln (INR n)) ->
    c_lim (dyadic_fft_mod_bin0 M chi Hchi sg Hsg w) c_zero).
Proof.
  intros M chi Hchi sg Hsg.
  assert (Happrox : forall (w : R) (tgt : C),
    (forall eps : R, 0 < eps ->
      exists K : nat,
        (forall t : R, c_abs (c_sub (dirichlet_L_val M chi Hchi sg Hsg t)
                                    (dirichlet_L_partial chi (sg, t) K)) < eps / 2) /\
        c_lim (fun L => c_scale (/ INR (dyadic_N L))
                (c_sum (fun j => c_mul (dirichlet_L_partial chi (sg, INR j * dyadic_dt L) K)
                                       (c_exp_cyl 0 (w * INR j * dyadic_dt L))) (dyadic_N L)))
              tgt) ->
    c_lim (dyadic_fft_mod_bin0 M chi Hchi sg Hsg w) tgt).
  { intros w tgt Hax.
    assert (Hdist : forall eps, 0 < eps -> exists N0, forall L, (N0 <= L)%nat ->
      c_abs (c_sub (dyadic_fft_mod_bin0 M chi Hchi sg Hsg w L) tgt) < eps).
    { intros eps Heps.
      destruct (Hax eps Heps) as [K [Htail [Hr Hi]]].
      destruct (Hr (eps / 4) ltac:(lra)) as [N1 HN1].
      destruct (Hi (eps / 4) ltac:(lra)) as [N2 HN2].
      exists (Nat.max N1 N2); intros L HL.
      rewrite dyadic_fft_bin0_eq_avg.
      set (N := dyadic_N L); set (dt := dyadic_dt L).
      set (AK := c_scale (/ INR N)
                   (c_sum (fun j => c_mul (dirichlet_L_partial chi (sg, INR j * dt) K)
                                          (c_exp_cyl 0 (w * INR j * dt))) N)).
      set (AL := c_scale (/ INR N)
                   (c_sum (fun j => c_mul (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))
                                          (c_exp_cyl 0 (w * INR j * dt))) N)).
      replace (c_sub AL tgt) with (c_add (c_sub AL AK) (c_sub AK tgt))
        by (destruct AL, AK, tgt; unfold c_sub, c_add; cbn [fst snd]; f_equal; ring).
      apply Rle_lt_trans with (c_abs (c_sub AL AK) + c_abs (c_sub AK tgt)); [apply c_abs_triang |].
      assert (HN_pos : 0 < INR N) by (apply lt_0_INR; unfold N, dyadic_N; pose proof (nat_lt_pow2 (2 * L)); lia).
      assert (Hdiff_bd : c_abs (c_sub AL AK) < eps / 2).
      { assert (Hsub_eq : c_sub AL AK = c_scale (/ INR N)
          (c_sum (fun j => c_mul (c_sub (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))
                                        (dirichlet_L_partial chi (sg, INR j * dt) K))
                                 (c_exp_cyl 0 (w * INR j * dt))) N)).
        { assert (Hs : forall f g, c_sub (c_sum f N) (c_sum g N) = c_sum (fun j => c_sub (f j) (g j)) N).
          { intros f g; clear; induction N as [| k IH]; cbn [c_sum];
              [unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring |
               rewrite <- IH; destruct (c_sum f k), (c_sum g k), (f k), (g k); unfold c_sub, c_add; cbn [fst snd]; f_equal; ring]. }
          assert (Hsc_sub : forall s a b, c_sub (c_scale s a) (c_scale s b) = c_scale s (c_sub a b))
            by (intros s [a1 a2] [b1 b2]; unfold c_sub, c_scale; cbn [fst snd]; f_equal; ring).
          unfold AL, AK; rewrite Hsc_sub, Hs; f_equal; apply c_sum_ext; intros j _.
          destruct (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt)),
                   (dirichlet_L_partial chi (sg, INR j * dt) K),
                   (c_exp_cyl 0 (w * INR j * dt));
            unfold c_sub, c_mul; cbn [fst snd]; f_equal; ring. }
        rewrite Hsub_eq.
        assert (Hsc_abs : forall c z, 0 <= c -> c_abs (c_scale c z) = c * c_abs z).
        { intros c [a b] Hc; unfold c_abs, c_norm2, c_scale; cbn [fst snd].
          replace (c * a * (c * a) + c * b * (c * b)) with ((c * c) * (a * a + b * b)) by ring.
          rewrite sqrt_mult by nra; rewrite sqrt_square by exact Hc; reflexivity. }
        rewrite Hsc_abs by (left; apply Rinv_0_lt_compat; exact HN_pos).
        eapply Rle_lt_trans; [apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; exact HN_pos | apply c_sum_triangle] |].
        assert (Hsum_lt : Rsum_nat (fun j => c_abs (c_mul (c_sub (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))
                                                                (dirichlet_L_partial chi (sg, INR j * dt) K))
                                                         (c_exp_cyl 0 (w * INR j * dt)))) N <
                          INR N * (eps / 2)).
        { clear - Htail HN_pos.
          assert (Hgen : forall K0, (1 <= K0)%nat ->
            Rsum_nat (fun j => c_abs (c_mul (c_sub (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))
                                                   (dirichlet_L_partial chi (sg, INR j * dt) K))
                                            (c_exp_cyl 0 (w * INR j * dt)))) K0 <
            INR K0 * (eps / 2)).
          { induction K0 as [| k IH]; intro HK0; [lia |].
            cbn [Rsum_nat]; rewrite c_abs_mul, c_exp_cyl_abs, exp_0, Rmult_1_r.
            destruct k as [| k'].
            - cbn [Rsum_nat]; change (INR 1) with 1; pose proof (Htail (INR 0 * dt)); lra.
            - pose proof (IH ltac:(lia)); pose proof (Htail (INR (S k') * dt)); rewrite (S_INR (S k')); lra. }
          exact (Hgen N ltac:(unfold N, dyadic_N; pose proof (nat_lt_pow2 (2 * L)); lia)). }
        apply Rmult_lt_compat_l with (r := / INR N) in Hsum_lt; [| apply Rinv_0_lt_compat; exact HN_pos].
        replace (/ INR N * (INR N * (eps / 2))) with (eps / 2) in Hsum_lt by (field; lra).
        exact Hsum_lt. }
      assert (HAK_lt : c_abs (c_sub AK tgt) < eps / 2).
      { pose proof (HN1 L (Nat.le_trans _ _ _ (Nat.le_max_l _ _) HL)) as H1.
        pose proof (HN2 L (Nat.le_trans _ _ _ (Nat.le_max_r _ _) HL)) as H2.
        unfold R_dist in H1, H2; unfold c_abs, c_norm2, c_sub; cbn [fst snd].
        set (a := fst AK - fst tgt); set (b := snd AK - snd tgt).
        assert (a * a + b * b < (eps / 2) * (eps / 2)).
        { pose proof (Rabs_def2 a (eps / 4) H1); pose proof (Rabs_def2 b (eps / 4) H2); nra. }
        rewrite <- (sqrt_square (eps / 2)) by lra.
        apply sqrt_lt_1_alt; split; [pose proof (Rle_0_sqr a); pose proof (Rle_0_sqr b); unfold Rsqr in *; nra | exact H]. }
      lra. }
    split; intros eps Heps; destruct (Hdist eps Heps) as [N0 HN0]; exists N0; intros L HL;
      specialize (HN0 L HL); unfold R_dist;
      [exact (Rle_lt_trans _ _ _ (proj1 (c_abs_components _)) HN0) |
       exact (Rle_lt_trans _ _ _ (proj1 (proj2 (c_abs_components _))) HN0)]. }
  assert (Hterm_lim : forall (w : R) (k : nat),
    c_lim (fun L => c_scale (/ INR (dyadic_N L))
            (c_sum (fun j => c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, INR j * dyadic_dt L)))
                                   (c_exp_cyl 0 (w * INR j * dyadic_dt L))) (dyadic_N L)))
          (if Req_EM_T w (ln (INR (S k)))
           then c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))
           else c_zero)).
  { intros w k.
    set (c := c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))).
    assert (Heq_fn : forall L,
      c_scale (/ INR (dyadic_N L))
        (c_sum (fun j => c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, INR j * dyadic_dt L)))
                               (c_exp_cyl 0 (w * INR j * dyadic_dt L))) (dyadic_N L)) =
      c_mul c (c_scale (/ INR (dyadic_N L))
                (c_sum (fun j => c_exp_cyl 0 ((w - ln (INR (S k))) * INR j * dyadic_dt L)) (dyadic_N L)))).
    { intro L.
      assert (Hsc_mul : forall s a b, c_scale s (c_mul a b) = c_mul a (c_scale s b))
        by (intros s [a1 a2] [b1 b2]; unfold c_scale, c_mul; cbn [fst snd]; f_equal; ring).
      rewrite <- Hsc_mul, <- c_sum_mul_l; f_equal; apply c_sum_ext; intros j _.
      unfold c, nat_cpow_neg.
      rewrite c_mul_assoc, c_mul_assoc; f_equal.
      cbn [fst snd]; rewrite <- !c_exp_cyl_add; f_equal; try (unfold cline_add; ring). }
    destruct (Req_EM_T w (ln (INR (S k)))) as [-> | Hne].
    - assert (Hconst : forall L,
        c_scale (/ INR (dyadic_N L))
          (c_sum (fun j => c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, INR j * dyadic_dt L)))
                                 (c_exp_cyl 0 (ln (INR (S k)) * INR j * dyadic_dt L))) (dyadic_N L)) = c).
      { intro L; rewrite Heq_fn.
        assert (Hones : forall K, c_sum (fun j => c_exp_cyl 0 ((ln (INR (S k)) - ln (INR (S k))) * INR j * dyadic_dt L)) K = (INR K, 0)).
        { induction K as [| k' IH]; cbn [c_sum]; [reflexivity |].
          rewrite IH; replace ((ln (INR (S k)) - ln (INR (S k))) * INR k' * dyadic_dt L) with 0 by ring.
          rewrite c_exp_cyl_eval, exp_0, cos_0, sin_0, S_INR; unfold c_add; cbn [fst snd]; f_equal; ring. }
        rewrite Hones.
        assert (HN_pos : INR (dyadic_N L) <> 0)
          by (apply not_0_INR; unfold dyadic_N; pose proof (nat_lt_pow2 (2 * L)); lia).
        destruct c; unfold c_scale, c_mul; cbn [fst snd]; f_equal; field; exact HN_pos. }
      split; intros eps Heps; exists 0%nat; intros L _; rewrite Hconst; unfold R_dist; rewrite Rminus_diag_eq by reflexivity; rewrite Rabs_R0; exact Heps.
    - assert (Hlim0 := dyadic_fft_mode_avg_cv_0 (w - ln (INR (S k))) ltac:(lra)).
      destruct Hlim0 as [Hr0 Hi0].
      assert (Hmul_lim : forall u L0, c_lim u L0 -> c_lim (fun L => c_mul c (u L)) (c_mul c L0)).
      { intros u [l1 l2] [Hu1 Hu2]; destruct c as [c1 c2]; unfold c_lim, c_mul; cbn [fst snd]; split;
          [exact (CV_minus _ _ _ _ (CV_mult _ _ _ _ (CV_const c1) Hu1) (CV_mult _ _ _ _ (CV_const c2) Hu2)) |
           exact (CV_plus _ _ _ _ (CV_mult _ _ _ _ (CV_const c1) Hu2) (CV_mult _ _ _ _ (CV_const c2) Hu1))]. }
      pose proof (Hmul_lim _ c_zero (conj Hr0 Hi0)) as Hml.
      replace (c_mul c c_zero) with c_zero in Hml
        by (destruct c; unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring).
      split; intros eps Heps;
        [destruct (proj1 Hml eps Heps) as [N0 HN0]; exists N0; intros L HL; rewrite Heq_fn; exact (HN0 L HL) |
         destruct (proj2 Hml eps Heps) as [N0 HN0]; exists N0; intros L HL; rewrite Heq_fn; exact (HN0 L HL)]. }
  assert (Hsum_lim : forall (w : R) (K : nat),
    c_lim (fun L => c_scale (/ INR (dyadic_N L))
            (c_sum (fun j => c_mul (dirichlet_L_partial chi (sg, INR j * dyadic_dt L) K)
                                   (c_exp_cyl 0 (w * INR j * dyadic_dt L))) (dyadic_N L)))
          (c_sum (fun k => if Req_EM_T w (ln (INR (S k)))
                           then c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))
                           else c_zero) K)).
  { intros w K; induction K as [| k [IHr IHi]].
    - split; intros eps Heps; exists 0%nat; intros L _;
        unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1; cbn [c_sum];
        assert (Hz : forall K0, c_sum (fun j => c_mul c_zero (c_exp_cyl 0 (w * INR j * dyadic_dt L))) K0 = c_zero)
          by (induction K0 as [| j IHj]; cbn [c_sum]; [reflexivity | rewrite IHj; destruct (c_exp_cyl _ _); unfold c_mul, c_add, c_zero; cbn [fst snd]; f_equal; ring]);
        rewrite (Hz (dyadic_N L)); unfold c_scale, c_zero, R_dist; cbn [fst snd];
        replace (/ INR (dyadic_N L) * 0 - 0) with 0 by ring; rewrite Rabs_R0; exact Heps.
    - pose proof (Hterm_lim w k) as [Htr Hti].
      assert (Hstep : forall L,
        c_scale (/ INR (dyadic_N L))
          (c_sum (fun j => c_mul (dirichlet_L_partial chi (sg, INR j * dyadic_dt L) (S k))
                                 (c_exp_cyl 0 (w * INR j * dyadic_dt L))) (dyadic_N L)) =
        c_add (c_scale (/ INR (dyadic_N L))
                (c_sum (fun j => c_mul (dirichlet_L_partial chi (sg, INR j * dyadic_dt L) k)
                                       (c_exp_cyl 0 (w * INR j * dyadic_dt L))) (dyadic_N L)))
              (c_scale (/ INR (dyadic_N L))
                (c_sum (fun j => c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, INR j * dyadic_dt L)))
                                       (c_exp_cyl 0 (w * INR j * dyadic_dt L))) (dyadic_N L)))).
      { intro L.
        assert (Hsc_add : forall s a b, c_add (c_scale s a) (c_scale s b) = c_scale s (c_add a b))
          by (intros s [a1 a2] [b1 b2]; unfold c_add, c_scale; cbn [fst snd]; f_equal; ring).
        rewrite Hsc_add, <- c_sum_add; f_equal; apply c_sum_ext; intros j _.
        unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1; cbn [c_sum].
        destruct (c_sum _ k), (c_mul (cyl_decode (chi (S k))) _), (c_exp_cyl 0 _);
          unfold c_add, c_mul; cbn [fst snd]; f_equal; ring. }
      split; intros eps Heps;
        [destruct (CV_plus _ _ _ _ IHr Htr eps Heps) as [N0 HN0]; exists N0; intros L HL; rewrite Hstep; exact (HN0 L HL) |
         destruct (CV_plus _ _ _ _ IHi Hti eps Heps) as [N0 HN0]; exists N0; intros L HL; rewrite Hstep; exact (HN0 L HL)]. }
  split.
  - intros m Hm.
    apply Happrox; intros eps Heps.
    destruct (proj2 (dirichlet_L_uniform_tail M chi Hchi sg Hsg) (eps / 2) ltac:(lra)) as [N0 HN0].
    set (K := Nat.max N0 m).
    exists K; split; [intro t; exact (HN0 K (Nat.le_max_l _ _) t) |].
    assert (Hpick : c_sum (fun k => if Req_EM_T (ln (INR m)) (ln (INR (S k)))
                                    then c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))
                                    else c_zero) K =
                    c_mul (cyl_decode (chi m)) (nat_cpow_neg m (sg, 0))).
    { assert (Hm_lt : (m - 1 < K)%nat) by (unfold K; lia).
      assert (Hln_inj : forall k, ln (INR m) = ln (INR (S k)) <-> S k = m).
      { intro k; split; intro H.
        - assert (INR m = INR (S k)).
          { rewrite <- (exp_ln (INR m)), H, exp_ln; [reflexivity | apply lt_0_INR; lia | apply lt_0_INR; lia]. }
          symmetry; exact (INR_eq _ _ H0).
        - rewrite H; reflexivity. }
      assert (Hgen : forall K0,
        c_sum (fun k => if Req_EM_T (ln (INR m)) (ln (INR (S k)))
                        then c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))
                        else c_zero) K0 =
        if Nat.ltb (m - 1)%nat K0
        then c_mul (cyl_decode (chi m)) (nat_cpow_neg m (sg, 0))
        else c_zero).
      { induction K0 as [| k IH]; cbn [c_sum]; [reflexivity |].
        rewrite IH.
        destruct (Req_EM_T (ln (INR m)) (ln (INR (S k)))) as [Heq | Hne].
        - apply Hln_inj in Heq.
          assert (k = (m - 1)%nat) by lia; subst k.
          replace (Nat.ltb (m - 1)%nat (m - 1)%nat) with false by (symmetry; apply Nat.ltb_irrefl).
          replace (Nat.ltb (m - 1)%nat (S (m - 1)%nat)) with true by (symmetry; apply Nat.ltb_lt; lia).
          rewrite Heq; unfold c_add, c_zero; destruct (c_mul _ _); cbn [fst snd]; f_equal; ring.
        - assert (Hkne : k <> (m - 1)%nat) by (intro; apply Hne, Hln_inj; lia).
          destruct (Nat.ltb_spec (m - 1)%nat k); destruct (Nat.ltb_spec (m - 1)%nat (S k)); try lia;
            try destruct (c_mul (cyl_decode (chi m)) (nat_cpow_neg m (sg, 0)));
            unfold c_add, c_zero; cbn [fst snd]; f_equal; ring. }
      rewrite Hgen, (proj2 (Nat.ltb_lt (m - 1)%nat K) Hm_lt); reflexivity. }
    rewrite <- Hpick; exact (Hsum_lim (ln (INR m)) K).
  - intros w Hmiss.
    apply Happrox; intros eps Heps.
    destruct (proj2 (dirichlet_L_uniform_tail M chi Hchi sg Hsg) (eps / 2) ltac:(lra)) as [N0 HN0].
    exists N0; split; [intro t; exact (HN0 N0 (le_n N0) t) |].
    assert (Hz : c_sum (fun k => if Req_EM_T w (ln (INR (S k)))
                                 then c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))
                                 else c_zero) N0 = c_zero).
    { clear - Hmiss; induction N0 as [| k IH]; cbn [c_sum]; [reflexivity |].
      destruct (Req_EM_T w (ln (INR (S k)))) as [Heq | _].
      { exfalso; exact (Hmiss (S k) ltac:(lia) Heq). }
      { rewrite IH; unfold c_add, c_zero; cbn [fst snd]; f_equal; ring. } }
    rewrite <- Hz; exact (Hsum_lim w N0).
Qed.

Definition dyadic_fft_parseval_avg (M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (L : nat) : R :=
  let N := dyadic_N L in
  let dt := dyadic_dt L in
  let xs := map (fun j => dirichlet_L_val M chi Hchi sg Hsg (INR j * dt)) (seq 0 N) in
  / (INR N * INR N) * Rsum_nat (fun k => c_norm2 (nth k (fft_radix2 (2 * L) xs) c_zero)) N.

Theorem unbounded_fft_tower_parseval_L : forall M chi Hchi sg Hsg,
  Un_cv (dyadic_fft_parseval_avg M chi Hchi sg Hsg)
        (dirichlet_L_parseval_energy M chi Hchi sg Hsg).
Proof.
  intros M chi Hchi sg Hsg.
  set (E := dirichlet_L_parseval_energy M chi Hchi sg Hsg).
  set (P := pseries_val sg Hsg).
  assert (Hbd_L : forall t, c_abs (dirichlet_L_val M chi Hchi sg Hsg t) <= P)
    by exact (proj2 (dirichlet_L_uniform_bound M chi Hchi sg Hsg)).
  assert (Hbd_K : forall t K, c_abs (dirichlet_L_partial chi (sg, t) K) <= P)
    by exact (proj1 (dirichlet_L_uniform_bound M chi Hchi sg Hsg)).
  assert (Hnorm2_diff : forall a b,
    c_abs a <= P -> c_abs b <= P -> Rabs (c_norm2 a - c_norm2 b) <= 2 * P * c_abs (c_sub a b)).
  { intros a b Ha Hb.
    rewrite <- !c_abs_sq.
    replace (c_abs a * c_abs a - c_abs b * c_abs b)
      with ((c_abs a + c_abs b) * (c_abs a - c_abs b)) by ring.
    rewrite Rabs_mult, Rabs_pos_eq by (pose proof (c_abs_nonneg a); pose proof (c_abs_nonneg b); lra).
    assert (Hrev : Rabs (c_abs a - c_abs b) <= c_abs (c_sub a b)).
    { apply Rabs_le; split.
      - pose proof (c_abs_triang a (c_sub b a)).
        replace (c_add a (c_sub b a)) with b in H by (destruct a, b; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
        assert (Hsym : c_abs (c_sub b a) = c_abs (c_sub a b))
          by (destruct a, b; unfold c_abs, c_norm2, c_sub; cbn [fst snd]; f_equal; ring).
        rewrite Hsym in H; lra.
      - pose proof (c_abs_triang b (c_sub a b)).
        replace (c_add b (c_sub a b)) with a in H by (destruct a, b; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
        lra. }
    pose proof (c_abs_nonneg a); pose proof (c_abs_nonneg b);
    apply Rmult_le_compat; [lra | apply Rabs_pos | lra | exact Hrev]. }
  assert (Hpart_avg_cv : forall K : nat,
    Un_cv (fun L => / INR (dyadic_N L) *
            Rsum_nat (fun j => c_norm2 (dirichlet_L_partial chi (sg, INR j * dyadic_dt L) K)) (dyadic_N L))
          (Rsum_nat (fun k => c_norm2 (cyl_decode (chi (S k))) * radial_decay (2 * sg) k) K)).
  { intro K.
    assert (Heq_expand : forall L,
      / INR (dyadic_N L) *
        Rsum_nat (fun j => c_norm2 (dirichlet_L_partial chi (sg, INR j * dyadic_dt L) K)) (dyadic_N L) =
      Rsum_nat (fun k => c_norm2 (cyl_decode (chi (S k))) * radial_decay (2 * sg) k) K +
      Rsum_nat (fun m => Rsum_nat (fun n =>
        if Nat.eqb m n then 0
        else fst (c_mul (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0)))
                        (c_mul (c_conj (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))))
                               (c_scale (/ INR (dyadic_N L))
                                 (c_sum (fun j => c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * dyadic_dt L)) (dyadic_N L)))))) K) K).
    { intro L.
      set (N := dyadic_N L); set (dt := dyadic_dt L).
      assert (HN_pos : INR N <> 0) by (apply not_0_INR; unfold N, dyadic_N; pose proof (nat_lt_pow2 (2 * L)); lia).
      assert (Hswap : forall (g : nat -> nat -> R) A B,
        Rsum_nat (fun i => Rsum_nat (fun j => g i j) B) A =
        Rsum_nat (fun j => Rsum_nat (fun i => g i j) A) B).
      { intros g A B; induction A as [| a IH]; cbn [Rsum_nat].
        - clear; induction B as [| b IHb]; cbn [Rsum_nat]; [reflexivity | rewrite <- IHb; ring].
        - rewrite IH, <- Rsum_nat_add; reflexivity. }
      rewrite (Rsum_nat_ext _ (fun j =>
        Rsum_nat (fun k => c_norm2 (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, INR j * dt)))) K +
        Rsum_nat (fun m => Rsum_nat (fun n =>
          if Nat.eqb m n then 0
          else fst (c_mul (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, INR j * dt)))
                          (c_conj (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, INR j * dt)))))) K) K) N)
        by (intros j _; exact (c_norm2_c_sum_expand _ K)).
      rewrite Rsum_nat_add, Rmult_plus_distr_l; f_equal.
      - assert (Hdiag_j : forall j,
          Rsum_nat (fun k => c_norm2 (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, INR j * dt)))) K =
          Rsum_nat (fun k => c_norm2 (cyl_decode (chi (S k))) * radial_decay (2 * sg) k) K).
        { intro j; apply Rsum_nat_ext; intros k _.
          rewrite <- c_abs_sq, c_abs_mul, nat_cpow_neg_abs; cbn [fst].
          replace (c_abs (cyl_decode (chi (S k))) * exp (- sg * ln (INR (S k))) *
                   (c_abs (cyl_decode (chi (S k))) * exp (- sg * ln (INR (S k)))))
            with ((c_abs (cyl_decode (chi (S k))) * c_abs (cyl_decode (chi (S k)))) *
                  (exp (- sg * ln (INR (S k))) * exp (- sg * ln (INR (S k))))) by ring.
          rewrite c_abs_sq, <- exp_plus; unfold radial_decay; f_equal; f_equal; ring. }
        rewrite (Rsum_nat_ext _ _ N (fun j _ => Hdiag_j j)).
        assert (Hconst : forall K0, Rsum_nat (fun _ => Rsum_nat (fun k => c_norm2 (cyl_decode (chi (S k))) * radial_decay (2 * sg) k) K) K0 =
          INR K0 * Rsum_nat (fun k => c_norm2 (cyl_decode (chi (S k))) * radial_decay (2 * sg) k) K)
          by (induction K0; cbn [Rsum_nat]; [change (INR 0) with 0; ring | rewrite IHK0, S_INR; ring]).
        rewrite Hconst; field; exact HN_pos.
      - rewrite Hswap.
        rewrite <- Rsum_nat_scale.
        apply Rsum_nat_ext; intros m _.
        rewrite Hswap, <- Rsum_nat_scale.
        apply Rsum_nat_ext; intros n _.
        destruct (Nat.eqb_spec m n) as [-> | Hne].
        + clear - HN_pos; assert (Hz : forall K0, Rsum_nat (fun _ => 0) K0 = 0) by (induction K0; cbn [Rsum_nat]; [ring | lra]); rewrite Hz; ring.
        + set (cm := c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0))).
          set (cn := c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))).
          set (w := ln (INR (S n)) - ln (INR (S m))).
          transitivity (fst (c_scale (/ INR N) (c_sum (fun j => c_mul cm (c_mul (c_conj cn) (c_exp_cyl 0 (w * INR j * dt)))) N))).
          * unfold c_scale; cbn [fst]; rewrite (proj1 (c_sum_components _ N)); f_equal.
            apply Rsum_nat_ext; intros j _; f_equal.
            unfold cm, cn, w, nat_cpow_neg.
            assert (Hrearr :
              c_mul (c_mul (cyl_decode (chi (S m))) (c_exp_cyl (- sg * ln (INR (S m))) (- (INR j * dt) * ln (INR (S m)))))
                    (c_conj (c_mul (cyl_decode (chi (S n))) (c_exp_cyl (- sg * ln (INR (S n))) (- (INR j * dt) * ln (INR (S n)))))) =
              c_mul (c_mul (cyl_decode (chi (S m))) (c_exp_cyl (- sg * ln (INR (S m))) (- 0 * ln (INR (S m)))))
                    (c_mul (c_conj (c_mul (cyl_decode (chi (S n))) (c_exp_cyl (- sg * ln (INR (S n))) (- 0 * ln (INR (S n))))))
                           (c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * dt)))).
            { rewrite !c_exp_cyl_eval.
              destruct (cyl_decode (chi (S m))), (cyl_decode (chi (S n)));
                unfold c_mul, c_conj; cbn [fst snd].
              replace (- (INR j * dt) * ln (INR (S m))) with (- INR j * dt * ln (INR (S m))) by ring.
              replace (- (INR j * dt) * ln (INR (S n))) with (- INR j * dt * ln (INR (S n))) by ring.
              replace (- 0 * ln (INR (S m))) with 0 by ring.
              replace (- 0 * ln (INR (S n))) with 0 by ring.
              rewrite !cos_0, !sin_0, exp_0.
              replace ((ln (INR (S n)) - ln (INR (S m))) * INR j * dt)
                with (- INR j * dt * ln (INR (S m)) - (- INR j * dt * ln (INR (S n)))) by ring.
              rewrite cos_minus, sin_minus; f_equal; ring. }
            exact Hrearr.
          * rewrite !c_sum_mul_l.
            destruct cm, (c_conj cn), (c_sum (fun j => c_exp_cyl 0 (w * INR j * dt)) N);
              unfold c_scale, c_mul; cbn [fst snd]; ring. }
    assert (Hcross_cv : forall K0,
      Un_cv (fun L => Rsum_nat (fun m => Rsum_nat (fun n =>
        if Nat.eqb m n then 0
        else fst (c_mul (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0)))
                        (c_mul (c_conj (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))))
                               (c_scale (/ INR (dyadic_N L))
                                 (c_sum (fun j => c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * dyadic_dt L)) (dyadic_N L)))))) K) K0) 0).
    { induction K0 as [| m IHm]; [cbn [Rsum_nat]; exact (CV_const 0) |].
      assert (Hcv0 : forall u v, Un_cv u 0 -> Un_cv v 0 -> Un_cv (fun L => u L + v L) 0)
        by (intros u v Hu Hv; pose proof (CV_plus _ _ _ _ Hu Hv) as Hp; rewrite Rplus_0_l in Hp; exact Hp).
      assert (Hrow : forall K1,
        Un_cv (fun L => Rsum_nat (fun n =>
          if Nat.eqb m n then 0
          else fst (c_mul (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0)))
                          (c_mul (c_conj (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))))
                                 (c_scale (/ INR (dyadic_N L))
                                   (c_sum (fun j => c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * dyadic_dt L)) (dyadic_N L)))))) K1) 0).
      { induction K1 as [| n IHn]; [cbn [Rsum_nat]; exact (CV_const 0) |].
        cbn [Rsum_nat]; apply Hcv0; [exact IHn |].
        destruct (Nat.eqb_spec m n) as [-> | Hne]; [exact (CV_const 0) |].
        assert (Hw_ne : ln (INR (S n)) - ln (INR (S m)) <> 0).
        { intro Heq; apply Hne.
          assert (INR (S n) = INR (S m)).
          { rewrite <- (exp_ln (INR (S n))), <- (exp_ln (INR (S m)));
              [f_equal; lra | apply lt_0_INR; lia | apply lt_0_INR; lia]. }
          symmetry; pose proof (INR_eq _ _ H); lia. }
        destruct (dyadic_fft_mode_avg_cv_0 _ Hw_ne) as [Hr0 Hi0].
        set (cm := c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0))).
        set (cn := c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))).
        set (d := c_mul cm (c_conj cn)).
        assert (Hrew : forall z, fst (c_mul cm (c_mul (c_conj cn) z)) = fst d * fst z - snd d * snd z)
          by (intro z; unfold d; destruct cm, (c_conj cn), z; unfold c_mul; cbn [fst snd]; ring).
        intros eps Heps.
        assert (Hlim : Un_cv (fun L => fst d * fst (c_scale (/ INR (dyadic_N L)) (c_sum (fun j => c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * dyadic_dt L)) (dyadic_N L))) -
                                       snd d * snd (c_scale (/ INR (dyadic_N L)) (c_sum (fun j => c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * dyadic_dt L)) (dyadic_N L)))) 0).
        { assert (Ht1 := CV_mult _ _ _ _ (CV_const (fst d)) Hr0).
          assert (Ht2 := CV_mult _ _ _ _ (CV_const (snd d)) Hi0).
          pose proof (CV_minus _ _ _ _ Ht1 Ht2) as Hm.
          rewrite Rmult_0_r, Rmult_0_r, Rminus_0_r in Hm; exact Hm. }
        destruct (Hlim eps Heps) as [N0 HN0]; exists N0; intros L HL; rewrite Hrew; exact (HN0 L HL). }
      cbn [Rsum_nat]; apply Hcv0; [exact IHm | exact (Hrow K)]. }
    intros eps Heps; destruct (Hcross_cv K eps Heps) as [N0 HN0]; exists N0; intros L HL.
    rewrite Heq_expand; unfold R_dist in *; specialize (HN0 L HL); rewrite Rminus_0_r in HN0.
    rewrite Rplus_comm, Rplus_minus_r; exact HN0. }
  intros eps Heps.
  destruct (proj2 (dirichlet_L_uniform_tail M chi Hchi sg Hsg) (eps / (6 * (P + 1))) ltac:(
    pose proof (Hbd_L 0); pose proof (c_abs_nonneg (dirichlet_L_val M chi Hchi sg Hsg 0)); apply Rdiv_lt_0_compat; lra))
    as [N1 HN1].
  destruct (dirichlet_L_parseval_energy_spec M chi Hchi sg Hsg (eps / 3) ltac:(lra)) as [N2 HN2].
  set (K := Nat.max N1 N2).
  destruct (Hpart_avg_cv K (eps / 3) ltac:(lra)) as [N3 HN3].
  exists N3; intros L HL.
  set (N := dyadic_N L); set (dt := dyadic_dt L).
  set (xs := map (fun j => dirichlet_L_val M chi Hchi sg Hsg (INR j * dt)) (seq 0 N)).
  assert (Hlen : length xs = Nat.pow 2 (2 * L)) by (unfold xs, N, dyadic_N; rewrite length_map, length_seq; reflexivity).
  assert (HN_pos : 0 < INR N) by (apply lt_0_INR; unfold N, dyadic_N; pose proof (nat_lt_pow2 (2 * L)); lia).
  assert (Hfft_eq : dyadic_fft_parseval_avg M chi Hchi sg Hsg L =
                    / INR N * Rsum_nat (fun j => c_norm2 (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))) N).
  { unfold dyadic_fft_parseval_avg; fold N dt xs.
    change N with (Nat.pow 2 (2 * L)) at 3.
    rewrite (fft_radix2_parseval (2 * L) xs Hlen).
    replace (Nat.pow 2 (2 * L)) with N by reflexivity.
    rewrite (Rsum_nat_ext _ (fun j => c_norm2 (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))) N)
      by (intros j Hj; unfold xs; rewrite nth_map_seq by exact Hj; reflexivity).
    field; lra. }
  rewrite Hfft_eq.
  set (SL := / INR N * Rsum_nat (fun j => c_norm2 (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))) N).
  set (SK := / INR N * Rsum_nat (fun j => c_norm2 (dirichlet_L_partial chi (sg, INR j * dt) K)) N).
  set (EK := Rsum_nat (fun k => c_norm2 (cyl_decode (chi (S k))) * radial_decay (2 * sg) k) K).
  assert (Hdiff1 : Rabs (SL - SK) < eps / 3).
  { assert (Hsub_sum : forall f g K0, Rsum_nat f K0 - Rsum_nat g K0 = Rsum_nat (fun j => f j - g j) K0)
      by (intros f g K0; induction K0; cbn [Rsum_nat]; [ring | rewrite <- IHK0; ring]).
    unfold SL, SK.
    rewrite <- Rmult_minus_distr_l, Hsub_sum.
    rewrite Rabs_mult, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; exact HN_pos).
    assert (Hsum_bd : Rabs (Rsum_nat (fun j => c_norm2 (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt)) -
                                              c_norm2 (dirichlet_L_partial chi (sg, INR j * dt) K)) N) <
                      INR N * (eps / 3)).
    { assert (HP_nn : 0 <= P) by (pose proof (Hbd_L 0); pose proof (c_abs_nonneg (dirichlet_L_val M chi Hchi sg Hsg 0)); lra).
      assert (Hgen : forall K0, (1 <= K0)%nat ->
        Rabs (Rsum_nat (fun j => c_norm2 (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt)) -
                                 c_norm2 (dirichlet_L_partial chi (sg, INR j * dt) K)) K0) < INR K0 * (eps / 3)).
      { induction K0 as [| k IH]; intro HK0; [lia |].
        assert (Hterm : Rabs (c_norm2 (dirichlet_L_val M chi Hchi sg Hsg (INR k * dt)) -
                              c_norm2 (dirichlet_L_partial chi (sg, INR k * dt) K)) < eps / 3).
        { apply Rle_lt_trans with (2 * P * c_abs (c_sub (dirichlet_L_val M chi Hchi sg Hsg (INR k * dt))
                                                         (dirichlet_L_partial chi (sg, INR k * dt) K)));
            [exact (Hnorm2_diff _ _ (Hbd_L _) (Hbd_K _ _)) |].
          pose proof (HN1 K (Nat.le_max_l _ _) (INR k * dt)).
          assert (2 * P * (eps / (6 * (P + 1))) < eps / 3).
          { unfold Rdiv; assert (Hinv : 0 < / (6 * (P + 1))) by (apply Rinv_0_lt_compat; lra).
            replace (2 * P * (eps * / (6 * (P + 1)))) with (eps / 3 * (P * / (P + 1))) by (field; lra).
            assert (P * / (P + 1) < 1) by (apply Rmult_lt_reg_r with (P + 1); [lra | rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra; lra]).
            nra. }
          nra. }
        destruct k as [| k']; cbn [Rsum_nat]; [change (INR 1) with 1; rewrite Rplus_0_l; lra |].
        eapply Rle_lt_trans; [apply Rabs_triang |].
        pose proof (IH ltac:(lia)) as Hih; rewrite (S_INR (S k')).
        replace ((INR (S k') + 1) * (eps / 3)) with (INR (S k') * (eps / 3) + eps / 3) by ring.
        exact (Rplus_lt_compat _ _ _ _ Hih Hterm). }
      exact (Hgen N ltac:(unfold N, dyadic_N; pose proof (nat_lt_pow2 (2 * L)); lia)). }
    apply Rmult_lt_compat_l with (r := / INR N) in Hsum_bd; [| apply Rinv_0_lt_compat; exact HN_pos].
    replace (/ INR N * (INR N * (eps / 3))) with (eps / 3) in Hsum_bd by (field; lra).
    exact Hsum_bd. }
  pose proof (HN3 L HL) as Hdiff2; unfold R_dist in Hdiff2.
  pose proof (HN2 K (Nat.le_max_r _ _)) as Hdiff3; unfold R_dist in Hdiff3.
  unfold R_dist; replace (SL - E) with ((SL - SK) + (SK - EK) + (EK - E)) by ring.
  eapply Rle_lt_trans; [apply Rabs_triang |].
  unfold R_dist, Rdist in Hdiff2, Hdiff3; fold N dt in Hdiff2; fold SK EK in Hdiff2; fold EK E in Hdiff3.
  pose proof (Rabs_triang (SL - SK) (SK - EK)); lra.
Qed.

