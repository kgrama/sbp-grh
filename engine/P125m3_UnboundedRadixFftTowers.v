(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125m3_UnboundedRadixFftTowers.v — Unbounded Radix-r, Radix-4, and
 *   Radix-13 Rader FFT Towers on the Wavy Plane ([L(sigma + i*t, chi)] and
 *   [zeta(sigma + i*t)]), Proving Full Base Independence in the Limit.
 *
 *  Part 3 of the radix-4 & radix-13 FFT suite ([P125m1]–[P125m3]):
 *    1. General unbounded radix-[r] FFT tower ([2 <= r], [N_L = r^(2L)],
 *       [dt_L = r^(-L)], [T_L = r^L -> +inf]): mode extraction
 *       ([unbounded_radix_fft_tower_extract_L]) and Parseval energy convergence
 *       ([unbounded_radix_fft_tower_parseval_L]).
 *    2. Explicit unbounded radix-4 quarter-turn tower ([fft_radix4],
 *       [unbounded_radix4_fft_extract_L], [unbounded_radix4_fft_parseval_L])
 *       and unbounded radix-13 Rader tower ([fft_radix13_rader],
 *       [unbounded_radix13_fft_extract_L], [unbounded_radix13_fft_parseval_L]).
 *    3. Full base-independence unification: radix-2 ([P125l2]), radix-4,
 *       radix-13 Rader, and continuous Bohr-Fourier ([P125l3]) all agree
 *       on every harmonic and on the Parseval energy for all [sigma > 1]
 *       ([unbounded_radix4_radix13_bohr_agree],
 *        [unbounded_zeta_radix4_radix13_agree]).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical] imports.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia Rseries SeqProp.
From SBP Require Import N05_ContinuousLine
                        N07_ComplexLine
                        N09_RadialDecayLine
                        P00P_SbpLogHeights
                        P00R_CylinderEquivalence
                        P85f_ComplexDirichlet
                        P87k_DirichletCylinderL
                        P125k_ComplexFftWavyPlane
                        P125l1_UnboundedDirichletCore
                        P125l2_UnboundedFftTower
                        P125l3_UnboundedBohrFourier
                        P125l4_UnboundedGaussFourierZeta
                        P125m1_GeneralAndRadix4Fft
                        P125m2_Radix13AndRaderFft.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GENERAL UNBOUNDED RADIX-r FFT TOWER (r >= 2, N_L = r^(2L))             *)
(** ========================================================================= *)

Definition radix_N (r L : nat) : nat := Nat.pow r (2 * L).
Definition radix_dt (r L : nat) : R := / INR (Nat.pow r L).

Lemma nat_lt_pow_r : forall r L : nat, (2 <= r)%nat -> (L < Nat.pow r L)%nat.
Proof.
  intros r L Hr; induction L as [| k IH]; cbn [Nat.pow]; nia.
Qed.

Lemma radix_T_ge_INR : forall r L : nat, (2 <= r)%nat -> INR L <= INR (Nat.pow r L).
Proof.
  intros r L Hr; apply le_INR; pose proof (nat_lt_pow_r r L Hr); lia.
Qed.

Lemma radix_fft_mode_avg_cv_0 : forall r : nat, (2 <= r)%nat -> forall w : R,
  w <> 0 ->
  c_lim (fun L => c_scale (/ INR (radix_N r L))
                    (c_sum (fun j => c_exp_cyl 0 (w * INR j * radix_dt r L)) (radix_N r L)))
        c_zero.
Proof.
  intros r Hr w Hw.
  assert (Hbd : forall L : nat,
    Rabs (w * radix_dt r L) <= 1 ->
    c_abs (c_scale (/ INR (radix_N r L))
            (c_sum (fun j => c_exp_cyl 0 (w * INR j * radix_dt r L)) (radix_N r L))) <=
    4 / (Rabs w * INR (Nat.pow r L))).
  { intros L Hsmall.
    set (th := w * radix_dt r L).
    assert (HT_pos : 0 < INR (Nat.pow r L)) by (apply lt_0_INR; pose proof (nat_lt_pow_r r L Hr); lia).
    assert (HN_eq : INR (radix_N r L) = INR (Nat.pow r L) * INR (Nat.pow r L)).
    { unfold radix_N; replace (2 * L)%nat with (L + L)%nat by lia; rewrite Nat.pow_add_r, mult_INR; reflexivity. }
    assert (HN_pos : 0 < INR (radix_N r L)) by (rewrite HN_eq; nra).
    assert (Hgeom := c_sum_exp_geom th (radix_N r L)).
    assert (Hsum_eq : c_sum (fun j => c_exp_cyl 0 (w * INR j * radix_dt r L)) (radix_N r L) =
                      c_sum (fun j => c_exp_cyl 0 (INR j * th)) (radix_N r L))
      by (apply c_sum_ext; intros j _; f_equal; unfold th; ring).
    rewrite Hsum_eq.
    apply (f_equal c_abs) in Hgeom; rewrite c_abs_mul in Hgeom.
    assert (Hrhs : c_abs (c_sub c_one (c_exp_cyl 0 (INR (radix_N r L) * th))) <= 2).
    { apply Rle_trans with (c_abs c_one + c_abs (c_exp_cyl 0 (INR (radix_N r L) * th))).
      - replace (c_sub c_one (c_exp_cyl 0 (INR (radix_N r L) * th)))
          with (c_add c_one (c_scale (-1) (c_exp_cyl 0 (INR (radix_N r L) * th))))
          by (destruct (c_exp_cyl 0 (INR (radix_N r L) * th)); unfold c_sub, c_add, c_scale; cbn [fst snd]; f_equal; ring).
        eapply Rle_trans; [apply c_abs_triang |].
        assert (Hsc : c_abs (c_scale (-1) (c_exp_cyl 0 (INR (radix_N r L) * th))) =
                      c_abs (c_exp_cyl 0 (INR (radix_N r L) * th))).
        { destruct (c_exp_cyl 0 (INR (radix_N r L) * th)) as [a b]; unfold c_abs, c_norm2, c_scale; cbn [fst snd]; f_equal; ring. }
        rewrite Hsc; lra.
      - rewrite c_exp_cyl_abs, exp_0.
        unfold c_abs, c_norm2, c_one; cbn [fst snd]; replace (1 * 1 + 0 * 0) with 1 by ring; rewrite sqrt_1; lra. }
    assert (Hlow := c_abs_one_minus_exp_ge th Hsmall).
    assert (Hth_abs : Rabs th = Rabs w / INR (Nat.pow r L)).
    { unfold th, radix_dt, Rdiv; rewrite Rabs_mult, (Rabs_pos_eq (/ INR (Nat.pow r L))) by (left; apply Rinv_0_lt_compat; exact HT_pos); ring. }
    assert (Hsum_bd : c_abs (c_sum (fun j => c_exp_cyl 0 (INR j * th)) (radix_N r L)) <=
                      4 * INR (Nat.pow r L) / Rabs w).
    { pose proof (c_abs_nonneg (c_sum (fun j => c_exp_cyl 0 (INR j * th)) (radix_N r L))).
      assert (Hw_pos : 0 < Rabs w) by (apply Rabs_pos_lt; exact Hw).
      assert (Hmul : Rabs w / INR (Nat.pow r L) / 2 *
                     c_abs (c_sum (fun j => c_exp_cyl 0 (INR j * th)) (radix_N r L)) <= 2)
        by (rewrite <- Hth_abs; nra).
      apply Rmult_le_reg_l with (Rabs w / INR (Nat.pow r L) / 2);
        [apply Rdiv_lt_0_compat; [apply Rdiv_lt_0_compat; lra | lra] |].
      replace (Rabs w / INR (Nat.pow r L) / 2 * (4 * INR (Nat.pow r L) / Rabs w)) with 2 by (field; split; lra).
      exact Hmul. }
    assert (Hsc_abs : forall c z, 0 <= c -> c_abs (c_scale c z) = c * c_abs z).
    { intros c [a b] Hc; unfold c_abs, c_norm2, c_scale; cbn [fst snd].
      replace (c * a * (c * a) + c * b * (c * b)) with ((c * c) * (a * a + b * b)) by ring.
      rewrite sqrt_mult by nra; rewrite sqrt_square by exact Hc; reflexivity. }
    rewrite Hsc_abs by (left; apply Rinv_0_lt_compat; exact HN_pos).
    apply Rle_trans with (/ INR (radix_N r L) * (4 * INR (Nat.pow r L) / Rabs w));
      [apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; exact HN_pos | exact Hsum_bd] |].
    rewrite HN_eq; right; field; split; [lra | apply Rabs_no_R0; exact Hw]. }
  assert (Habs_cv : Un_cv (fun L => c_abs (c_scale (/ INR (radix_N r L))
    (c_sum (fun j => c_exp_cyl 0 (w * INR j * radix_dt r L)) (radix_N r L)))) 0).
  { intros eps Heps.
    assert (Hw_pos : 0 < Rabs w) by (apply Rabs_pos_lt; exact Hw).
    set (B := Rmax (Rabs w) (4 / (Rabs w * eps)) + 1).
    exists (Z.to_nat (Z.max 0 (up B))). intros L HL.
    assert (HT_gt : B < INR (Nat.pow r L)).
    { apply Rlt_le_trans with (IZR (up B)); [exact (proj1 (archimed B)) |].
      apply Rle_trans with (IZR (Z.max 0 (up B))); [apply IZR_le; lia |].
      apply Rle_trans with (INR L);
        [rewrite INR_IZR_INZ; apply IZR_le; rewrite <- (Z2Nat.id (Z.max 0 (up B))) by lia; lia |].
      exact (radix_T_ge_INR r L Hr). }
    assert (HT_pos : 0 < INR (Nat.pow r L)) by (apply lt_0_INR; pose proof (nat_lt_pow_r r L Hr); lia).
    assert (Hsmall : Rabs (w * radix_dt r L) <= 1).
    { unfold radix_dt; rewrite Rabs_mult, (Rabs_pos_eq (/ INR (Nat.pow r L))) by (left; apply Rinv_0_lt_compat; exact HT_pos).
      assert (Rabs w <= INR (Nat.pow r L)) by (unfold B in HT_gt; pose proof (Rmax_l (Rabs w) (4 / (Rabs w * eps))); lra).
      apply Rmult_le_reg_r with (INR (Nat.pow r L)); [exact HT_pos |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra; exact H. }
    unfold R_dist; rewrite Rminus_0_r, Rabs_pos_eq by apply c_abs_nonneg.
    apply Rle_lt_trans with (4 / (Rabs w * INR (Nat.pow r L))); [exact (Hbd L Hsmall) |].
    assert (4 / (Rabs w * eps) < INR (Nat.pow r L)) by (unfold B in HT_gt; pose proof (Rmax_r (Rabs w) (4 / (Rabs w * eps))); lra).
    apply Rmult_lt_reg_r with (Rabs w * INR (Nat.pow r L)); [nra |].
    unfold Rdiv; replace (4 * / (Rabs w * INR (Nat.pow r L)) * (Rabs w * INR (Nat.pow r L))) with 4 by (field; nra).
    assert (H4 : 4 < eps * Rabs w * INR (Nat.pow r L)).
    { apply Rmult_lt_compat_l with (r := Rabs w * eps) in H; [| nra].
      replace (Rabs w * eps * (4 / (Rabs w * eps))) with 4 in H by (field; split; lra).
      replace (eps * Rabs w * INR (Nat.pow r L)) with (Rabs w * eps * INR (Nat.pow r L)) by ring.
      exact H. }
    replace (eps * (Rabs w * INR (Nat.pow r L))) with (eps * Rabs w * INR (Nat.pow r L)) by ring.
    exact H4. }
  split; intros eps Heps; destruct (Habs_cv eps Heps) as [N HN]; exists N; intros L HL;
    specialize (HN L HL); unfold R_dist in *; cbn [fst snd] in *;
    rewrite Rminus_0_r in *; rewrite Rabs_pos_eq in HN by apply c_abs_nonneg;
    [exact (Rle_lt_trans _ _ _ (proj1 (c_abs_components _)) HN) |
     exact (Rle_lt_trans _ _ _ (proj1 (proj2 (c_abs_components _))) HN)].
Qed.

Definition radix_fft_mod_bin0 (r M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (w : R) (L : nat) : C :=
  let N := radix_N r L in
  let dt := radix_dt r L in
  let xs := map (fun j => c_mul (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))
                                (c_exp_cyl 0 (w * INR j * dt))) (seq 0 N) in
  c_scale (/ INR N) (nth 0%nat (fft_radix r (2 * L) xs) c_zero).

Lemma radix_fft_bin0_eq_avg : forall r M chi Hchi sg Hsg w L,
  (1 <= r)%nat ->
  radix_fft_mod_bin0 r M chi Hchi sg Hsg w L =
  c_scale (/ INR (radix_N r L))
    (c_sum (fun j => c_mul (dirichlet_L_val M chi Hchi sg Hsg (INR j * radix_dt r L))
                           (c_exp_cyl 0 (w * INR j * radix_dt r L))) (radix_N r L)).
Proof.
  intros r M chi Hchi sg Hsg w L Hr; unfold radix_fft_mod_bin0.
  set (N := radix_N r L); set (dt := radix_dt r L).
  set (xs := map (fun j => c_mul (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))
                                 (c_exp_cyl 0 (w * INR j * dt))) (seq 0 N)).
  assert (Hlen : length xs = Nat.pow r (2 * L)) by (unfold xs, N, radix_N; rewrite length_map, length_seq; reflexivity).
  assert (HN : (1 <= N)%nat) by (unfold N, radix_N; exact (nat_pow_pos r (2 * L) Hr)).
  rewrite (fft_radix_eq_dft r (2 * L) xs Hr Hlen).
  rewrite (nth_dft N xs 0%nat Hlen ltac:(lia)).
  f_equal; unfold dft_bin; apply c_sum_ext; intros j Hj.
  unfold xs; rewrite nth_map_seq by exact Hj.
  replace (0 * j)%nat with 0%nat by lia; change (Z.of_nat 0%nat) with 0%Z; rewrite omega_0.
  set (z := c_mul (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt)) (c_exp_cyl 0 (w * INR j * dt))).
  destruct z as [za zb]; unfold c_mul, c_one; cbn [fst snd]; f_equal; ring.
Qed.

Theorem unbounded_radix_fft_tower_extract_L : forall r M chi Hchi sg Hsg,
  (2 <= r)%nat ->
  (forall m : nat, (1 <= m)%nat ->
    c_lim (radix_fft_mod_bin0 r M chi Hchi sg Hsg (ln (INR m)))
          (c_mul (cyl_decode (chi m)) (nat_cpow_neg m (sg, 0)))) /\
  (forall w : R, (forall n : nat, (1 <= n)%nat -> w <> ln (INR n)) ->
    c_lim (radix_fft_mod_bin0 r M chi Hchi sg Hsg w) c_zero).
Proof.
  intros r M chi Hchi sg Hsg Hr.
  assert (Hr1 : (1 <= r)%nat) by lia.
  assert (Happrox : forall (w : R) (tgt : C),
    (forall eps : R, 0 < eps ->
      exists K : nat,
        (forall t : R, c_abs (c_sub (dirichlet_L_val M chi Hchi sg Hsg t)
                                    (dirichlet_L_partial chi (sg, t) K)) < eps / 2) /\
        c_lim (fun L => c_scale (/ INR (radix_N r L))
                (c_sum (fun j => c_mul (dirichlet_L_partial chi (sg, INR j * radix_dt r L) K)
                                       (c_exp_cyl 0 (w * INR j * radix_dt r L))) (radix_N r L)))
              tgt) ->
    c_lim (radix_fft_mod_bin0 r M chi Hchi sg Hsg w) tgt).
  { intros w tgt Hax.
    assert (Hdist : forall eps, 0 < eps -> exists N0, forall L, (N0 <= L)%nat ->
      c_abs (c_sub (radix_fft_mod_bin0 r M chi Hchi sg Hsg w L) tgt) < eps).
    { intros eps Heps.
      destruct (Hax eps Heps) as [K [Htail [Hre Him]]].
      destruct (Hre (eps / 4) ltac:(lra)) as [N1 HN1].
      destruct (Him (eps / 4) ltac:(lra)) as [N2 HN2].
      exists (Nat.max N1 N2); intros L HL.
      rewrite (radix_fft_bin0_eq_avg r M chi Hchi sg Hsg w L Hr1).
      set (N := radix_N r L); set (dt := radix_dt r L).
      set (AK := c_scale (/ INR N)
                   (c_sum (fun j => c_mul (dirichlet_L_partial chi (sg, INR j * dt) K)
                                          (c_exp_cyl 0 (w * INR j * dt))) N)).
      set (AL := c_scale (/ INR N)
                   (c_sum (fun j => c_mul (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))
                                          (c_exp_cyl 0 (w * INR j * dt))) N)).
      replace (c_sub AL tgt) with (c_add (c_sub AL AK) (c_sub AK tgt))
        by (destruct AL, AK, tgt; unfold c_sub, c_add; cbn [fst snd]; f_equal; ring).
      apply Rle_lt_trans with (c_abs (c_sub AL AK) + c_abs (c_sub AK tgt)); [apply c_abs_triang |].
      assert (HN_pos : 0 < INR N) by (apply lt_0_INR; unfold N, radix_N; exact (nat_pow_pos r (2 * L) Hr1)).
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
        { clear - Htail HN_pos Hr1.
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
          exact (Hgen N ltac:(unfold N, radix_N; exact (nat_pow_pos r (2 * L) Hr1))). }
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
    c_lim (fun L => c_scale (/ INR (radix_N r L))
            (c_sum (fun j => c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, INR j * radix_dt r L)))
                                   (c_exp_cyl 0 (w * INR j * radix_dt r L))) (radix_N r L)))
          (if Req_EM_T w (ln (INR (S k)))
           then c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))
           else c_zero)).
  { intros w k.
    set (c := c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))).
    assert (Heq_fn : forall L,
      c_scale (/ INR (radix_N r L))
        (c_sum (fun j => c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, INR j * radix_dt r L)))
                               (c_exp_cyl 0 (w * INR j * radix_dt r L))) (radix_N r L)) =
      c_mul c (c_scale (/ INR (radix_N r L))
                (c_sum (fun j => c_exp_cyl 0 ((w - ln (INR (S k))) * INR j * radix_dt r L)) (radix_N r L)))).
    { intro L.
      assert (Hsc_mul : forall s a b, c_scale s (c_mul a b) = c_mul a (c_scale s b))
        by (intros s [a1 a2] [b1 b2]; unfold c_scale, c_mul; cbn [fst snd]; f_equal; ring).
      rewrite <- Hsc_mul, <- c_sum_mul_l; f_equal; apply c_sum_ext; intros j _.
      unfold c, nat_cpow_neg; rewrite c_mul_assoc, c_mul_assoc; f_equal.
      cbn [fst snd]; rewrite <- !c_exp_cyl_add; f_equal; try (unfold cline_add; ring). }
    destruct (Req_EM_T w (ln (INR (S k)))) as [-> | Hne].
    - assert (Hconst : forall L,
        c_scale (/ INR (radix_N r L))
          (c_sum (fun j => c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, INR j * radix_dt r L)))
                                 (c_exp_cyl 0 (ln (INR (S k)) * INR j * radix_dt r L))) (radix_N r L)) = c).
      { intro L; rewrite Heq_fn.
        assert (Hones : forall K, c_sum (fun j => c_exp_cyl 0 ((ln (INR (S k)) - ln (INR (S k))) * INR j * radix_dt r L)) K = (INR K, 0)).
        { induction K as [| k' IH]; cbn [c_sum]; [reflexivity |].
          rewrite IH; replace ((ln (INR (S k)) - ln (INR (S k))) * INR k' * radix_dt r L) with 0 by ring.
          rewrite c_exp_cyl_eval, exp_0, cos_0, sin_0, S_INR; unfold c_add; cbn [fst snd]; f_equal; ring. }
        rewrite Hones.
        assert (HN_pos : INR (radix_N r L) <> 0)
          by (apply not_0_INR; unfold radix_N; pose proof (nat_pow_pos r (2 * L) Hr1); lia).
        destruct c; unfold c_scale, c_mul; cbn [fst snd]; f_equal; field; exact HN_pos. }
      split; intros eps Heps; exists 0%nat; intros L _; rewrite Hconst; unfold R_dist; rewrite Rminus_diag_eq by reflexivity; rewrite Rabs_R0; exact Heps.
    - assert (Hlim0 := radix_fft_mode_avg_cv_0 r Hr (w - ln (INR (S k))) ltac:(lra)).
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
    c_lim (fun L => c_scale (/ INR (radix_N r L))
            (c_sum (fun j => c_mul (dirichlet_L_partial chi (sg, INR j * radix_dt r L) K)
                                   (c_exp_cyl 0 (w * INR j * radix_dt r L))) (radix_N r L)))
          (c_sum (fun k => if Req_EM_T w (ln (INR (S k)))
                           then c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))
                           else c_zero) K)).
  { intros w K; induction K as [| k [IHr IHi]].
    - split; intros eps Heps; exists 0%nat; intros L _;
        unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1; cbn [c_sum];
        assert (Hz : forall K0, c_sum (fun j => c_mul c_zero (c_exp_cyl 0 (w * INR j * radix_dt r L))) K0 = c_zero)
          by (induction K0 as [| j IHj]; cbn [c_sum]; [reflexivity | rewrite IHj; destruct (c_exp_cyl _ _); unfold c_mul, c_add, c_zero; cbn [fst snd]; f_equal; ring]);
        rewrite (Hz (radix_N r L)); unfold c_scale, c_zero, R_dist; cbn [fst snd];
        replace (/ INR (radix_N r L) * 0 - 0) with 0 by ring; rewrite Rabs_R0; exact Heps.
    - pose proof (Hterm_lim w k) as [Htr Hti].
      assert (Hstep : forall L,
        c_scale (/ INR (radix_N r L))
          (c_sum (fun j => c_mul (dirichlet_L_partial chi (sg, INR j * radix_dt r L) (S k))
                                 (c_exp_cyl 0 (w * INR j * radix_dt r L))) (radix_N r L)) =
        c_add (c_scale (/ INR (radix_N r L))
                (c_sum (fun j => c_mul (dirichlet_L_partial chi (sg, INR j * radix_dt r L) k)
                                       (c_exp_cyl 0 (w * INR j * radix_dt r L))) (radix_N r L)))
              (c_scale (/ INR (radix_N r L))
                (c_sum (fun j => c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, INR j * radix_dt r L)))
                                       (c_exp_cyl 0 (w * INR j * radix_dt r L))) (radix_N r L)))).
      { intro L.
        assert (Hsc_add : forall s a b, c_scale s (c_add a b) = c_add (c_scale s a) (c_scale s b))
          by (intros s [a1 a2] [b1 b2]; unfold c_scale, c_add; cbn [fst snd]; f_equal; ring).
        rewrite <- Hsc_add, <- c_sum_add; f_equal; apply c_sum_ext; intros j _.
        unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1; cbn [c_sum].
        destruct (c_sum _ k), (c_mul (cyl_decode _) _), (c_exp_cyl _ _);
          unfold c_add, c_mul; cbn [fst snd]; f_equal; ring. }
      split; intros eps Heps;
        [destruct (CV_plus _ _ _ _ IHr Htr eps Heps) as [N0 HN0]; exists N0; intros L HL; rewrite Hstep; exact (HN0 L HL) |
         destruct (CV_plus _ _ _ _ IHi Hti eps Heps) as [N0 HN0]; exists N0; intros L HL; rewrite Hstep; exact (HN0 L HL)]. }
  split.
  - intros m Hm; apply Happrox; intros eps Heps.
    destruct (proj2 (dirichlet_L_uniform_tail M chi Hchi sg Hsg) (eps / 2) ltac:(lra)) as [N0 HN0].
    set (K := Nat.max N0 m).
    exists K; split; [exact (HN0 K (Nat.le_max_l _ _)) |].
    assert (Hpick : c_sum (fun k => if Req_EM_T (ln (INR m)) (ln (INR (S k)))
                                    then c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))
                                    else c_zero) K =
                    c_mul (cyl_decode (chi m)) (nat_cpow_neg m (sg, 0))).
    { assert (Hgen : forall K0,
        c_sum (fun k => if Req_EM_T (ln (INR m)) (ln (INR (S k)))
                        then c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))
                        else c_zero) K0 =
        if Nat.ltb m (S K0) then c_mul (cyl_decode (chi m)) (nat_cpow_neg m (sg, 0)) else c_zero).
      { induction K0 as [| k IH]; cbn [c_sum]; [replace (Nat.ltb m 1) with false by (symmetry; apply Nat.ltb_ge; lia); reflexivity |].
        rewrite IH.
        destruct (Req_EM_T (ln (INR m)) (ln (INR (S k)))) as [Heq | Hne].
        - assert (Hmk : m = S k).
          { assert (INR m = INR (S k)) by (rewrite <- (exp_ln (INR m)), <- (exp_ln (INR (S k))); [f_equal; exact Heq | apply lt_0_INR; lia | apply lt_0_INR; lia]).
            exact (INR_eq _ _ H). }
          subst m; replace (Nat.ltb (S k) (S k)) with false by (symmetry; apply Nat.ltb_irrefl).
          replace (Nat.ltb (S k) (S (S k))) with true by (symmetry; apply Nat.ltb_lt; lia).
          destruct (c_mul _ _); unfold c_add, c_zero; cbn [fst snd]; f_equal; ring.
        - assert (Hmk : m <> S k) by (intro He; subst; exact (Hne eq_refl)).
          replace (Nat.ltb m (S (S k))) with (Nat.ltb m (S k))
            by (destruct (Nat.ltb_spec m (S k)); destruct (Nat.ltb_spec m (S (S k))); lia).
          destruct (c_mul _ _), (if Nat.ltb m (S k) then _ else _); unfold c_add, c_zero; cbn [fst snd]; f_equal; ring. }
      rewrite Hgen; replace (Nat.ltb m (S K)) with true by (symmetry; apply Nat.ltb_lt; lia); reflexivity. }
    rewrite <- Hpick; exact (Hsum_lim (ln (INR m)) K).
  - intros w Hmiss; apply Happrox; intros eps Heps.
    destruct (proj2 (dirichlet_L_uniform_tail M chi Hchi sg Hsg) (eps / 2) ltac:(lra)) as [N0 HN0].
    exists N0; split; [exact (HN0 N0 (le_n N0)) |].
    assert (Hz : c_sum (fun k => if Req_EM_T w (ln (INR (S k)))
                                 then c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))
                                 else c_zero) N0 = c_zero).
    { clear - Hmiss; induction N0 as [| k IH]; cbn [c_sum]; [reflexivity |].
      destruct (Req_EM_T w (ln (INR (S k)))) as [Heq | Hne];
        [exfalso; exact (Hmiss (S k) ltac:(lia) Heq) |
         rewrite IH; unfold c_add, c_zero; cbn [fst snd]; f_equal; ring]. }
    rewrite <- Hz; exact (Hsum_lim w N0).
Qed.

Definition radix_fft_parseval_avg (r M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (L : nat) : R :=
  let N := radix_N r L in
  let dt := radix_dt r L in
  let xs := map (fun j => dirichlet_L_val M chi Hchi sg Hsg (INR j * dt)) (seq 0 N) in
  / (INR N * INR N) * Rsum_nat (fun k => c_norm2 (nth k (fft_radix r (2 * L) xs) c_zero)) N.

Theorem unbounded_radix_fft_tower_parseval_L : forall r M chi Hchi sg Hsg,
  (2 <= r)%nat ->
  Un_cv (radix_fft_parseval_avg r M chi Hchi sg Hsg)
        (dirichlet_L_parseval_energy M chi Hchi sg Hsg).
Proof.
  intros r M chi Hchi sg Hsg Hr.
  assert (Hr1 : (1 <= r)%nat) by lia.
  set (E := dirichlet_L_parseval_energy M chi Hchi sg Hsg).
  set (P := pseries_val sg Hsg).
  assert (Hbd_L : forall t, c_abs (dirichlet_L_val M chi Hchi sg Hsg t) <= P)
    by exact (proj2 (dirichlet_L_uniform_bound M chi Hchi sg Hsg)).
  assert (Hbd_K : forall t K, c_abs (dirichlet_L_partial chi (sg, t) K) <= P)
    by exact (proj1 (dirichlet_L_uniform_bound M chi Hchi sg Hsg)).
  assert (Hnorm2_diff : forall a b,
    c_abs a <= P -> c_abs b <= P -> Rabs (c_norm2 a - c_norm2 b) <= 2 * P * c_abs (c_sub a b)).
  { intros a b Ha Hb; rewrite <- !c_abs_sq.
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
    Un_cv (fun L => / INR (radix_N r L) *
            Rsum_nat (fun j => c_norm2 (dirichlet_L_partial chi (sg, INR j * radix_dt r L) K)) (radix_N r L))
          (Rsum_nat (fun k => c_norm2 (cyl_decode (chi (S k))) * radial_decay (2 * sg) k) K)).
  { intro K.
    assert (Heq_expand : forall L,
      / INR (radix_N r L) *
        Rsum_nat (fun j => c_norm2 (dirichlet_L_partial chi (sg, INR j * radix_dt r L) K)) (radix_N r L) =
      Rsum_nat (fun k => c_norm2 (cyl_decode (chi (S k))) * radial_decay (2 * sg) k) K +
      Rsum_nat (fun m => Rsum_nat (fun n =>
        if Nat.eqb m n then 0
        else fst (c_mul (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0)))
                        (c_mul (c_conj (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))))
                               (c_scale (/ INR (radix_N r L))
                                 (c_sum (fun j => c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * radix_dt r L)) (radix_N r L)))))) K) K).
    { intro L.
      set (N := radix_N r L); set (dt := radix_dt r L).
      assert (HN_pos : INR N <> 0) by (apply not_0_INR; unfold N, radix_N; pose proof (nat_pow_pos r (2 * L) Hr1); lia).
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
      - rewrite Hswap, <- Rsum_nat_scale; apply Rsum_nat_ext; intros m _.
        rewrite Hswap, <- Rsum_nat_scale; apply Rsum_nat_ext; intros n _.
        destruct (Nat.eqb_spec m n) as [-> | Hne].
        + clear - HN_pos; assert (Hz : forall K0, Rsum_nat (fun _ => 0) K0 = 0) by (induction K0; cbn [Rsum_nat]; [ring | lra]); rewrite Hz; ring.
        + set (cm := c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0))).
          set (cn := c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))).
          set (w := ln (INR (S n)) - ln (INR (S m))).
          transitivity (fst (c_scale (/ INR N) (c_sum (fun j => c_mul cm (c_mul (c_conj cn) (c_exp_cyl 0 (w * INR j * dt)))) N))).
          * unfold c_scale; cbn [fst]; rewrite (proj1 (c_sum_components _ N)); f_equal.
            apply Rsum_nat_ext; intros j _; f_equal.
            unfold cm, cn, w, nat_cpow_neg; rewrite !c_exp_cyl_eval.
            destruct (cyl_decode (chi (S m))), (cyl_decode (chi (S n))); unfold c_mul, c_conj; cbn [fst snd].
            replace (- (INR j * dt) * ln (INR (S m))) with (- INR j * dt * ln (INR (S m))) by ring.
            replace (- (INR j * dt) * ln (INR (S n))) with (- INR j * dt * ln (INR (S n))) by ring.
            replace (- 0 * ln (INR (S m))) with 0 by ring; replace (- 0 * ln (INR (S n))) with 0 by ring.
            rewrite !cos_0, !sin_0, exp_0.
            replace ((ln (INR (S n)) - ln (INR (S m))) * INR j * dt)
              with (- INR j * dt * ln (INR (S m)) - (- INR j * dt * ln (INR (S n)))) by ring.
            rewrite cos_minus, sin_minus; f_equal; ring.
          * rewrite !c_sum_mul_l.
            destruct cm, (c_conj cn), (c_sum (fun j => c_exp_cyl 0 (w * INR j * dt)) N);
              unfold c_scale, c_mul; cbn [fst snd]; ring. }
    assert (Hcross_cv : forall K0,
      Un_cv (fun L => Rsum_nat (fun m => Rsum_nat (fun n =>
        if Nat.eqb m n then 0
        else fst (c_mul (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0)))
                        (c_mul (c_conj (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))))
                               (c_scale (/ INR (radix_N r L))
                                 (c_sum (fun j => c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * radix_dt r L)) (radix_N r L)))))) K) K0) 0).
    { induction K0 as [| m IHm]; [cbn [Rsum_nat]; exact (CV_const 0) |].
      assert (Hcv0 : forall u v, Un_cv u 0 -> Un_cv v 0 -> Un_cv (fun L => u L + v L) 0)
        by (intros u v Hu Hv; pose proof (CV_plus _ _ _ _ Hu Hv) as Hp; rewrite Rplus_0_l in Hp; exact Hp).
      assert (Hrow : forall K1,
        Un_cv (fun L => Rsum_nat (fun n =>
          if Nat.eqb m n then 0
          else fst (c_mul (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0)))
                          (c_mul (c_conj (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))))
                                 (c_scale (/ INR (radix_N r L))
                                   (c_sum (fun j => c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * radix_dt r L)) (radix_N r L)))))) K1) 0).
      { induction K1 as [| n IHn]; [cbn [Rsum_nat]; exact (CV_const 0) |].
        cbn [Rsum_nat]; apply Hcv0; [exact IHn |].
        destruct (Nat.eqb_spec m n) as [-> | Hne]; [exact (CV_const 0) |].
        assert (Hw_ne : ln (INR (S n)) - ln (INR (S m)) <> 0).
        { intro Heq; apply Hne.
          assert (INR (S n) = INR (S m)) by (rewrite <- (exp_ln (INR (S n))), <- (exp_ln (INR (S m))); [f_equal; lra | apply lt_0_INR; lia | apply lt_0_INR; lia]).
          symmetry; pose proof (INR_eq _ _ H); lia. }
        destruct (radix_fft_mode_avg_cv_0 r Hr _ Hw_ne) as [Hr0 Hi0].
        set (cm := c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0))).
        set (cn := c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))).
        set (d := c_mul cm (c_conj cn)).
        assert (Hrew : forall z, fst (c_mul cm (c_mul (c_conj cn) z)) = fst d * fst z - snd d * snd z)
          by (intro z; unfold d; destruct cm, (c_conj cn), z; unfold c_mul; cbn [fst snd]; ring).
        intros eps Heps.
        assert (Hlim : Un_cv (fun L => fst d * fst (c_scale (/ INR (radix_N r L)) (c_sum (fun j => c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * radix_dt r L)) (radix_N r L))) -
                                       snd d * snd (c_scale (/ INR (radix_N r L)) (c_sum (fun j => c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * radix_dt r L)) (radix_N r L)))) 0).
        { pose proof (CV_minus _ _ _ _ (CV_mult _ _ _ _ (CV_const (fst d)) Hr0) (CV_mult _ _ _ _ (CV_const (snd d)) Hi0)) as Hm.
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
  set (N := radix_N r L); set (dt := radix_dt r L).
  set (xs := map (fun j => dirichlet_L_val M chi Hchi sg Hsg (INR j * dt)) (seq 0 N)).
  assert (Hlen : length xs = Nat.pow r (2 * L)) by (unfold xs, N, radix_N; rewrite length_map, length_seq; reflexivity).
  assert (HN_pos : 0 < INR N) by (apply lt_0_INR; unfold N, radix_N; exact (nat_pow_pos r (2 * L) Hr1)).
  assert (Hfft_eq : radix_fft_parseval_avg r M chi Hchi sg Hsg L =
                    / INR N * Rsum_nat (fun j => c_norm2 (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))) N).
  { unfold radix_fft_parseval_avg; fold N dt xs.
    change N with (Nat.pow r (2 * L)) at 3.
    rewrite (fft_radix_parseval r (2 * L) xs Hr1 Hlen).
    replace (Nat.pow r (2 * L)) with N by reflexivity.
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
    unfold SL, SK; rewrite <- Rmult_minus_distr_l, Hsub_sum.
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
      exact (Hgen N ltac:(unfold N, radix_N; exact (nat_pow_pos r (2 * L) Hr1))). }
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

(** ========================================================================= *)
(** 2. EXPLICIT UNBOUNDED RADIX-4 & RADIX-13 RADER TOWERS                     *)
(** ========================================================================= *)

Definition radix4_fft_mod_bin0 (M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (w : R) (L : nat) : C :=
  let N := radix_N 4 L in
  let dt := radix_dt 4 L in
  let xs := map (fun j => c_mul (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))
                                (c_exp_cyl 0 (w * INR j * dt))) (seq 0 N) in
  c_scale (/ INR N) (nth 0%nat (fft_radix4 (2 * L) xs) c_zero).

Definition radix4_fft_parseval_avg (M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (L : nat) : R :=
  let N := radix_N 4 L in
  let dt := radix_dt 4 L in
  let xs := map (fun j => dirichlet_L_val M chi Hchi sg Hsg (INR j * dt)) (seq 0 N) in
  / (INR N * INR N) * Rsum_nat (fun k => c_norm2 (nth k (fft_radix4 (2 * L) xs) c_zero)) N.

Lemma radix4_mod_bin0_eq : forall M chi Hchi sg Hsg w L,
  radix4_fft_mod_bin0 M chi Hchi sg Hsg w L = radix_fft_mod_bin0 4 M chi Hchi sg Hsg w L.
Proof.
  intros M chi Hchi sg Hsg w L; unfold radix4_fft_mod_bin0, radix_fft_mod_bin0.
  set (N := radix_N 4 L); set (dt := radix_dt 4 L).
  set (xs := map (fun j => c_mul (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))
                                 (c_exp_cyl 0 (w * INR j * dt))) (seq 0 N)).
  assert (Hlen : length xs = Nat.pow 4 (2 * L)) by (unfold xs, N, radix_N; rewrite length_map, length_seq; reflexivity).
  rewrite (fft_radix4_eq_dft (2 * L) xs Hlen), (fft_radix_eq_dft 4 (2 * L) xs ltac:(lia) Hlen); reflexivity.
Qed.

Lemma radix4_parseval_avg_eq : forall M chi Hchi sg Hsg L,
  radix4_fft_parseval_avg M chi Hchi sg Hsg L = radix_fft_parseval_avg 4 M chi Hchi sg Hsg L.
Proof.
  intros M chi Hchi sg Hsg L; unfold radix4_fft_parseval_avg, radix_fft_parseval_avg.
  set (N := radix_N 4 L); set (dt := radix_dt 4 L).
  set (xs := map (fun j => dirichlet_L_val M chi Hchi sg Hsg (INR j * dt)) (seq 0 N)).
  assert (Hlen : length xs = Nat.pow 4 (2 * L)) by (unfold xs, N, radix_N; rewrite length_map, length_seq; reflexivity).
  rewrite (fft_radix4_eq_dft (2 * L) xs Hlen), (fft_radix_eq_dft 4 (2 * L) xs ltac:(lia) Hlen); reflexivity.
Qed.

Theorem unbounded_radix4_fft_extract_L : forall M chi Hchi sg Hsg,
  (forall m : nat, (1 <= m)%nat ->
    c_lim (radix4_fft_mod_bin0 M chi Hchi sg Hsg (ln (INR m)))
          (c_mul (cyl_decode (chi m)) (nat_cpow_neg m (sg, 0)))) /\
  (forall w : R, (forall n : nat, (1 <= n)%nat -> w <> ln (INR n)) ->
    c_lim (radix4_fft_mod_bin0 M chi Hchi sg Hsg w) c_zero).
Proof.
  intros M chi Hchi sg Hsg.
  destruct (unbounded_radix_fft_tower_extract_L 4 M chi Hchi sg Hsg ltac:(lia)) as [Hhit Hmiss].
  split.
  - intros m Hm; destruct (Hhit m Hm) as [Hr Hi]; split; intros eps Heps;
      [destruct (Hr eps Heps) as [N HN]; exists N; intros L HL; rewrite radix4_mod_bin0_eq; exact (HN L HL) |
       destruct (Hi eps Heps) as [N HN]; exists N; intros L HL; rewrite radix4_mod_bin0_eq; exact (HN L HL)].
  - intros w Hw; destruct (Hmiss w Hw) as [Hr Hi]; split; intros eps Heps;
      [destruct (Hr eps Heps) as [N HN]; exists N; intros L HL; rewrite radix4_mod_bin0_eq; exact (HN L HL) |
       destruct (Hi eps Heps) as [N HN]; exists N; intros L HL; rewrite radix4_mod_bin0_eq; exact (HN L HL)].
Qed.

Theorem unbounded_radix4_fft_parseval_L : forall M chi Hchi sg Hsg,
  Un_cv (radix4_fft_parseval_avg M chi Hchi sg Hsg)
        (dirichlet_L_parseval_energy M chi Hchi sg Hsg).
Proof.
  intros M chi Hchi sg Hsg eps Heps.
  destruct (unbounded_radix_fft_tower_parseval_L 4 M chi Hchi sg Hsg ltac:(lia) eps Heps) as [N HN].
  exists N; intros L HL; rewrite radix4_parseval_avg_eq; exact (HN L HL).
Qed.

Definition radix13_fft_mod_bin0 (M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (w : R) (L : nat) : C :=
  let N := radix_N 13 L in
  let dt := radix_dt 13 L in
  let xs := map (fun j => c_mul (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))
                                (c_exp_cyl 0 (w * INR j * dt))) (seq 0 N) in
  c_scale (/ INR N) (nth 0%nat (fft_radix13_rader (2 * L) xs) c_zero).

Definition radix13_fft_parseval_avg (M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (L : nat) : R :=
  let N := radix_N 13 L in
  let dt := radix_dt 13 L in
  let xs := map (fun j => dirichlet_L_val M chi Hchi sg Hsg (INR j * dt)) (seq 0 N) in
  / (INR N * INR N) * Rsum_nat (fun k => c_norm2 (nth k (fft_radix13_rader (2 * L) xs) c_zero)) N.

Lemma radix13_mod_bin0_eq : forall M chi Hchi sg Hsg w L,
  radix13_fft_mod_bin0 M chi Hchi sg Hsg w L = radix_fft_mod_bin0 13 M chi Hchi sg Hsg w L.
Proof.
  intros M chi Hchi sg Hsg w L; unfold radix13_fft_mod_bin0, radix_fft_mod_bin0.
  set (N := radix_N 13 L); set (dt := radix_dt 13 L).
  set (xs := map (fun j => c_mul (dirichlet_L_val M chi Hchi sg Hsg (INR j * dt))
                                 (c_exp_cyl 0 (w * INR j * dt))) (seq 0 N)).
  assert (Hlen : length xs = Nat.pow 13 (2 * L)) by (unfold xs, N, radix_N; rewrite length_map, length_seq; reflexivity).
  rewrite (fft_radix13_rader_eq_dft (2 * L) xs Hlen), (fft_radix_eq_dft 13 (2 * L) xs ltac:(lia) Hlen); reflexivity.
Qed.

Lemma radix13_parseval_avg_eq : forall M chi Hchi sg Hsg L,
  radix13_fft_parseval_avg M chi Hchi sg Hsg L = radix_fft_parseval_avg 13 M chi Hchi sg Hsg L.
Proof.
  intros M chi Hchi sg Hsg L; unfold radix13_fft_parseval_avg, radix_fft_parseval_avg.
  set (N := radix_N 13 L); set (dt := radix_dt 13 L).
  set (xs := map (fun j => dirichlet_L_val M chi Hchi sg Hsg (INR j * dt)) (seq 0 N)).
  assert (Hlen : length xs = Nat.pow 13 (2 * L)) by (unfold xs, N, radix_N; rewrite length_map, length_seq; reflexivity).
  rewrite (fft_radix13_rader_eq_dft (2 * L) xs Hlen), (fft_radix_eq_dft 13 (2 * L) xs ltac:(lia) Hlen); reflexivity.
Qed.

Theorem unbounded_radix13_fft_extract_L : forall M chi Hchi sg Hsg,
  (forall m : nat, (1 <= m)%nat ->
    c_lim (radix13_fft_mod_bin0 M chi Hchi sg Hsg (ln (INR m)))
          (c_mul (cyl_decode (chi m)) (nat_cpow_neg m (sg, 0)))) /\
  (forall w : R, (forall n : nat, (1 <= n)%nat -> w <> ln (INR n)) ->
    c_lim (radix13_fft_mod_bin0 M chi Hchi sg Hsg w) c_zero).
Proof.
  intros M chi Hchi sg Hsg.
  destruct (unbounded_radix_fft_tower_extract_L 13 M chi Hchi sg Hsg ltac:(lia)) as [Hhit Hmiss].
  split.
  - intros m Hm; destruct (Hhit m Hm) as [Hr Hi]; split; intros eps Heps;
      [destruct (Hr eps Heps) as [N HN]; exists N; intros L HL; rewrite radix13_mod_bin0_eq; exact (HN L HL) |
       destruct (Hi eps Heps) as [N HN]; exists N; intros L HL; rewrite radix13_mod_bin0_eq; exact (HN L HL)].
  - intros w Hw; destruct (Hmiss w Hw) as [Hr Hi]; split; intros eps Heps;
      [destruct (Hr eps Heps) as [N HN]; exists N; intros L HL; rewrite radix13_mod_bin0_eq; exact (HN L HL) |
       destruct (Hi eps Heps) as [N HN]; exists N; intros L HL; rewrite radix13_mod_bin0_eq; exact (HN L HL)].
Qed.

Theorem unbounded_radix13_fft_parseval_L : forall M chi Hchi sg Hsg,
  Un_cv (radix13_fft_parseval_avg M chi Hchi sg Hsg)
        (dirichlet_L_parseval_energy M chi Hchi sg Hsg).
Proof.
  intros M chi Hchi sg Hsg eps Heps.
  destruct (unbounded_radix_fft_tower_parseval_L 13 M chi Hchi sg Hsg ltac:(lia) eps Heps) as [N HN].
  exists N; intros L HL; rewrite radix13_parseval_avg_eq; exact (HN L HL).
Qed.

(** ========================================================================= *)
(** 3. UNBOUNDED BASE INDEPENDENCE: RADIX-2, RADIX-4, RADIX-13 & BOHR-FOURIER *)
(** ========================================================================= *)

Theorem unbounded_radix4_radix13_bohr_agree : forall M chi Hchi sg Hsg,
  let E := dirichlet_L_parseval_energy M chi Hchi sg Hsg in
  Un_cv (dyadic_fft_parseval_avg M chi Hchi sg Hsg) E /\
  Un_cv (radix4_fft_parseval_avg M chi Hchi sg Hsg) E /\
  Un_cv (radix13_fft_parseval_avg M chi Hchi sg Hsg) E /\
  (let pr_n := fun T (HT : 0 < T) =>
     @continuity_implies_RiemannInt
       (fun t => c_norm2 (dirichlet_L_val M chi Hchi sg Hsg t))
       (- T) T ltac:(lra)
       (fun x _ => proj2 (proj2 (dirichlet_L_val_continuous M chi Hchi sg Hsg)) x) in
   R_lim_inf (fun T => match Rlt_dec 0 T with
                       | left HT => / (2 * T) * RiemannInt (pr_n T HT)
                       | right _ => 0
                       end) E).
Proof.
  intros M chi Hchi sg Hsg E.
  refine (conj (unbounded_fft_tower_parseval_L M chi Hchi sg Hsg)
         (conj (unbounded_radix4_fft_parseval_L M chi Hchi sg Hsg)
         (conj (unbounded_radix13_fft_parseval_L M chi Hchi sg Hsg)
               (unbounded_bohr_parseval_L M chi Hchi sg Hsg)))).
Qed.

Corollary unbounded_zeta_radix4_radix13_agree : forall sg (Hsg : 1 < sg),
  Un_cv (radix4_fft_parseval_avg 1 chi_triv chi_triv_is_dirichlet sg Hsg)
        (pseries_val (2 * sg) ltac:(lra)) /\
  Un_cv (radix13_fft_parseval_avg 1 chi_triv chi_triv_is_dirichlet sg Hsg)
        (pseries_val (2 * sg) ltac:(lra)).
Proof.
  intros sg Hsg.
  rewrite <- (zeta_subst_energy_eq_pseries sg Hsg).
  split.
  - exact (unbounded_radix4_fft_parseval_L 1 chi_triv chi_triv_is_dirichlet sg Hsg).
  - exact (unbounded_radix13_fft_parseval_L 1 chi_triv chi_triv_is_dirichlet sg Hsg).
Qed.
