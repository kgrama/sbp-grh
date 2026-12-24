(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125n2_LogDerivUnboundedFftAndBohr.v — Unbounded Radix-r / Radix-4 /
 *   Radix-13 Rader FFT Towers and Continuous Bohr-Fourier Transform on
 *   [-L'/L(sigma + i*t, chi)], Spiking Strictly on Prime-Cylinder Heights
 *   [k * ln p] with Amplitude [Lambda(p^k) * chi(p^k) * p^(-k*sigma)].
 *
 *  Part 2 of the log-derivative wavy-plane FFT suite ([P125n1]–[P125n3]).
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical] imports.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia Rseries SeqProp Ranalysis1 RiemannInt.
From SBP Require Import N05_ContinuousLine
                        N07_ComplexLine
                        N09_RadialDecayLine
                        N15_VonMangoldtLine
                        P00P_SbpLogHeights
                        P00R_CylinderEquivalence
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P85f_ComplexDirichlet
                        P87k_DirichletCylinderL
                        P87ap3a1_DirichletLogDerivCore
                        P87ar_PrimeCylinderSum
                        P125k_ComplexFftWavyPlane
                        P125l1_UnboundedDirichletCore
                        P125l2_UnboundedFftTower
                        P125l3_UnboundedBohrFourier
                        P125m1_GeneralAndRadix4Fft
                        P125m2_Radix13AndRaderFft
                        P125m3_UnboundedRadixFftTowers
                        P125n1_LogDerivPrimeCylinderCore.
Import ListNotations.

Open Scope R_scope.

Lemma c_add_0_l : forall z : C, c_add c_zero z = z.
Proof. intros [a b]; unfold c_add, c_zero; cbn [fst snd]; f_equal; ring. Qed.

Lemma c_add_0_r : forall z : C, c_add z c_zero = z.
Proof. intros [a b]; unfold c_add, c_zero; cbn [fst snd]; f_equal; ring. Qed.

Lemma cross_factor_exp : forall (cm0 cn0 : C) (a b : nat) (sg t : R),
  c_mul (c_mul cm0 (nat_cpow_neg a (sg, t)))
        (c_conj (c_mul cn0 (nat_cpow_neg b (sg, t)))) =
  c_mul (c_mul cm0 (nat_cpow_neg a (sg, 0)))
        (c_mul (c_conj (c_mul cn0 (nat_cpow_neg b (sg, 0))))
               (c_exp_cyl 0 ((ln (INR b) - ln (INR a)) * t))).
Proof.
  intros [r r0] [r1 r2] a b sg t.
  unfold nat_cpow_neg; rewrite !c_exp_cyl_eval; unfold c_mul, c_conj; cbn [fst snd].
  replace (- 0 * ln (INR a)) with 0 by ring; replace (- 0 * ln (INR b)) with 0 by ring.
  rewrite !cos_0, !sin_0, exp_0.
  replace ((ln (INR b) - ln (INR a)) * t) with (- t * ln (INR a) - (- t * ln (INR b))) by ring.
  rewrite cos_minus, sin_minus; f_equal; ring.
Qed.

(** ========================================================================= *)
(** 1. UNBOUNDED RADIX-r / RADIX-4 / RADIX-13 FFT TOWERS ON [-L'/L]           *)
(** ========================================================================= *)

Definition radix_vm_fft_mod_bin0 (r M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (w : R) (L : nat) : C :=
  let N := radix_N r L in
  let dt := radix_dt r L in
  let xs := map (fun j => c_mul (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt))
                                (c_exp_cyl 0 (w * INR j * dt))) (seq 0 N) in
  c_scale (/ INR N) (nth 0%nat (fft_radix r (2 * L) xs) c_zero).

Lemma radix_vm_fft_bin0_eq_avg : forall r M chi Hchi sg Hsg w L,
  (1 <= r)%nat ->
  radix_vm_fft_mod_bin0 r M chi Hchi sg Hsg w L =
  c_scale (/ INR (radix_N r L))
    (c_sum (fun j => c_mul (dirichlet_vm_val M chi Hchi sg Hsg (INR j * radix_dt r L))
                           (c_exp_cyl 0 (w * INR j * radix_dt r L))) (radix_N r L)).
Proof.
  intros r M chi Hchi sg Hsg w L Hr; unfold radix_vm_fft_mod_bin0.
  set (N := radix_N r L); set (dt := radix_dt r L).
  set (xs := map (fun j => c_mul (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt))
                                 (c_exp_cyl 0 (w * INR j * dt))) (seq 0 N)).
  assert (Hlen : length xs = Nat.pow r (2 * L)) by (unfold xs, N, radix_N; rewrite length_map, length_seq; reflexivity).
  assert (HN : (1 <= N)%nat) by (unfold N, radix_N; exact (nat_pow_pos r (2 * L) Hr)).
  rewrite (fft_radix_eq_dft r (2 * L) xs Hr Hlen).
  rewrite (nth_dft N xs 0%nat Hlen ltac:(lia)).
  f_equal; unfold dft_bin; apply c_sum_ext; intros j Hj.
  unfold xs; rewrite nth_map_seq by exact Hj.
  replace (0 * j)%nat with 0%nat by lia; change (Z.of_nat 0%nat) with 0%Z; rewrite omega_0.
  set (z := c_mul (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt)) (c_exp_cyl 0 (w * INR j * dt))).
  destruct z as [za zb]; unfold c_mul, c_one; cbn [fst snd]; f_equal; ring.
Qed.

Theorem unbounded_radix_vm_fft_extract_prime_powers : forall r M chi Hchi sg Hsg,
  (2 <= r)%nat ->
  (forall (p k : nat) (lnB : R),
    is_prime_nat p -> (1 <= k)%nat -> lnB <> 0 ->
    c_lim (radix_vm_fft_mod_bin0 r M chi Hchi sg Hsg (bvcyl_inv_rho (pp_cyl lnB (Nat.pow p k))))
          (c_mul (c_scale (von_mangoldt (Nat.pow p k)) (cyl_decode (chi (Nat.pow p k))))
                 (nat_cpow_neg (Nat.pow p k) (sg, 0))) /\
    c_mul (c_scale (von_mangoldt (Nat.pow p k)) (cyl_decode (chi (Nat.pow p k))))
          (nat_cpow_neg (Nat.pow p k) (sg, 0)) =
    c_mul (c_scale (bvcyl_inv_rho (pp_cyl lnB p)) (cyl_decode (chi (Nat.pow p k))))
          (c_exp_cyl (- sg * INR k * ln (INR p)) 0)) /\
  (forall w : R,
    (forall p k : nat, is_prime_nat p -> (1 <= k)%nat -> w <> INR k * ln (INR p)) ->
    c_lim (radix_vm_fft_mod_bin0 r M chi Hchi sg Hsg w) c_zero).
Proof.
  intros r M chi Hchi sg Hsg Hr.
  assert (Hr1 : (1 <= r)%nat) by lia.
  assert (Happrox : forall (w : R) (tgt : C),
    (forall eps : R, 0 < eps ->
      exists K : nat,
        (forall t : R, c_abs (c_sub (dirichlet_vm_val M chi Hchi sg Hsg t)
                                    (dirichlet_vm_partial chi (sg, t) K)) < eps / 2) /\
        c_lim (fun L => c_scale (/ INR (radix_N r L))
                (c_sum (fun j => c_mul (dirichlet_vm_partial chi (sg, INR j * radix_dt r L) K)
                                       (c_exp_cyl 0 (w * INR j * radix_dt r L))) (radix_N r L)))
              tgt) ->
    c_lim (radix_vm_fft_mod_bin0 r M chi Hchi sg Hsg w) tgt).
  { intros w tgt Hax.
    assert (Hdist : forall eps, 0 < eps -> exists N0, forall L, (N0 <= L)%nat ->
      c_abs (c_sub (radix_vm_fft_mod_bin0 r M chi Hchi sg Hsg w L) tgt) < eps).
    { intros eps Heps.
      destruct (Hax eps Heps) as [K [Htail [Hre Him]]].
      destruct (Hre (eps / 4) ltac:(lra)) as [N1 HN1].
      destruct (Him (eps / 4) ltac:(lra)) as [N2 HN2].
      exists (Nat.max N1 N2); intros L HL.
      rewrite (radix_vm_fft_bin0_eq_avg r M chi Hchi sg Hsg w L Hr1).
      set (N := radix_N r L); set (dt := radix_dt r L).
      set (AK := c_scale (/ INR N) (c_sum (fun j => c_mul (dirichlet_vm_partial chi (sg, INR j * dt) K) (c_exp_cyl 0 (w * INR j * dt))) N)).
      set (AL := c_scale (/ INR N) (c_sum (fun j => c_mul (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt)) (c_exp_cyl 0 (w * INR j * dt))) N)).
      replace (c_sub AL tgt) with (c_add (c_sub AL AK) (c_sub AK tgt))
        by (destruct AL, AK, tgt; unfold c_sub, c_add; cbn [fst snd]; f_equal; ring).
      apply Rle_lt_trans with (c_abs (c_sub AL AK) + c_abs (c_sub AK tgt)); [apply c_abs_triang |].
      assert (HN_pos : 0 < INR N) by (apply lt_0_INR; unfold N, radix_N; exact (nat_pow_pos r (2 * L) Hr1)).
      assert (Hdiff_bd : c_abs (c_sub AL AK) < eps / 2).
      { assert (Hsub_eq : c_sub AL AK = c_scale (/ INR N)
          (c_sum (fun j => c_mul (c_sub (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt))
                                        (dirichlet_vm_partial chi (sg, INR j * dt) K))
                                 (c_exp_cyl 0 (w * INR j * dt))) N)).
        { assert (Hs : forall f g, c_sub (c_sum f N) (c_sum g N) = c_sum (fun j => c_sub (f j) (g j)) N)
            by (intros f g; clear; induction N as [| k IH]; cbn [c_sum];
                [unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring |
                 rewrite <- IH; destruct (c_sum f k), (c_sum g k), (f k), (g k); unfold c_sub, c_add; cbn [fst snd]; f_equal; ring]).
          assert (Hsc_sub : forall s a b, c_sub (c_scale s a) (c_scale s b) = c_scale s (c_sub a b))
            by (intros s [a1 a2] [b1 b2]; unfold c_sub, c_scale; cbn [fst snd]; f_equal; ring).
          unfold AL, AK; rewrite Hsc_sub, Hs; f_equal; apply c_sum_ext; intros j _.
          destruct (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt)), (dirichlet_vm_partial chi (sg, INR j * dt) K), (c_exp_cyl 0 (w * INR j * dt));
            unfold c_sub, c_mul; cbn [fst snd]; f_equal; ring. }
        rewrite Hsub_eq, c_abs_scale, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; exact HN_pos).
        eapply Rle_lt_trans; [apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; exact HN_pos | apply c_sum_triangle] |].
        assert (Hsum_lt : Rsum_nat (fun j => c_abs (c_mul (c_sub (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt))
                                                                (dirichlet_vm_partial chi (sg, INR j * dt) K))
                                                         (c_exp_cyl 0 (w * INR j * dt)))) N < INR N * (eps / 2)).
        { clear - Htail HN_pos Hr1.
          assert (Hgen : forall K0, (1 <= K0)%nat ->
            Rsum_nat (fun j => c_abs (c_mul (c_sub (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt))
                                                   (dirichlet_vm_partial chi (sg, INR j * dt) K))
                                            (c_exp_cyl 0 (w * INR j * dt)))) K0 < INR K0 * (eps / 2)).
          { induction K0 as [| k IH]; intro HK0; [lia |].
            cbn [Rsum_nat]; rewrite c_abs_mul, c_exp_cyl_abs, exp_0, Rmult_1_r.
            destruct k as [| k'];
              [cbn [Rsum_nat]; change (INR 1) with 1; pose proof (Htail (INR 0 * dt)); lra |
               pose proof (IH ltac:(lia)); pose proof (Htail (INR (S k') * dt)); rewrite (S_INR (S k')); lra]. }
          exact (Hgen N (nat_pow_pos r (2 * L) Hr1)). }
        apply Rmult_lt_compat_l with (r := / INR N) in Hsum_lt; [| apply Rinv_0_lt_compat; exact HN_pos].
        replace (/ INR N * (INR N * (eps / 2))) with (eps / 2) in Hsum_lt by (field; lra); exact Hsum_lt. }
      assert (HAK_lt : c_abs (c_sub AK tgt) < eps / 2).
      { pose proof (HN1 L (Nat.le_trans _ _ _ (Nat.le_max_l _ _) HL)) as H1.
        pose proof (HN2 L (Nat.le_trans _ _ _ (Nat.le_max_r _ _) HL)) as H2.
        unfold R_dist in H1, H2; unfold c_abs, c_norm2, c_sub; cbn [fst snd].
        set (a := fst AK - fst tgt); set (b := snd AK - snd tgt).
        assert (a * a + b * b < (eps / 2) * (eps / 2))
          by (pose proof (Rabs_def2 a (eps / 4) H1); pose proof (Rabs_def2 b (eps / 4) H2); nra).
        rewrite <- (sqrt_square (eps / 2)) by lra.
        apply sqrt_lt_1_alt; split; [nra | exact H]. }
      lra. }
    split; intros eps Heps; destruct (Hdist eps Heps) as [N0 HN0]; exists N0; intros L HL;
      specialize (HN0 L HL); unfold R_dist;
      [exact (Rle_lt_trans _ _ _ (proj1 (c_abs_components _)) HN0) |
       exact (Rle_lt_trans _ _ _ (proj1 (proj2 (c_abs_components _))) HN0)]. }
  assert (Hterm_lim : forall (w : R) (k : nat),
    c_lim (fun L => c_scale (/ INR (radix_N r L))
            (c_sum (fun j => c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, INR j * radix_dt r L)))
                                   (c_exp_cyl 0 (w * INR j * radix_dt r L))) (radix_N r L)))
          (if Req_EM_T w (ln (INR (S k)))
           then c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, 0))
           else c_zero)).
  { intros w k.
    set (c := c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, 0))).
    assert (Heq_fn : forall L,
      c_scale (/ INR (radix_N r L))
        (c_sum (fun j => c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, INR j * radix_dt r L)))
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
          (c_sum (fun j => c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, INR j * radix_dt r L)))
                                 (c_exp_cyl 0 (ln (INR (S k)) * INR j * radix_dt r L))) (radix_N r L)) = c).
      { intro L; rewrite Heq_fn.
        assert (Hones : forall K, c_sum (fun j => c_exp_cyl 0 ((ln (INR (S k)) - ln (INR (S k))) * INR j * radix_dt r L)) K = (INR K, 0)).
        { induction K as [| k' IH]; cbn [c_sum]; [reflexivity |].
          rewrite IH; replace ((ln (INR (S k)) - ln (INR (S k))) * INR k' * radix_dt r L) with 0 by ring.
          rewrite c_exp_cyl_eval, exp_0, cos_0, sin_0, S_INR; unfold c_add; cbn [fst snd]; f_equal; ring. }
        rewrite Hones.
        assert (HN_pos : INR (radix_N r L) <> 0) by (apply not_0_INR; unfold radix_N; pose proof (nat_pow_pos r (2 * L) Hr1); lia).
        destruct c; unfold c_scale, c_mul; cbn [fst snd]; f_equal; field; exact HN_pos. }
      split; intros eps Heps; exists 0%nat; intros L _; rewrite Hconst; unfold R_dist; rewrite Rminus_diag_eq by reflexivity; rewrite Rabs_R0; exact Heps.
    - destruct (radix_fft_mode_avg_cv_0 r Hr (w - ln (INR (S k))) ltac:(lra)) as [Hr0 Hi0].
      assert (Hml : c_lim (fun L => c_mul c (c_scale (/ INR (radix_N r L))
        (c_sum (fun j => c_exp_cyl 0 ((w - ln (INR (S k))) * INR j * radix_dt r L)) (radix_N r L)))) (c_mul c c_zero)).
      { destruct c as [c1 c2]; unfold c_lim, c_mul; cbn [fst snd]; split;
          [exact (CV_minus _ _ _ _ (CV_mult _ _ _ _ (CV_const c1) Hr0) (CV_mult _ _ _ _ (CV_const c2) Hi0)) |
           exact (CV_plus _ _ _ _ (CV_mult _ _ _ _ (CV_const c1) Hi0) (CV_mult _ _ _ _ (CV_const c2) Hr0))]. }
      replace (c_mul c c_zero) with c_zero in Hml
        by (destruct c; unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring).
      split; intros eps Heps;
        [destruct (proj1 Hml eps Heps) as [N0 HN0]; exists N0; intros L HL; rewrite Heq_fn; exact (HN0 L HL) |
         destruct (proj2 Hml eps Heps) as [N0 HN0]; exists N0; intros L HL; rewrite Heq_fn; exact (HN0 L HL)]. }
  assert (Hsum_lim : forall (w : R) (K : nat),
    c_lim (fun L => c_scale (/ INR (radix_N r L))
            (c_sum (fun j => c_mul (dirichlet_vm_partial chi (sg, INR j * radix_dt r L) K)
                                   (c_exp_cyl 0 (w * INR j * radix_dt r L))) (radix_N r L)))
          (c_sum (fun k => if Req_EM_T w (ln (INR (S k)))
                           then c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, 0))
                           else c_zero) K)).
  { intros w K; induction K as [| k [IHr IHi]].
    - split; intros eps Heps; exists 0%nat; intros L _;
        unfold dirichlet_vm_partial, dirichlet_partial, c_sum_from1; cbn [c_sum];
        assert (Hz : forall K0, c_sum (fun j => c_mul c_zero (c_exp_cyl 0 (w * INR j * radix_dt r L))) K0 = c_zero)
          by (induction K0 as [| j IHj]; cbn [c_sum]; [reflexivity | rewrite IHj; destruct (c_exp_cyl _ _); unfold c_mul, c_add, c_zero; cbn [fst snd]; f_equal; ring]);
        rewrite (Hz (radix_N r L)); unfold c_scale, c_zero, R_dist; cbn [fst snd];
        replace (/ INR (radix_N r L) * 0 - 0) with 0 by ring; rewrite Rabs_R0; exact Heps.
    - pose proof (Hterm_lim w k) as [Htr Hti].
      assert (Hstep : forall L,
        c_scale (/ INR (radix_N r L)) (c_sum (fun j => c_mul (dirichlet_vm_partial chi (sg, INR j * radix_dt r L) (S k)) (c_exp_cyl 0 (w * INR j * radix_dt r L))) (radix_N r L)) =
        c_add (c_scale (/ INR (radix_N r L)) (c_sum (fun j => c_mul (dirichlet_vm_partial chi (sg, INR j * radix_dt r L) k) (c_exp_cyl 0 (w * INR j * radix_dt r L))) (radix_N r L)))
              (c_scale (/ INR (radix_N r L)) (c_sum (fun j => c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, INR j * radix_dt r L))) (c_exp_cyl 0 (w * INR j * radix_dt r L))) (radix_N r L)))).
      { intro L.
        assert (Hsc_add : forall s a b, c_scale s (c_add a b) = c_add (c_scale s a) (c_scale s b))
          by (intros s [a1 a2] [b1 b2]; unfold c_scale, c_add; cbn [fst snd]; f_equal; ring).
        rewrite <- Hsc_add, <- c_sum_add; f_equal; apply c_sum_ext; intros j _.
        unfold dirichlet_vm_partial, dirichlet_partial, c_sum_from1; cbn [c_sum].
        destruct (c_sum _ k), (c_mul (c_scale _ _) _), (c_exp_cyl _ _);
          unfold c_add, c_mul; cbn [fst snd]; f_equal; ring. }
      split; intros eps Heps;
        [destruct (CV_plus _ _ _ _ IHr Htr eps Heps) as [N0 HN0]; exists N0; intros L HL; rewrite Hstep; exact (HN0 L HL) |
         destruct (CV_plus _ _ _ _ IHi Hti eps Heps) as [N0 HN0]; exists N0; intros L HL; rewrite Hstep; exact (HN0 L HL)]. }
  split.
  - intros p k lnB Hp Hk HlnB.
    pose proof (prime_nat_ge_2 p Hp) as Hp2.
    destruct (prime_cylinder_vm_amplitude lnB p k HlnB Hp Hk) as [Hvm_eq [Hln_eq Hsc_eq]].
    set (m := Nat.pow p k).
    assert (Hm_pos : (1 <= m)%nat) by (unfold m; pose proof (Nat.pow_lower_bound p k ltac:(lia)); lia).
    split.
    + fold m in Hln_eq; rewrite <- Hln_eq.
      apply Happrox; intros eps Heps.
      destruct (proj2 (dirichlet_vm_uniform_tail M chi Hchi sg Hsg) (eps / 2) ltac:(lra)) as [N0 HN0].
      set (K := Nat.max N0 m).
      exists K; split; [exact (HN0 K (Nat.le_max_l _ _)) |].
      assert (Hpick : c_sum (fun j => if Req_EM_T (ln (INR m)) (ln (INR (S j)))
                                      then c_mul (c_scale (von_mangoldt (S j)) (cyl_decode (chi (S j)))) (nat_cpow_neg (S j) (sg, 0))
                                      else c_zero) K =
                      c_mul (c_scale (von_mangoldt m) (cyl_decode (chi m))) (nat_cpow_neg m (sg, 0))).
      { assert (Hgen : forall K0,
          c_sum (fun j => if Req_EM_T (ln (INR m)) (ln (INR (S j)))
                          then c_mul (c_scale (von_mangoldt (S j)) (cyl_decode (chi (S j)))) (nat_cpow_neg (S j) (sg, 0))
                          else c_zero) K0 =
          if Nat.ltb m (S K0) then c_mul (c_scale (von_mangoldt m) (cyl_decode (chi m))) (nat_cpow_neg m (sg, 0)) else c_zero).
        { induction K0 as [| j IH]; cbn [c_sum]; [replace (Nat.ltb m 1) with false by (symmetry; apply Nat.ltb_ge; lia); reflexivity |].
          rewrite IH.
          destruct (Req_EM_T (ln (INR m)) (ln (INR (S j)))) as [Heq | Hne].
          - assert (Hmj : m = S j).
            { assert (INR m = INR (S j)) by (rewrite <- (exp_ln (INR m)), <- (exp_ln (INR (S j))); [f_equal; exact Heq | apply lt_0_INR; lia | apply lt_0_INR; lia]).
              exact (INR_eq _ _ H). }
            rewrite Hmj; replace (Nat.ltb (S j) (S j)) with false by (symmetry; apply Nat.ltb_irrefl).
            replace (Nat.ltb (S j) (S (S j))) with true by (symmetry; apply Nat.ltb_lt; lia).
            cbn iota; apply c_add_0_l.
          - assert (Hmj : m <> S j) by (intro He; rewrite He in Hne; exact (Hne eq_refl)).
            replace (Nat.ltb m (S (S j))) with (Nat.ltb m (S j))
              by (destruct (Nat.ltb_spec m (S j)); destruct (Nat.ltb_spec m (S (S j))); lia).
            apply c_add_0_r. }
        rewrite Hgen; replace (Nat.ltb m (S K)) with true by (symmetry; apply Nat.ltb_lt; lia); reflexivity. }
      rewrite <- Hpick; exact (Hsum_lim (ln (INR m)) K).
    + unfold m; rewrite Hvm_eq; f_equal; unfold nat_cpow_neg; cbn [fst snd]; rewrite (ln_INR_pow p k ltac:(lia)); f_equal; ring.
  - intros w Hmiss; apply Happrox; intros eps Heps.
    destruct (proj2 (dirichlet_vm_uniform_tail M chi Hchi sg Hsg) (eps / 2) ltac:(lra)) as [N0 HN0].
    exists N0; split; [exact (HN0 N0 (le_n N0)) |].
    assert (Hz : c_sum (fun j => if Req_EM_T w (ln (INR (S j)))
                                 then c_mul (c_scale (von_mangoldt (S j)) (cyl_decode (chi (S j)))) (nat_cpow_neg (S j) (sg, 0))
                                 else c_zero) N0 = c_zero).
    { clear - Hmiss; induction N0 as [| j IH]; cbn [c_sum]; [reflexivity |].
      rewrite IH; destruct (Req_EM_T w (ln (INR (S j)))) as [Heq | Hne].
      - assert (Hnot_pp : ~ exists p k, is_prime_nat p /\ (1 <= k)%nat /\ S j = Nat.pow p k).
        { intros [p [k [Hp [Hk He]]]].
          pose proof (prime_nat_ge_2 p Hp).
          apply (Hmiss p k Hp Hk); rewrite Heq, He, (ln_INR_pow p k ltac:(lia)); reflexivity. }
        rewrite (von_mangoldt_zero_of_not_prime_pow (S j) Hnot_pp).
        destruct (cyl_decode (chi (S j))), (nat_cpow_neg (S j) (sg, 0));
          unfold c_add, c_mul, c_scale, c_zero; cbn [fst snd]; f_equal; ring.
      - unfold c_add, c_zero; cbn [fst snd]; f_equal; ring. }
    rewrite <- Hz; exact (Hsum_lim w N0).
Qed.

Definition radix_vm_fft_parseval_avg (r M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (L : nat) : R :=
  let N := radix_N r L in
  let dt := radix_dt r L in
  let xs := map (fun j => dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt)) (seq 0 N) in
  / (INR N * INR N) * Rsum_nat (fun k => c_norm2 (nth k (fft_radix r (2 * L) xs) c_zero)) N.

Theorem unbounded_radix_vm_fft_parseval : forall r M chi Hchi sg Hsg,
  (2 <= r)%nat ->
  Un_cv (radix_vm_fft_parseval_avg r M chi Hchi sg Hsg)
        (dirichlet_vm_parseval_energy M chi Hchi sg Hsg).
Proof.
  intros r M chi Hchi sg Hsg Hr.
  assert (Hr1 : (1 <= r)%nat) by lia.
  set (E := dirichlet_vm_parseval_energy M chi Hchi sg Hsg).
  set (P := (/ vm_eps sg) * pseries_val (vm_sg' sg) (vm_sg'_gt_1 sg Hsg)).
  assert (Hbd_L : forall t, c_abs (dirichlet_vm_val M chi Hchi sg Hsg t) <= P)
    by exact (proj2 (dirichlet_vm_uniform_bound M chi Hchi sg Hsg)).
  assert (Hbd_K : forall t K, c_abs (dirichlet_vm_partial chi (sg, t) K) <= P)
    by exact (proj1 (dirichlet_vm_uniform_bound M chi Hchi sg Hsg)).
  assert (Hnorm2_diff : forall a b,
    c_abs a <= P -> c_abs b <= P -> Rabs (c_norm2 a - c_norm2 b) <= 2 * P * c_abs (c_sub a b)).
  { intros a b Ha Hb; rewrite <- !c_abs_sq.
    replace (c_abs a * c_abs a - c_abs b * c_abs b) with ((c_abs a + c_abs b) * (c_abs a - c_abs b)) by ring.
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
            Rsum_nat (fun j => c_norm2 (dirichlet_vm_partial chi (sg, INR j * radix_dt r L) K)) (radix_N r L))
          (Rsum_nat (fun k => c_norm2 (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * radial_decay (2 * sg) k) K)).
  { intro K.
    assert (Heq_expand : forall L,
      / INR (radix_N r L) * Rsum_nat (fun j => c_norm2 (dirichlet_vm_partial chi (sg, INR j * radix_dt r L) K)) (radix_N r L) =
      Rsum_nat (fun k => c_norm2 (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * radial_decay (2 * sg) k) K +
      Rsum_nat (fun m => Rsum_nat (fun n =>
        if Nat.eqb m n then 0
        else fst (c_mul (c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, 0)))
                        (c_mul (c_conj (c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, 0))))
                               (c_scale (/ INR (radix_N r L))
                                 (c_sum (fun j => c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * radix_dt r L)) (radix_N r L)))))) K) K).
    { intro L; set (N := radix_N r L); set (dt := radix_dt r L).
      assert (HN_pos : INR N <> 0) by (apply not_0_INR; unfold N, radix_N; pose proof (nat_pow_pos r (2 * L) Hr1); lia).
      assert (Hswap : forall (g : nat -> nat -> R) A B, Rsum_nat (fun i => Rsum_nat (fun j => g i j) B) A = Rsum_nat (fun j => Rsum_nat (fun i => g i j) A) B)
        by (intros g A B; induction A as [| a IH]; cbn [Rsum_nat]; [clear; induction B; cbn [Rsum_nat]; [reflexivity | rewrite <- IHB; ring] | rewrite IH, <- Rsum_nat_add; reflexivity]).
      rewrite (Rsum_nat_ext _ (fun j =>
        Rsum_nat (fun k => c_norm2 (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, INR j * dt)))) K +
        Rsum_nat (fun m => Rsum_nat (fun n =>
          if Nat.eqb m n then 0
          else fst (c_mul (c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, INR j * dt)))
                          (c_conj (c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, INR j * dt)))))) K) K) N)
        by (intros j _; exact (c_norm2_c_sum_expand _ K)).
      rewrite Rsum_nat_add, Rmult_plus_distr_l; f_equal.
      - assert (Hdiag_j : forall j,
          Rsum_nat (fun k => c_norm2 (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, INR j * dt)))) K =
          Rsum_nat (fun k => c_norm2 (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * radial_decay (2 * sg) k) K).
        { intro j; apply Rsum_nat_ext; intros k _.
          rewrite <- c_abs_sq, c_abs_mul, nat_cpow_neg_abs; cbn [fst].
          set (ak := c_abs (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k))))).
          set (ek := exp (- sg * ln (INR (S k)))).
          replace (ak * ek * (ak * ek)) with ((ak * ak) * (ek * ek)) by ring.
          unfold ak, ek; rewrite c_abs_sq, <- exp_plus; unfold radial_decay; f_equal; f_equal; ring. }
        rewrite (Rsum_nat_ext _ _ N (fun j _ => Hdiag_j j)).
        assert (Hconst : forall K0, Rsum_nat (fun _ => Rsum_nat (fun k => c_norm2 (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * radial_decay (2 * sg) k) K) K0 =
          INR K0 * Rsum_nat (fun k => c_norm2 (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * radial_decay (2 * sg) k) K)
          by (induction K0; cbn [Rsum_nat]; [change (INR 0) with 0; ring | rewrite IHK0, S_INR; ring]).
        rewrite Hconst; field; exact HN_pos.
      - rewrite Hswap, <- Rsum_nat_scale; apply Rsum_nat_ext; intros m _.
        rewrite Hswap, <- Rsum_nat_scale; apply Rsum_nat_ext; intros n _.
        destruct (Nat.eqb_spec m n) as [-> | Hne].
        + clear - HN_pos; assert (Hz : forall K0, Rsum_nat (fun _ => 0) K0 = 0) by (induction K0; cbn [Rsum_nat]; [ring | lra]); rewrite Hz; ring.
        + set (cm := c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, 0))).
          set (cn := c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, 0))).
          set (w := ln (INR (S n)) - ln (INR (S m))).
          transitivity (fst (c_scale (/ INR N) (c_sum (fun j => c_mul cm (c_mul (c_conj cn) (c_exp_cyl 0 (w * INR j * dt)))) N))).
          * unfold c_scale; cbn [fst]; rewrite (proj1 (c_sum_components _ N)); f_equal; apply Rsum_nat_ext; intros j _; f_equal.
            unfold cm, cn, w; replace ((ln (INR (S n)) - ln (INR (S m))) * INR j * dt) with ((ln (INR (S n)) - ln (INR (S m))) * (INR j * dt)) by ring.
            exact (cross_factor_exp _ _ (S m) (S n) sg (INR j * dt)).
          * rewrite !c_sum_mul_l; destruct cm, (c_conj cn), (c_sum (fun j => c_exp_cyl 0 (w * INR j * dt)) N);
              unfold c_scale, c_mul; cbn [fst snd]; ring. }
    assert (Hcross_cv : forall K0,
      Un_cv (fun L => Rsum_nat (fun m => Rsum_nat (fun n =>
        if Nat.eqb m n then 0
        else fst (c_mul (c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, 0)))
                        (c_mul (c_conj (c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, 0))))
                               (c_scale (/ INR (radix_N r L))
                                 (c_sum (fun j => c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * radix_dt r L)) (radix_N r L)))))) K) K0) 0).
    { induction K0 as [| m IHm]; [cbn [Rsum_nat]; exact (CV_const 0) |].
      assert (Hcv0 : forall u v, Un_cv u 0 -> Un_cv v 0 -> Un_cv (fun L => u L + v L) 0)
        by (intros u v Hu Hv; pose proof (CV_plus _ _ _ _ Hu Hv) as Hp; rewrite Rplus_0_l in Hp; exact Hp).
      assert (Hrow : forall K1,
        Un_cv (fun L => Rsum_nat (fun n =>
          if Nat.eqb m n then 0
          else fst (c_mul (c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, 0)))
                          (c_mul (c_conj (c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, 0))))
                                 (c_scale (/ INR (radix_N r L))
                                   (c_sum (fun j => c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * radix_dt r L)) (radix_N r L)))))) K1) 0).
      { induction K1 as [| n IHn]; [cbn [Rsum_nat]; exact (CV_const 0) |].
        cbn [Rsum_nat]; apply Hcv0; [exact IHn |].
        destruct (Nat.eqb_spec m n) as [-> | Hne]; [exact (CV_const 0) |].
        assert (Hw_ne : ln (INR (S n)) - ln (INR (S m)) <> 0).
        { intro Heq; apply Hne; assert (INR (S n) = INR (S m)) by (rewrite <- (exp_ln (INR (S n))), <- (exp_ln (INR (S m))); [f_equal; lra | apply lt_0_INR; lia | apply lt_0_INR; lia]); symmetry; pose proof (INR_eq _ _ H); lia. }
        destruct (radix_fft_mode_avg_cv_0 r Hr _ Hw_ne) as [Hr0 Hi0].
        set (cm := c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, 0))).
        set (cn := c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, 0))).
        set (d := c_mul cm (c_conj cn)).
        assert (Hrew : forall z, fst (c_mul cm (c_mul (c_conj cn) z)) = fst d * fst z - snd d * snd z)
          by (intro z; unfold d; destruct cm, (c_conj cn), z; unfold c_mul; cbn [fst snd]; ring).
        intros eps Heps.
        assert (Hlim : Un_cv (fun L => fst d * fst (c_scale (/ INR (radix_N r L)) (c_sum (fun j => c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * radix_dt r L)) (radix_N r L))) -
                                       snd d * snd (c_scale (/ INR (radix_N r L)) (c_sum (fun j => c_exp_cyl 0 ((ln (INR (S n)) - ln (INR (S m))) * INR j * radix_dt r L)) (radix_N r L)))) 0)
          by (pose proof (CV_minus _ _ _ _ (CV_mult _ _ _ _ (CV_const (fst d)) Hr0) (CV_mult _ _ _ _ (CV_const (snd d)) Hi0)) as Hm; rewrite Rmult_0_r, Rmult_0_r, Rminus_0_r in Hm; exact Hm).
        destruct (Hlim eps Heps) as [N0 HN0]; exists N0; intros L HL; rewrite Hrew; exact (HN0 L HL). }
      cbn [Rsum_nat]; apply Hcv0; [exact IHm | exact (Hrow K)]. }
    intros eps Heps; destruct (Hcross_cv K eps Heps) as [N0 HN0]; exists N0; intros L HL.
    rewrite Heq_expand; unfold R_dist in *; specialize (HN0 L HL); rewrite Rminus_0_r in HN0.
    rewrite Rplus_comm, Rplus_minus_r; exact HN0. }
  intros eps Heps.
  assert (HP_nn : 0 <= P) by (pose proof (Hbd_L 0); pose proof (c_abs_nonneg (dirichlet_vm_val M chi Hchi sg Hsg 0)); lra).
  destruct (proj2 (dirichlet_vm_uniform_tail M chi Hchi sg Hsg) (eps / (6 * (P + 1))) ltac:(apply Rdiv_lt_0_compat; lra)) as [N1 HN1].
  destruct (dirichlet_vm_parseval_energy_spec M chi Hchi sg Hsg (eps / 3) ltac:(lra)) as [N2 HN2].
  set (K := Nat.max N1 N2).
  destruct (Hpart_avg_cv K (eps / 3) ltac:(lra)) as [N3 HN3].
  exists N3; intros L HL.
  set (N := radix_N r L); set (dt := radix_dt r L).
  set (xs := map (fun j => dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt)) (seq 0 N)).
  assert (Hlen : length xs = Nat.pow r (2 * L)) by (unfold xs, N, radix_N; rewrite length_map, length_seq; reflexivity).
  assert (HN_pos : 0 < INR N) by (apply lt_0_INR; unfold N, radix_N; exact (nat_pow_pos r (2 * L) Hr1)).
  assert (Hfft_eq : radix_vm_fft_parseval_avg r M chi Hchi sg Hsg L =
                    / INR N * Rsum_nat (fun j => c_norm2 (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt))) N).
  { unfold radix_vm_fft_parseval_avg; fold N dt xs; change N with (Nat.pow r (2 * L)) at 3.
    rewrite (fft_radix_parseval r (2 * L) xs Hr1 Hlen); replace (Nat.pow r (2 * L)) with N by reflexivity.
    rewrite (Rsum_nat_ext _ (fun j => c_norm2 (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt))) N)
      by (intros j Hj; unfold xs; rewrite nth_map_seq by exact Hj; reflexivity).
    field; lra. }
  rewrite Hfft_eq.
  set (SL := / INR N * Rsum_nat (fun j => c_norm2 (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt))) N).
  set (SK := / INR N * Rsum_nat (fun j => c_norm2 (dirichlet_vm_partial chi (sg, INR j * dt) K)) N).
  set (EK := Rsum_nat (fun k => c_norm2 (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * radial_decay (2 * sg) k) K).
  assert (Hdiff1 : Rabs (SL - SK) < eps / 3).
  { assert (Hsub_sum : forall f g K0, Rsum_nat f K0 - Rsum_nat g K0 = Rsum_nat (fun j => f j - g j) K0)
      by (intros f g K0; induction K0; cbn [Rsum_nat]; [ring | rewrite <- IHK0; ring]).
    unfold SL, SK; rewrite <- Rmult_minus_distr_l, Hsub_sum, Rabs_mult, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; exact HN_pos).
    assert (Hsum_bd : Rabs (Rsum_nat (fun j => c_norm2 (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt)) -
                                              c_norm2 (dirichlet_vm_partial chi (sg, INR j * dt) K)) N) < INR N * (eps / 3)).
    { assert (Hgen : forall K0, (1 <= K0)%nat ->
        Rabs (Rsum_nat (fun j => c_norm2 (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt)) -
                                 c_norm2 (dirichlet_vm_partial chi (sg, INR j * dt) K)) K0) < INR K0 * (eps / 3)).
      { induction K0 as [| k IH]; intro HK0; [lia |].
        assert (Hterm : Rabs (c_norm2 (dirichlet_vm_val M chi Hchi sg Hsg (INR k * dt)) -
                              c_norm2 (dirichlet_vm_partial chi (sg, INR k * dt) K)) < eps / 3).
        { apply Rle_lt_trans with (2 * P * c_abs (c_sub (dirichlet_vm_val M chi Hchi sg Hsg (INR k * dt)) (dirichlet_vm_partial chi (sg, INR k * dt) K)));
            [exact (Hnorm2_diff _ _ (Hbd_L _) (Hbd_K _ _)) |].
          pose proof (HN1 K (Nat.le_max_l _ _) (INR k * dt)).
          assert (2 * P * (eps / (6 * (P + 1))) < eps / 3).
          { unfold Rdiv; replace (2 * P * (eps * / (6 * (P + 1)))) with (eps / 3 * (P * / (P + 1))) by (field; lra).
            assert (P * / (P + 1) < 1) by (apply Rmult_lt_reg_r with (P + 1); [lra | rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra; lra]).
            nra. }
          nra. }
        destruct k as [| k']; cbn [Rsum_nat]; [change (INR 1) with 1; rewrite Rplus_0_l; lra |].
        eapply Rle_lt_trans; [apply Rabs_triang |].
        pose proof (IH ltac:(lia)) as Hih; rewrite (S_INR (S k')).
        replace ((INR (S k') + 1) * (eps / 3)) with (INR (S k') * (eps / 3) + eps / 3) by ring.
        exact (Rplus_lt_compat _ _ _ _ Hih Hterm). }
      exact (Hgen N (nat_pow_pos r (2 * L) Hr1)). }
    apply Rmult_lt_compat_l with (r := / INR N) in Hsum_bd; [| apply Rinv_0_lt_compat; exact HN_pos].
    replace (/ INR N * (INR N * (eps / 3))) with (eps / 3) in Hsum_bd by (field; lra); exact Hsum_bd. }
  pose proof (HN3 L HL) as Hdiff2; pose proof (HN2 K (Nat.le_max_r _ _)) as Hdiff3.
  unfold R_dist, Rdist in *; fold N dt in Hdiff2; fold SK EK in Hdiff2; fold EK E in Hdiff3.
  replace (SL - E) with ((SL - SK) + (SK - EK) + (EK - E)) by ring.
  eapply Rle_lt_trans; [apply Rabs_triang |]; pose proof (Rabs_triang (SL - SK) (SK - EK)); lra.
Qed.

(** Explicit Radix-4 Quarter-Turn & Radix-13 Rader Unbounded Towers on [-L'/L]. *)
Definition radix4_vm_fft_mod_bin0 (M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (w : R) (L : nat) : C :=
  let N := radix_N 4 L in let dt := radix_dt 4 L in
  let xs := map (fun j => c_mul (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt)) (c_exp_cyl 0 (w * INR j * dt))) (seq 0 N) in
  c_scale (/ INR N) (nth 0%nat (fft_radix4 (2 * L) xs) c_zero).

Definition radix4_vm_fft_parseval_avg (M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (L : nat) : R :=
  let N := radix_N 4 L in let dt := radix_dt 4 L in
  let xs := map (fun j => dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt)) (seq 0 N) in
  / (INR N * INR N) * Rsum_nat (fun k => c_norm2 (nth k (fft_radix4 (2 * L) xs) c_zero)) N.

Definition radix13_vm_fft_mod_bin0 (M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (w : R) (L : nat) : C :=
  let N := radix_N 13 L in let dt := radix_dt 13 L in
  let xs := map (fun j => c_mul (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt)) (c_exp_cyl 0 (w * INR j * dt))) (seq 0 N) in
  c_scale (/ INR N) (nth 0%nat (fft_radix13_rader (2 * L) xs) c_zero).

Definition radix13_vm_fft_parseval_avg (M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (L : nat) : R :=
  let N := radix_N 13 L in let dt := radix_dt 13 L in
  let xs := map (fun j => dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt)) (seq 0 N) in
  / (INR N * INR N) * Rsum_nat (fun k => c_norm2 (nth k (fft_radix13_rader (2 * L) xs) c_zero)) N.

Lemma radix4_vm_mod_bin0_eq : forall M chi Hchi sg Hsg w L,
  radix4_vm_fft_mod_bin0 M chi Hchi sg Hsg w L = radix_vm_fft_mod_bin0 4 M chi Hchi sg Hsg w L.
Proof.
  intros; unfold radix4_vm_fft_mod_bin0, radix_vm_fft_mod_bin0.
  set (N := radix_N 4 L); set (dt := radix_dt 4 L).
  set (xs := map (fun j => c_mul (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt)) (c_exp_cyl 0 (w * INR j * dt))) (seq 0 N)).
  assert (Hlen : length xs = Nat.pow 4 (2 * L)) by (unfold xs, N, radix_N; rewrite length_map, length_seq; reflexivity).
  rewrite (fft_radix4_eq_dft (2 * L) xs Hlen), (fft_radix_eq_dft 4 (2 * L) xs ltac:(lia) Hlen); reflexivity.
Qed.

Lemma radix4_vm_parseval_avg_eq : forall M chi Hchi sg Hsg L,
  radix4_vm_fft_parseval_avg M chi Hchi sg Hsg L = radix_vm_fft_parseval_avg 4 M chi Hchi sg Hsg L.
Proof.
  intros; unfold radix4_vm_fft_parseval_avg, radix_vm_fft_parseval_avg.
  set (N := radix_N 4 L); set (dt := radix_dt 4 L).
  set (xs := map (fun j => dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt)) (seq 0 N)).
  assert (Hlen : length xs = Nat.pow 4 (2 * L)) by (unfold xs, N, radix_N; rewrite length_map, length_seq; reflexivity).
  rewrite (fft_radix4_eq_dft (2 * L) xs Hlen), (fft_radix_eq_dft 4 (2 * L) xs ltac:(lia) Hlen); reflexivity.
Qed.

Lemma radix13_vm_mod_bin0_eq : forall M chi Hchi sg Hsg w L,
  radix13_vm_fft_mod_bin0 M chi Hchi sg Hsg w L = radix_vm_fft_mod_bin0 13 M chi Hchi sg Hsg w L.
Proof.
  intros; unfold radix13_vm_fft_mod_bin0, radix_vm_fft_mod_bin0.
  set (N := radix_N 13 L); set (dt := radix_dt 13 L).
  set (xs := map (fun j => c_mul (dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt)) (c_exp_cyl 0 (w * INR j * dt))) (seq 0 N)).
  assert (Hlen : length xs = Nat.pow 13 (2 * L)) by (unfold xs, N, radix_N; rewrite length_map, length_seq; reflexivity).
  rewrite (fft_radix13_rader_eq_dft (2 * L) xs Hlen), (fft_radix_eq_dft 13 (2 * L) xs ltac:(lia) Hlen); reflexivity.
Qed.

Lemma radix13_vm_parseval_avg_eq : forall M chi Hchi sg Hsg L,
  radix13_vm_fft_parseval_avg M chi Hchi sg Hsg L = radix_vm_fft_parseval_avg 13 M chi Hchi sg Hsg L.
Proof.
  intros; unfold radix13_vm_fft_parseval_avg, radix_vm_fft_parseval_avg.
  set (N := radix_N 13 L); set (dt := radix_dt 13 L).
  set (xs := map (fun j => dirichlet_vm_val M chi Hchi sg Hsg (INR j * dt)) (seq 0 N)).
  assert (Hlen : length xs = Nat.pow 13 (2 * L)) by (unfold xs, N, radix_N; rewrite length_map, length_seq; reflexivity).
  rewrite (fft_radix13_rader_eq_dft (2 * L) xs Hlen), (fft_radix_eq_dft 13 (2 * L) xs ltac:(lia) Hlen); reflexivity.
Qed.

Theorem unbounded_radix4_vm_fft_prime_spectrum : forall M chi Hchi sg Hsg,
  (forall (p k : nat) (lnB : R),
    is_prime_nat p -> (1 <= k)%nat -> lnB <> 0 ->
    c_lim (radix4_vm_fft_mod_bin0 M chi Hchi sg Hsg (bvcyl_inv_rho (pp_cyl lnB (Nat.pow p k))))
          (c_mul (c_scale (von_mangoldt (Nat.pow p k)) (cyl_decode (chi (Nat.pow p k))))
                 (nat_cpow_neg (Nat.pow p k) (sg, 0)))) /\
  (forall w : R,
    (forall p k : nat, is_prime_nat p -> (1 <= k)%nat -> w <> INR k * ln (INR p)) ->
    c_lim (radix4_vm_fft_mod_bin0 M chi Hchi sg Hsg w) c_zero).
Proof.
  intros M chi Hchi sg Hsg.
  destruct (unbounded_radix_vm_fft_extract_prime_powers 4 M chi Hchi sg Hsg ltac:(lia)) as [Hhit Hmiss].
  split.
  - intros p k lnB Hp Hk HlnB; destruct (proj1 (Hhit p k lnB Hp Hk HlnB)) as [Hr Hi].
    split; intros e He; [destruct (Hr e He) as [N HN]; exists N; intros L HL; rewrite radix4_vm_mod_bin0_eq; exact (HN L HL) |
                         destruct (Hi e He) as [N HN]; exists N; intros L HL; rewrite radix4_vm_mod_bin0_eq; exact (HN L HL)].
  - intros w Hw; destruct (Hmiss w Hw) as [Hr Hi].
    split; intros e He; [destruct (Hr e He) as [N HN]; exists N; intros L HL; rewrite radix4_vm_mod_bin0_eq; exact (HN L HL) |
                         destruct (Hi e He) as [N HN]; exists N; intros L HL; rewrite radix4_vm_mod_bin0_eq; exact (HN L HL)].
Qed.

Theorem unbounded_radix4_vm_fft_parseval : forall M chi Hchi sg Hsg,
  Un_cv (radix4_vm_fft_parseval_avg M chi Hchi sg Hsg) (dirichlet_vm_parseval_energy M chi Hchi sg Hsg).
Proof.
  intros M chi Hchi sg Hsg e He; destruct (unbounded_radix_vm_fft_parseval 4 M chi Hchi sg Hsg ltac:(lia) e He) as [N HN].
  exists N; intros L HL; rewrite radix4_vm_parseval_avg_eq; exact (HN L HL).
Qed.

Theorem unbounded_radix13_vm_fft_prime_spectrum : forall M chi Hchi sg Hsg,
  (forall (p k : nat) (lnB : R),
    is_prime_nat p -> (1 <= k)%nat -> lnB <> 0 ->
    c_lim (radix13_vm_fft_mod_bin0 M chi Hchi sg Hsg (bvcyl_inv_rho (pp_cyl lnB (Nat.pow p k))))
          (c_mul (c_scale (von_mangoldt (Nat.pow p k)) (cyl_decode (chi (Nat.pow p k))))
                 (nat_cpow_neg (Nat.pow p k) (sg, 0)))) /\
  (forall w : R,
    (forall p k : nat, is_prime_nat p -> (1 <= k)%nat -> w <> INR k * ln (INR p)) ->
    c_lim (radix13_vm_fft_mod_bin0 M chi Hchi sg Hsg w) c_zero).
Proof.
  intros M chi Hchi sg Hsg.
  destruct (unbounded_radix_vm_fft_extract_prime_powers 13 M chi Hchi sg Hsg ltac:(lia)) as [Hhit Hmiss].
  split.
  - intros p k lnB Hp Hk HlnB; destruct (proj1 (Hhit p k lnB Hp Hk HlnB)) as [Hr Hi].
    split; intros e He; [destruct (Hr e He) as [N HN]; exists N; intros L HL; rewrite radix13_vm_mod_bin0_eq; exact (HN L HL) |
                         destruct (Hi e He) as [N HN]; exists N; intros L HL; rewrite radix13_vm_mod_bin0_eq; exact (HN L HL)].
  - intros w Hw; destruct (Hmiss w Hw) as [Hr Hi].
    split; intros e He; [destruct (Hr e He) as [N HN]; exists N; intros L HL; rewrite radix13_vm_mod_bin0_eq; exact (HN L HL) |
                         destruct (Hi e He) as [N HN]; exists N; intros L HL; rewrite radix13_vm_mod_bin0_eq; exact (HN L HL)].
Qed.

Theorem unbounded_radix13_vm_fft_parseval : forall M chi Hchi sg Hsg,
  Un_cv (radix13_vm_fft_parseval_avg M chi Hchi sg Hsg) (dirichlet_vm_parseval_energy M chi Hchi sg Hsg).
Proof.
  intros M chi Hchi sg Hsg e He; destruct (unbounded_radix_vm_fft_parseval 13 M chi Hchi sg Hsg ltac:(lia) e He) as [N HN].
  exists N; intros L HL; rewrite radix13_vm_parseval_avg_eq; exact (HN L HL).
Qed.

(** ========================================================================= *)
(** 2. UNBOUNDED CONTINUOUS BOHR-FOURIER TRANSFORM ON [-L'/L] (T -> +inf)     *)
(** ========================================================================= *)

Lemma continuity_bohr_vm_L : forall M chi Hchi sg Hsg w,
  continuity (fun t => fst (c_mul (dirichlet_vm_val M chi Hchi sg Hsg t) (c_exp_cyl 0 (w * t)))) /\
  continuity (fun t => snd (c_mul (dirichlet_vm_val M chi Hchi sg Hsg t) (c_exp_cyl 0 (w * t)))).
Proof.
  intros M chi Hchi sg Hsg w.
  destruct (dirichlet_vm_val_continuous M chi Hchi sg Hsg) as [Hr [Hi _]].
  exact (continuity_c_mul_exp (dirichlet_vm_val M chi Hchi sg Hsg) w Hr Hi).
Qed.

Lemma continuity_bohr_vm_term : forall chi sg w k,
  continuity (fun t => fst (c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (w * t)))) /\
  continuity (fun t => snd (c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (w * t)))).
Proof.
  intros chi sg w k.
  destruct (continuity_vm_term chi sg k) as [Hr Hi].
  exact (continuity_c_mul_exp _ w Hr Hi).
Qed.

Theorem unbounded_bohr_vm_extract_prime_powers : forall M chi Hchi sg Hsg,
  let f := fun w t => c_mul (dirichlet_vm_val M chi Hchi sg Hsg t) (c_exp_cyl 0 (w * t)) in
  let pr_re := fun w T (HT : 0 < T) => @continuity_implies_RiemannInt (fun t => fst (f w t)) (- T) T ltac:(lra) (fun x _ => proj1 (continuity_bohr_vm_L M chi Hchi sg Hsg w) x) in
  let pr_im := fun w T (HT : 0 < T) => @continuity_implies_RiemannInt (fun t => snd (f w t)) (- T) T ltac:(lra) (fun x _ => proj2 (continuity_bohr_vm_L M chi Hchi sg Hsg w) x) in
  let avg := fun w T => match Rlt_dec 0 T with
                        | left HT => (/ (2 * T) * RiemannInt (pr_re w T HT), / (2 * T) * RiemannInt (pr_im w T HT))
                        | right _ => c_zero
                        end in
  (forall (p k : nat) (lnB : R),
    is_prime_nat p -> (1 <= k)%nat -> lnB <> 0 ->
    c_lim_inf (avg (bvcyl_inv_rho (pp_cyl lnB (Nat.pow p k))))
              (c_mul (c_scale (von_mangoldt (Nat.pow p k)) (cyl_decode (chi (Nat.pow p k))))
                     (nat_cpow_neg (Nat.pow p k) (sg, 0)))) /\
  (forall w : R,
    (forall p k : nat, is_prime_nat p -> (1 <= k)%nat -> w <> INR k * ln (INR p)) ->
    c_lim_inf (avg w) c_zero).
Proof.
  intros M chi Hchi sg Hsg f pr_re pr_im avg.
  assert (Hterm_lim : forall (w : R) (k : nat),
    let fk := fun t => c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (w * t)) in
    forall (pr_r : forall T (HT : 0 < T), Riemann_integrable (fun t => fst (fk t)) (- T) T)
           (pr_i : forall T (HT : 0 < T), Riemann_integrable (fun t => snd (fk t)) (- T) T),
      c_lim_inf (fun T => match Rlt_dec 0 T with
                          | left HT => (/ (2 * T) * RiemannInt (pr_r T HT), / (2 * T) * RiemannInt (pr_i T HT))
                          | right _ => c_zero
                          end)
                (if Req_EM_T w (ln (INR (S k)))
                 then c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, 0))
                 else c_zero)).
  { intros w k fk pr_r pr_i.
    set (c := c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, 0))).
    set (u := w - ln (INR (S k))).
    assert (Hfk_eq : forall t, fk t = c_mul c (c_exp_cyl 0 (u * t))).
    { intro t; unfold fk, c, u, nat_cpow_neg; rewrite c_mul_assoc, c_mul_assoc; f_equal.
      cbn [fst snd]; rewrite <- !c_exp_cyl_add; f_equal; try (unfold cline_add; ring). }
    assert (Hint_lin : forall T (HT : 0 < T),
      let pr_c := @continuity_implies_RiemannInt (fun t => cos (u * t)) (- T) T ltac:(lra) (fun x _ => continuity_pt_lin_cos u x) in
      let pr_s := @continuity_implies_RiemannInt (fun t => sin (u * t)) (- T) T ltac:(lra) (fun x _ => continuity_pt_lin_sin u x) in
      RiemannInt (pr_r T HT) = fst c * RiemannInt pr_c - snd c * RiemannInt pr_s /\
      RiemannInt (pr_i T HT) = fst c * RiemannInt pr_s + snd c * RiemannInt pr_c).
    { intros T HT pr_c pr_s; split.
      - assert (Hl1 : Riemann_integrable (fun t => 0 + fst c * cos (u * t)) (- T) T) by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact pr_c]).
        assert (Hl2 : Riemann_integrable (fun t => (0 + fst c * cos (u * t)) + (- snd c) * sin (u * t)) (- T) T) by (apply RiemannInt_P10; [exact Hl1 | exact pr_s]).
        transitivity (RiemannInt Hl2);
          [apply (RiemannInt_P18 (pr_r T HT) Hl2 ltac:(lra)); intros x _; rewrite Hfk_eq, c_exp_cyl_eval, exp_0, !Rmult_1_l; destruct c; unfold c_mul; cbn [fst snd]; ring |].
        pose proof (RiemannInt_P13 Hl1 pr_s Hl2) as HA; pose proof (RiemannInt_P13 (RiemannInt_P14 _ _ 0) pr_c Hl1) as HB; rewrite RiemannInt_P15 in HB; unfold fct_cte in *; lra.
      - assert (Hl1 : Riemann_integrable (fun t => 0 + fst c * sin (u * t)) (- T) T) by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact pr_s]).
        assert (Hl2 : Riemann_integrable (fun t => (0 + fst c * sin (u * t)) + snd c * cos (u * t)) (- T) T) by (apply RiemannInt_P10; [exact Hl1 | exact pr_c]).
        transitivity (RiemannInt Hl2);
          [apply (RiemannInt_P18 (pr_i T HT) Hl2 ltac:(lra)); intros x _; rewrite Hfk_eq, c_exp_cyl_eval, exp_0, !Rmult_1_l; destruct c; unfold c_mul; cbn [fst snd]; ring |].
        pose proof (RiemannInt_P13 Hl1 pr_c Hl2) as HA; pose proof (RiemannInt_P13 (RiemannInt_P14 _ _ 0) pr_s Hl1) as HB; rewrite RiemannInt_P15 in HB; unfold fct_cte in *; lra. }
    destruct (Req_EM_T w (ln (INR (S k)))) as [-> | Hne].
    - split.
      + intros eps Heps; exists 1; split; [lra |]; intros T HT; destruct (Rlt_dec 0 T) as [HTp |]; [| lra].
        pose proof (Hint_lin T HTp) as [Hr _]; cbn [fst snd].
        assert (Hu0 : u = 0) by (unfold u; ring).
        set (pr_c := @continuity_implies_RiemannInt (fun t => cos (u * t)) (- T) T ltac:(lra) (fun x _ => continuity_pt_lin_cos u x)).
        set (pr_s := @continuity_implies_RiemannInt (fun t => sin (u * t)) (- T) T ltac:(lra) (fun x _ => continuity_pt_lin_sin u x)).
        assert (Hc_eq : RiemannInt pr_c = 2 * T) by (transitivity (RiemannInt (RiemannInt_P14 (- T) T 1)); [apply (RiemannInt_P18 pr_c _ ltac:(lra)); intros x _; rewrite Hu0, Rmult_0_l, cos_0; reflexivity | rewrite RiemannInt_P15; ring]).
        assert (Hs_eq : RiemannInt pr_s = 0) by (transitivity (RiemannInt (RiemannInt_P14 (- T) T 0)); [apply (RiemannInt_P18 pr_s _ ltac:(lra)); intros x _; rewrite Hu0, Rmult_0_l, sin_0; reflexivity | rewrite RiemannInt_P15; ring]).
        match type of Hr with _ = _ * RiemannInt ?pc - _ * RiemannInt ?ps => rewrite (RiemannInt_P5 pc pr_c), (RiemannInt_P5 ps pr_s) in Hr end; rewrite Hr, Hc_eq, Hs_eq.
        replace (/ (2 * T) * (fst c * (2 * T) - snd c * 0) - fst c) with 0 by (field; lra); rewrite Rabs_R0; exact Heps.
      + intros eps Heps; exists 1; split; [lra |]; intros T HT; destruct (Rlt_dec 0 T) as [HTp |]; [| lra].
        pose proof (Hint_lin T HTp) as [_ Hi]; cbn [fst snd].
        assert (Hu0 : u = 0) by (unfold u; ring).
        set (pr_c := @continuity_implies_RiemannInt (fun t => cos (u * t)) (- T) T ltac:(lra) (fun x _ => continuity_pt_lin_cos u x)).
        set (pr_s := @continuity_implies_RiemannInt (fun t => sin (u * t)) (- T) T ltac:(lra) (fun x _ => continuity_pt_lin_sin u x)).
        assert (Hc_eq : RiemannInt pr_c = 2 * T) by (transitivity (RiemannInt (RiemannInt_P14 (- T) T 1)); [apply (RiemannInt_P18 pr_c _ ltac:(lra)); intros x _; rewrite Hu0, Rmult_0_l, cos_0; reflexivity | rewrite RiemannInt_P15; ring]).
        assert (Hs_eq : RiemannInt pr_s = 0) by (transitivity (RiemannInt (RiemannInt_P14 (- T) T 0)); [apply (RiemannInt_P18 pr_s _ ltac:(lra)); intros x _; rewrite Hu0, Rmult_0_l, sin_0; reflexivity | rewrite RiemannInt_P15; ring]).
        match type of Hi with _ = _ * RiemannInt ?ps + _ * RiemannInt ?pc => rewrite (RiemannInt_P5 ps pr_s), (RiemannInt_P5 pc pr_c) in Hi end; rewrite Hi, Hc_eq, Hs_eq.
        replace (/ (2 * T) * (fst c * 0 + snd c * (2 * T)) - snd c) with 0 by (field; lra); rewrite Rabs_R0; exact Heps.
    - set (pr_c_fn := fun T (HT : 0 < T) => @continuity_implies_RiemannInt (fun t => cos (u * t)) (- T) T ltac:(lra) (fun x _ => continuity_pt_lin_cos u x)).
      set (pr_s_fn := fun T (HT : 0 < T) => @continuity_implies_RiemannInt (fun t => sin (u * t)) (- T) T ltac:(lra) (fun x _ => continuity_pt_lin_sin u x)).
      destruct (bohr_exp_mode_lim_0 u ltac:(unfold u; lra) pr_c_fn pr_s_fn) as [Hmr Hsin0].
      split.
      + intros eps Heps.
        assert (Hbd_c : 0 < Rabs (fst c) + Rabs (snd c) + 1) by (pose proof (Rabs_pos (fst c)); pose proof (Rabs_pos (snd c)); lra).
        destruct (Hmr (eps / (Rabs (fst c) + Rabs (snd c) + 1)) ltac:(apply Rdiv_lt_0_compat; lra)) as [T1 [HT1p HT1]].
        exists T1; split; [exact HT1p |]; intros T HT; destruct (Rlt_dec 0 T) as [HTp |]; [| lra].
        pose proof (Hint_lin T HTp) as [Hr _]; cbn [fst snd]; rewrite Hr, Rminus_0_r.
        match type of Hr with _ = _ * RiemannInt ?pc - _ * RiemannInt ?ps =>
          rewrite (RiemannInt_P5 pc (pr_c_fn T HTp)), (RiemannInt_P5 ps (pr_s_fn T HTp))
        end.
        rewrite (Hsin0 T HTp), Rmult_0_r, Rminus_0_r.
        replace (/ (2 * T) * (fst c * RiemannInt (pr_c_fn T HTp))) with (fst c * (/ (2 * T) * RiemannInt (pr_c_fn T HTp))) by ring.
        rewrite Rabs_mult; pose proof (HT1 T HTp HT) as H1.
        pose proof (Rabs_pos (fst c)); pose proof (Rabs_pos (snd c)); pose proof (Rabs_pos (/ (2 * T) * RiemannInt (pr_c_fn T HTp))).
        apply Rle_lt_trans with ((Rabs (fst c) + Rabs (snd c)) * (eps / (Rabs (fst c) + Rabs (snd c) + 1))); [nra |].
        unfold Rdiv; replace ((Rabs (fst c) + Rabs (snd c)) * (eps * / (Rabs (fst c) + Rabs (snd c) + 1))) with (eps * ((Rabs (fst c) + Rabs (snd c)) * / (Rabs (fst c) + Rabs (snd c) + 1))) by ring.
        assert ((Rabs (fst c) + Rabs (snd c)) * / (Rabs (fst c) + Rabs (snd c) + 1) < 1)
          by (apply Rmult_lt_reg_r with (Rabs (fst c) + Rabs (snd c) + 1); [lra | rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra; lra]); nra.
      + intros eps Heps.
        assert (Hbd_c : 0 < Rabs (fst c) + Rabs (snd c) + 1) by (pose proof (Rabs_pos (fst c)); pose proof (Rabs_pos (snd c)); lra).
        destruct (Hmr (eps / (Rabs (fst c) + Rabs (snd c) + 1)) ltac:(apply Rdiv_lt_0_compat; lra)) as [T1 [HT1p HT1]].
        exists T1; split; [exact HT1p |]; intros T HT; destruct (Rlt_dec 0 T) as [HTp |]; [| lra].
        pose proof (Hint_lin T HTp) as [_ Hi]; cbn [fst snd]; rewrite Hi, Rminus_0_r.
        match type of Hi with _ = _ * RiemannInt ?ps + _ * RiemannInt ?pc =>
          rewrite (RiemannInt_P5 ps (pr_s_fn T HTp)), (RiemannInt_P5 pc (pr_c_fn T HTp))
        end.
        rewrite (Hsin0 T HTp), Rmult_0_r, Rplus_0_l.
        replace (/ (2 * T) * (snd c * RiemannInt (pr_c_fn T HTp))) with (snd c * (/ (2 * T) * RiemannInt (pr_c_fn T HTp))) by ring.
        rewrite Rabs_mult; pose proof (HT1 T HTp HT) as H1.
        pose proof (Rabs_pos (fst c)); pose proof (Rabs_pos (snd c)); pose proof (Rabs_pos (/ (2 * T) * RiemannInt (pr_c_fn T HTp))).
        apply Rle_lt_trans with ((Rabs (fst c) + Rabs (snd c)) * (eps / (Rabs (fst c) + Rabs (snd c) + 1))); [nra |].
        unfold Rdiv; replace ((Rabs (fst c) + Rabs (snd c)) * (eps * / (Rabs (fst c) + Rabs (snd c) + 1))) with (eps * ((Rabs (fst c) + Rabs (snd c)) * / (Rabs (fst c) + Rabs (snd c) + 1))) by ring.
        assert ((Rabs (fst c) + Rabs (snd c)) * / (Rabs (fst c) + Rabs (snd c) + 1) < 1)
          by (apply Rmult_lt_reg_r with (Rabs (fst c) + Rabs (snd c) + 1); [lra | rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra; lra]); nra. }
  assert (Hsum_lim : forall (w : R) (K : nat),
    let fK := fun t => c_mul (dirichlet_vm_partial chi (sg, t) K) (c_exp_cyl 0 (w * t)) in
    let pr_Kr := fun T (HT : 0 < T) => @continuity_implies_RiemannInt (fun t => fst (fK t)) (- T) T ltac:(lra)
      (fun x _ => proj1 (continuity_c_mul_exp (fun t => dirichlet_vm_partial chi (sg, t) K) w (proj1 (dirichlet_vm_partial_continuous chi sg K)) (proj2 (dirichlet_vm_partial_continuous chi sg K))) x) in
    let pr_Ki := fun T (HT : 0 < T) => @continuity_implies_RiemannInt (fun t => snd (fK t)) (- T) T ltac:(lra)
      (fun x _ => proj2 (continuity_c_mul_exp (fun t => dirichlet_vm_partial chi (sg, t) K) w (proj1 (dirichlet_vm_partial_continuous chi sg K)) (proj2 (dirichlet_vm_partial_continuous chi sg K))) x) in
    c_lim_inf (fun T => match Rlt_dec 0 T with
                        | left HT => (/ (2 * T) * RiemannInt (pr_Kr T HT), / (2 * T) * RiemannInt (pr_Ki T HT))
                        | right _ => c_zero
                        end)
              (c_sum (fun k => if Req_EM_T w (ln (INR (S k)))
                               then c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, 0))
                               else c_zero) K)).
  { intros w K fK pr_Kr pr_Ki.
    set (fk_r := fun k t => fst (c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (w * t)))).
    set (fk_i := fun k t => snd (c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (w * t)))).
    set (pr_rk := fun k T (HT : 0 < T) => @continuity_implies_RiemannInt (fk_r k) (- T) T ltac:(lra) (fun x _ => proj1 (continuity_bohr_vm_term chi sg w k) x)).
    set (pr_ik := fun k T (HT : 0 < T) => @continuity_implies_RiemannInt (fk_i k) (- T) T ltac:(lra) (fun x _ => proj2 (continuity_bohr_vm_term chi sg w k) x)).
    assert (Hlin_r : forall T (HT : 0 < T), RiemannInt (pr_Kr T HT) = Rsum_nat (fun k => RiemannInt (pr_rk k T HT)) K).
    { intros T HT.
      set (pr_sum := @continuity_implies_RiemannInt (fun t => Rsum_nat (fun k => fk_r k t) K) (- T) T ltac:(lra)
        (fun x _ => continuity_Rsum_nat _ K (fun k _ => proj1 (continuity_bohr_vm_term chi sg w k)) x)).
      transitivity (RiemannInt pr_sum).
      - apply (RiemannInt_P18 (pr_Kr T HT) pr_sum ltac:(lra)); intros x _.
        unfold fK, dirichlet_vm_partial, dirichlet_partial, c_sum_from1, fk_r.
        clear; induction K as [| k IH]; cbn [c_sum Rsum_nat]; [destruct (c_exp_cyl 0 (w * x)); unfold c_mul, c_zero; cbn [fst snd]; ring |].
        rewrite <- IH; destruct (c_sum _ k), (c_mul (c_scale _ _) _), (c_exp_cyl 0 (w * x)); unfold c_add, c_mul; cbn [fst snd]; ring.
      - exact (RiemannInt_Rsum_nat fk_r (- T) T K (fun k => pr_rk k T HT) pr_sum ltac:(lra) (fun k _ x _ => proj1 (continuity_bohr_vm_term chi sg w k) x)). }
    assert (Hlin_i : forall T (HT : 0 < T), RiemannInt (pr_Ki T HT) = Rsum_nat (fun k => RiemannInt (pr_ik k T HT)) K).
    { intros T HT.
      set (pr_sum := @continuity_implies_RiemannInt (fun t => Rsum_nat (fun k => fk_i k t) K) (- T) T ltac:(lra)
        (fun x _ => continuity_Rsum_nat _ K (fun k _ => proj2 (continuity_bohr_vm_term chi sg w k)) x)).
      transitivity (RiemannInt pr_sum).
      - apply (RiemannInt_P18 (pr_Ki T HT) pr_sum ltac:(lra)); intros x _.
        unfold fK, dirichlet_vm_partial, dirichlet_partial, c_sum_from1, fk_i.
        clear; induction K as [| k IH]; cbn [c_sum Rsum_nat]; [destruct (c_exp_cyl 0 (w * x)); unfold c_mul, c_zero; cbn [fst snd]; ring |].
        rewrite <- IH; destruct (c_sum _ k), (c_mul (c_scale _ _) _), (c_exp_cyl 0 (w * x)); unfold c_add, c_mul; cbn [fst snd]; ring.
      - exact (RiemannInt_Rsum_nat fk_i (- T) T K (fun k => pr_ik k T HT) pr_sum ltac:(lra) (fun k _ x _ => proj2 (continuity_bohr_vm_term chi sg w k) x)). }
    assert (Hpart_lim : forall K0,
      c_lim_inf (fun T => match Rlt_dec 0 T with
                          | left HT => (Rsum_nat (fun k => / (2 * T) * RiemannInt (pr_rk k T HT)) K0,
                                        Rsum_nat (fun k => / (2 * T) * RiemannInt (pr_ik k T HT)) K0)
                          | right _ => c_zero
                          end)
                (c_sum (fun k => if Req_EM_T w (ln (INR (S k)))
                                 then c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, 0))
                                 else c_zero) K0)).
    { induction K0 as [| k [IHr IHi]]; cbn [c_sum].
      - split; (intros eps Heps; exists 1; split; [lra |]; intros T HT; destruct (Rlt_dec 0 T); unfold c_zero; cbn [Rsum_nat fst snd]; rewrite Rminus_0_r, Rabs_R0; exact Heps).
      - destruct (Hterm_lim w k (pr_rk k) (pr_ik k)) as [Htr Hti].
        split; intros eps Heps.
        + destruct (IHr (eps / 2) ltac:(lra)) as [T1 [HT1p HT1]]; destruct (Htr (eps / 2) ltac:(lra)) as [T2 [HT2p HT2]].
          exists (Rmax T1 T2); split; [pose proof (Rmax_l T1 T2); lra |]; intros T HT; pose proof (HT1 T ltac:(pose proof (Rmax_l T1 T2); lra)) as H1; pose proof (HT2 T ltac:(pose proof (Rmax_r T1 T2); lra)) as H2.
          destruct (Rlt_dec 0 T) as [HTp |] in H1, H2 |- *; cbn [Rsum_nat] in *; [| pose proof (Rmax_l T1 T2); lra].
          cbn [fst] in H1, H2 |- *.
          match goal with |- Rabs (?a + ?b - fst (c_add ?c ?d)) < _ =>
            replace (a + b - fst (c_add c d)) with ((a - fst c) + (b - fst d)) by (destruct c, d; unfold c_add; cbn [fst snd]; ring)
          end.
          eapply Rle_lt_trans; [apply Rabs_triang |].
          replace eps with (eps / 2 + eps / 2) by lra; apply Rplus_lt_compat; [exact H1 | exact H2].
        + destruct (IHi (eps / 2) ltac:(lra)) as [T1 [HT1p HT1]]; destruct (Hti (eps / 2) ltac:(lra)) as [T2 [HT2p HT2]].
          exists (Rmax T1 T2); split; [pose proof (Rmax_l T1 T2); lra |]; intros T HT; pose proof (HT1 T ltac:(pose proof (Rmax_l T1 T2); lra)) as H1; pose proof (HT2 T ltac:(pose proof (Rmax_r T1 T2); lra)) as H2.
          destruct (Rlt_dec 0 T) as [HTp |] in H1, H2 |- *; cbn [Rsum_nat] in *; [| pose proof (Rmax_l T1 T2); lra].
          cbn [snd] in H1, H2 |- *.
          match goal with |- Rabs (?a + ?b - snd (c_add ?c ?d)) < _ =>
            replace (a + b - snd (c_add c d)) with ((a - snd c) + (b - snd d)) by (destruct c, d; unfold c_add; cbn [fst snd]; ring)
          end.
          eapply Rle_lt_trans; [apply Rabs_triang |].
          replace eps with (eps / 2 + eps / 2) by lra; apply Rplus_lt_compat; [exact H1 | exact H2]. }
    destruct (Hpart_lim K) as [Hr Hi]; split; intros eps Heps;
      [destruct (Hr eps Heps) as [T0 [HT0p HT0]]; exists T0; split; [exact HT0p |]; intros T HT; specialize (HT0 T HT); destruct (Rlt_dec 0 T) as [HTp |]; cbn [fst] in *; [rewrite Hlin_r, <- Rsum_nat_scale; exact HT0 | exact HT0] |
       destruct (Hi eps Heps) as [T0 [HT0p HT0]]; exists T0; split; [exact HT0p |]; intros T HT; specialize (HT0 T HT); destruct (Rlt_dec 0 T) as [HTp |]; cbn [snd] in *; [rewrite Hlin_i, <- Rsum_nat_scale; exact HT0 | exact HT0]]. }
  assert (Happrox : forall (w : R) (tgt : C),
    (forall eps : R, 0 < eps ->
      exists K : nat,
        (forall t : R, c_abs (c_sub (dirichlet_vm_val M chi Hchi sg Hsg t) (dirichlet_vm_partial chi (sg, t) K)) < eps / 2) /\
        c_lim_inf (fun T =>
          let fK := fun t => c_mul (dirichlet_vm_partial chi (sg, t) K) (c_exp_cyl 0 (w * t)) in
          match Rlt_dec 0 T with
          | left HT => (/ (2 * T) * RiemannInt (@continuity_implies_RiemannInt (fun t => fst (fK t)) (- T) T ltac:(lra) (fun x _ => proj1 (continuity_c_mul_exp (fun t => dirichlet_vm_partial chi (sg, t) K) w (proj1 (dirichlet_vm_partial_continuous chi sg K)) (proj2 (dirichlet_vm_partial_continuous chi sg K))) x)),
                        / (2 * T) * RiemannInt (@continuity_implies_RiemannInt (fun t => snd (fK t)) (- T) T ltac:(lra) (fun x _ => proj2 (continuity_c_mul_exp (fun t => dirichlet_vm_partial chi (sg, t) K) w (proj1 (dirichlet_vm_partial_continuous chi sg K)) (proj2 (dirichlet_vm_partial_continuous chi sg K))) x)))
          | right _ => c_zero
          end) tgt) ->
    c_lim_inf (avg w) tgt).
  { intros w tgt Hax; split; intros eps Heps;
      destruct (Hax eps Heps) as [K [Htail [Hr Hi]]].
    - destruct (Hr (eps / 2) ltac:(lra)) as [T0 [HT0p HT0]]; exists (Rmax 1 T0); split; [pose proof (Rmax_l 1 T0); lra |]; intros T HT.
      unfold avg; destruct (Rlt_dec 0 T) as [HTp |]; [| pose proof (Rmax_l 1 T0); lra].
      pose proof (HT0 T ltac:(pose proof (Rmax_r 1 T0); lra)) as H2; destruct (Rlt_dec 0 T) as [HTp' |] in H2; [| contradiction].
      cbn [fst] in *; set (fK := fun t => c_mul (dirichlet_vm_partial chi (sg, t) K) (c_exp_cyl 0 (w * t))).
      set (pr_Kr := @continuity_implies_RiemannInt (fun t => fst (fK t)) (- T) T ltac:(lra) (fun x _ => proj1 (continuity_c_mul_exp (fun t => dirichlet_vm_partial chi (sg, t) K) w (proj1 (dirichlet_vm_partial_continuous chi sg K)) (proj2 (dirichlet_vm_partial_continuous chi sg K))) x)).
      match type of H2 with Rabs (_ * RiemannInt ?p - _) < _ => rewrite (RiemannInt_P5 p pr_Kr) in H2 end.
      assert (Hdiff_pr : Riemann_integrable (fun t => fst (f w t) + (- 1) * fst (fK t)) (- T) T) by (apply RiemannInt_P10; [exact (pr_re w T HTp) | exact pr_Kr]).
      assert (Hdiff1 : Rabs (/ (2 * T) * RiemannInt (pr_re w T HTp) - / (2 * T) * RiemannInt pr_Kr) <= eps / 2).
      { rewrite <- Rmult_minus_distr_l, Rabs_mult, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; lra).
        replace (RiemannInt (pr_re w T HTp) - RiemannInt pr_Kr) with (RiemannInt Hdiff_pr) by (pose proof (RiemannInt_P13 (pr_re w T HTp) pr_Kr Hdiff_pr); lra).
        assert (Habs := RiemannInt_abs_le (fun t => fst (f w t) + (- 1) * fst (fK t)) (- T) T (eps / 2) Hdiff_pr ltac:(lra)
          (fun x _ => continuity_pt_plus _ _ x (proj1 (continuity_bohr_vm_L M chi Hchi sg Hsg w) x)
            (continuity_pt_scal _ _ x (proj1 (continuity_c_mul_exp (fun t => dirichlet_vm_partial chi (sg, t) K) w (proj1 (dirichlet_vm_partial_continuous chi sg K)) (proj2 (dirichlet_vm_partial_continuous chi sg K))) x)))
          (fun x _ => ltac:(unfold f, fK;
            replace (fst (c_mul (dirichlet_vm_val M chi Hchi sg Hsg x) (c_exp_cyl 0 (w * x))) + (- 1) * fst (c_mul (dirichlet_vm_partial chi (sg, x) K) (c_exp_cyl 0 (w * x))))
              with (fst (c_mul (c_sub (dirichlet_vm_val M chi Hchi sg Hsg x) (dirichlet_vm_partial chi (sg, x) K)) (c_exp_cyl 0 (w * x))))
              by (destruct (dirichlet_vm_val M chi Hchi sg Hsg x), (dirichlet_vm_partial chi (sg, x) K), (c_exp_cyl 0 (w * x)); unfold c_sub, c_mul; cbn [fst snd]; ring);
            eapply Rle_trans; [exact (proj1 (c_abs_components _)) | rewrite c_abs_mul, c_exp_cyl_abs, exp_0, Rmult_1_r; left; exact (Htail x)]))).
        replace (T - - T) with (2 * T) in Habs by ring.
        apply Rmult_le_compat_l with (r := / (2 * T)) in Habs; [| left; apply Rinv_0_lt_compat; lra].
        replace (/ (2 * T) * (eps / 2 * (2 * T))) with (eps / 2) in Habs by (field; lra); exact Habs. }
      replace (/ (2 * T) * RiemannInt (pr_re w T HTp) - fst tgt)
        with ((/ (2 * T) * RiemannInt (pr_re w T HTp) - / (2 * T) * RiemannInt pr_Kr) + (/ (2 * T) * RiemannInt pr_Kr - fst tgt)) by ring.
      eapply Rle_lt_trans; [apply Rabs_triang | replace eps with (eps / 2 + eps / 2) by lra; apply Rplus_le_lt_compat; [exact Hdiff1 | exact H2]].
    - destruct (Hi (eps / 2) ltac:(lra)) as [T0 [HT0p HT0]]; exists (Rmax 1 T0); split; [pose proof (Rmax_l 1 T0); lra |]; intros T HT.
      unfold avg; destruct (Rlt_dec 0 T) as [HTp |]; [| pose proof (Rmax_l 1 T0); lra].
      pose proof (HT0 T ltac:(pose proof (Rmax_r 1 T0); lra)) as H2; destruct (Rlt_dec 0 T) as [HTp' |] in H2; [| contradiction].
      cbn [snd] in *; set (fK := fun t => c_mul (dirichlet_vm_partial chi (sg, t) K) (c_exp_cyl 0 (w * t))).
      set (pr_Ki := @continuity_implies_RiemannInt (fun t => snd (fK t)) (- T) T ltac:(lra) (fun x _ => proj2 (continuity_c_mul_exp (fun t => dirichlet_vm_partial chi (sg, t) K) w (proj1 (dirichlet_vm_partial_continuous chi sg K)) (proj2 (dirichlet_vm_partial_continuous chi sg K))) x)).
      match type of H2 with Rabs (_ * RiemannInt ?p - _) < _ => rewrite (RiemannInt_P5 p pr_Ki) in H2 end.
      assert (Hdiff_pr : Riemann_integrable (fun t => snd (f w t) + (- 1) * snd (fK t)) (- T) T) by (apply RiemannInt_P10; [exact (pr_im w T HTp) | exact pr_Ki]).
      assert (Hdiff1 : Rabs (/ (2 * T) * RiemannInt (pr_im w T HTp) - / (2 * T) * RiemannInt pr_Ki) <= eps / 2).
      { rewrite <- Rmult_minus_distr_l, Rabs_mult, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; lra).
        replace (RiemannInt (pr_im w T HTp) - RiemannInt pr_Ki) with (RiemannInt Hdiff_pr) by (pose proof (RiemannInt_P13 (pr_im w T HTp) pr_Ki Hdiff_pr); lra).
        assert (Habs := RiemannInt_abs_le (fun t => snd (f w t) + (- 1) * snd (fK t)) (- T) T (eps / 2) Hdiff_pr ltac:(lra)
          (fun x _ => continuity_pt_plus _ _ x (proj2 (continuity_bohr_vm_L M chi Hchi sg Hsg w) x)
            (continuity_pt_scal _ _ x (proj2 (continuity_c_mul_exp (fun t => dirichlet_vm_partial chi (sg, t) K) w (proj1 (dirichlet_vm_partial_continuous chi sg K)) (proj2 (dirichlet_vm_partial_continuous chi sg K))) x)))
          (fun x _ => ltac:(unfold f, fK;
            replace (snd (c_mul (dirichlet_vm_val M chi Hchi sg Hsg x) (c_exp_cyl 0 (w * x))) + (- 1) * snd (c_mul (dirichlet_vm_partial chi (sg, x) K) (c_exp_cyl 0 (w * x))))
              with (snd (c_mul (c_sub (dirichlet_vm_val M chi Hchi sg Hsg x) (dirichlet_vm_partial chi (sg, x) K)) (c_exp_cyl 0 (w * x))))
              by (destruct (dirichlet_vm_val M chi Hchi sg Hsg x), (dirichlet_vm_partial chi (sg, x) K), (c_exp_cyl 0 (w * x)); unfold c_sub, c_mul; cbn [fst snd]; ring);
            eapply Rle_trans; [exact (proj1 (proj2 (c_abs_components _))) | rewrite c_abs_mul, c_exp_cyl_abs, exp_0, Rmult_1_r; left; exact (Htail x)]))).
        replace (T - - T) with (2 * T) in Habs by ring.
        apply Rmult_le_compat_l with (r := / (2 * T)) in Habs; [| left; apply Rinv_0_lt_compat; lra].
        replace (/ (2 * T) * (eps / 2 * (2 * T))) with (eps / 2) in Habs by (field; lra); exact Habs. }
      replace (/ (2 * T) * RiemannInt (pr_im w T HTp) - snd tgt)
        with ((/ (2 * T) * RiemannInt (pr_im w T HTp) - / (2 * T) * RiemannInt pr_Ki) + (/ (2 * T) * RiemannInt pr_Ki - snd tgt)) by ring.
      eapply Rle_lt_trans; [apply Rabs_triang | replace eps with (eps / 2 + eps / 2) by lra; apply Rplus_le_lt_compat; [exact Hdiff1 | exact H2]]. }
  split.
  - intros p k lnB Hp Hk HlnB.
    pose proof (prime_nat_ge_2 p Hp) as Hp2.
    destruct (prime_cylinder_vm_amplitude lnB p k HlnB Hp Hk) as [_ [Hln_eq _]].
    set (m := Nat.pow p k).
    assert (Hm_pos : (1 <= m)%nat) by (unfold m; pose proof (Nat.pow_lower_bound p k ltac:(lia)); lia).
    fold m in Hln_eq; rewrite <- Hln_eq; apply Happrox; intros eps Heps.
    destruct (proj2 (dirichlet_vm_uniform_tail M chi Hchi sg Hsg) (eps / 2) ltac:(lra)) as [N0 HN0].
    set (K := Nat.max N0 m).
    exists K; split; [exact (HN0 K (Nat.le_max_l _ _)) |].
    assert (Hpick : c_sum (fun j => if Req_EM_T (ln (INR m)) (ln (INR (S j)))
                                    then c_mul (c_scale (von_mangoldt (S j)) (cyl_decode (chi (S j)))) (nat_cpow_neg (S j) (sg, 0))
                                    else c_zero) K =
                    c_mul (c_scale (von_mangoldt m) (cyl_decode (chi m))) (nat_cpow_neg m (sg, 0))).
    { assert (Hgen : forall K0,
        c_sum (fun j => if Req_EM_T (ln (INR m)) (ln (INR (S j)))
                        then c_mul (c_scale (von_mangoldt (S j)) (cyl_decode (chi (S j)))) (nat_cpow_neg (S j) (sg, 0))
                        else c_zero) K0 =
        if Nat.ltb m (S K0) then c_mul (c_scale (von_mangoldt m) (cyl_decode (chi m))) (nat_cpow_neg m (sg, 0)) else c_zero).
      { induction K0 as [| j IH]; cbn [c_sum]; [replace (Nat.ltb m 1) with false by (symmetry; apply Nat.ltb_ge; lia); reflexivity |].
        rewrite IH; destruct (Req_EM_T (ln (INR m)) (ln (INR (S j)))) as [Heq | Hne].
        - assert (Hmj : m = S j) by (assert (INR m = INR (S j)) by (rewrite <- (exp_ln (INR m)), <- (exp_ln (INR (S j))); [f_equal; exact Heq | apply lt_0_INR; lia | apply lt_0_INR; lia]); exact (INR_eq _ _ H)).
          rewrite Hmj; replace (Nat.ltb (S j) (S j)) with false by (symmetry; apply Nat.ltb_irrefl).
          replace (Nat.ltb (S j) (S (S j))) with true by (symmetry; apply Nat.ltb_lt; lia).
          cbn iota; apply c_add_0_l.
        - assert (Hmj : m <> S j) by (intro He; rewrite He in Hne; exact (Hne eq_refl)).
          replace (Nat.ltb m (S (S j))) with (Nat.ltb m (S j)) by (destruct (Nat.ltb_spec m (S j)); destruct (Nat.ltb_spec m (S (S j))); lia).
          apply c_add_0_r. }
      rewrite Hgen; replace (Nat.ltb m (S K)) with true by (symmetry; apply Nat.ltb_lt; lia); reflexivity. }
    rewrite <- Hpick; exact (Hsum_lim (ln (INR m)) K).
  - intros w Hmiss; apply Happrox; intros eps Heps.
    destruct (proj2 (dirichlet_vm_uniform_tail M chi Hchi sg Hsg) (eps / 2) ltac:(lra)) as [N0 HN0].
    exists N0; split; [exact (HN0 N0 (le_n N0)) |].
    assert (Hz : c_sum (fun j => if Req_EM_T w (ln (INR (S j)))
                                 then c_mul (c_scale (von_mangoldt (S j)) (cyl_decode (chi (S j)))) (nat_cpow_neg (S j) (sg, 0))
                                 else c_zero) N0 = c_zero).
    { clear - Hmiss; induction N0 as [| j IH]; cbn [c_sum]; [reflexivity |].
      rewrite IH; destruct (Req_EM_T w (ln (INR (S j)))) as [Heq | Hne].
      - assert (Hnot_pp : ~ exists p k, is_prime_nat p /\ (1 <= k)%nat /\ S j = Nat.pow p k)
          by (intros [p [k [Hp [Hk He]]]]; pose proof (prime_nat_ge_2 p Hp); apply (Hmiss p k Hp Hk); rewrite Heq, He, (ln_INR_pow p k ltac:(lia)); reflexivity).
        rewrite (von_mangoldt_zero_of_not_prime_pow (S j) Hnot_pp).
        destruct (cyl_decode (chi (S j))), (nat_cpow_neg (S j) (sg, 0)); unfold c_add, c_mul, c_scale, c_zero; cbn [fst snd]; f_equal; ring.
      - unfold c_add, c_zero; cbn [fst snd]; f_equal; ring. }
    pose proof (Hsum_lim w N0) as Hsl; rewrite Hz in Hsl; exact Hsl.
Qed.

Theorem unbounded_bohr_vm_parseval : forall M chi Hchi sg Hsg,
  let pr_n := fun T (HT : 0 < T) =>
    @continuity_implies_RiemannInt
      (fun t => c_norm2 (dirichlet_vm_val M chi Hchi sg Hsg t))
      (- T) T ltac:(lra)
      (fun x _ => proj2 (proj2 (dirichlet_vm_val_continuous M chi Hchi sg Hsg)) x) in
  R_lim_inf (fun T => match Rlt_dec 0 T with
                      | left HT => / (2 * T) * RiemannInt (pr_n T HT)
                      | right _ => 0
                      end)
            (dirichlet_vm_parseval_energy M chi Hchi sg Hsg).
Proof.
  intros M chi Hchi sg Hsg pr_n.
  set (E := dirichlet_vm_parseval_energy M chi Hchi sg Hsg).
  set (P := (/ vm_eps sg) * pseries_val (vm_sg' sg) (vm_sg'_gt_1 sg Hsg)).
  assert (Hbd_L : forall t, c_abs (dirichlet_vm_val M chi Hchi sg Hsg t) <= P)
    by exact (proj2 (dirichlet_vm_uniform_bound M chi Hchi sg Hsg)).
  assert (Hbd_K : forall t K, c_abs (dirichlet_vm_partial chi (sg, t) K) <= P)
    by exact (proj1 (dirichlet_vm_uniform_bound M chi Hchi sg Hsg)).
  assert (Hnorm2_diff : forall a b,
    c_abs a <= P -> c_abs b <= P -> Rabs (c_norm2 a - c_norm2 b) <= 2 * P * c_abs (c_sub a b)).
  { intros a b Ha Hb; rewrite <- !c_abs_sq.
    replace (c_abs a * c_abs a - c_abs b * c_abs b) with ((c_abs a + c_abs b) * (c_abs a - c_abs b)) by ring.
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
  assert (Hnorm_cont_K : forall K, continuity (fun t => c_norm2 (dirichlet_vm_partial chi (sg, t) K))).
  { intros K x; destruct (dirichlet_vm_partial_continuous chi sg K) as [Hr Hi]; unfold c_norm2.
    apply continuity_pt_plus; [apply continuity_pt_mult; exact (Hr x) | apply continuity_pt_mult; exact (Hi x)]. }
  assert (Hcross_cont : forall m n,
    continuity (fun t => if Nat.eqb m n then 0
                         else fst (c_mul (c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, t)))
                                         (c_conj (c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, t))))))).
  { intros m n; destruct (Nat.eqb_spec m n);
      [intro x; apply continuity_pt_const; unfold constant; intros; reflexivity |].
    destruct (continuity_vm_term chi sg m) as [Hmr Hmi].
    destruct (continuity_vm_term chi sg n) as [Hnr Hni].
    exact (continuity_c_mul_conj _ _ Hmr Hmi Hnr Hni). }
  intros eps Heps.
  assert (HP_nn : 0 <= P) by (pose proof (Hbd_L 0); pose proof (c_abs_nonneg (dirichlet_vm_val M chi Hchi sg Hsg 0)); lra).
  destruct (proj2 (dirichlet_vm_uniform_tail M chi Hchi sg Hsg) (eps / (6 * (P + 1))) ltac:(apply Rdiv_lt_0_compat; lra)) as [N1 HN1].
  destruct (dirichlet_vm_parseval_energy_spec M chi Hchi sg Hsg (eps / 3) ltac:(lra)) as [N2 HN2].
  set (K := Nat.max N1 N2).
  set (EK := Rsum_nat (fun k => c_norm2 (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * radial_decay (2 * sg) k) K).
  set (cross := fun m n t =>
    if Nat.eqb m n then 0
    else fst (c_mul (c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, t)))
                    (c_conj (c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, t)))))).
  set (C := Rsum_nat (fun m => Rsum_nat (fun n =>
    if Nat.eqb m n then 0
    else c_abs (c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, 0))) *
         c_abs (c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, 0))) /
         Rabs (ln (INR (S n)) - ln (INR (S m)))) K) K).
  assert (Hone : forall m n T (HT : 0 < T),
    let pr_mn := @continuity_implies_RiemannInt (cross m n) (- T) T ltac:(lra) (fun x _ => Hcross_cont m n x) in
    Rabs (/ (2 * T) * RiemannInt pr_mn) <=
    if Nat.eqb m n then 0
    else c_abs (c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, 0))) *
         c_abs (c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, 0))) /
         (Rabs (ln (INR (S n)) - ln (INR (S m))) * T)).
  { intros m n T HT pr_mn; destruct (Nat.eqb_spec m n) as [-> | Hne].
    - assert (Hz : RiemannInt pr_mn = 0)
        by (transitivity (RiemannInt (RiemannInt_P14 (- T) T 0)); [exact (RiemannInt_P18 pr_mn _ ltac:(lra) (fun x _ => ltac:(unfold cross; rewrite Nat.eqb_refl; reflexivity))) | rewrite RiemannInt_P15; ring]).
      rewrite Hz, Rmult_0_r, Rabs_R0; lra.
    - set (cm := c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, 0))).
      set (cn := c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, 0))).
      set (d := c_mul cm (c_conj cn)).
      set (w := ln (INR (S n)) - ln (INR (S m))).
      assert (Hw_ne : w <> 0).
      { intro Heq; apply Hne; assert (INR (S n) = INR (S m)) by (rewrite <- (exp_ln (INR (S n))), <- (exp_ln (INR (S m))); [f_equal; unfold w in Heq; lra | apply lt_0_INR; lia | apply lt_0_INR; lia]); symmetry; pose proof (INR_eq _ _ H); lia. }
      assert (Hpt : forall t, cross m n t = fst d * cos (w * t) - snd d * sin (w * t)).
      { intro t; unfold cross; destruct (Nat.eqb_spec m n); [contradiction |].
        assert (Hrearr : c_mul (c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, t)))
                               (c_conj (c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, t)))) =
                         c_mul d (c_exp_cyl 0 (w * t))).
        { unfold d, cm, cn, w; rewrite (cross_factor_exp _ _ (S m) (S n) sg t); rewrite !c_mul_assoc; reflexivity. }
        rewrite Hrearr, c_exp_cyl_eval, exp_0, !Rmult_1_l; destruct d; unfold c_mul; cbn [fst snd]; ring. }
      set (prc := @continuity_implies_RiemannInt (fun t => cos (w * t)) (- T) T ltac:(lra) (fun x _ => continuity_pt_lin_cos w x)).
      set (prs := @continuity_implies_RiemannInt (fun t => sin (w * t)) (- T) T ltac:(lra) (fun x _ => continuity_pt_lin_sin w x)).
      assert (Hlin : RiemannInt pr_mn = fst d * RiemannInt prc).
      { assert (Hl1 : Riemann_integrable (fun t => 0 + fst d * cos (w * t)) (- T) T) by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact prc]).
        assert (Hl2 : Riemann_integrable (fun t => (0 + fst d * cos (w * t)) + (- snd d) * sin (w * t)) (- T) T) by (apply RiemannInt_P10; [exact Hl1 | exact prs]).
        assert (Hpr_eq : RiemannInt pr_mn = RiemannInt Hl2) by exact (RiemannInt_P18 pr_mn Hl2 ltac:(lra) (fun x _ => ltac:(rewrite Hpt; ring))).
        rewrite Hpr_eq; pose proof (RiemannInt_P13 Hl1 prs Hl2) as HA; pose proof (RiemannInt_P13 (RiemannInt_P14 _ _ 0) prc Hl1) as HB.
        rewrite RiemannInt_P15 in HB; rewrite (bohr_sin_int_zero w T prs (Rlt_le _ _ HT)) in HA; unfold fct_cte in *; lra. }
      rewrite Hlin; replace (/ (2 * T) * (fst d * RiemannInt prc)) with (fst d * (/ (2 * T) * RiemannInt prc)) by ring.
      rewrite Rabs_mult; apply Rle_trans with (c_abs cm * c_abs cn * (/ (Rabs w * T))).
      + apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | | exact (bohr_cos_avg_bound w T prc Hw_ne HT)].
        eapply Rle_trans; [exact (proj1 (c_abs_components d)) | unfold d; rewrite c_abs_mul; right; f_equal;
          destruct cn; unfold c_abs, c_norm2, c_conj; cbn [fst snd]; f_equal; ring].
      + right; unfold Rdiv; rewrite Rinv_mult; ring. }
  assert (Hcross_bd : forall T (HT : 0 < T),
    let pr_cr := @continuity_implies_RiemannInt (fun t => Rsum_nat (fun m => Rsum_nat (fun n => cross m n t) K) K) (- T) T ltac:(lra)
      (fun x _ => continuity_Rsum_nat _ K (fun m _ => continuity_Rsum_nat _ K (fun n _ => Hcross_cont m n)) x) in
    Rabs (/ (2 * T) * RiemannInt pr_cr) <= C / T).
  { intros T HT pr_cr.
    set (pr_row := fun m => @continuity_implies_RiemannInt (fun t => Rsum_nat (fun n => cross m n t) K) (- T) T ltac:(lra)
      (fun x _ => continuity_Rsum_nat _ K (fun n _ => Hcross_cont m n) x)).
    set (pr_mn := fun m n => @continuity_implies_RiemannInt (cross m n) (- T) T ltac:(lra) (fun x _ => Hcross_cont m n x)).
    rewrite (RiemannInt_Rsum_nat (fun m t => Rsum_nat (fun n => cross m n t) K) (- T) T K pr_row pr_cr ltac:(lra)
               (fun m _ x _ => continuity_Rsum_nat _ K (fun n _ => Hcross_cont m n) x)).
    rewrite <- Rsum_nat_scale.
    assert (Houter : forall K0,
      Rabs (Rsum_nat (fun m => / (2 * T) * RiemannInt (pr_row m)) K0) <=
      Rsum_nat (fun m => Rsum_nat (fun n =>
        if Nat.eqb m n then 0
        else c_abs (c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, 0))) *
             c_abs (c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, 0))) /
             (Rabs (ln (INR (S n)) - ln (INR (S m))) * T)) K) K0).
    { induction K0 as [| m IH]; cbn [Rsum_nat]; [rewrite Rabs_R0; lra |].
      eapply Rle_trans; [apply Rabs_triang | apply Rplus_le_compat; [exact IH |]].
      rewrite (RiemannInt_Rsum_nat (fun n t => cross m n t) (- T) T K (pr_mn m) (pr_row m) ltac:(lra) (fun n _ x _ => Hcross_cont m n x)).
      rewrite <- Rsum_nat_scale.
      assert (Hrow_bd : forall K1,
        Rabs (Rsum_nat (fun n => / (2 * T) * RiemannInt (pr_mn m n)) K1) <=
        Rsum_nat (fun n => if Nat.eqb m n then 0
          else c_abs (c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, 0))) *
               c_abs (c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, 0))) /
               (Rabs (ln (INR (S n)) - ln (INR (S m))) * T)) K1).
      { induction K1 as [| n IHn]; cbn [Rsum_nat]; [rewrite Rabs_R0; lra |].
        eapply Rle_trans; [apply Rabs_triang | apply Rplus_le_compat; [exact IHn | exact (Hone m n T HT)]]. }
      exact (Hrow_bd K). }
    eapply Rle_trans; [exact (Houter K) | right].
    unfold C, Rdiv; rewrite Rmult_comm, <- Rsum_nat_scale; apply Rsum_nat_ext; intros m _.
    rewrite <- Rsum_nat_scale; apply Rsum_nat_ext; intros n _.
    destruct (Nat.eqb_spec m n); [ring | unfold Rdiv; rewrite Rinv_mult; ring]. }
  assert (HC_nn : 0 <= C).
  { assert (Hgen : forall K0, 0 <= Rsum_nat (fun m => Rsum_nat (fun n =>
      if Nat.eqb m n then 0
      else c_abs (c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, 0))) *
           c_abs (c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, 0))) /
           Rabs (ln (INR (S n)) - ln (INR (S m)))) K) K0).
    { induction K0 as [| m IH]; cbn [Rsum_nat]; [lra | apply Rplus_le_le_0_compat; [exact IH |]].
      assert (Hr0 : forall K1, 0 <= Rsum_nat (fun n =>
        if Nat.eqb m n then 0
        else c_abs (c_mul (c_scale (von_mangoldt (S m)) (cyl_decode (chi (S m)))) (nat_cpow_neg (S m) (sg, 0))) *
             c_abs (c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, 0))) /
             Rabs (ln (INR (S n)) - ln (INR (S m)))) K1).
      { induction K1 as [| n IHn]; cbn [Rsum_nat]; [lra | apply Rplus_le_le_0_compat; [exact IHn |]].
        destruct (Nat.eqb_spec m n); [lra | apply Rdiv_nonneg_local; [apply Rmult_le_pos; apply c_abs_nonneg | apply Rabs_pos]]. }
      exact (Hr0 K). }
    exact (Hgen K). }
  exists (Rmax 1 (3 * C / eps + 1)); split; [pose proof (Rmax_l 1 (3 * C / eps + 1)); lra |]; intros T HT.
  assert (HT' : 0 < T) by (pose proof (Rmax_l 1 (3 * C / eps + 1)); lra).
  assert (HT_big : 3 * C / eps < T) by (pose proof (Rmax_r 1 (3 * C / eps + 1)); lra).
  destruct (Rlt_dec 0 T) as [HTp |]; [| contradiction].
  set (pr_k := @continuity_implies_RiemannInt (fun t => c_norm2 (dirichlet_vm_partial chi (sg, t) K)) (- T) T ltac:(lra) (fun x _ => Hnorm_cont_K K x)).
  set (pr_cr := @continuity_implies_RiemannInt (fun t => Rsum_nat (fun m => Rsum_nat (fun n => cross m n t) K) K) (- T) T ltac:(lra)
    (fun x _ => continuity_Rsum_nat _ K (fun m _ => continuity_Rsum_nat _ K (fun n _ => Hcross_cont m n)) x)).
  assert (Hdiff1 : Rabs (/ (2 * T) * (RiemannInt (pr_n T HTp) - RiemannInt pr_k)) < eps / 3).
  { rewrite Rabs_mult, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; lra).
    assert (Hdp : Riemann_integrable (fun t => c_norm2 (dirichlet_vm_val M chi Hchi sg Hsg t) + (- 1) * c_norm2 (dirichlet_vm_partial chi (sg, t) K)) (- T) T)
      by (apply RiemannInt_P10; [exact (pr_n T HTp) | exact pr_k]).
    replace (RiemannInt (pr_n T HTp) - RiemannInt pr_k) with (RiemannInt Hdp) by (pose proof (RiemannInt_P13 (pr_n T HTp) pr_k Hdp); lra).
    set (c_bd := 2 * P * (eps / (6 * (P + 1)))).
    assert (Hc_lt : c_bd < eps / 3).
    { unfold c_bd, Rdiv; replace (2 * P * (eps * / (6 * (P + 1)))) with (eps / 3 * (P * / (P + 1))) by (field; lra).
      assert (P * / (P + 1) < 1) by (apply Rmult_lt_reg_r with (P + 1); [lra | rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra; lra]); nra. }
    assert (Hle := RiemannInt_abs_le _ (- T) T c_bd Hdp ltac:(lra)
      (fun x _ => continuity_pt_plus _ _ x (proj2 (proj2 (dirichlet_vm_val_continuous M chi Hchi sg Hsg)) x)
        (continuity_pt_scal _ _ x (Hnorm_cont_K K x)))
      (fun x _ => ltac:(cbn beta; replace (c_norm2 (dirichlet_vm_val M chi Hchi sg Hsg x) + (- 1) * c_norm2 (dirichlet_vm_partial chi (sg, x) K))
        with (c_norm2 (dirichlet_vm_val M chi Hchi sg Hsg x) - c_norm2 (dirichlet_vm_partial chi (sg, x) K)) by ring;
        eapply Rle_trans; [exact (Hnorm2_diff _ _ (Hbd_L x) (Hbd_K x K)) |];
        apply Rmult_le_compat_l; [lra | left; exact (HN1 K (Nat.le_max_l _ _) x)]))).
    replace (T - - T) with (2 * T) in Hle by ring.
    apply Rle_lt_trans with (/ (2 * T) * (c_bd * (2 * T))); [apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; lra | exact Hle] |].
    replace (/ (2 * T) * (c_bd * (2 * T))) with c_bd by (field; lra); exact Hc_lt. }
  assert (Hdiff2 : Rabs (/ (2 * T) * RiemannInt pr_k - EK) < eps / 3).
  { assert (Hpk_eq : RiemannInt pr_k = 2 * T * EK + RiemannInt pr_cr).
    { assert (Hadd_pr : Riemann_integrable (fun t => EK + 1 * Rsum_nat (fun m => Rsum_nat (fun n => cross m n t) K) K) (- T) T)
        by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact pr_cr]).
      transitivity (RiemannInt Hadd_pr);
        [apply (RiemannInt_P18 pr_k Hadd_pr ltac:(lra)); intros x _; cbn beta;
         rewrite Rmult_1_l; unfold dirichlet_vm_partial, dirichlet_partial, c_sum_from1;
         rewrite (c_norm2_c_sum_expand _ K); f_equal; unfold EK;
         apply Rsum_nat_ext; intros k _; rewrite <- c_abs_sq, c_abs_mul, nat_cpow_neg_abs; cbn [fst];
         set (ak := c_abs (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k))))); set (ek := exp (- sg * ln (INR (S k))));
         replace (ak * ek * (ak * ek)) with ((ak * ak) * (ek * ek)) by ring;
         unfold ak, ek; rewrite c_abs_sq, <- exp_plus; unfold radial_decay; f_equal; f_equal; ring |].
      pose proof (RiemannInt_P13 (RiemannInt_P14 (- T) T EK) pr_cr Hadd_pr) as HA; rewrite RiemannInt_P15 in HA; unfold fct_cte in *; lra. }
    rewrite Hpk_eq; replace (/ (2 * T) * (2 * T * EK + RiemannInt pr_cr) - EK) with (/ (2 * T) * RiemannInt pr_cr) by (field; lra).
    pose proof (Hcross_bd T HTp) as Hcb; cbn zeta in Hcb.
    match type of Hcb with Rabs (_ * RiemannInt ?p) <= _ => rewrite (RiemannInt_P5 pr_cr p); eapply Rle_lt_trans; [exact Hcb |] end.
    apply Rmult_lt_reg_r with T; [exact HTp | unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra].
    apply Rmult_lt_compat_l with (r := eps / 3) in HT_big; [| lra].
    replace (eps / 3 * (3 * C / eps)) with C in HT_big by (field; lra); lra. }
  pose proof (HN2 K (Nat.le_max_r _ _)) as Hdiff3; unfold R_dist, Rdist in Hdiff3.
  replace (/ (2 * T) * RiemannInt (pr_n T HTp) - E)
    with (/ (2 * T) * (RiemannInt (pr_n T HTp) - RiemannInt pr_k) + (/ (2 * T) * RiemannInt pr_k - EK) + (EK - E)) by ring.
  eapply Rle_lt_trans; [apply Rabs_triang |]; pose proof (Rabs_triang (/ (2 * T) * (RiemannInt (pr_n T HTp) - RiemannInt pr_k)) (/ (2 * T) * RiemannInt pr_k - EK));
  fold EK E in Hdiff3; lra.
Qed.
