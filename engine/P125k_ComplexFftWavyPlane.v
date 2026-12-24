(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125k_ComplexFftWavyPlane.v — Exact Complex DFT & Cooley-Tukey Radix-2 FFT
 *   on the SBP Polar Cylinder ([P00R]), Wired to the Wavy Plane [zeta(s)] and
 *   Twisted [L(s, chi)] ([P125j]).
 *
 *  Directly reuses [N07_ComplexLine], [P00P_SbpLogHeights],
 *  [P00R_CylinderEquivalence], [P85f_ComplexDirichlet],
 *  [P87k_DirichletCylinderL], and [P125j_ZetaSubstitutedDirichletL]:
 *    1. Roots of unity [omega N k := c_exp_cyl 0 (- 2 * PI * k / N)] and exact
 *       orthogonality ([root_of_unity_orthogonality]).
 *    2. Complex DFT, recursive Cooley-Tukey radix-2 FFT [fft_radix2],
 *       exact butterfly identity ([cooley_tukey_butterfly_exact]),
 *       exact equivalence [fft_radix2_eq_dft], exact inversion
 *       ([dft_inverse_exact]), and Parseval energy conservation
 *       ([dft_parseval_exact], [fft_radix2_parseval]).
 *    3. Wavy-plane spectral theorems:
 *         - [dft_harmonic_mode_spike]: exact Kronecker delta spike per mode;
 *         - [fft_wavy_plane_prime_power_invariant]: FFT energy along any
 *           horizontal slice [sigma + i*n*dt] is invariant under every
 *           unramified Dirichlet character twist [chi(p)];
 *         - [dirichlet_gauss_sum_fft_parseval]: exact Parseval identity and
 *           [M^2] bound for Dirichlet Gauss sums as the DFT of [chi].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine
                        N07_ComplexLine
                        N09_RadialDecayLine
                        P00P_SbpLogHeights
                        P00R_CylinderEquivalence
                        P85f_ComplexDirichlet
                        P87k_DirichletCylinderL
                        P125j_ZetaSubstitutedDirichletL.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. COMPLEX TWIDDLE FACTORS [omega N k] & ORTHOGONALITY ON P00R            *)
(** ========================================================================= *)

Definition omega (N : nat) (k : Z) : C :=
  c_exp_cyl 0 (- 2 * PI * IZR k / INR N).

Lemma c_exp_cyl_eval : forall r th,
  c_exp_cyl r th = (exp r * cos th, exp r * sin th).
Proof.
  intros r th; unfold c_exp_cyl, cyl_decode, ccx_re, ccx_im.
  rewrite cval_exp_0_1; reflexivity.
Qed.

Lemma omega_eval : forall N k,
  omega N k = (cos (- 2 * PI * IZR k / INR N), sin (- 2 * PI * IZR k / INR N)).
Proof.
  intros N k; unfold omega; rewrite c_exp_cyl_eval, exp_0, !Rmult_1_l; reflexivity.
Qed.

Lemma omega_0 : forall N, omega N 0%Z = c_one.
Proof.
  intro N; rewrite omega_eval; cbn [IZR].
  replace (- 2 * PI * 0 / INR N) with 0 by (unfold Rdiv; ring).
  rewrite cos_0, sin_0; reflexivity.
Qed.

Lemma omega_abs : forall N k, c_abs (omega N k) = 1.
Proof.
  intros N k; unfold omega; rewrite c_exp_cyl_abs; apply exp_0.
Qed.

Lemma omega_add : forall N a b,
  (1 <= N)%nat ->
  c_mul (omega N a) (omega N b) = omega N (a + b)%Z.
Proof.
  intros N a b HN.
  assert (HNR : INR N <> 0) by (apply not_0_INR; lia).
  unfold omega; rewrite <- c_exp_cyl_add.
  f_equal; [unfold cline_add; ring | rewrite plus_IZR; field; exact HNR].
Qed.

Lemma omega_pow : forall N a n,
  (1 <= N)%nat ->
  c_pow (omega N a) n = omega N (a * Z.of_nat n)%Z.
Proof.
  intros N a n HN; induction n as [| n' IH].
  - cbn [c_pow]; rewrite Z.mul_0_r, omega_0; reflexivity.
  - cbn [c_pow]; rewrite IH, omega_add by exact HN.
    f_equal; rewrite Nat2Z.inj_succ; ring.
Qed.

Lemma omega_conj : forall N k,
  c_conj (omega N k) = omega N (- k)%Z.
Proof.
  intros N k; rewrite !omega_eval; unfold c_conj; cbn [fst snd].
  rewrite opp_IZR.
  replace (- 2 * PI * - IZR k / INR N) with (- (- 2 * PI * IZR k / INR N))
    by (unfold Rdiv; ring).
  rewrite cos_neg, sin_neg; reflexivity.
Qed.

Lemma c_exp_cyl_2PI_int : forall z : Z,
  c_exp_cyl 0 (- 2 * PI * IZR z) = c_one.
Proof.
  assert (Hstep : forall th, c_exp_cyl 0 (th - 2 * PI) = c_exp_cyl 0 th).
  { intro th; rewrite !c_exp_cyl_eval, exp_0, !Rmult_1_l.
    rewrite cos_minus, sin_minus, cos_2PI, sin_2PI; f_equal; ring. }
  assert (Hnat : forall n : nat, c_exp_cyl 0 (- 2 * PI * INR n) = c_one).
  { induction n as [| n' IH].
    - cbn [INR]; replace (- 2 * PI * 0) with 0 by ring.
      rewrite c_exp_cyl_eval, exp_0, cos_0, sin_0; unfold c_one; f_equal; ring.
    - rewrite S_INR.
      replace (- 2 * PI * (INR n' + 1)) with (- 2 * PI * INR n' - 2 * PI) by ring.
      rewrite Hstep; exact IH. }
  intro z.
  destruct (Z.le_gt_cases 0 z) as [Hz | Hz].
  - replace z with (Z.of_nat (Z.to_nat z)) by (apply Z2Nat.id; lia).
    rewrite <- INR_IZR_INZ; exact (Hnat (Z.to_nat z)).
  - assert (Hpos : c_exp_cyl 0 (- 2 * PI * IZR (- z)) = c_one).
    { replace (- z)%Z with (Z.of_nat (Z.to_nat (- z))) by (apply Z2Nat.id; lia).
      rewrite <- INR_IZR_INZ; exact (Hnat (Z.to_nat (- z))). }
    rewrite opp_IZR in Hpos.
    rewrite !c_exp_cyl_eval, exp_0, !Rmult_1_l in *.
    unfold c_one in *; injection Hpos as Hc Hs.
    replace (- 2 * PI * IZR z) with (- (- 2 * PI * - IZR z)) by ring.
    rewrite cos_neg, sin_neg, Hc, Hs; f_equal; ring.
Qed.

Lemma omega_mul_N : forall N m,
  (1 <= N)%nat ->
  omega N (m * Z.of_nat N)%Z = c_one.
Proof.
  intros N m HN.
  assert (HNR : INR N <> 0) by (apply not_0_INR; lia).
  unfold omega; rewrite mult_IZR, <- INR_IZR_INZ.
  replace (- 2 * PI * (IZR m * INR N) / INR N) with (- 2 * PI * IZR m) by (field; exact HNR).
  apply c_exp_cyl_2PI_int.
Qed.

Lemma omega_period : forall N k,
  (1 <= N)%nat ->
  omega N (k + Z.of_nat N)%Z = omega N k.
Proof.
  intros N k HN.
  rewrite <- omega_add by exact HN.
  replace (Z.of_nat N) with (1 * Z.of_nat N)%Z by ring.
  rewrite omega_mul_N by exact HN.
  destruct (omega N k) as [a b]; unfold c_mul, c_one; cbn [fst snd]; f_equal; ring.
Qed.

Lemma omega_half : forall M,
  (1 <= M)%nat ->
  omega (2 * M)%nat (Z.of_nat M) = (-1, 0).
Proof.
  intros M HM.
  assert (HMR : INR M <> 0) by (apply not_0_INR; lia).
  rewrite omega_eval, <- INR_IZR_INZ, mult_INR; cbn [INR].
  replace (- 2 * PI * INR M / ((1 + 1) * INR M)) with (- PI) by (field; exact HMR).
  rewrite cos_neg, sin_neg, cos_PI, sin_PI; f_equal; ring.
Qed.

Lemma omega_even_scale : forall M k,
  (1 <= M)%nat ->
  omega (2 * M)%nat (2 * k)%Z = omega M k.
Proof.
  intros M k HM.
  assert (HMR : INR M <> 0) by (apply not_0_INR; lia).
  unfold omega; rewrite mult_IZR, mult_INR; cbn [IZR INR].
  f_equal; field; exact HMR.
Qed.

Lemma omega_ne_one_of_lt : forall N j,
  (1 <= j < N)%nat ->
  omega N (Z.of_nat j) <> c_one.
Proof.
  intros N j [Hj1 HjN] Heq.
  rewrite omega_eval, <- INR_IZR_INZ in Heq.
  unfold c_one in Heq; injection Heq as Hc _.
  set (alpha := 2 * PI * INR j / INR N).
  replace (- 2 * PI * INR j / INR N) with (- alpha) in Hc by (unfold alpha, Rdiv; ring).
  rewrite cos_neg in Hc.
  assert (Hpi : 0 < PI) by exact PI_RGT_0.
  assert (HjR : 0 < INR j) by (apply lt_0_INR; lia).
  assert (HNR : 0 < INR N) by (apply lt_0_INR; lia).
  assert (HjltN : INR j < INR N) by (apply lt_INR; lia).
  assert (Ha_pos : 0 < alpha) by (unfold alpha; apply Rdiv_lt_0_compat; nra).
  assert (Ha_lt2 : alpha < 2 * PI).
  { unfold alpha; apply (Rmult_lt_reg_r (INR N)); [exact HNR |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l by lra; nra. }
  assert (Hcos_lt1 : cos alpha < 1).
  { destruct (Rle_lt_dec alpha PI) as [Hle | Hgt].
    - rewrite <- cos_0; apply cos_decreasing_1; lra.
    - replace (cos alpha) with (cos (2 * PI - alpha))
        by (rewrite cos_minus, cos_2PI, sin_2PI; ring).
      rewrite <- cos_0; apply cos_decreasing_1; lra. }
  lra.
Qed.

Lemma omega_ne_one_diff : forall N m n,
  (m < N)%nat -> (n < N)%nat -> m <> n ->
  omega N (Z.of_nat m - Z.of_nat n)%Z <> c_one.
Proof.
  intros N m n Hm Hn Hne.
  destruct (lt_dec n m) as [Hnm | Hmn].
  - replace (Z.of_nat m - Z.of_nat n)%Z with (Z.of_nat (m - n)) by lia.
    apply omega_ne_one_of_lt; lia.
  - intro Heq.
    apply (f_equal c_conj) in Heq.
    rewrite omega_conj in Heq.
    replace (- (Z.of_nat m - Z.of_nat n))%Z with (Z.of_nat (n - m)) in Heq by lia.
    replace (c_conj c_one) with c_one in Heq
      by (unfold c_conj, c_one; cbn [fst snd]; f_equal; ring).
    exact (omega_ne_one_of_lt N (n - m)%nat ltac:(lia) Heq).
Qed.

(** Exact discrete root-of-unity orthogonality on the SBP polar cylinder. *)
Theorem root_of_unity_orthogonality :
  forall (N : nat),
    (1 <= N)%nat ->
    c_sum (fun _ => omega N 0%Z) N = (INR N, 0) /\
    (forall m : Z,
       omega N m <> c_one ->
       c_sum (fun n => omega N (m * Z.of_nat n)%Z) N = c_zero).
Proof.
  intros N HN; split.
  - assert (Hones : forall K, c_sum (fun _ => omega N 0%Z) K = (INR K, 0)).
    { induction K as [| k IH]; cbn [c_sum]; [reflexivity |].
      rewrite IH, omega_0, S_INR; unfold c_add, c_one; cbn [fst snd]; f_equal; ring. }
    exact (Hones N).
  - intros m Hne.
    assert (Hpow_eq : forall K, c_sum (fun n => omega N (m * Z.of_nat n)%Z) K =
                                c_sum (c_pow (omega N m)) K).
    { induction K as [| k IH]; cbn [c_sum]; [reflexivity |].
      rewrite IH, (omega_pow N m k HN); reflexivity. }
    rewrite Hpow_eq.
    pose proof (c_geom_sum_identity (omega N m) N) as Hg.
    rewrite (omega_pow N m N HN), (omega_mul_N N m HN) in Hg.
    replace (c_sub c_one c_one) with c_zero in Hg
      by (unfold c_sub, c_one, c_zero; cbn [fst snd]; f_equal; ring).
    assert (Hdiff_nz : c_sub c_one (omega N m) <> c_zero).
    { intro Hz; apply Hne.
      destruct (omega N m) as [a b]; unfold c_sub, c_one, c_zero in Hz;
        injection Hz as Ha Hb; unfold c_one; f_equal; lra. }
    apply (proj2 (proj1 (c_is_zero_iff_norm _))).
    apply (proj1 (proj1 (c_is_zero_iff_norm _))) in Hg.
    rewrite c_norm2_mul in Hg.
    assert (Hdn : c_norm2 (c_sub c_one (omega N m)) <> 0)
      by (intro Hn; apply Hdiff_nz; apply (proj2 (proj1 (c_is_zero_iff_norm _))); exact Hn).
    destruct (Rmult_integral _ _ Hg); [contradiction | exact H].
Qed.

(** ========================================================================= *)
(** 2. COMPLEX DFT, COOLEY-TUKEY RADIX-2 FFT, INVERSION & PARSEVAL            *)
(** ========================================================================= *)

Lemma c_sum_ext : forall f g N,
  (forall k, (k < N)%nat -> f k = g k) ->
  c_sum f N = c_sum g N.
Proof.
  intros f g N; induction N as [| k IH]; intro H; cbn [c_sum]; [reflexivity |].
  rewrite (IH (fun j Hj => H j ltac:(lia))), (H k ltac:(lia)); reflexivity.
Qed.

Lemma c_sum_add : forall f g N,
  c_sum (fun k => c_add (f k) (g k)) N = c_add (c_sum f N) (c_sum g N).
Proof.
  intros f g N; induction N as [| k IH]; cbn [c_sum].
  - unfold c_add, c_zero; cbn [fst snd]; f_equal; ring.
  - rewrite IH.
    destruct (c_sum f k), (c_sum g k), (f k), (g k);
      unfold c_add; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_sum_mul_l : forall a f N,
  c_sum (fun k => c_mul a (f k)) N = c_mul a (c_sum f N).
Proof.
  intros a f N; induction N as [| k IH]; cbn [c_sum].
  - destruct a; unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring.
  - rewrite IH.
    destruct a, (c_sum f k), (f k); unfold c_mul, c_add; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_sum_mul_r : forall f a N,
  c_sum (fun k => c_mul (f k) a) N = c_mul (c_sum f N) a.
Proof.
  intros f a N; induction N as [| k IH]; cbn [c_sum].
  - destruct a; unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring.
  - rewrite IH.
    destruct a, (c_sum f k), (f k); unfold c_mul, c_add; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_sum_conj : forall f N,
  c_conj (c_sum f N) = c_sum (fun k => c_conj (f k)) N.
Proof.
  intros f N; induction N as [| k IH]; cbn [c_sum].
  - unfold c_conj, c_zero; cbn [fst snd]; f_equal; ring.
  - rewrite <- IH.
    destruct (c_sum f k), (f k); unfold c_conj, c_add; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_sum_swap : forall (f : nat -> nat -> C) N M,
  c_sum (fun i => c_sum (fun j => f i j) M) N =
  c_sum (fun j => c_sum (fun i => f i j) N) M.
Proof.
  intros f N M; induction N as [| k IH]; cbn [c_sum].
  - clear; induction M as [| m IHm]; cbn [c_sum]; [reflexivity |].
    rewrite <- IHm; unfold c_add, c_zero; cbn [fst snd]; f_equal; ring.
  - rewrite IH, <- c_sum_add; reflexivity.
Qed.

Lemma c_sum_even_odd : forall f M,
  c_sum f (2 * M)%nat =
  c_add (c_sum (fun j => f (2 * j)%nat) M)
        (c_sum (fun j => f (2 * j + 1)%nat) M).
Proof.
  intros f M; induction M as [| k IH].
  - rewrite Nat.mul_0_r; cbn [c_sum]; unfold c_add, c_zero; cbn [fst snd]; f_equal; ring.
  - replace (2 * S k)%nat with (S (S (2 * k))) by lia.
    change (c_sum f (S (S (2 * k))))
      with (c_add (c_add (c_sum f (2 * k)) (f (2 * k)%nat)) (f (S (2 * k)))).
    rewrite IH.
    replace (S (2 * k)) with (2 * k + 1)%nat by lia.
    cbn [c_sum].
    destruct (c_sum (fun j => f (2 * j)%nat) k),
             (c_sum (fun j => f (2 * j + 1)%nat) k),
             (f (2 * k)%nat), (f (2 * k + 1)%nat);
      unfold c_add; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_mul_comm : forall a b, c_mul a b = c_mul b a.
Proof. intros [a1 a2] [b1 b2]; unfold c_mul; cbn [fst snd]; f_equal; ring. Qed.

Lemma c_mul_assoc : forall a b c, c_mul (c_mul a b) c = c_mul a (c_mul b c).
Proof. intros [a1 a2] [b1 b2] [c1 c2]; unfold c_mul; cbn [fst snd]; f_equal; ring. Qed.

Lemma c_mul_conj_self : forall z, c_mul z (c_conj z) = (c_norm2 z, 0).
Proof. intros [a b]; unfold c_mul, c_conj, c_norm2; cbn [fst snd]; f_equal; ring. Qed.

Definition dft_bin (N : nat) (xs : list C) (k : nat) : C :=
  c_sum (fun n => c_mul (nth n xs c_zero) (omega N (Z.of_nat (k * n)))) N.

Definition dft (xs : list C) : list C :=
  map (dft_bin (length xs) xs) (seq 0 (length xs)).

Definition idft_bin (N : nat) (Xs : list C) (n : nat) : C :=
  c_scale (/ INR N)
    (c_sum (fun k => c_mul (nth k Xs c_zero) (omega N (- Z.of_nat (k * n))%Z)) N).

Definition even_half (M : nat) (xs : list C) : list C :=
  map (fun j => nth (2 * j)%nat xs c_zero) (seq 0 M).

Definition odd_half (M : nat) (xs : list C) : list C :=
  map (fun j => nth (2 * j + 1)%nat xs c_zero) (seq 0 M).

Fixpoint fft_radix2 (L : nat) (xs : list C) : list C :=
  match L with
  | O => [nth 0%nat xs c_zero]
  | S L' =>
      let M := Nat.pow 2 L' in
      let E := fft_radix2 L' (even_half M xs) in
      let O_ := fft_radix2 L' (odd_half M xs) in
      map (fun k => c_add (nth k E c_zero)
                          (c_mul (omega (2 * M)%nat (Z.of_nat k)) (nth k O_ c_zero)))
          (seq 0 M) ++
      map (fun k => c_sub (nth k E c_zero)
                          (c_mul (omega (2 * M)%nat (Z.of_nat k)) (nth k O_ c_zero)))
          (seq 0 M)
  end.

Lemma nth_map_seq : forall {A : Type} (f : nat -> A) (d : A) (M j : nat),
  (j < M)%nat -> nth j (map f (seq 0 M)) d = f j.
Proof.
  intros A f d M j Hj.
  assert (Hgen : forall (M0 s j0 : nat), (j0 < M0)%nat ->
    nth j0 (map f (seq s M0)) d = f (s + j0)%nat).
  { induction M0 as [| M0' IH]; intros s j0 Hj0; [lia |].
    destruct j0 as [| j0']; cbn [seq map nth].
    - f_equal; lia.
    - rewrite (IH (S s) j0' ltac:(lia)); f_equal; lia. }
  exact (Hgen M 0%nat j Hj).
Qed.

Lemma nth_even_half : forall M xs j,
  (j < M)%nat -> nth j (even_half M xs) c_zero = nth (2 * j)%nat xs c_zero.
Proof.
  intros M xs j Hj; unfold even_half.
  exact (nth_map_seq (fun j => nth (2 * j)%nat xs c_zero) c_zero M j Hj).
Qed.

Lemma nth_odd_half : forall M xs j,
  (j < M)%nat -> nth j (odd_half M xs) c_zero = nth (2 * j + 1)%nat xs c_zero.
Proof.
  intros M xs j Hj; unfold odd_half.
  exact (nth_map_seq (fun j => nth (2 * j + 1)%nat xs c_zero) c_zero M j Hj).
Qed.

(** Exact Cooley-Tukey radix-2 butterfly identity on [P00R] twiddle factors. *)
Theorem cooley_tukey_butterfly_exact :
  forall (M : nat) (xs : list C) (k : nat),
    (1 <= M)%nat ->
    length xs = (2 * M)%nat ->
    (k < M)%nat ->
    let tw := omega (2 * M)%nat (Z.of_nat k) in
    let Ek := dft_bin M (even_half M xs) k in
    let Ok := dft_bin M (odd_half M xs) k in
    dft_bin (2 * M)%nat xs k = c_add Ek (c_mul tw Ok) /\
    dft_bin (2 * M)%nat xs (k + M)%nat = c_sub Ek (c_mul tw Ok).
Proof.
  intros M xs k HM _ Hk tw Ek Ok.
  split.
  - unfold Ek, Ok, tw, dft_bin.
    rewrite c_sum_even_odd.
    f_equal.
    + apply c_sum_ext; intros j Hj.
      rewrite (nth_even_half M xs j Hj).
      f_equal; replace (Z.of_nat (k * (2 * j))) with (2 * Z.of_nat (k * j))%Z by lia.
      exact (omega_even_scale M (Z.of_nat (k * j)) HM).
    + rewrite <- c_sum_mul_l.
      apply c_sum_ext; intros j Hj.
      rewrite (nth_odd_half M xs j Hj), <- c_mul_assoc, (c_mul_comm (omega _ _) (nth _ _ _)), c_mul_assoc.
      f_equal.
      replace (Z.of_nat (k * (2 * j + 1))) with (2 * Z.of_nat (k * j) + Z.of_nat k)%Z by lia.
      rewrite <- omega_add by lia.
      rewrite (omega_even_scale M (Z.of_nat (k * j)) HM), c_mul_comm; reflexivity.
  - unfold Ek, Ok, tw, dft_bin.
    rewrite c_sum_even_odd.
    assert (Hsub : forall a b, c_sub a b = c_add a (c_mul (-1, 0) b))
      by (intros [a1 a2] [b1 b2]; unfold c_sub, c_add, c_mul; cbn [fst snd]; f_equal; ring).
    rewrite Hsub; f_equal.
    + apply c_sum_ext; intros j Hj.
      rewrite (nth_even_half M xs j Hj).
      f_equal.
      replace (Z.of_nat ((k + M) * (2 * j)))
        with (2 * Z.of_nat (k * j) + Z.of_nat j * Z.of_nat (2 * M))%Z by lia.
      rewrite <- omega_add by lia; rewrite (omega_mul_N (2 * M)%nat (Z.of_nat j) ltac:(lia)).
      rewrite (omega_even_scale M (Z.of_nat (k * j)) HM).
      destruct (omega M (Z.of_nat (k * j))); unfold c_mul, c_one; cbn [fst snd]; f_equal; ring.
    + rewrite <- !c_sum_mul_l.
      apply c_sum_ext; intros j Hj.
      rewrite (nth_odd_half M xs j Hj).
      assert (Homega :
        omega (2 * M)%nat (Z.of_nat ((k + M) * (2 * j + 1))) =
        c_mul (-1, 0) (c_mul (omega (2 * M)%nat (Z.of_nat k)) (omega M (Z.of_nat (k * j))))).
      { replace (Z.of_nat ((k + M) * (2 * j + 1)))
          with (Z.of_nat M + (Z.of_nat k + (2 * Z.of_nat (k * j) + Z.of_nat j * Z.of_nat (2 * M))))%Z by lia.
        rewrite <- !omega_add by lia.
        rewrite (omega_half M HM), (omega_mul_N (2 * M)%nat (Z.of_nat j) ltac:(lia)).
        rewrite (omega_even_scale M (Z.of_nat (k * j)) HM).
        destruct (omega (2 * M)%nat (Z.of_nat k)), (omega M (Z.of_nat (k * j)));
          unfold c_mul, c_one; cbn [fst snd]; f_equal; ring. }
      rewrite Homega.
      destruct (nth (2 * j + 1)%nat xs c_zero),
               (omega (2 * M)%nat (Z.of_nat k)),
               (omega M (Z.of_nat (k * j)));
        unfold c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Lemma nth_dft : forall N xs k,
  length xs = N ->
  (k < N)%nat ->
  nth k (dft xs) c_zero = dft_bin N xs k.
Proof.
  intros N xs k Hlen Hk; unfold dft; rewrite Hlen.
  exact (nth_map_seq (fun k => dft_bin N xs k) c_zero N k Hk).
Qed.

Theorem fft_radix2_eq_dft :
  forall (L : nat) (xs : list C),
    length xs = Nat.pow 2 L ->
    fft_radix2 L xs = dft xs.
Proof.
  induction L as [| L' IH]; intros xs Hlen.
  - cbn [Nat.pow] in Hlen.
    destruct xs as [| x0 [| x1 xr]]; cbn [length] in Hlen; try discriminate.
    unfold fft_radix2, dft, dft_bin; cbn [length seq map nth c_sum].
    rewrite omega_0; destruct x0; unfold c_add, c_mul, c_zero, c_one; cbn [fst snd]; do 2 f_equal; ring.
  - set (M := Nat.pow 2 L').
    assert (HM_pos : (1 <= M)%nat)
      by (unfold M; clear; induction L'; cbn [Nat.pow]; lia).
    assert (Hlen2 : length xs = (2 * M)%nat)
      by (rewrite Hlen; cbn [Nat.pow]; unfold M; lia).
    assert (HlenE : length (even_half M xs) = M)
      by (unfold even_half; rewrite length_map, length_seq; reflexivity).
    assert (HlenO : length (odd_half M xs) = M)
      by (unfold odd_half; rewrite length_map, length_seq; reflexivity).
    apply (nth_ext _ _ c_zero c_zero).
    + cbn [fft_radix2]; fold M.
      rewrite length_app, !length_map, !length_seq; unfold dft; rewrite length_map, length_seq; lia.
    + intros k Hk.
      cbn [fft_radix2] in Hk |- *; fold M in Hk |- *.
      rewrite length_app, !length_map, !length_seq in Hk.
      assert (Hk2M : (k < 2 * M)%nat) by lia.
      rewrite (IH (even_half M xs) HlenE), (IH (odd_half M xs) HlenO).
      rewrite (nth_dft (2 * M)%nat xs k Hlen2 Hk2M).
      destruct (lt_dec k M) as [HkM | Hkge].
      * rewrite app_nth1 by (rewrite length_map, length_seq; exact HkM).
        rewrite nth_map_seq by exact HkM.
        rewrite (nth_dft M (even_half M xs) k HlenE HkM).
        rewrite (nth_dft M (odd_half M xs) k HlenO HkM).
        symmetry; exact (proj1 (cooley_tukey_butterfly_exact M xs k HM_pos Hlen2 HkM)).
      * rewrite app_nth2 by (rewrite length_map, length_seq; lia).
        rewrite length_map, length_seq.
        set (k' := (k - M)%nat).
        assert (Hk'M : (k' < M)%nat) by lia.
        rewrite nth_map_seq by exact Hk'M.
        rewrite (nth_dft M (even_half M xs) k' HlenE Hk'M).
        rewrite (nth_dft M (odd_half M xs) k' HlenO Hk'M).
        replace k with (k' + M)%nat by lia.
        symmetry; exact (proj2 (cooley_tukey_butterfly_exact M xs k' HM_pos Hlen2 Hk'M)).
Qed.

Theorem dft_inverse_exact :
  forall (N : nat) (xs : list C) (n : nat),
    (1 <= N)%nat ->
    length xs = N ->
    (n < N)%nat ->
    idft_bin N (dft xs) n = nth n xs c_zero.
Proof.
  intros N xs n HN Hlen Hn.
  assert (HNR : INR N <> 0) by (apply not_0_INR; lia).
  unfold idft_bin.
  assert (Hinner :
    c_sum (fun k => c_mul (nth k (dft xs) c_zero) (omega N (- Z.of_nat (k * n))%Z)) N =
    c_mul (INR N, 0) (nth n xs c_zero)).
  { transitivity (c_sum (fun k => c_sum (fun m =>
      c_mul (nth m xs c_zero) (omega N ((Z.of_nat m - Z.of_nat n) * Z.of_nat k)%Z)) N) N).
    - apply c_sum_ext; intros k Hk.
      rewrite (nth_dft N xs k Hlen Hk).
      unfold dft_bin; rewrite <- c_sum_mul_r.
      apply c_sum_ext; intros m Hm.
      rewrite c_mul_assoc, omega_add by exact HN.
      f_equal; f_equal; lia.
    - rewrite c_sum_swap.
      transitivity (c_sum (fun m =>
        if Nat.eqb m n then c_mul (nth n xs c_zero) (INR N, 0) else c_zero) N).
      + apply c_sum_ext; intros m Hm.
        rewrite c_sum_mul_l.
        destruct (Nat.eqb_spec m n) as [-> | Hne].
        * rewrite (c_sum_ext _ (fun _ => omega N 0%Z) N) by (intros k _; f_equal; lia).
          rewrite (proj1 (root_of_unity_orthogonality N HN)); reflexivity.
        * rewrite (proj2 (root_of_unity_orthogonality N HN) (Z.of_nat m - Z.of_nat n)%Z
                    (omega_ne_one_diff N m n Hm Hn Hne)).
          destruct (nth m xs c_zero); unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring.
      + clear - Hn.
        assert (Hdelta : forall K,
          c_sum (fun m => if Nat.eqb m n then c_mul (nth n xs c_zero) (INR N, 0) else c_zero) K =
          if Nat.ltb n K then c_mul (nth n xs c_zero) (INR N, 0) else c_zero).
        { induction K as [| K' IH]; cbn [c_sum]; [reflexivity |].
          rewrite IH.
          destruct (Nat.eqb_spec K' n) as [-> | Hne].
          - replace (Nat.ltb n n) with false by (symmetry; apply Nat.ltb_irrefl).
            replace (Nat.ltb n (S n)) with true by (symmetry; apply Nat.ltb_lt; lia).
            destruct (c_mul (nth n xs c_zero) (INR N, 0)); unfold c_add, c_zero; cbn [fst snd]; f_equal; ring.
          - destruct (Nat.ltb_spec n K'); destruct (Nat.ltb_spec n (S K')); try lia;
              destruct (c_mul (nth n xs c_zero) (INR N, 0)); unfold c_add, c_zero; cbn [fst snd]; f_equal; ring. }
        rewrite Hdelta, (proj2 (Nat.ltb_lt n N) Hn), c_mul_comm; reflexivity. }
  rewrite Hinner; destruct (nth n xs c_zero) as [a b].
  unfold c_scale, c_mul; cbn [fst snd]; f_equal; field; exact HNR.
Qed.

Theorem dft_parseval_exact :
  forall (N : nat) (xs : list C),
    (1 <= N)%nat ->
    length xs = N ->
    Rsum_nat (fun k => c_norm2 (dft_bin N xs k)) N =
    INR N * Rsum_nat (fun n => c_norm2 (nth n xs c_zero)) N.
Proof.
  intros N xs HN Hlen.
  assert (Hre_sum : forall f K, fst (c_sum f K) = Rsum_nat (fun k => fst (f k)) K)
    by (intros f K; exact (proj1 (c_sum_components f K))).
  assert (Hlhs :
    c_sum (fun k => c_mul (dft_bin N xs k) (c_conj (dft_bin N xs k))) N =
    (INR N * Rsum_nat (fun n => c_norm2 (nth n xs c_zero)) N, 0)).
  { transitivity (c_sum (fun n =>
      c_mul (nth n xs c_zero) (c_mul (INR N, 0) (c_conj (nth n xs c_zero)))) N).
    - transitivity (c_sum (fun k => c_sum (fun n =>
        c_mul (c_mul (nth n xs c_zero) (omega N (Z.of_nat (k * n))))
              (c_conj (dft_bin N xs k))) N) N).
      + apply c_sum_ext; intros k _; unfold dft_bin; rewrite <- c_sum_mul_r; reflexivity.
      + rewrite c_sum_swap.
        apply c_sum_ext; intros n Hn.
        rewrite c_sum_ext with (g := fun k =>
          c_mul (nth n xs c_zero)
                (c_conj (c_mul (dft_bin N xs k) (omega N (- Z.of_nat (k * n))%Z)))).
        * rewrite c_sum_mul_l, <- c_sum_conj.
          assert (Hinv := dft_inverse_exact N xs n HN Hlen Hn).
          unfold idft_bin in Hinv.
          assert (HNR : INR N <> 0) by (apply not_0_INR; lia).
          assert (Hraw : c_sum (fun k => c_mul (nth k (dft xs) c_zero) (omega N (- Z.of_nat (k * n))%Z)) N =
                         c_mul (INR N, 0) (nth n xs c_zero)).
          { rewrite <- Hinv; destruct (c_sum _ N); unfold c_scale, c_mul; cbn [fst snd];
              f_equal; field; exact HNR. }
          rewrite (c_sum_ext (fun k => c_mul (dft_bin N xs k) (omega N (- Z.of_nat (k * n))%Z))
                             (fun k => c_mul (nth k (dft xs) c_zero) (omega N (- Z.of_nat (k * n))%Z)) N).
          -- rewrite Hraw.
             destruct (nth n xs c_zero); unfold c_conj, c_mul; cbn [fst snd]; f_equal; ring.
          -- intros k Hk; rewrite (nth_dft N xs k Hlen Hk); reflexivity.
        * intros k _.
          rewrite c_mul_assoc. f_equal.
          replace (c_conj (c_mul (dft_bin N xs k) (omega N (- Z.of_nat (k * n))%Z)))
            with (c_mul (c_conj (dft_bin N xs k)) (c_conj (omega N (- Z.of_nat (k * n))%Z)))
            by (destruct (dft_bin N xs k), (omega N (- Z.of_nat (k * n))%Z);
                unfold c_conj, c_mul; cbn [fst snd]; f_equal; ring).
          rewrite omega_conj, Z.opp_involutive, c_mul_comm; reflexivity.
    - assert (Hpack : forall K,
        c_sum (fun n => c_mul (nth n xs c_zero) (c_mul (INR N, 0) (c_conj (nth n xs c_zero)))) K =
        (INR N * Rsum_nat (fun n => c_norm2 (nth n xs c_zero)) K, 0)).
      { induction K as [| k IH]; cbn [c_sum Rsum_nat].
        - unfold c_zero; cbn [fst snd]; f_equal; ring.
        - rewrite IH.
          assert (Hterm : c_mul (nth k xs c_zero) (c_mul (INR N, 0) (c_conj (nth k xs c_zero))) =
                          (INR N * c_norm2 (nth k xs c_zero), 0)).
          { destruct (nth k xs c_zero); unfold c_mul, c_conj, c_norm2; cbn [fst snd]; f_equal; ring. }
          rewrite Hterm; unfold c_add; cbn [fst snd]; f_equal; ring. }
      exact (Hpack N). }
  apply (f_equal fst) in Hlhs; cbn [fst] in Hlhs.
  rewrite Hre_sum in Hlhs; rewrite <- Hlhs.
  assert (Hre_norm : forall K,
    Rsum_nat (fun k => c_norm2 (dft_bin N xs k)) K =
    Rsum_nat (fun k => fst (c_mul (dft_bin N xs k) (c_conj (dft_bin N xs k)))) K).
  { induction K as [| k IH]; cbn [Rsum_nat]; [reflexivity |].
    rewrite IH, c_mul_conj_self; reflexivity. }
  exact (Hre_norm N).
Qed.

Theorem fft_radix2_parseval :
  forall (L : nat) (xs : list C),
    length xs = Nat.pow 2 L ->
    Rsum_nat (fun k => c_norm2 (nth k (fft_radix2 L xs) c_zero)) (Nat.pow 2 L) =
    INR (Nat.pow 2 L) * Rsum_nat (fun n => c_norm2 (nth n xs c_zero)) (Nat.pow 2 L).
Proof.
  intros L xs Hlen.
  set (N := Nat.pow 2 L) in *.
  assert (HN : (1 <= N)%nat) by (unfold N; clear; induction L; cbn [Nat.pow]; lia).
  rewrite (fft_radix2_eq_dft L xs Hlen).
  rewrite <- (dft_parseval_exact N xs HN Hlen).
  assert (Hext : forall K,
    (K <= N)%nat ->
    Rsum_nat (fun k => c_norm2 (nth k (dft xs) c_zero)) K =
    Rsum_nat (fun k => c_norm2 (dft_bin N xs k)) K).
  { induction K as [| k IH]; intro HK; cbn [Rsum_nat]; [reflexivity |].
    rewrite (IH ltac:(lia)); f_equal; f_equal.
    rewrite (nth_dft N xs k Hlen ltac:(lia)); reflexivity. }
  exact (Hext N (le_n N)).
Qed.

(** ========================================================================= *)
(** 3. FFT ON THE WAVY PLANE, TWISTED PRIMES & DIRICHLET GAUSS SUMS           *)
(** ========================================================================= *)

Theorem dft_harmonic_mode_spike :
  forall (N j k : nat) (A : C),
    (1 <= N)%nat -> (j < N)%nat -> (k < N)%nat ->
    let xs := map (fun n => c_mul A (omega N (- Z.of_nat (j * n))%Z)) (seq 0 N) in
    dft_bin N xs k = if Nat.eqb k j then c_scale (INR N) A else c_zero.
Proof.
  intros N j k A HN Hj Hk xs.
  unfold dft_bin.
  rewrite c_sum_ext with (g := fun n => c_mul A (omega N ((Z.of_nat k - Z.of_nat j) * Z.of_nat n)%Z)).
  - rewrite c_sum_mul_l.
    destruct (Nat.eqb_spec k j) as [-> | Hne].
    + rewrite (c_sum_ext _ (fun _ => omega N 0%Z) N) by (intros n _; f_equal; lia).
      rewrite (proj1 (root_of_unity_orthogonality N HN)).
      destruct A; unfold c_mul, c_scale; cbn [fst snd]; f_equal; ring.
    + rewrite (proj2 (root_of_unity_orthogonality N HN) (Z.of_nat k - Z.of_nat j)%Z
                (omega_ne_one_diff N k j Hk Hj Hne)).
      destruct A; unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring.
  - intros n Hn.
    unfold xs; rewrite nth_map_seq by exact Hn.
    rewrite c_mul_assoc, omega_add by exact HN.
    f_equal; f_equal; lia.
Qed.

Lemma c_abs_sq : forall z, c_abs z * c_abs z = c_norm2 z.
Proof.
  intro z; unfold c_abs; apply sqrt_sqrt; apply c_norm2_nonneg.
Qed.

(** Along any horizontal slice [sigma + i*n*dt] of the wavy plane, twisting
    prime [p] by ANY unramified Dirichlet character [chi(p)] leaves the full
    radix-2 FFT power spectrum energy invariant at [N^2 * p^(-2*sigma)]. *)
Theorem fft_wavy_plane_prime_power_invariant :
  forall (L M : nat) (chi : nat -> cyl_val) (p : nat) (r th sg dt : R),
    is_dirichlet_cyl M chi ->
    is_prime_nat p ->
    chi p = cyl_finite r th ->
    let N := Nat.pow 2 L in
    let xs_untwisted := map (fun n => nat_cpow_neg p (sg, INR n * dt)) (seq 0 N) in
    let xs_twisted   := map (fun n => c_mul (cyl_decode (chi p))
                                            (nat_cpow_neg p (sg, INR n * dt))) (seq 0 N) in
    Rsum_nat (fun k => c_norm2 (nth k (fft_radix2 L xs_twisted) c_zero)) N =
      INR N * INR N * exp (- 2 * sg * ln (INR p)) /\
    Rsum_nat (fun k => c_norm2 (nth k (fft_radix2 L xs_twisted) c_zero)) N =
      Rsum_nat (fun k => c_norm2 (nth k (fft_radix2 L xs_untwisted) c_zero)) N.
Proof.
  intros L M chi p r th sg dt Hchi Hp Hcp N xs_untwisted xs_twisted.
  assert (Hlu : length xs_untwisted = N) by (unfold xs_untwisted; rewrite length_map, length_seq; reflexivity).
  assert (Hlt : length xs_twisted = N) by (unfold xs_twisted; rewrite length_map, length_seq; reflexivity).
  assert (Hsum_val : forall (f : nat -> C),
    (forall n, (n < N)%nat -> c_norm2 (f n) = exp (- 2 * sg * ln (INR p))) ->
    Rsum_nat (fun n => c_norm2 (f n)) N = INR N * exp (- 2 * sg * ln (INR p))).
  { intros f Hf.
    assert (Hgen : forall K, (K <= N)%nat ->
      Rsum_nat (fun n => c_norm2 (f n)) K = INR K * exp (- 2 * sg * ln (INR p))).
    { induction K as [| k IH]; intro HK; cbn [Rsum_nat]; [cbn [INR]; ring |].
      rewrite (IH ltac:(lia)), (Hf k ltac:(lia)), S_INR; ring. }
    exact (Hgen N (le_n N)). }
  assert (Htw_e : Rsum_nat (fun k => c_norm2 (nth k (fft_radix2 L xs_twisted) c_zero)) N =
                  INR N * INR N * exp (- 2 * sg * ln (INR p))).
  { unfold N; rewrite (fft_radix2_parseval L xs_twisted Hlt); fold N.
    rewrite Hsum_val.
    - ring.
    - intros n Hn; unfold xs_twisted.
      rewrite nth_map_seq by exact Hn.
      pose proof (char_phase_absorption_exact M chi p (sg, INR n * dt) Hchi Hp) as Habs.
      rewrite Hcp in Habs; destruct Habs as [_ [_ [_ [Hmul [_ _]]]]].
      rewrite Hcp, Hmul, <- c_abs_sq, nat_cpow_neg_abs; cbn [fst].
      rewrite <- exp_plus; f_equal; ring. }
  assert (Hun_e : Rsum_nat (fun k => c_norm2 (nth k (fft_radix2 L xs_untwisted) c_zero)) N =
                  INR N * INR N * exp (- 2 * sg * ln (INR p))).
  { unfold N; rewrite (fft_radix2_parseval L xs_untwisted Hlu); fold N.
    rewrite Hsum_val.
    - ring.
    - intros n Hn; unfold xs_untwisted.
      rewrite nth_map_seq by exact Hn.
      rewrite <- c_abs_sq, nat_cpow_neg_abs; cbn [fst].
      rewrite <- exp_plus; f_equal; ring. }
  split; [exact Htw_e | lra].
Qed.

(** Dirichlet Gauss sums are literally the DFT of [chi], obeying exact Parseval
    and the universal [M^2] spectral energy cap. *)
Definition dirichlet_gauss_sum (M : nat) (chi : nat -> cyl_val) (k : nat) : C :=
  dft_bin M (map (fun a => cyl_decode (chi a)) (seq 0 M)) k.

Theorem dirichlet_gauss_sum_fft_parseval :
  forall (M : nat) (chi : nat -> cyl_val),
    is_dirichlet_cyl M chi ->
    Rsum_nat (fun k => c_norm2 (dirichlet_gauss_sum M chi k)) M =
      INR M * Rsum_nat (fun a => c_norm2 (cyl_decode (chi a))) M /\
    Rsum_nat (fun k => c_norm2 (dirichlet_gauss_sum M chi k)) M <=
      INR M * INR M.
Proof.
  intros M chi Hchi.
  pose proof (dchi_mod_pos M chi Hchi) as HM.
  set (xs := map (fun a => cyl_decode (chi a)) (seq 0 M)).
  assert (Hlen : length xs = M) by (unfold xs; rewrite length_map, length_seq; reflexivity).
  assert (Hpars : Rsum_nat (fun k => c_norm2 (dirichlet_gauss_sum M chi k)) M =
                  INR M * Rsum_nat (fun a => c_norm2 (cyl_decode (chi a))) M).
  { unfold dirichlet_gauss_sum; fold xs.
    rewrite (dft_parseval_exact M xs HM Hlen).
    f_equal.
    assert (Hext : forall K, (K <= M)%nat ->
      Rsum_nat (fun n => c_norm2 (nth n xs c_zero)) K =
      Rsum_nat (fun a => c_norm2 (cyl_decode (chi a))) K).
    { induction K as [| k IH]; intro HK; cbn [Rsum_nat]; [reflexivity |].
      rewrite (IH ltac:(lia)); f_equal; f_equal; unfold xs.
      rewrite nth_map_seq by lia; reflexivity. }
    exact (Hext M (le_n M)). }
  split; [exact Hpars |].
  rewrite Hpars.
  assert (Hbd : forall K, Rsum_nat (fun a => c_norm2 (cyl_decode (chi a))) K <= INR K).
  { induction K as [| k IH]; cbn [Rsum_nat]; [cbn [INR]; lra |].
    rewrite S_INR.
    pose proof (cyl_unit_or_zero_abs_le_1 (chi k) (dchi_unit _ _ Hchi k)) as Ha.
    pose proof (c_abs_nonneg (cyl_decode (chi k))) as Hnn.
    rewrite <- c_abs_sq; nra. }
  apply Rmult_le_compat_l; [apply pos_INR | exact (Hbd M)].
Qed.
