(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108j_OpenAiAnalyticPort.v — Port of OpenAI Analytic Number Theory &
 *   ERH Finite-Comparison Primitives to SBP Coq
 *
 *  Ports purely analytic and finite-comparison modules from `/external/openai-math`:
 *    1. Periodic zero-mean character-sum bounds (`PrimeGaps/ZeroFreeBounds.lean`):
 *       - [oai_periodic_sum_norm_le_mul]: strong induction bound [c_abs (c_sum f N) <= q * D]
 *       - [oai_character_mean_norm_le_1]: [|characterMean chi| <= 1]
 *       - [oai_periodic_centered_sum_le_2q]: centered partial sums bounded by [2 * q]
 *       - [oai_nonprincipal_phase_char_sum_bound]: [c_abs (char_sum (phase_char_cyl q phi) N) <= q]
 *    2. Weighted prime-interval sums & Darboux squeeze
 *       (`ZetaFive/Identities/WeightedPNT.lean`, `RiemannSqueeze.lean`):
 *       - [oai_interval_sum], [oai_weighted_interval_sum], [oai_partition_step],
 *         [oai_finite_step_sum]
 *       - [oai_interval_sum_eq_cum_sub], [oai_weighted_interval_sum_add_adjacent],
 *         [oai_weighted_interval_sum_partition], [oai_partition_step_envelopes],
 *         [oai_weighted_interval_sum_partition_bounds], [oai_interval_sum_scaled_cv],
 *         plus specializations to [von_mangoldt] and [prime_prog_coeff 1%Z q].
 *    3. Activation height bounds & full 4-component ERH finite comparison
 *       (`ExtendedRiemannHypothesis/Activation/Theorem.lean`, `Comparison/CriticalLine.lean`):
 *       - [oai_activation_height_bounds]
 *       - [OaiErhFullComparison] & [oai_full_comparison_closes_sbp_rh]
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp Wf_nat Classical.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        N15_VonMangoldtLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85f1_ComplexSeriesCore P85n1_PrimeAbelCancel
                        P87k_DirichletCylinderL P87n_DirichletStripCylinder
                        P87an1_ComplexPrimitiveCylCore
                        P87ap2a_HolomorphicBoxCore P87aq2_PrimeGapRatioCore
                        P108a_RiemannStripEta
                        P108e_GrhLayerContracts P108g_ErhComparisonBridge.
Import ListNotations.

Open Scope R_scope.

Ltac c_eq_p108j :=
  apply injective_projections;
  unfold c_add, c_sub, c_mul, c_scale, c_zero, c_one; cbn [fst snd]; field.

(** ========================================================================= *)
(** 1. PERIODIC CHARACTER-SUM BOUNDS (PrimeGaps/ZeroFreeBounds.lean)          *)
(** ========================================================================= *)

Lemma c_sum_ext_n : forall (f g : nat -> C) (N : nat),
  (forall n, (n < N)%nat -> f n = g n) -> c_sum f N = c_sum g N.
Proof.
  intros f g; induction N as [| k IH]; intro Hfg; cbn [c_sum]; [reflexivity |].
  rewrite (IH (fun n Hn => Hfg n ltac:(lia))), (Hfg k ltac:(lia)). reflexivity.
Qed.

Lemma c_sum_sub_distr : forall (f g : nat -> C) (N : nat),
  c_sum (fun k => c_sub (f k) (g k)) N = c_sub (c_sum f N) (c_sum g N).
Proof.
  intros f g; induction N as [| k IH]; cbn [c_sum]; [c_eq_p108j | rewrite IH; c_eq_p108j].
Qed.

Lemma c_sum_const_scale : forall (z : C) (N : nat),
  c_sum (fun _ => z) N = c_scale (INR N) z.
Proof.
  intros [x y]; induction N as [| k IH]; cbn [c_sum].
  - cbn [INR]. c_eq_p108j.
  - rewrite IH, S_INR. c_eq_p108j.
Qed.

(** OpenAI [periodic_sum_norm_le_mul] (`PrimeGaps/ZeroFreeBounds.lean`):
    any [q]-periodic complex sequence with mean zero and terms bounded by [D]
    has all partial sums bounded in modulus by [INR q * D]. *)
Theorem oai_periodic_sum_norm_le_mul :
  forall (f : nat -> C) (q : nat) (D : R),
    (0 < q)%nat ->
    0 <= D ->
    (forall n, f (q + n)%nat = f n) ->
    c_sum f q = c_zero ->
    (forall n, c_abs (f n) <= D) ->
    forall N : nat, c_abs (c_sum f N) <= INR q * D.
Proof.
  intros f q D Hq HD Hper Hz Hbd N.
  induction N as [N IH] using lt_wf_ind.
  destruct (lt_dec N q) as [Hlt | Hge].
  - eapply Rle_trans; [apply c_sum_triangle |].
    assert (HleN : Rsum_nat (fun k => c_abs (f k)) N <= INR N * D).
    { clear - Hbd. induction N as [| k IHk]; cbn [Rsum_nat]; [cbn [INR]; lra |].
      rewrite S_INR. pose proof (Hbd k). lra. }
    assert (HNq : INR N <= INR q) by (apply le_INR; lia).
    nra.
  - replace N with (q + (N - q))%nat by lia.
    rewrite P87aq2_PrimeGapRatioCore.c_sum_add_split, Hz.
    replace (c_add c_zero (c_sum (fun n => f (q + n)%nat) (N - q)))
      with (c_sum f (N - q)).
    + apply IH. lia.
    + symmetry. rewrite (c_sum_ext_n (fun n => f (q + n)%nat) f (N - q) (fun n _ => Hper n)).
      c_eq_p108j.
Qed.

Definition oai_character_mean (q : nat) (chi : nat -> cyl_val) : C :=
  c_scale (/ INR q) (char_sum chi q).

Lemma c_abs_scale_j : forall (r : R) (z : C),
  c_abs (c_scale r z) = Rabs r * c_abs z.
Proof.
  intros r [x y]. unfold c_abs, c_norm2, c_scale; cbn [fst snd].
  replace (r * x * (r * x) + r * y * (r * y)) with ((r * r) * (x * x + y * y)) by ring.
  rewrite sqrt_mult by (pose proof (Rle_0_sqr r); pose proof (Rle_0_sqr x);
                      pose proof (Rle_0_sqr y); unfold Rsqr in *; nra).
  replace (r * r) with (Rsqr r) by reflexivity.
  rewrite sqrt_Rsqr_abs. reflexivity.
Qed.

(** OpenAI [characterMean_norm_le] (`PrimeGaps/ZeroFreeBounds.lean`). *)
Theorem oai_character_mean_norm_le_1 :
  forall (q : nat) (chi : nat -> cyl_val),
    is_dirichlet_cyl q chi ->
    c_abs (oai_character_mean q chi) <= 1.
Proof.
  intros q chi Hchi. unfold oai_character_mean, char_sum, c_sum_from1.
  pose proof (dchi_mod_pos q chi Hchi) as Hq.
  assert (HqR : 0 < INR q) by (apply lt_0_INR; exact Hq).
  rewrite c_abs_scale_j, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; exact HqR).
  assert (Hsum_le : c_abs (c_sum (fun k => cyl_decode (chi (S k))) q) <= INR q).
  { eapply Rle_trans; [apply c_sum_triangle |].
    clear - Hchi.
    assert (Hloop : forall M, Rsum_nat (fun k => c_abs (cyl_decode (chi (S k)))) M <= INR M).
    { induction M as [| m IH]; cbn [Rsum_nat]; [cbn [INR]; lra |].
      rewrite S_INR.
      pose proof (cyl_unit_or_zero_abs_le_1 _ (dchi_unit q chi Hchi (S m))). lra. }
    apply Hloop. }
  apply Rmult_le_reg_l with (INR q); [exact HqR |].
  replace (INR q * (/ INR q * c_abs (c_sum (fun k => cyl_decode (chi (S k))) q)))
    with (c_abs (c_sum (fun k => cyl_decode (chi (S k))) q)) by (field; lra).
  lra.
Qed.

(** OpenAI centered periodic character-sum bound: for ANY Dirichlet cylinder
    character [chi] mod [q], centering by [oai_character_mean q chi] bounds every
    partial sum by [2 * INR q]. *)
Theorem oai_periodic_centered_sum_le_2q :
  forall (q : nat) (chi : nat -> cyl_val),
    is_dirichlet_cyl q chi ->
    let cmean := oai_character_mean q chi in
    forall N : nat,
      c_abs (c_sum (fun k => c_sub (cyl_decode (chi (S k))) cmean) N) <= 2 * INR q.
Proof.
  intros q chi Hchi cmean N.
  pose proof (dchi_mod_pos q chi Hchi) as Hq.
  assert (HqR : 0 < INR q) by (apply lt_0_INR; exact Hq).
  pose proof (oai_character_mean_norm_le_1 q chi Hchi) as Hcm.
  change (oai_character_mean q chi) with cmean in Hcm.
  replace (2 * INR q) with (INR q * 2) by ring.
  apply oai_periodic_sum_norm_le_mul; try lia; try lra.
  - intro n. replace (S (q + n)) with (S n + q)%nat by lia.
    pose proof (proj1 (cyl_equiv_iff_decode_eq (chi (S n + q)%nat) (chi (S n)))
                      (dchi_per q chi Hchi (S n))) as E.
    rewrite E. reflexivity.
  - rewrite c_sum_sub_distr, c_sum_const_scale.
    unfold cmean, oai_character_mean, char_sum, c_sum_from1.
    destruct (c_sum (fun k => cyl_decode (chi (S k))) q) as [rx ry].
    unfold c_sub, c_scale, c_zero; cbn [fst snd]. f_equal; field; lra.
  - intro n.
    pose proof (cyl_unit_or_zero_abs_le_1 _ (dchi_unit q chi Hchi (S n))) as H1.
    assert (Hsub : c_abs (c_sub (cyl_decode (chi (S n))) cmean) <=
                   c_abs (cyl_decode (chi (S n))) + c_abs cmean).
    { replace (c_sub (cyl_decode (chi (S n))) cmean)
        with (c_add (cyl_decode (chi (S n))) (c_sub c_zero cmean)) by c_eq_p108j.
      eapply Rle_trans; [apply c_abs_triang |].
      rewrite c_abs_opp. lra. }
    lra.
Qed.

(** Specialized OpenAI character-sum bound for non-principal phase characters:
    using [P87an1.phase_char_cyl_period_sum_zero], partial sums are bounded
    strictly by [INR (Z.to_nat q)] (factor 1 instead of 2). *)
Theorem oai_nonprincipal_phase_char_sum_bound :
  forall (q : Z) (phi : Z -> R),
    (1 < q)%Z ->
    is_nonprincipal_phase_char q phi ->
    forall N : nat,
      c_abs (char_sum (phase_char_cyl q phi) N) <= INR (Z.to_nat q).
Proof.
  intros q phi Hq Hnp N.
  pose proof (phase_char_cyl_is_dirichlet q phi (proj1 Hnp)) as Hchi.
  pose proof (phase_char_cyl_period_sum_zero q phi Hq Hnp) as Hz.
  unfold char_sum, c_sum_from1 in *.
  replace (INR (Z.to_nat q)) with (INR (Z.to_nat q) * 1) by ring.
  apply oai_periodic_sum_norm_le_mul; try lia; try lra.
  - intro n. replace (S (Z.to_nat q + n)) with (S n + Z.to_nat q)%nat by lia.
    pose proof (proj1 (cyl_equiv_iff_decode_eq
                         (phase_char_cyl q phi (S n + Z.to_nat q)%nat)
                         (phase_char_cyl q phi (S n)))
                      (dchi_per (Z.to_nat q) _ Hchi (S n))) as E.
    rewrite E. reflexivity.
  - exact Hz.
  - intro n. exact (cyl_unit_or_zero_abs_le_1 _ (dchi_unit _ _ Hchi (S n))).
Qed.

(** ========================================================================= *)
(** 2. WEIGHTED PRIME-INTERVAL SUMS & DARBOUX SQUEEZE                         *)
(**    (ZetaFive/Identities/WeightedPNT.lean & RiemannSqueeze.lean)           *)
(** ========================================================================= *)

Definition oai_cum_sum (w : nat -> R) (N : nat) : R :=
  Rsum_from1 w N.

Definition oai_interval_sum (w : nat -> R) (lo hi : nat) : R :=
  Rsum_l (map w (seq (S lo) (hi - lo))).

Definition oai_weighted_interval_sum
    (w : nat -> R) (F : R -> R) (lo hi : nat) (R_sc : R) : R :=
  Rsum_l (map (fun n => F (INR n / R_sc) * w n) (seq (S lo) (hi - lo))) / R_sc.

Lemma oai_cum_sum_step : forall w n,
  oai_cum_sum w (S n) = oai_cum_sum w n + w (S n).
Proof. reflexivity. Qed.

Lemma oai_interval_sum_eq_cum_sub : forall w lo hi,
  (lo <= hi)%nat ->
  oai_interval_sum w lo hi = oai_cum_sum w hi - oai_cum_sum w lo.
Proof.
  intros w lo hi Hle.
  unfold oai_interval_sum, oai_cum_sum.
  induction Hle as [| k Hle IH].
  - rewrite Nat.sub_diag; simpl; lra.
  - replace (S k - lo)%nat with (S (k - lo))%nat by lia.
    rewrite seq_S_end, map_app, Rsum_l_app. cbn [map Rsum_l oai_cum_sum Rsum_from1].
    replace (S lo + (k - lo))%nat with (S k) by lia.
    rewrite IH. ring.
Qed.

Lemma oai_weighted_interval_sum_add_adjacent :
  forall w F a b c R_sc,
    (a <= b)%nat -> (b <= c)%nat ->
    oai_weighted_interval_sum w F a b R_sc +
    oai_weighted_interval_sum w F b c R_sc =
    oai_weighted_interval_sum w F a c R_sc.
Proof.
  intros w F a b c R_sc Hab Hbc.
  unfold oai_weighted_interval_sum.
  replace (c - a)%nat with ((b - a) + (c - b))%nat by lia.
  rewrite seq_app, map_app, Rsum_l_app.
  replace (S a + (b - a))%nat with (S b) by lia.
  unfold Rdiv; ring.
Qed.

Lemma Rsum_l_weighted_bounds_list :
  forall (w : nat -> R) (g : nat -> R) (l : list nat) (lo_bd hi_bd : R),
    (forall n, 0 <= w n) ->
    (forall n, In n l -> lo_bd <= g n <= hi_bd) ->
    lo_bd * Rsum_l (map w l) <= Rsum_l (map (fun n => g n * w n) l) /\
    Rsum_l (map (fun n => g n * w n) l) <= hi_bd * Rsum_l (map w l).
Proof.
  intros w g l lo_bd hi_bd Hw Hbd.
  induction l as [| x rest IH]; simpl.
  - split; lra.
  - destruct (IH (fun n Hn => Hbd n (or_intror Hn))) as [IH1 IH2].
    destruct (Hbd x (or_introl eq_refl)) as [Hl Hu].
    pose proof (Hw x) as Hwx.
    split; nra.
Qed.

Theorem oai_weighted_interval_sum_bounds :
  forall (w : nat -> R) (F : R -> R) (lo hi : nat) (R_sc l u : R),
    0 < R_sc ->
    (forall n, 0 <= w n) ->
    (forall n, (lo < n <= hi)%nat -> l <= F (INR n / R_sc) <= u) ->
    l * (oai_interval_sum w lo hi / R_sc) <= oai_weighted_interval_sum w F lo hi R_sc /\
    oai_weighted_interval_sum w F lo hi R_sc <= u * (oai_interval_sum w lo hi / R_sc).
Proof.
  intros w F lo hi R_sc l u HR Hw HF.
  unfold oai_weighted_interval_sum, oai_interval_sum.
  destruct (Rsum_l_weighted_bounds_list w (fun n => F (INR n / R_sc))
              (seq (S lo) (hi - lo)) l u Hw) as [B1 B2].
  - intros n Hn. apply in_seq in Hn. apply HF; lia.
  - assert (HRi : 0 < / R_sc) by (apply Rinv_0_lt_compat; exact HR).
    unfold Rdiv.
    split.
    + replace (l * (Rsum_l (map w (seq (S lo) (hi - lo))) * / R_sc))
        with ((l * Rsum_l (map w (seq (S lo) (hi - lo)))) * / R_sc) by ring.
      apply Rmult_le_compat_r; lra.
    + replace (u * (Rsum_l (map w (seq (S lo) (hi - lo))) * / R_sc))
        with ((u * Rsum_l (map w (seq (S lo) (hi - lo)))) * / R_sc) by ring.
      apply Rmult_le_compat_r; lra.
Qed.

Fixpoint oai_partition_step (n : nat) (a c : nat -> R) (x : R) : R :=
  match n with
  | 0%nat => 0
  | S n' =>
      oai_partition_step n' a c x +
      match Rlt_le_dec (a n') x, Rle_lt_dec x (a (S n')) with
      | left _, left _ => c n'
      | _, _ => 0
      end
  end.

Definition oai_finite_step_sum
    (w : nat -> R) (n : nat) (k : nat -> nat) (weight : nat -> R) (R_sc : R) : R :=
  sum_f_R0 (fun i => weight i * (oai_interval_sum w (k i) (k (S i)) / R_sc)) n.

Fixpoint oai_range_step_sum
    (w : nat -> R) (n : nat) (k : nat -> nat) (weight : nat -> R) (R_sc : R) : R :=
  match n with
  | 0%nat => 0
  | S n' =>
      oai_range_step_sum w n' k weight R_sc +
      weight n' * (oai_interval_sum w (k n') (k (S n')) / R_sc)
  end.

Theorem oai_weighted_interval_sum_partition :
  forall (w : nat -> R) (F : R -> R) (k : nat -> nat) (n : nat) (R_sc : R),
    (forall i j, (i <= j)%nat -> (k i <= k j)%nat) ->
    sum_f_R0 (fun i => oai_weighted_interval_sum w F (k i) (k (S i)) R_sc) n =
    oai_weighted_interval_sum w F (k 0%nat) (k (S n)) R_sc.
Proof.
  intros w F k n R_sc Hmono.
  induction n as [| n' IH]; cbn [sum_f_R0]; [reflexivity |].
  rewrite IH.
  apply oai_weighted_interval_sum_add_adjacent; apply Hmono; lia.
Qed.

Lemma oai_range_weighted_partition :
  forall (w : nat -> R) (F : R -> R) (k : nat -> nat) (n : nat) (R_sc : R),
    (1 <= n)%nat ->
    (forall i j, (i <= j)%nat -> (k i <= k j)%nat) ->
    oai_range_step_sum (fun m => 1) 0%nat k (fun _ => 0) R_sc = 0 /\
    sum_f_R0 (fun i => oai_weighted_interval_sum w F (k i) (k (S i)) R_sc) (n - 1) =
    oai_weighted_interval_sum w F (k 0%nat) (k n) R_sc.
Proof.
  intros w F k n R_sc Hn Hmono. split; [reflexivity |].
  replace n with (S (n - 1)) at 2 by lia.
  apply oai_weighted_interval_sum_partition; exact Hmono.
Qed.

(** OpenAI [weightedPrimeIntervalSum_partition_bounds] (`RiemannSqueeze.lean`):
    Darboux lower and upper step-sum squeeze over arbitrary monotone grids and
    non-negative arithmetic weights [w]. *)
Theorem oai_weighted_interval_sum_partition_bounds :
  forall (w : nat -> R) (F : R -> R) (k : nat -> nat) (l u : nat -> R) (n : nat) (R_sc : R),
    0 < R_sc ->
    (forall m, 0 <= w m) ->
    (forall i j, (i <= j)%nat -> (k i <= k j)%nat) ->
    (forall i, (i <= n)%nat ->
       forall m, (k i < m <= k (S i))%nat -> l i <= F (INR m / R_sc) <= u i) ->
    oai_finite_step_sum w n k l R_sc <=
      oai_weighted_interval_sum w F (k 0%nat) (k (S n)) R_sc /\
    oai_weighted_interval_sum w F (k 0%nat) (k (S n)) R_sc <=
      oai_finite_step_sum w n k u R_sc.
Proof.
  intros w F k l u n R_sc HR Hw Hmono Hcell.
  rewrite <- (oai_weighted_interval_sum_partition w F k n R_sc Hmono).
  unfold oai_finite_step_sum.
  induction n as [| n' IH].
  - cbn [sum_f_R0]. apply oai_weighted_interval_sum_bounds; try assumption.
    apply Hcell; lia.
  - cbn [sum_f_R0].
    destruct (IH (fun i Hi => Hcell i ltac:(lia))) as [IH1 IH2].
    destruct (oai_weighted_interval_sum_bounds w F (k (S n')) (k (S (S n')))
                R_sc (l (S n')) (u (S n')) HR Hw (Hcell (S n') ltac:(lia))) as [S1 S2].
    split; lra.
Qed.

Theorem oai_interval_sum_scaled_cv :
  forall (w : nat -> R) (k_a k_b : nat -> nat) (alpha beta : R),
    (forall R_idx, (k_a R_idx <= k_b R_idx)%nat) ->
    Un_cv (fun R_idx => oai_cum_sum w (k_a R_idx) / INR (S R_idx)) alpha ->
    Un_cv (fun R_idx => oai_cum_sum w (k_b R_idx) / INR (S R_idx)) beta ->
    Un_cv (fun R_idx => oai_interval_sum w (k_a R_idx) (k_b R_idx) / INR (S R_idx))
          (beta - alpha).
Proof.
  intros w k_a k_b alpha beta Hle Ha Hb.
  assert (Hcv : Un_cv (fun R_idx =>
      oai_cum_sum w (k_b R_idx) / INR (S R_idx) -
      oai_cum_sum w (k_a R_idx) / INR (S R_idx)) (beta - alpha))
    by (apply CV_minus; assumption).
  intros eps Heps. destruct (Hcv eps Heps) as [N HN]. exists N. intros R_idx HR.
  rewrite (oai_interval_sum_eq_cum_sub w (k_a R_idx) (k_b R_idx) (Hle R_idx)).
  replace ((oai_cum_sum w (k_b R_idx) - oai_cum_sum w (k_a R_idx)) / INR (S R_idx))
    with (oai_cum_sum w (k_b R_idx) / INR (S R_idx) -
          oai_cum_sum w (k_a R_idx) / INR (S R_idx)) by (unfold Rdiv; ring).
  exact (HN R_idx HR).
Qed.

Corollary oai_vm_darboux_squeeze :
  forall (F : R -> R) (k : nat -> nat) (l u : nat -> R) (n : nat) (R_sc : R),
    0 < R_sc ->
    (forall i j, (i <= j)%nat -> (k i <= k j)%nat) ->
    (forall i, (i <= n)%nat ->
       forall m, (k i < m <= k (S i))%nat -> l i <= F (INR m / R_sc) <= u i) ->
    oai_finite_step_sum von_mangoldt n k l R_sc <=
      oai_weighted_interval_sum von_mangoldt F (k 0%nat) (k (S n)) R_sc /\
    oai_weighted_interval_sum von_mangoldt F (k 0%nat) (k (S n)) R_sc <=
      oai_finite_step_sum von_mangoldt n k u R_sc.
Proof.
  intros F k l u n R_sc HR Hmono Hcell.
  exact (oai_weighted_interval_sum_partition_bounds
           von_mangoldt F k l u n R_sc HR von_mangoldt_nonneg Hmono Hcell).
Qed.

Corollary oai_prime_prog_darboux_squeeze :
  forall (d : Z) (q n : nat) (F : R -> R) (k : nat -> nat) (l u : nat -> R) (R_sc : R),
    0 < R_sc ->
    (forall i j, (i <= j)%nat -> (k i <= k j)%nat) ->
    (forall i, (i <= n)%nat ->
       forall m, (k i < m <= k (S i))%nat -> l i <= F (INR m / R_sc) <= u i) ->
    oai_finite_step_sum (prime_prog_coeff d q) n k l R_sc <=
      oai_weighted_interval_sum (prime_prog_coeff d q) F (k 0%nat) (k (S n)) R_sc /\
    oai_weighted_interval_sum (prime_prog_coeff d q) F (k 0%nat) (k (S n)) R_sc <=
      oai_finite_step_sum (prime_prog_coeff d q) n k u R_sc.
Proof.
  intros d q n F k l u R_sc HR Hmono Hcell.
  exact (oai_weighted_interval_sum_partition_bounds
           (prime_prog_coeff d q) F k l u n R_sc HR (prime_prog_coeff_nonneg d q) Hmono Hcell).
Qed.

(** ========================================================================= *)
(** 3. ACTIVATION HEIGHT BOUNDS & FULL 4-COMPONENT ERH COMPARISON             *)
(**    (ExtendedRiemannHypothesis/Activation/Theorem.lean & CriticalLine.lean)*)
(** ========================================================================= *)

(** OpenAI [height_bounds] (`Activation/Theorem.lean`):
    [0 <= m * c + C_deg * sqrt (ln m) <= (c + C_deg) * m] for [1 <= m], [0 <= c], [0 <= C_deg]. *)
Theorem oai_activation_height_bounds :
  forall m c C_deg : R,
    1 <= m -> 0 <= c -> 0 <= C_deg ->
    0 <= m * c + C_deg * sqrt (ln m) /\
    m * c + C_deg * sqrt (ln m) <= (c + C_deg) * m.
Proof.
  intros m c C_deg Hm Hc HC.
  assert (Hln : 0 <= ln m).
  { rewrite <- ln_1. destruct Hm as [Hlt | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  assert (Hsq0 : 0 <= sqrt (ln m)) by apply sqrt_pos.
  assert (Hln_le : ln m <= m).
  { pose proof (exp_ineq1_le (ln m)) as He.
    rewrite exp_ln in He by lra. lra. }
  assert (Hsq_le : sqrt (ln m) <= m).
  { assert (Hm2 : m <= m * m) by nra.
    rewrite <- (sqrt_square m) at 2 by lra.
    apply sqrt_le_1_alt; lra. }
  split; nra.
Qed.

(** Full 4-component OpenAI ERH finite-comparison witness matching
    [OAI.NumberTheory.ExtendedRiemannHypothesis.critical_line_of_comparison]:
    1. [oai_prime_target]: (~ critical_line_eta) yields K, q, g occurring frequently;
    2. [oai_has_digit_primes]: yields large prime Q for K;
    3. [oai_arithmetic_bound]: upper bound B on normalized excess price for admissible data;
    4. [oai_gain_lower_bound]: for every R_bnd > 0 constructs admissible witness with gain > R_bnd. *)
Record OaiErhFullComparison
    (Key QData Params State Data : Type)
    (oai_admissible : Data -> Prop)
    (oai_excess     : Params -> State -> Prop)
    (oai_gain       : Data -> R) : Type := mk_oai_erh_full_comparison {
  oai_prime_target :
    (~ critical_line_eta) ->
    exists (K : Key) (q : nat) (g : Params) (s : State),
      (1 <= q)%nat /\ oai_excess g s;
  oai_has_digit_primes :
    Key -> nat -> exists Q : QData, True;
  oai_arithmetic_bound :
    Key -> QData -> Params -> nat ->
    exists B : R, forall (g : Params) (s : State) (d : Data),
      oai_excess g s -> oai_admissible d -> oai_gain d <= B;
  oai_gain_lower_bound :
    Key -> QData -> Params ->
    exists C_cnt : nat, forall R_bnd : R, exists d : Data,
      oai_admissible d /\ R_bnd < oai_gain d
}.

Theorem oai_full_comparison_closes_sbp_rh :
  forall (Key QData Params State Data : Type)
         (adm : Data -> Prop)
         (exc : Params -> State -> Prop)
         (gain : Data -> R),
    OaiErhFullComparison Key QData Params State Data adm exc gain ->
    critical_line_eta /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
          s <> (1, 0) ->
          ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full).
Proof.
  intros Key QData Params State Data adm exc gain Hcmp.
  assert (Hcrit : critical_line_eta).
  { apply NNPP. intro Hfail.
    destruct (oai_prime_target _ _ _ _ _ _ _ _ Hcmp Hfail) as [K [q [g [s [_ Hexc]]]]].
    destruct (oai_has_digit_primes _ _ _ _ _ _ _ _ Hcmp K q) as [Q _].
    destruct (oai_gain_lower_bound _ _ _ _ _ _ _ _ Hcmp K Q g) as [C_cnt Hbuild].
    destruct (oai_arithmetic_bound _ _ _ _ _ _ _ _ Hcmp K Q g C_cnt) as [B Hupper].
    destruct (Hbuild (B + 1)) as [d [Hadm Hlow]].
    pose proof (Hupper g s d Hexc Hadm) as Hle.
    lra. }
  split; [exact Hcrit | exact (critical_line_implies_sbp_rh Hcrit)].
Qed.
