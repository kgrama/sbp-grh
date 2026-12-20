(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N15a_WeightedPntLine.v — Weighted PNT Interval Sums, Partition Step
 *   Envelopes, and Riemann Squeeze Lemmas (L1 von Mangoldt Line Extension).
 *
 *  Ported from OpenAI Lean (`OAI/NumberTheory/ZetaFive/Identities/`
 *  `WeightedPNT.lean`, `WeightedOrder.lean`, `RiemannSqueeze.lean`).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Lia Reals Lra Rseries SeqProp List.
From SBP Require Import N15_VonMangoldtLine N16_RadicalLine.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CHEBYSHEV THETA, PRIME INTERVAL SUMS & WEIGHTED INTERVAL SUMS          *)
(** ========================================================================= *)

Definition chebyshev_theta (N : nat) : R :=
  Rsum_l (map (fun p => if is_prime_spf p then ln (INR p) else 0) (seq 1 N)).

Definition prime_interval_sum (lo hi : nat) : R :=
  Rsum_l (map (fun p => if is_prime_spf p then ln (INR p) else 0) (seq (S lo) (hi - lo))).

Definition weighted_prime_interval_sum (F : R -> R) (lo hi : nat) (R_scale : R) : R :=
  Rsum_l (map (fun p => if is_prime_spf p then F (INR p / R_scale) * ln (INR p) else 0)
              (seq (S lo) (hi - lo))) / R_scale.

Fixpoint Rsum_nat_fn (f : nat -> R) (n : nat) : R :=
  match n with
  | O => 0
  | S k => Rsum_nat_fn f k + f k
  end.

Definition finite_step_prime_sum (n : nat) (a b : nat -> nat) (weight : nat -> R) (R_scale : R) : R :=
  Rsum_nat_fn (fun i => weight i * (prime_interval_sum (a i) (b i) / R_scale)) n.

Definition partition_cell_term (a c : nat -> R) (i : nat) (x : R) : R :=
  if Rlt_dec (a i) x then (if Rle_dec x (a (S i)) then c i else 0) else 0.

Definition partition_step (n : nat) (a c : nat -> R) (x : R) : R :=
  Rsum_nat_fn (fun i => partition_cell_term a c i x) n.

Definition monotone_nat_seq (a : nat -> nat) : Prop :=
  forall i j : nat, (i <= j)%nat -> (a i <= a j)%nat.

Definition monotone_R_seq (a : nat -> R) : Prop :=
  forall i j : nat, (i <= j)%nat -> a i <= a j.

(** ========================================================================= *)
(** 2. LIST-SUM & SEQ HELPERS                                                 *)
(** ========================================================================= *)

Lemma Rsum_l_map_abs_le : forall {A : Type} (f : A -> R) (l : list A),
  Rabs (Rsum_l (map f l)) <= Rsum_l (map (fun x => Rabs (f x)) l).
Proof.
  intros A f l. induction l as [| x xs IH]; simpl; [rewrite Rabs_R0; lra |].
  eapply Rle_trans; [apply Rabs_triang | lra].
Qed.

Lemma Rsum_nat_fn_ext : forall (f g : nat -> R) (n : nat),
  (forall i, (i < n)%nat -> f i = g i) ->
  Rsum_nat_fn f n = Rsum_nat_fn g n.
Proof.
  intros f g n Hext. induction n as [| k IH]; simpl; [reflexivity |].
  rewrite IH, (Hext k ltac:(lia)); [reflexivity | intros i Hi; apply Hext; lia].
Qed.

Lemma Rsum_nat_fn_le : forall (f g : nat -> R) (n : nat),
  (forall i, (i < n)%nat -> f i <= g i) ->
  Rsum_nat_fn f n <= Rsum_nat_fn g n.
Proof.
  intros f g n Hle. induction n as [| k IH]; simpl; [lra |].
  pose proof (IH (fun i Hi => Hle i ltac:(lia))) as Hrec.
  pose proof (Hle k ltac:(lia)) as Hk.
  lra.
Qed.

Lemma Rsum_nat_fn_zero : forall (f : nat -> R) (n : nat),
  (forall i, (i < n)%nat -> f i = 0) ->
  Rsum_nat_fn f n = 0.
Proof.
  intros f n Hz. induction n as [| k IH]; simpl; [reflexivity |].
  rewrite IH, (Hz k ltac:(lia)); [ring | intros i Hi; apply Hz; lia].
Qed.

Lemma Rsum_nat_fn_single : forall (f : nat -> R) (n i : nat) (v : R),
  (i < n)%nat ->
  f i = v ->
  (forall j, (j < n)%nat -> j <> i -> f j = 0) ->
  Rsum_nat_fn f n = v.
Proof.
  intros f n. induction n as [| k IH]; intros i v Hi Hfi Hzero; [lia |].
  simpl. destruct (Nat.eq_dec i k) as [-> | Hne].
  - rewrite Rsum_nat_fn_zero; [lra | intros j Hj; apply Hzero; lia].
  - rewrite (IH i v ltac:(lia) Hfi (fun j Hj Hji => Hzero j ltac:(lia) Hji)).
    rewrite (Hzero k ltac:(lia) ltac:(lia)); ring.
Qed.

Lemma in_seq_interval_iff : forall lo hi p : nat,
  In p (seq (S lo) (hi - lo)) <-> (lo < p <= hi)%nat.
Proof.
  intros lo hi p. rewrite in_seq. lia.
Qed.

(** ========================================================================= *)
(** 3. BASIC IDENTITIES, MONOTONICITY & UNIFORM ERROR BOUNDS                  *)
(** ========================================================================= *)

Lemma ln_prime_nonneg : forall p : nat,
  is_prime_spf p = true -> 0 <= ln (INR p).
Proof.
  intros p Hp. apply is_prime_spf_iff_Zprime in Hp.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  assert (HpR : 1 <= INR p) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  rewrite <- ln_1. destruct HpR as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity].
Qed.

Theorem prime_interval_sum_eq_theta_sub : forall lo hi : nat,
  (lo <= hi)%nat ->
  prime_interval_sum lo hi = chebyshev_theta hi - chebyshev_theta lo.
Proof.
  intros lo hi Hle. unfold prime_interval_sum, chebyshev_theta.
  replace (seq 1 hi) with (seq 1 (lo + (hi - lo))) by (f_equal; lia).
  rewrite seq_app, map_app, Rsum_l_app.
  replace (1 + lo)%nat with (S lo) by lia.
  ring.
Qed.

Theorem prime_interval_sum_add_adjacent : forall lo mid hi : nat,
  (lo <= mid)%nat -> (mid <= hi)%nat ->
  prime_interval_sum lo mid + prime_interval_sum mid hi = prime_interval_sum lo hi.
Proof.
  intros lo mid hi H1 H2.
  rewrite !prime_interval_sum_eq_theta_sub by lia.
  ring.
Qed.

Theorem weighted_prime_interval_sum_const : forall (c : R) (lo hi : nat) (R_scale : R),
  weighted_prime_interval_sum (fun _ => c) lo hi R_scale =
  c * (prime_interval_sum lo hi / R_scale).
Proof.
  intros c lo hi R_scale.
  unfold weighted_prime_interval_sum, prime_interval_sum.
  replace (Rsum_l (map (fun p => if is_prime_spf p then c * ln (INR p) else 0) (seq (S lo) (hi - lo))))
    with (Rsum_l (map (fun p => c * (if is_prime_spf p then ln (INR p) else 0)) (seq (S lo) (hi - lo)))).
  - rewrite Rsum_l_map_scale. unfold Rdiv. ring.
  - apply Rsum_l_map_ext; intros p _. destruct (is_prime_spf p); ring.
Qed.

Theorem weighted_prime_interval_sum_mono : forall (F G : R -> R) (lo hi : nat) (R_scale : R),
  0 < R_scale ->
  (forall p : nat, (lo < p <= hi)%nat -> is_prime_spf p = true ->
     F (INR p / R_scale) <= G (INR p / R_scale)) ->
  weighted_prime_interval_sum F lo hi R_scale <=
  weighted_prime_interval_sum G lo hi R_scale.
Proof.
  intros F G lo hi R_scale HR HFG.
  unfold weighted_prime_interval_sum, Rdiv.
  apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact HR |].
  apply Rsum_l_map_le. intros p Hp. apply in_seq_interval_iff in Hp.
  destruct (is_prime_spf p) eqn:Ep; [| lra].
  apply Rmult_le_compat_r; [apply ln_prime_nonneg; exact Ep | exact (HFG p Hp Ep)].
Qed.

Theorem weighted_prime_interval_sum_nonneg : forall (F : R -> R) (lo hi : nat) (R_scale : R),
  0 < R_scale ->
  (forall p : nat, (lo < p <= hi)%nat -> is_prime_spf p = true ->
     0 <= F (INR p / R_scale)) ->
  0 <= weighted_prime_interval_sum F lo hi R_scale.
Proof.
  intros F lo hi R_scale HR HF.
  pose proof (weighted_prime_interval_sum_mono (fun _ => 0) F lo hi R_scale HR HF) as H.
  rewrite weighted_prime_interval_sum_const, Rmult_0_l in H. exact H.
Qed.

Theorem weighted_prime_interval_sum_bounds : forall (F : R -> R) (lo hi : nat) (R_scale l u : R),
  0 < R_scale ->
  (forall p : nat, (lo < p <= hi)%nat -> is_prime_spf p = true ->
     l <= F (INR p / R_scale) /\ F (INR p / R_scale) <= u) ->
  l * (prime_interval_sum lo hi / R_scale) <= weighted_prime_interval_sum F lo hi R_scale /\
  weighted_prime_interval_sum F lo hi R_scale <= u * (prime_interval_sum lo hi / R_scale).
Proof.
  intros F lo hi R_scale l u HR HF. split.
  - rewrite <- (weighted_prime_interval_sum_const l lo hi R_scale).
    apply weighted_prime_interval_sum_mono; [exact HR | intros p Hp Ep; exact (proj1 (HF p Hp Ep))].
  - rewrite <- (weighted_prime_interval_sum_const u lo hi R_scale).
    apply weighted_prime_interval_sum_mono; [exact HR | intros p Hp Ep; exact (proj2 (HF p Hp Ep))].
Qed.

Theorem weighted_prime_interval_sum_sub : forall (F G : R -> R) (lo hi : nat) (R_scale : R),
  weighted_prime_interval_sum (fun x => F x - G x) lo hi R_scale =
  weighted_prime_interval_sum F lo hi R_scale - weighted_prime_interval_sum G lo hi R_scale.
Proof.
  intros F G lo hi R_scale. unfold weighted_prime_interval_sum.
  replace (Rsum_l (map (fun p => if is_prime_spf p then (F (INR p / R_scale) - G (INR p / R_scale)) * ln (INR p) else 0)
                       (seq (S lo) (hi - lo))))
    with (Rsum_l (map (fun p => (if is_prime_spf p then F (INR p / R_scale) * ln (INR p) else 0) -
                                 (if is_prime_spf p then G (INR p / R_scale) * ln (INR p) else 0))
                       (seq (S lo) (hi - lo)))).
  - rewrite Rsum_l_map_sub. unfold Rdiv. ring.
  - apply Rsum_l_map_ext; intros p _. destruct (is_prime_spf p); ring.
Qed.

Theorem weighted_prime_interval_sum_uniform_error : forall (F G : R -> R) (lo hi : nat) (R_scale eps : R),
  0 < R_scale ->
  (forall p : nat, (lo < p <= hi)%nat -> is_prime_spf p = true ->
     Rabs (F (INR p / R_scale) - G (INR p / R_scale)) <= eps) ->
  Rabs (weighted_prime_interval_sum F lo hi R_scale -
        weighted_prime_interval_sum G lo hi R_scale) <=
  eps * (prime_interval_sum lo hi / R_scale).
Proof.
  intros F G lo hi R_scale eps HR HFG.
  destruct (weighted_prime_interval_sum_bounds (fun x => F x - G x) lo hi R_scale (- eps) eps HR) as [Hlo Hhi].
  - intros p Hp Ep. pose proof (HFG p Hp Ep) as Hrp.
    unfold Rabs in Hrp; destruct (Rcase_abs (F (INR p / R_scale) - G (INR p / R_scale))); lra.
  - rewrite weighted_prime_interval_sum_sub in Hlo, Hhi.
    apply Rabs_le. lra.
Qed.

(** ========================================================================= *)
(** 4. PARTITION STEP ENVELOPES & RIEMANN SQUEEZE                             *)
(** ========================================================================= *)

Theorem partition_step_eq_on_cell : forall (n i : nat) (a c : nat -> R) (x : R),
  monotone_R_seq a -> (i < n)%nat ->
  a i < x -> x <= a (S i) ->
  partition_step n a c x = c i.
Proof.
  intros n i a c x Hmono Hi Hlo Hhi. unfold partition_step.
  apply (Rsum_nat_fn_single _ n i (c i)).
  - exact Hi.
  - unfold partition_cell_term.
    destruct (Rlt_dec (a i) x); [destruct (Rle_dec x (a (S i))); [reflexivity | lra] | lra].
  - intros j Hj Hji. unfold partition_cell_term.
    destruct (lt_eq_lt_dec j i) as [[Hlt | Heq] | Hgt]; [| contradiction |].
    + pose proof (Hmono (S j) i ltac:(lia)) as Hle.
      destruct (Rlt_dec (a j) x); [destruct (Rle_dec x (a (S j))); [lra | reflexivity] | reflexivity].
    + pose proof (Hmono (S i) j ltac:(lia)) as Hle.
      destruct (Rlt_dec (a j) x); [lra | reflexivity].
Qed.

Theorem exists_partition_cell : forall (n : nat) (a : nat -> R) (x : R),
  a 0%nat < x -> x <= a n ->
  exists i : nat, (i < n)%nat /\ a i < x /\ x <= a (S i).
Proof.
  intros n a x. induction n as [| k IH]; intros H0 Hn; [lra |].
  destruct (Rle_lt_dec x (a k)) as [Hle | Hgt].
  - destruct (IH H0 Hle) as [i [Hi [H1 H2]]]. exists i; repeat split; [lia | exact H1 | exact H2].
  - exists k; repeat split; [lia | exact Hgt | exact Hn].
Qed.

Theorem partition_step_envelopes : forall (n : nat) (a l u : nat -> R) (F : R -> R) (x : R),
  monotone_R_seq a ->
  (forall i : nat, (i < n)%nat -> forall y : R, a i < y -> y <= a (S i) -> l i <= F y /\ F y <= u i) ->
  a 0%nat < x -> x <= a n ->
  partition_step n a l x <= F x /\ F x <= partition_step n a u x.
Proof.
  intros n a l u F x Hmono Hcell H0 Hn.
  destruct (exists_partition_cell n a x H0 Hn) as [i [Hi [Hx1 Hx2]]].
  rewrite (partition_step_eq_on_cell n i a l x Hmono Hi Hx1 Hx2).
  rewrite (partition_step_eq_on_cell n i a u x Hmono Hi Hx1 Hx2).
  exact (Hcell i Hi x Hx1 Hx2).
Qed.

Theorem weighted_prime_interval_sum_add_adjacent : forall (F : R -> R) (lo mid hi : nat) (R_scale : R),
  (lo <= mid)%nat -> (mid <= hi)%nat -> R_scale <> 0 ->
  weighted_prime_interval_sum F lo mid R_scale + weighted_prime_interval_sum F mid hi R_scale =
  weighted_prime_interval_sum F lo hi R_scale.
Proof.
  intros F lo mid hi R_scale H1 H2 HR. unfold weighted_prime_interval_sum.
  replace (seq (S lo) (hi - lo)) with (seq (S lo) ((mid - lo) + (hi - mid))) by (f_equal; lia).
  rewrite seq_app, map_app, Rsum_l_app.
  replace (S lo + (mid - lo))%nat with (S mid) by lia.
  unfold Rdiv. ring.
Qed.

Theorem weighted_prime_interval_sum_partition : forall (F : R -> R) (a : nat -> nat) (n : nat) (R_scale : R),
  monotone_nat_seq a -> R_scale <> 0 ->
  Rsum_nat_fn (fun i => weighted_prime_interval_sum F (a i) (a (S i)) R_scale) n =
  weighted_prime_interval_sum F (a 0%nat) (a n) R_scale.
Proof.
  intros F a n R_scale Hmono HR. induction n as [| k IH]; simpl.
  - unfold weighted_prime_interval_sum. rewrite Nat.sub_diag. simpl. unfold Rdiv. ring.
  - rewrite IH.
    apply weighted_prime_interval_sum_add_adjacent;
      [apply Hmono; lia | apply Hmono; lia | exact HR].
Qed.

Theorem weighted_prime_interval_sum_partition_bounds :
  forall (n : nat) (a : nat -> nat) (l u : nat -> R) (F : R -> R) (R_scale : R),
  monotone_nat_seq a -> 0 < R_scale ->
  (forall i : nat, (i < n)%nat -> forall p : nat,
     (a i < p <= a (S i))%nat -> is_prime_spf p = true ->
     l i <= F (INR p / R_scale) /\ F (INR p / R_scale) <= u i) ->
  finite_step_prime_sum n a (fun i => a (S i)) l R_scale <=
    weighted_prime_interval_sum F (a 0%nat) (a n) R_scale /\
  weighted_prime_interval_sum F (a 0%nat) (a n) R_scale <=
    finite_step_prime_sum n a (fun i => a (S i)) u R_scale.
Proof.
  intros n a l u F R_scale Hmono HR Hcell.
  rewrite <- (weighted_prime_interval_sum_partition F a n R_scale Hmono ltac:(lra)).
  unfold finite_step_prime_sum. split; apply Rsum_nat_fn_le; intros i Hi;
    exact (proj1 (weighted_prime_interval_sum_bounds F (a i) (a (S i)) R_scale (l i) (u i) HR (Hcell i Hi))) ||
    exact (proj2 (weighted_prime_interval_sum_bounds F (a i) (a (S i)) R_scale (l i) (u i) HR (Hcell i Hi))).
Qed.

Theorem weighted_prime_interval_sum_partition_step :
  forall (n : nat) (a : nat -> nat) (c : nat -> R) (R_scale : R),
  monotone_nat_seq a -> 0 < R_scale ->
  weighted_prime_interval_sum
    (partition_step n (fun i => INR (a i) / R_scale) c)
    (a 0%nat) (a n) R_scale =
  finite_step_prime_sum n a (fun i => a (S i)) c R_scale.
Proof.
  intros n a c R_scale Hmono HR.
  assert (HmonoR : monotone_R_seq (fun i => INR (a i) / R_scale)).
  { intros i j Hij. unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact HR |].
    apply le_INR, Hmono; exact Hij. }
  rewrite <- (weighted_prime_interval_sum_partition
                (partition_step n (fun i => INR (a i) / R_scale) c) a n R_scale Hmono ltac:(lra)).
  unfold finite_step_prime_sum. apply Rsum_nat_fn_ext. intros i Hi.
  rewrite <- (weighted_prime_interval_sum_const (c i) (a i) (a (S i)) R_scale).
  unfold weighted_prime_interval_sum. f_equal. apply Rsum_l_map_ext. intros p Hp.
  apply in_seq_interval_iff in Hp.
  assert (Hlt1 : INR (a i) / R_scale < INR p / R_scale).
  { unfold Rdiv. apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; exact HR | apply lt_INR; lia]. }
  assert (Hle2 : INR p / R_scale <= INR (a (S i)) / R_scale).
  { unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact HR | apply le_INR; lia]. }
  rewrite (partition_step_eq_on_cell n i (fun j => INR (a j) / R_scale) c (INR p / R_scale) HmonoR Hi Hlt1 Hle2).
  reflexivity.
Qed.

(** ========================================================================= *)
(** 5. SCALED PNT CONVERGENCE BRIDGE                                          *)
(** ========================================================================= *)

Theorem theta_scaled_cv : forall (k : nat),
  (1 <= k)%nat ->
  Un_cv (fun N => chebyshev_theta N / INR N) 1 ->
  Un_cv (fun N => chebyshev_theta (k * N)%nat / INR N) (INR k).
Proof.
  intros k Hk Hcv eps Heps.
  assert (HkR : 0 < INR k) by (apply lt_0_INR; lia).
  destruct (Hcv (eps / INR k) ltac:(apply Rdiv_lt_0_compat; assumption)) as [N0 HN0].
  exists (Nat.max N0 1%nat). intros N HN.
  assert (HN1 : (1 <= N)%nat) by lia.
  assert (HkN : (N0 <= k * N)%nat) by nia.
  pose proof (HN0 (k * N)%nat HkN) as Hbd.
  unfold R_dist in *.
  assert (HNR : 0 < INR N) by (apply lt_0_INR; lia).
  replace (chebyshev_theta (k * N)%nat / INR N - INR k)
    with (INR k * (chebyshev_theta (k * N)%nat / INR (k * N)%nat - 1)).
  - rewrite Rabs_mult, Rabs_pos_eq by lra.
    apply Rlt_le_trans with (INR k * (eps / INR k));
      [apply Rmult_lt_compat_l; assumption | unfold Rdiv; rewrite (Rmult_comm eps), <- Rmult_assoc, Rinv_r, Rmult_1_l by lra; lra].
  - rewrite mult_INR. field. split; lra.
Qed.

Theorem prime_interval_sum_scaled_cv : forall (a b : nat),
  (1 <= a)%nat -> (a < b)%nat ->
  Un_cv (fun N => chebyshev_theta N / INR N) 1 ->
  Un_cv (fun N => prime_interval_sum (a * N)%nat (b * N)%nat / INR N) (INR b - INR a).
Proof.
  intros a b Ha Hab Hcv.
  pose proof (theta_scaled_cv b ltac:(lia) Hcv) as Hb.
  pose proof (theta_scaled_cv a Ha Hcv) as Ha_cv.
  intros eps Heps.
  destruct (Hb (eps / 2) ltac:(lra)) as [Nb HNb].
  destruct (Ha_cv (eps / 2) ltac:(lra)) as [Na HNa].
  exists (Nat.max Na Nb). intros N HN.
  rewrite prime_interval_sum_eq_theta_sub by nia.
  unfold R_dist in *.
  replace ((chebyshev_theta (b * N)%nat - chebyshev_theta (a * N)%nat) / INR N - (INR b - INR a))
    with ((chebyshev_theta (b * N)%nat / INR N - INR b) -
          (chebyshev_theta (a * N)%nat / INR N - INR a)) by (unfold Rdiv; ring).
  eapply Rle_lt_trans; [apply Rabs_triang |].
  rewrite Rabs_Ropp.
  pose proof (HNb N ltac:(lia)) as H1.
  pose proof (HNa N ltac:(lia)) as H2.
  lra.
Qed.
