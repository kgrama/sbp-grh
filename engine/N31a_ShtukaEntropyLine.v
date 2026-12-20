(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N31a_ShtukaEntropyLine.v — Pure Shtuka Entropy & Rational Filtered System
 *   Cost Line: Shannon Filtration Entropy, Gibbs Inequality, Prime-Divisor
 *   Log-Sum Bound, Rank-Loss Divisibility & [RatFilteredSystem].
 *
 *  Built strictly on [Stdlib] + [N12], [N13], [N13a], [N16], [N17a], [N31]
 *  (ZERO [P*] imports):
 *    1. Rank-2 mod-[p] rank-loss divisibility ([mat2_rank_loss_divides_det]).
 *    2. Shannon filtration entropy [shannon_entropy], Gibbs inequality
 *       ([gibbs_log_sum_entropy_bound]), and prime-divisor log-sum bound via
 *       [N16_RadicalLine] ([prime_div_log_sum_le_ln_rad]).
 *    3. [RatFilteredSystem] (rational system of filtered subspaces), concrete
 *       rank-2 constructor [mk_rank2_shtuka_system], weighted log-[p] local-loss
 *       bound by matrix+entropy cost [shtuka_line_log_loss_cost_bound], and
 *       Frobenius + filtration compatibility ([shtuka_line_frob_compat]).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute],
 *  zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Bool.
From SBP Require Import N12_QuadraticLine N13_SignedCFLine N13a_KuttakaSolverLine
                        N15_VonMangoldtLine N16_RadicalLine N17a_LatticeCovolumeLine N31_ShtukaLine.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. RANK-2 MOD-p RANK-LOSS DIVISIBILITY                                    *)
(** ========================================================================= *)

Definition mat2_rank_mod (p : Z) (A : mat2) : nat :=
  if Z.eqb (mat2_det A mod p) 0 then
    if (Z.eqb (m11 A mod p) 0 && Z.eqb (m12 A mod p) 0 &&
        Z.eqb (m21 A mod p) 0 && Z.eqb (m22 A mod p) 0)%bool
    then 0%nat else 1%nat
  else 2%nat.

Theorem mat2_rank_loss_divides_det : forall p A,
  Z.prime p -> mat2_det A <> 0%Z ->
  (p ^ Z.of_nat (2 - mat2_rank_mod p A) | Z.abs (mat2_det A))%Z.
Proof.
  intros p [a b c d] Hp Hdet. pose proof (Z.prime_ge_2 p Hp) as Hp2.
  unfold mat2_rank_mod, mat2_det in *; cbn [m11 m12 m21 m22] in *.
  destruct (Z.eqb_spec ((a * d - b * c) mod p) 0) as [Hd0 | Hdnz].
  - destruct (Z.eqb (a mod p)%Z 0%Z && Z.eqb (b mod p)%Z 0%Z &&
              Z.eqb (c mod p)%Z 0%Z && Z.eqb (d mod p)%Z 0%Z)%bool eqn:Hall;
      cbn [Nat.sub].
    + apply andb_prop in Hall as [H1 Ed]; apply andb_prop in H1 as [H2 Ec];
        apply andb_prop in H2 as [Ea Eb].
      apply Z.eqb_eq in Ea; apply Z.eqb_eq in Eb; apply Z.eqb_eq in Ec; apply Z.eqb_eq in Ed.
      apply Z.mod_divide in Ea; apply Z.mod_divide in Eb;
        apply Z.mod_divide in Ec; apply Z.mod_divide in Ed; try lia.
      destruct Ea as [ka ->], Eb as [kb ->], Ec as [kc ->], Ed as [kd ->].
      destruct (Z.abs_spec (ka * p * (kd * p) - kb * p * (kc * p))) as [[_ ->] | [_ ->]];
        [exists (ka * kd - kb * kc)%Z | exists (- (ka * kd - kb * kc))%Z];
        replace (Z.of_nat 2) with 2%Z by reflexivity; ring.
    + rewrite Z.pow_1_r; apply Z.mod_divide in Hd0; [| lia];
        destruct (Z.abs_spec (a * d - b * c)) as [[_ ->] | [_ ->]]; [exact Hd0 | apply Z.divide_opp_r; exact Hd0].
  - cbn [Nat.sub Z.of_nat Z.pow]; apply Z.divide_1_l.
Qed.

(** ========================================================================= *)
(** 2. SHANNON FILTRATION ENTROPY, GIBBS INEQUALITY & PRIME-DIVISOR LOG BOUND *)
(** ========================================================================= *)

Fixpoint rlist_sum (l : list R) : R :=
  match l with
  | [] => 0
  | x :: tl => x + rlist_sum tl
  end.

Fixpoint rlist_dot (xs ys : list R) : R :=
  match xs, ys with
  | x :: xt, y :: yt => x * y + rlist_dot xt yt
  | _, _ => 0
  end.

Definition shannon_entropy (qs : list R) : R :=
  rlist_sum (map (fun w => - w * ln w) qs).

Lemma rlist_sum_nonneg : forall l,
  Forall (fun x => 0 <= x) l -> 0 <= rlist_sum l.
Proof.
  intros l H; induction H; simpl; lra.
Qed.

Theorem shannon_entropy_nonneg : forall qs,
  Forall (fun w => 0 < w <= 1) qs -> 0 <= shannon_entropy qs.
Proof.
  intros qs H; unfold shannon_entropy; apply rlist_sum_nonneg; rewrite Forall_map.
  eapply Forall_impl; [| exact H]; intros w [Hw0 Hw1].
  assert (Hln : ln w <= 0) by (rewrite <- ln_1; apply ln_le_compat; lra).
  nra.
Qed.

Lemma ln_le_sub_1 : forall y : R,
  0 < y -> ln y <= y - 1.
Proof.
  intros y Hy.
  assert (Hexp : 1 + ln y <= exp (ln y)) by apply exp_ineq1_le.
  rewrite exp_ln in Hexp by exact Hy; lra.
Qed.

Lemma gibbs_diff_le_aux : forall S xs qs,
  0 < S ->
  length xs = length qs ->
  Forall (fun x => 0 < x) xs ->
  Forall (fun w => 0 < w) qs ->
  rlist_dot qs (map ln xs) + shannon_entropy qs - rlist_sum qs * ln S <=
  (rlist_sum xs / S) - rlist_sum qs.
Proof.
  intros S xs; induction xs as [| x xs' IH]; intros [| w qs'] HS Hlen Hxs Hqs;
    simpl in Hlen; try discriminate; [unfold shannon_entropy; simpl; lra |].
  inversion Hxs as [| ? ? Hx Hxs']; subst; inversion Hqs as [| ? ? Hw Hqs']; subst.
  pose proof (IH qs' HS ltac:(lia) Hxs' Hqs') as Hih.
  assert (Harg : 0 < x / (w * S)) by (apply Rdiv_lt_0_compat; nra).
  pose proof (ln_le_sub_1 (x / (w * S)) Harg) as Hln.
  unfold Rdiv in Hln; rewrite ln_mult, ln_Rinv, ln_mult in Hln by (try apply Rinv_0_lt_compat; nra).
  assert (Hstep : w * ln x + (- w * ln w) - w * ln S <= x / S - w).
  { replace (w * ln x + - w * ln w - w * ln S) with (w * (ln x - (ln w + ln S))) by ring.
    replace (x / S - w) with (w * (x / (w * S) - 1)) by (field; nra).
    apply Rmult_le_compat_l; lra. }
  unfold shannon_entropy in Hih |- *; simpl in *; lra.
Qed.

Theorem gibbs_log_sum_entropy_bound : forall xs qs : list R,
  length xs = length qs ->
  Forall (fun x => 0 < x) xs ->
  Forall (fun w => 0 < w) qs ->
  rlist_sum qs = 1 ->
  rlist_dot qs (map ln xs) <= ln (rlist_sum xs) - shannon_entropy qs.
Proof.
  intros xs qs Hlen Hxs Hqs Hsum.
  assert (HS_pos : 0 < rlist_sum xs).
  { destruct xs as [| x0 xs']; [destruct qs; simpl in *; [lra | discriminate] |].
    inversion Hxs as [| ? ? Hx0 Hxs']; subst; simpl.
    pose proof (rlist_sum_nonneg xs' (Forall_impl _ (fun t Ht => Rlt_le _ _ Ht) Hxs')); lra. }
  pose proof (gibbs_diff_le_aux (rlist_sum xs) xs qs HS_pos Hlen Hxs Hqs) as Haux.
  rewrite Hsum in Haux; replace (rlist_sum xs / rlist_sum xs) with 1 in Haux by (field; lra).
  lra.
Qed.

Lemma rlist_sum_map_le : forall {A : Type} (f g : A -> R) (l : list A),
  Forall (fun x => f x <= g x) l ->
  rlist_sum (map f l) <= rlist_sum (map g l).
Proof.
  intros A f g l H; induction H; simpl; lra.
Qed.

Lemma rlist_sum_map_filter_split : forall {A : Type} (P : A -> bool) (f : A -> R) (l : list A),
  (forall x, In x l -> P x = false -> f x = 0) ->
  rlist_sum (map f l) = rlist_sum (map f (filter P l)).
Proof.
  intros A P f l Hzero. induction l as [| x xs IH]; simpl; [reflexivity |].
  destruct (P x) eqn:HP; simpl.
  - f_equal; apply IH; intros y Hy; apply Hzero; right; exact Hy.
  - rewrite (Hzero x ltac:(left; reflexivity) HP), Rplus_0_l.
    apply IH; intros y Hy; apply Hzero; right; exact Hy.
Qed.

Theorem prime_div_log_sum_le_ln_rad : forall ps N (f : nat -> R),
  NoDup ps ->
  Forall (fun p => Z.prime (Z.of_nat p)) ps ->
  (1 <= N)%nat ->
  Forall (fun p => 0 <= f p <= 1 /\ (~ Nat.divide p N -> f p = 0)) ps ->
  rlist_sum (map (fun p => f p * ln (INR p)) ps) <= ln (INR (rad N)).
Proof.
  intros ps N f Hnd Hpr HN Hf.
  set (P := fun p => Nat.eqb (N mod p) 0).
  rewrite (rlist_sum_map_filter_split P (fun p => f p * ln (INR p)) ps).
  - set (ps_div := filter P ps).
    assert (Hfa_div : Forall (fun p => Z.prime (Z.of_nat p) /\ 0 <= f p <= 1) ps_div).
    { unfold ps_div; rewrite Forall_forall; intros p Hp.
      apply filter_In in Hp as [Hpin _].
      rewrite Forall_forall in Hpr, Hf; split; [apply Hpr; exact Hpin | apply (proj1 (Hf p Hpin))]. }
    assert (Hle_sum : rlist_sum (map (fun p => f p * ln (INR p)) ps_div) <=
                      rlist_sum (map (fun p => ln (INR p)) ps_div)).
    { apply rlist_sum_map_le; eapply Forall_impl; [| exact Hfa_div].
      intros p [Hp [Hf0 Hf1]]; pose proof (Z.prime_ge_2 _ Hp) as Hp2.
      assert (Hln : 0 <= ln (INR p))
        by (rewrite <- ln_1; apply ln_le_compat; [lra | replace 1 with (INR 1) by reflexivity; apply le_INR; lia]).
      nra. }
    eapply Rle_trans; [exact Hle_sum |].
    assert (Hprod_log : rlist_sum (map (fun p => ln (INR p)) ps_div) = ln (INR (nat_prod ps_div))).
    { assert (Hge2 : Forall (fun p => (2 <= p)%nat) ps_div)
        by (eapply Forall_impl; [| exact Hfa_div]; intros p [Hp _]; pose proof (Z.prime_ge_2 _ Hp); lia).
      clear - Hge2; induction Hge2 as [| p tl Hp Htl IH]; simpl; [rewrite ln_1; reflexivity |].
      assert (Hpos_tl : (1 <= nat_prod tl)%nat)
        by (apply nat_prod_pos; intros y Hy; rewrite Forall_forall in Htl; pose proof (Htl y Hy); lia).
      cbn [nat_prod fold_right]; rewrite mult_INR, ln_mult, IH;
        [reflexivity | apply lt_0_INR; lia | apply lt_0_INR; exact Hpos_tl]. }
    rewrite Hprod_log; apply ln_le_compat.
    + apply lt_0_INR, nat_prod_pos; intros p Hp; rewrite Forall_forall in Hfa_div;
        destruct (Hfa_div p Hp) as [Hpr_p _]; pose proof (Z.prime_ge_2 _ Hpr_p); lia.
    + apply le_INR, nat_prod_incl_le.
      * unfold ps_div; apply NoDup_filter; exact Hnd.
      * intros p Hp; apply (proj1 (in_prime_factors_iff N p HN)) in Hp; lia.
      * intros p Hp; unfold ps_div in Hp; apply filter_In in Hp as [Hpin Heqb].
        rewrite Forall_forall in Hpr; pose proof (Hpr p Hpin) as Hpr_p.
        pose proof (Z.prime_ge_2 _ Hpr_p) as Hp2; unfold P in Heqb; apply Nat.eqb_eq in Heqb.
        apply (proj2 (in_prime_factors_iff N p HN)); split; [lia | split; [| exact Hpr_p]].
        exists (N / p)%nat; pose proof (Nat.div_mod N p ltac:(lia)); lia.
  - intros p Hpin Hfalse; rewrite Forall_forall in Hpr, Hf.
    pose proof (Z.prime_ge_2 _ (Hpr p Hpin)) as Hp2; unfold P in Hfalse; apply Nat.eqb_neq in Hfalse.
    rewrite (proj2 (Hf p Hpin)); [ring | intros [q Hq]; rewrite Hq, Nat.Div0.mod_mul in Hfalse; lia].
Qed.

(** ========================================================================= *)
(** 3. RATIONAL FILTERED SUBSPACE SYSTEM, MATRIX+ENTROPY COST & FROBENIUS    *)
(** ========================================================================= *)

Record RatFilteredSystem : Type := mk_rat_filtered_system {
  rfs_amb_dim   : nat;
  rfs_denom     : Z;
  rfs_denom_pos : (0 < rfs_denom)%Z;
  rfs_mat       : matZ;
  rfs_rows_wf   : Forall (fun row => length row = rfs_amb_dim) rfs_mat;
  rfs_cutoffs   : list nat;
  rfs_weights   : list R;
  rfs_minors    : list Z;
  rfs_cut_inc   : Forall (fun r => (r <= length rfs_mat)%nat) rfs_cutoffs;
  rfs_wt_len    : length rfs_weights = length rfs_cutoffs;
  rfs_wt_pos    : Forall (fun w => 0 < w) rfs_weights;
  rfs_wt_sum    : rlist_sum rfs_weights = 1;
  rfs_min_len   : length rfs_minors = length rfs_cutoffs;
  rfs_min_nz    : Forall (fun D => D <> 0%Z) rfs_minors;
  rfs_good_full : forall j p,
    (j < length rfs_cutoffs)%nat ->
    Z.prime p ->
    (nth j rfs_minors 0%Z mod p <> 0)%Z ->
    mat_fp_im_dim p rfs_amb_dim (mat_red p (firstn (nth j rfs_cutoffs 0%nat) rfs_mat)) =
    INR (nth j rfs_cutoffs 0%nat)
}.

Definition rfs_reduce_at (S : RatFilteredSystem) (p : Z) (j : nat) : matZ :=
  mat_red p (firstn (nth j (rfs_cutoffs S) 0%nat) (rfs_mat S)).

Definition rfs_local_dim (S : RatFilteredSystem) (p : Z) (j : nat) : R :=
  mat_fp_im_dim p (rfs_amb_dim S) (rfs_reduce_at S p j).

Definition rfs_stage_loss (S : RatFilteredSystem) (p : Z) (j : nat) : R :=
  let r := nth j (rfs_cutoffs S) 0%nat in
  match r with
  | O => 0
  | _ => (INR r - rfs_local_dim S p j) / INR r
  end.

Fixpoint rfs_loss_aux (Sys : RatFilteredSystem) (p : Z) (j : nat) (ws : list R) : R :=
  match ws with
  | [] => 0
  | w :: tl => w * rfs_stage_loss Sys p j + rfs_loss_aux Sys p (S j) tl
  end.

Definition rfs_local_loss (S : RatFilteredSystem) (p : Z) : R :=
  rfs_loss_aux S p 0%nat (rfs_weights S).

Definition shtuka_weighted_loss_sum (S : RatFilteredSystem) (ps : list nat) : R :=
  rlist_sum (map (fun p => rfs_local_loss S (Z.of_nat p) * ln (INR p)) ps).

Definition shtuka_matrix_entropy_cost (bs qs : list R) : R :=
  ln (rlist_sum bs) - shannon_entropy qs.

Lemma rfs_loss_aux_swap_sum : forall S ps j ws,
  rlist_sum (map (fun p => rfs_loss_aux S (Z.of_nat p) j ws * ln (INR p)) ps) =
  rlist_sum (map (fun jw => snd jw *
    rlist_sum (map (fun p => rfs_stage_loss S (Z.of_nat p) (fst jw) * ln (INR p)) ps))
    (combine (seq j (length ws)) ws)).
Proof.
  intros S ps j ws; revert j; induction ws as [| w ws' IH]; intro j; simpl.
  - induction ps as [| p ps' IHp]; simpl; [reflexivity | rewrite Rmult_0_l, Rplus_0_l; exact IHp].
  - rewrite <- IH; clear IH; induction ps as [| p ps' IH]; simpl; [ring | rewrite IH; ring].
Qed.

Lemma rfs_stage_loss_bounds : forall S p j,
  (j < length (rfs_cutoffs S))%nat ->
  Z.prime p ->
  0 <= rfs_stage_loss S p j <= 1 /\
  (~ Nat.divide (Z.to_nat p) (Z.to_nat (Z.abs (nth j (rfs_minors S) 0%Z))) ->
   rfs_stage_loss S p j = 0).
Proof.
  intros Sys p j Hj Hp. pose proof (Z.prime_ge_2 p Hp) as Hp2.
  unfold rfs_stage_loss, rfs_local_dim, rfs_reduce_at.
  pose proof (mat_fp_im_dim_bounds p (rfs_amb_dim Sys)
                (mat_red p (firstn (nth j (rfs_cutoffs Sys) 0%nat) (rfs_mat Sys))) Hp) as [H0 Hhi].
  assert (Hlen : length (mat_red p (firstn (nth j (rfs_cutoffs Sys) 0%nat) (rfs_mat Sys))) =
                 nth j (rfs_cutoffs Sys) 0%nat).
  { unfold mat_red; rewrite length_map, length_firstn.
    pose proof (proj1 (Forall_forall _ (rfs_cutoffs Sys)) (rfs_cut_inc Sys)
                      (nth j (rfs_cutoffs Sys) 0%nat) (nth_In (rfs_cutoffs Sys) 0%nat Hj)) as Hcut;
      cbv beta in Hcut; lia. }
  rewrite Hlen in Hhi.
  destruct (nth j (rfs_cutoffs Sys) 0%nat) as [| r'] eqn:Er; [split; [lra | auto] |].
  assert (Hrpos : 0 < INR (S r')) by (apply lt_0_INR; lia).
  split.
  - split; [unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; exact Hrpos] |].
    apply (Rmult_le_reg_r (INR (S r'))); [exact Hrpos |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_l, Rmult_1_r by lra; lra.
  - intro Hndiv.
    assert (Hcop : (nth j (rfs_minors Sys) 0%Z mod p <> 0)%Z).
    { intro Hmod0; apply Hndiv; apply Z.mod_divide in Hmod0; [| lia].
      assert (Habs : (p | Z.abs (nth j (rfs_minors Sys) 0%Z))%Z)
        by (destruct (Z.abs_spec (nth j (rfs_minors Sys) 0%Z)) as [[_ ->] | [_ ->]];
            [exact Hmod0 | apply Z.divide_opp_r; exact Hmod0]).
      destruct Habs as [k Hk]; exists (Z.to_nat k); apply Nat2Z.inj;
        rewrite Nat2Z.inj_mul, !Z2Nat.id by nia; exact Hk. }
    pose proof (rfs_good_full Sys j p Hj Hp Hcop) as Hfull.
    rewrite Er in Hfull; unfold rfs_reduce_at in *; rewrite Hfull.
    replace (INR (S r') - INR (S r')) with 0 by ring; unfold Rdiv; ring.
Qed.

Theorem shtuka_line_log_loss_cost_bound : forall S (bs : list R) (ps : list nat),
  NoDup ps ->
  Forall (fun p => Z.prime (Z.of_nat p)) ps ->
  length bs = length (rfs_cutoffs S) ->
  Forall2 (fun b D => IZR (Z.abs D) <= b) bs (rfs_minors S) ->
  shtuka_weighted_loss_sum S ps <= shtuka_matrix_entropy_cost bs (rfs_weights S).
Proof.
  intros Sys bs ps Hnd Hpr Hblen Hdom.
  unfold shtuka_weighted_loss_sum, rfs_local_loss, shtuka_matrix_entropy_cost.
  rewrite rfs_loss_aux_swap_sum.
  assert (Hbs_pos : Forall (fun b => 0 < b) bs).
  { pose proof (rfs_min_nz Sys) as Hnz.
    clear - Hdom Hnz; induction Hdom as [| b D bs' Ds Hbd Hrest IH]; [constructor |].
    inversion Hnz as [| ? ? HD HDs]; subst; constructor; [| apply IH; exact HDs].
    assert (HposD : (1 <= Z.abs D)%Z) by lia; apply IZR_le in HposD;
      replace (IZR 1) with 1 in HposD by reflexivity; lra. }
  assert (Hstage_le :
    rlist_sum (map (fun jw => snd jw *
      rlist_sum (map (fun p => rfs_stage_loss Sys (Z.of_nat p) (fst jw) * ln (INR p)) ps))
      (combine (seq 0 (length (rfs_weights Sys))) (rfs_weights Sys))) <=
    rlist_dot (rfs_weights Sys) (map ln bs)).
  { pose proof (rfs_wt_len Sys) as Hwlen; pose proof (rfs_min_len Sys) as Hmlen.
    pose proof (rfs_wt_pos Sys) as Hwpos; pose proof (rfs_min_nz Sys) as Hmnz.
    assert (Hbound_tail : forall bs' Ds,
      Forall2 (fun b D => IZR (Z.abs D) <= b) bs' Ds ->
      forall k ws,
      (k + length ws <= length (rfs_cutoffs Sys))%nat ->
      length bs' = length ws ->
      length Ds = length ws ->
      Forall (fun w => 0 < w) ws ->
      Forall (fun D => D <> 0%Z) Ds ->
      (forall i, (i < length ws)%nat -> nth i Ds 0%Z = nth (k + i) (rfs_minors Sys) 0%Z) ->
      rlist_sum (map (fun jw => snd jw *
        rlist_sum (map (fun p => rfs_stage_loss Sys (Z.of_nat p) (fst jw) * ln (INR p)) ps))
        (combine (seq k (length ws)) ws)) <=
      rlist_dot ws (map ln bs')).
    { intros bs' Ds Hfa2; induction Hfa2 as [| b D bs'' Ds' Hbd Hfa2' IH]; intros k [| w ws']
        Hkle Hbl Hdl Hwp Hdnz Hnth; simpl in *; try discriminate; [lra |].
      assert (Hw : 0 < w) by (inversion Hwp; assumption).
      assert (Hws' : Forall (fun w0 => 0 < w0) ws') by (inversion Hwp; assumption).
      assert (HD : D <> 0%Z) by (inversion Hdnz; assumption).
      assert (HDs' : Forall (fun D0 => D0 <> 0%Z) Ds') by (inversion Hdnz; assumption).
      assert (Hhead_rad :
        rlist_sum (map (fun p => rfs_stage_loss Sys (Z.of_nat p) k * ln (INR p)) ps) <= ln b).
      { eapply Rle_trans; [apply (prime_div_log_sum_le_ln_rad ps (Z.to_nat (Z.abs D))) |].
        - exact Hnd.
        - exact Hpr.
        - lia.
        - rewrite Forall_forall; intros p Hin.
          rewrite Forall_forall in Hpr; pose proof (Hpr p Hin) as Hprp.
          destruct (rfs_stage_loss_bounds Sys (Z.of_nat p) k ltac:(lia) Hprp) as [Hbnds Hdiv].
          split; [exact Hbnds | intro Hnot; apply Hdiv; rewrite Nat2Z.id].
          assert (Hnth0 : D = nth k (rfs_minors Sys) 0%Z) by (rewrite (Hnth 0%nat ltac:(lia)); f_equal; lia).
          rewrite <- Hnth0; exact Hnot.
        - eapply Rle_trans; [apply ln_rad_le; lia |].
          apply ln_le_compat; [apply lt_0_INR; lia |].
          rewrite INR_IZR_INZ, Z2Nat.id by lia; exact Hbd. }
      assert (Hnth' : forall i, (i < length ws')%nat -> nth i Ds' 0%Z = nth (S k + i) (rfs_minors Sys) 0%Z)
        by (intros i Hi; rewrite (Hnth (S i) ltac:(lia)); f_equal; lia).
      assert (Htail := IH (S k) ws' ltac:(lia) ltac:(lia) ltac:(lia) Hws' HDs' Hnth').
      nra. }
    exact (Hbound_tail bs (rfs_minors Sys) Hdom 0%nat (rfs_weights Sys) ltac:(lia) ltac:(lia) ltac:(lia)
                       (rfs_wt_pos Sys) (rfs_min_nz Sys) (fun i _ => eq_refl)). }
  eapply Rle_trans; [exact Hstage_le |].
  apply gibbs_log_sum_entropy_bound;
    [rewrite Hblen, (rfs_wt_len Sys); reflexivity | exact Hbs_pos | exact (rfs_wt_pos Sys) | exact (rfs_wt_sum Sys)].
Qed.

Theorem shtuka_line_frob_compat : forall (S : RatFilteredSystem) (p : Z) (j1 j2 : nat),
  Z.prime p ->
  (j1 < length (rfs_cutoffs S))%nat ->
  (j2 < length (rfs_cutoffs S))%nat ->
  (nth j1 (rfs_cutoffs S) 0%nat <= nth j2 (rfs_cutoffs S) 0%nat)%nat ->
  mat_frob_pow p (rfs_reduce_at S p j1) = rfs_reduce_at S p j1 /\
  mat_fp_im_dim p (rfs_amb_dim S) (mat_frob_pow p (rfs_reduce_at S p j1)) = rfs_local_dim S p j1 /\
  rfs_local_dim S p j1 <= rfs_local_dim S p j2.
Proof.
  intros S p j1 j2 Hp Hj1 Hj2 Hle.
  destruct (mat_frob_preserves_im_dim p (rfs_amb_dim S)
              (firstn (nth j1 (rfs_cutoffs S) 0%nat) (rfs_mat S)) Hp) as [Hm [_ [_ Hd]]].
  change (mat_red p (firstn (nth j1 (rfs_cutoffs S) 0%nat) (rfs_mat S))) with (rfs_reduce_at S p j1) in Hm, Hd.
  split; [exact Hm | split; [exact Hd |]].
  unfold rfs_local_dim, rfs_reduce_at; apply mat_fp_im_dim_prefix_mono;
    [exact Hp | exact (rfs_rows_wf S) | split; [exact Hle |]].
  exact (proj1 (Forall_forall _ (rfs_cutoffs S)) (rfs_cut_inc S)
               (nth j2 (rfs_cutoffs S) 0%nat) (nth_In (rfs_cutoffs S) 0%nat Hj2)).
Qed.

Definition mk_rank2_shtuka_system
  (A : mat2) (Hdet : mat2_det A <> 0%Z) (D : Z) (HD : (0 < D)%Z)
  (w1 w2 : R) (Hw1 : 0 < w1) (Hw2 : 0 < w2) (Hsum : w1 + w2 = 1) : RatFilteredSystem.
Proof.
  refine (mk_rat_filtered_system
    2%nat D HD (mat2_to_matZ A) _ [1%nat; 2%nat] [w1; w2]
    [(if Z.eq_dec (m11 A) 0 then m12 A else m11 A); mat2_det A] _ _ _ _ _ _ _).
  - unfold mat2_to_matZ; repeat constructor.
  - repeat constructor; simpl; lia.
  - reflexivity.
  - repeat constructor; assumption.
  - simpl; lra.
  - reflexivity.
  - constructor; [destruct (Z.eq_dec (m11 A) 0) as [Hm0 | Hmne];
      [intro H12; destruct A; simpl in *; subst; apply Hdet; unfold mat2_det; simpl; ring
      | exact Hmne] |].
    constructor; [exact Hdet | constructor].
  - intros j p Hj Hp Hmod. destruct j as [| [| j']]; simpl in Hj; try lia.
    + replace (INR 1) with 1 by reflexivity; destruct (Z.eq_dec (m11 A) 0) as [_|_];
        [exact (proj2 (mat2_row1_coprime_im_dim p A Hp (or_intror Hmod)))
        |exact (proj2 (mat2_row1_coprime_im_dim p A Hp (or_introl Hmod)))].
    + replace (INR 2) with 2 by (cbn [INR]; ring);
        change (firstn 2 (mat2_to_matZ A)) with (mat2_to_matZ A);
        exact (proj2 (mat2_det_coprime_full_im_dim p A Hp Hmod)).
Defined.
