(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P113b_KuttakaRebaseDiophantine.v — Nonlinear Multiplicative-Rebase Kuttaka
 *   on Positive Real Bases & Constructive d-Variable Linear Diophantine Solver.
 *
 *  Bridges the pure arbitrary-dimension signed Kuttaka engine [N13e_DTupleKuttakaLine]
 *  to multiplicative products of real bases and linear forms in logarithms:
 *    1. Integer-exponent real powers [zpow_R b e = exp (IZR e * ln b)] for [b > 0].
 *    2. Multiplicative-rebase operator [dkuttaka_rebase_op] on [N13e.dtuple_R],
 *       preserving positivity ([dtR_pos]), dimension, the exact multiplicative
 *       product [prod b_i^e_i = prod B_j^e'_j] ([dkuttaka_rebase_op_mprod_inv]),
 *       and the exact linear form in logarithms [sum e_i ln b_i]
 *       ([dkuttaka_rebase_op_log_form_inv]).
 *    3. Iterated chain theorem [dkuttaka_nonlinear_rebase_chain_master] combining
 *       multiplicative-rebase invariance, log-form invariance, strict exponential
 *       halving [2^k |c_k| <= |c_0|], and exact d-tuple GCD invariance.
 *    4. Constructive d-variable linear Diophantine solver
 *       ([list_linear_diophantine_iff], [dkuttaka_linear_diophantine_iff],
 *        [dkuttaka_iter_diophantine_iff]).
 *
 *  Zero Admitted, zero custom Axiom, zero Parameter, zero vm_compute.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Reals Rpower List Lra Lia Arith PeanoNat.
From SBP Require Import N13_SignedCFLine N13a_KuttakaSolverLine N13e_DTupleKuttakaLine.
Import ListNotations.

Open Scope Z_scope.

(* ============================================================================
 * Section 1: Integer-Exponent Real Powers via exp/ln Bridge
 * ============================================================================ *)

Definition zpow_R (b : R) (e : Z) : R :=
  match e with
  | Z0 => 1%R
  | Zpos p => pow b (Pos.to_nat p)
  | Zneg p => / pow b (Pos.to_nat p)
  end.

Lemma pow_eq_exp_ln : forall (b : R) (n : nat),
  (0 < b)%R -> (b ^ n = exp (INR n * ln b))%R.
Proof.
  intros b n Hb.
  induction n as [| n' IH].
  - cbn [pow INR]. rewrite Rmult_0_l, exp_0. reflexivity.
  - cbn [pow]. rewrite S_INR, Rmult_plus_distr_r, Rmult_1_l, exp_plus, exp_ln by exact Hb.
    rewrite IH. ring.
Qed.

Lemma zpow_R_eq_exp_ln : forall (b : R) (e : Z),
  (0 < b)%R -> zpow_R b e = exp (IZR e * ln b).
Proof.
  intros b e Hb.
  destruct e as [| p | p]; unfold zpow_R.
  - cbn [IZR]. rewrite Rmult_0_l, exp_0. reflexivity.
  - rewrite pow_eq_exp_ln by exact Hb.
    rewrite INR_IZR_INZ, positive_nat_Z. reflexivity.
  - rewrite pow_eq_exp_ln by exact Hb.
    rewrite INR_IZR_INZ, positive_nat_Z, <- exp_Ropp.
    f_equal.
    replace (Z.neg p) with (- Z.pos p)%Z by reflexivity.
    rewrite opp_IZR. ring.
Qed.

Lemma zpow_R_pos : forall (b : R) (e : Z),
  (0 < b)%R -> (0 < zpow_R b e)%R.
Proof.
  intros b e Hb.
  rewrite zpow_R_eq_exp_ln by exact Hb.
  apply exp_pos.
Qed.

Lemma zpow_R_add : forall (b : R) (e1 e2 : Z),
  (0 < b)%R -> zpow_R b (e1 + e2)%Z = (zpow_R b e1 * zpow_R b e2)%R.
Proof.
  intros b e1 e2 Hb.
  rewrite !zpow_R_eq_exp_ln by exact Hb.
  rewrite plus_IZR, Rmult_plus_distr_r, exp_plus.
  reflexivity.
Qed.

Lemma zpow_R_mul : forall (b : R) (e1 e2 : Z),
  (0 < b)%R -> zpow_R (zpow_R b e1) e2 = zpow_R b (e1 * e2)%Z.
Proof.
  intros b e1 e2 Hb.
  rewrite zpow_R_eq_exp_ln by (apply zpow_R_pos; exact Hb).
  rewrite zpow_R_eq_exp_ln by exact Hb.
  rewrite ln_exp, zpow_R_eq_exp_ln by exact Hb.
  rewrite mult_IZR. f_equal. ring.
Qed.

Lemma zpow_R_inv : forall (b : R) (e : Z),
  (0 < b)%R -> zpow_R b (- e)%Z = / zpow_R b e.
Proof.
  intros b e Hb.
  rewrite !zpow_R_eq_exp_ln by exact Hb.
  rewrite opp_IZR, <- exp_Ropp. f_equal. ring.
Qed.

Lemma ln_zpow_R : forall (b : R) (e : Z),
  (0 < b)%R -> ln (zpow_R b e) = (IZR e * ln b)%R.
Proof.
  intros b e Hb.
  rewrite zpow_R_eq_exp_ln by exact Hb.
  apply ln_exp.
Qed.

Lemma zpow_R_mult_base : forall (a b : R) (e : Z),
  (0 < a)%R -> (0 < b)%R -> zpow_R (a * b) e = (zpow_R a e * zpow_R b e)%R.
Proof.
  intros a b e Ha Hb.
  rewrite !zpow_R_eq_exp_ln by nra.
  rewrite ln_mult by assumption.
  rewrite Rmult_plus_distr_l, exp_plus.
  reflexivity.
Qed.

(* ============================================================================
 * Section 2: Nonlinear Multiplicative-Rebase Action on N13e.dtuple_R
 * ============================================================================ *)

Definition dtR_pos (b : dtuple_R) : Prop :=
  (0 < dtr_a b)%R /\ Forall (fun x => (0 < x)%R) (dtr_mid b) /\ (0 < dtr_c b)%R.

Fixpoint list_mprod (bs : list R) (es : list Z) : R :=
  match bs, es with
  | b :: bs', e :: es' => (zpow_R b e * list_mprod bs' es')%R
  | _, _ => 1%R
  end.

Definition dt_mprod (b : dtuple_R) (e : dtuple) : R :=
  (zpow_R (dtr_a b) (dt_a e) *
   list_mprod (dtr_mid b) (dt_mid e) *
   zpow_R (dtr_c b) (dt_c e))%R.

Fixpoint list_log_form (bs : list R) (es : list Z) : R :=
  match bs, es with
  | b :: bs', e :: es' => (IZR e * ln b + list_log_form bs' es')%R
  | _, _ => 0%R
  end.

Definition dt_log_form (b : dtuple_R) (e : dtuple) : R :=
  (IZR (dt_a e) * ln (dtr_a b) +
   list_log_form (dtr_mid b) (dt_mid e) +
   IZR (dt_c e) * ln (dtr_c b))%R.

Lemma list_mprod_pos : forall (bs : list R) (es : list Z),
  Forall (fun x => (0 < x)%R) bs -> (0 < list_mprod bs es)%R.
Proof.
  induction bs as [| b bs' IH]; intros [| e es'] Hpos; cbn [list_mprod].
  - lra.
  - lra.
  - lra.
  - inversion Hpos as [| ? ? Hb Hrest]; subst.
    apply Rmult_lt_0_compat; [apply zpow_R_pos; exact Hb | apply IH; exact Hrest].
Qed.

Lemma dt_mprod_pos : forall (b : dtuple_R) (e : dtuple),
  dtR_pos b -> (0 < dt_mprod b e)%R.
Proof.
  intros b e [Ha [Hmid Hc]].
  unfold dt_mprod.
  apply Rmult_lt_0_compat;
    [apply Rmult_lt_0_compat; [apply zpow_R_pos; exact Ha | apply list_mprod_pos; exact Hmid]
    | apply zpow_R_pos; exact Hc].
Qed.

Lemma ln_list_mprod : forall (bs : list R) (es : list Z),
  Forall (fun x => (0 < x)%R) bs ->
  length bs = length es ->
  ln (list_mprod bs es) = list_log_form bs es.
Proof.
  induction bs as [| b bs' IH]; intros [| e es'] Hpos Hlen; cbn [length] in Hlen; try discriminate.
  - cbn [list_mprod list_log_form]. exact ln_1.
  - inversion Hpos as [| ? ? Hb Hrest]; subst.
    assert (Hlen' : length bs' = length es') by lia.
    cbn [list_mprod list_log_form].
    rewrite ln_mult by (first [apply zpow_R_pos; exact Hb | apply list_mprod_pos; exact Hrest]).
    rewrite ln_zpow_R by exact Hb.
    rewrite (IH es' Hrest Hlen').
    reflexivity.
Qed.

Lemma ln_dt_mprod : forall (b : dtuple_R) (e : dtuple),
  dtR_pos b ->
  length (dtr_mid b) = length (dt_mid e) ->
  ln (dt_mprod b e) = dt_log_form b e.
Proof.
  intros b e [Ha [Hmid Hc]] Hlen.
  unfold dt_mprod, dt_log_form.
  rewrite ln_mult by
    (first [apply Rmult_lt_0_compat; [apply zpow_R_pos; exact Ha | apply list_mprod_pos; exact Hmid]
           | apply zpow_R_pos; exact Hc]).
  rewrite ln_mult by (first [apply zpow_R_pos; exact Ha | apply list_mprod_pos; exact Hmid]).
  rewrite !ln_zpow_R by assumption.
  rewrite ln_list_mprod by assumption.
  reflexivity.
Qed.

Fixpoint rebase_list (ba : R) (s : Z) (bs : list R) (qs : list Z) : list R :=
  match bs, qs with
  | b :: bs', q :: qs' => (b * zpow_R ba (s * q))%R :: rebase_list ba s bs' qs'
  | _, _ => []
  end.

Definition dkuttaka_rebase_op (op : dkuttaka_op) (b : dtuple_R) : dtuple_R :=
  let ba := dtr_a b in
  let s := op_s op in
  let bc_new := (dtr_c b * zpow_R ba (s * op_qlast op))%R in
  match dtr_mid b, op_qmid op with
  | [], _ => mk_dtR bc_new [] (zpow_R ba s)
  | bm0 :: bms, q0 :: qms =>
      mk_dtR (bm0 * zpow_R ba (s * q0))%R (rebase_list ba s bms qms ++ [bc_new]) (zpow_R ba s)
  | bm0 :: bms, [] =>
      mk_dtR bm0 (bms ++ [bc_new]) (zpow_R ba s)
  end.

Lemma rebase_list_pos : forall (ba : R) (s : Z) (bs : list R) (qs : list Z),
  (0 < ba)%R ->
  Forall (fun x => (0 < x)%R) bs ->
  Forall (fun x => (0 < x)%R) (rebase_list ba s bs qs).
Proof.
  intros ba s.
  induction bs as [| b bs' IH]; intros [| q qs'] Hba Hpos; cbn [rebase_list].
  - constructor.
  - constructor.
  - constructor.
  - inversion Hpos as [| ? ? Hb Hrest]; subst.
    constructor.
    + apply Rmult_lt_0_compat; [exact Hb | apply zpow_R_pos; exact Hba].
    + apply IH; [exact Hba | exact Hrest].
Qed.

Lemma rebase_list_length : forall (ba : R) (s : Z) (bs : list R) (qs : list Z),
  length bs = length qs ->
  length (rebase_list ba s bs qs) = length bs.
Proof.
  intros ba s.
  induction bs as [| b bs' IH]; intros [| q qs'] Hlen; cbn [length] in Hlen; try discriminate.
  - reflexivity.
  - cbn [rebase_list length]. f_equal. apply IH. lia.
Qed.

Lemma dkuttaka_rebase_op_pos : forall (op : dkuttaka_op) (b : dtuple_R),
  dtR_pos b -> dtR_pos (dkuttaka_rebase_op op b).
Proof.
  intros op [ba bmid bc] [Ha [Hmid Hc]].
  unfold dkuttaka_rebase_op, dtR_pos; cbn [dtr_a dtr_mid dtr_c] in *.
  assert (Hbc : (0 < bc * zpow_R ba (op_s op * op_qlast op))%R)
    by (apply Rmult_lt_0_compat; [exact Hc | apply zpow_R_pos; exact Ha]).
  assert (Hbs : (0 < zpow_R ba (op_s op))%R) by (apply zpow_R_pos; exact Ha).
  destruct bmid as [| bm0 bms].
  - repeat split; cbn [dtr_a dtr_mid dtr_c]; [exact Hbc | constructor | exact Hbs].
  - inversion Hmid as [| ? ? Hbm0 Hbms]; subst.
    destruct (op_qmid op) as [| q0 qms]; cbn [dtr_a dtr_mid dtr_c]; repeat split.
    + exact Hbm0.
    + apply Forall_app; split; [exact Hbms | constructor; [exact Hbc | constructor]].
    + exact Hbs.
    + apply Rmult_lt_0_compat; [exact Hbm0 | apply zpow_R_pos; exact Ha].
    + apply Forall_app; split;
        [apply rebase_list_pos; [exact Ha | exact Hbms] | constructor; [exact Hbc | constructor]].
    + exact Hbs.
Qed.

Lemma dkuttaka_rebase_op_mid_len : forall (op : dkuttaka_op) (b : dtuple_R),
  length (dtr_mid b) = length (op_qmid op) ->
  length (dtr_mid (dkuttaka_rebase_op op b)) = length (dtr_mid b).
Proof.
  intros op [ba bmid bc] Hlen.
  unfold dkuttaka_rebase_op; cbn [dtr_mid] in *.
  destruct bmid as [| bm0 bms]; destruct (op_qmid op) as [| q0 qms]; cbn [length] in Hlen;
    try discriminate.
  - reflexivity.
  - cbn [dtr_mid]. rewrite length_app, rebase_list_length by lia. cbn [length]. lia.
Qed.

Lemma list_mprod_app_singleton : forall (bs : list R) (es : list Z) (b : R) (c : Z),
  length bs = length es ->
  list_mprod (bs ++ [b]) (es ++ [c]) = (list_mprod bs es * zpow_R b c)%R.
Proof.
  induction bs as [| b0 bs' IH]; intros [| e0 es'] b c Hlen; cbn [length] in Hlen;
    try discriminate.
  - cbn [app list_mprod]. ring.
  - cbn [app list_mprod]. rewrite IH by lia. ring.
Qed.

Lemma list_mprod_rebase : forall (ba : R) (s : Z) (bs : list R) (qs es : list Z),
  (0 < ba)%R ->
  Forall (fun x => (0 < x)%R) bs ->
  length bs = length qs ->
  length bs = length es ->
  list_mprod (rebase_list ba s bs qs) es =
  (list_mprod bs es * zpow_R ba (s * dot_z qs es))%R.
Proof.
  intros ba s.
  induction bs as [| b bs' IH]; intros [| q qs'] [| e es'] Hba Hpos Hlq Hle;
    cbn [length] in Hlq, Hle; try discriminate.
  - cbn [rebase_list list_mprod dot_z].
    replace (s * 0)%Z with 0%Z by ring.
    cbn [zpow_R]. ring.
  - inversion Hpos as [| ? ? Hb Hrest]; subst.
    cbn [rebase_list list_mprod dot_z].
    rewrite IH by (first [exact Hba | exact Hrest | lia]).
    rewrite zpow_R_mult_base by (first [exact Hb | apply zpow_R_pos; exact Hba]).
    rewrite zpow_R_mul by exact Hba.
    transitivity ((zpow_R b e * list_mprod bs' es') *
                  (zpow_R ba (s * q * e) * zpow_R ba (s * dot_z qs' es')))%R; [ring |].
    rewrite <- zpow_R_add by exact Hba.
    replace (s * (q * e + dot_z qs' es'))%Z
      with ((s * q) * e + s * dot_z qs' es')%Z by ring.
    ring.
Qed.

Theorem dkuttaka_rebase_op_mprod_inv : forall (op : dkuttaka_op) (b : dtuple_R) (e : dtuple),
  dtR_pos b ->
  (op_s op * op_s op = 1)%Z ->
  length (dtr_mid b) = length (dt_mid e) ->
  length (op_qmid op) = length (dt_mid e) ->
  dt_mprod (dkuttaka_rebase_op op b) (dkuttaka_op_fwd op e) = dt_mprod b e.
Proof.
  intros op [ba bmid bc] [a mid c] [Hba [Hmid Hbc]] Hs Hlen_b Hlen_q.
  cbn [dtr_a dtr_mid dtr_c dt_a dt_mid dt_c] in *.
  set (s := op_s op) in *.
  set (ql := op_qlast op) in *.
  unfold dkuttaka_rebase_op, dkuttaka_op_fwd, dt_shift, dt_mprod.
  cbn [dtr_a dtr_mid dtr_c dt_a dt_mid dt_c].
  destruct mid as [| m0 ms]; destruct bmid as [| bm0 bms]; destruct (op_qmid op) as [| q0 qms];
    cbn [length] in Hlen_b, Hlen_q; try discriminate.
  - cbn [dt_a dt_mid dt_c dtr_a dtr_mid dtr_c dot_z list_mprod].
    rewrite zpow_R_mult_base by (first [exact Hbc | apply zpow_R_pos; exact Hba]).
    rewrite !zpow_R_mul by exact Hba.
    transitivity ((zpow_R ba (s * ql * c) * zpow_R ba (s * (s * a - 0 - ql * c))) * zpow_R bc c)%R;
      [fold s ql; ring |].
    rewrite <- zpow_R_add by exact Hba.
    replace (s * ql * c + s * (s * a - 0 - ql * c))%Z with ((s * s) * a)%Z by ring.
    rewrite Hs, Z.mul_1_l.
    ring.
  - inversion Hmid as [| ? ? Hbm0 Hbms]; subst.
    cbn [dt_a dt_mid dt_c dtr_a dtr_mid dtr_c dot_z list_mprod].
    rewrite list_mprod_app_singleton by (rewrite rebase_list_length by lia; lia).
    rewrite list_mprod_rebase by (first [exact Hba | exact Hbms | lia]).
    rewrite !zpow_R_mult_base by (first [exact Hbm0 | exact Hbc | apply zpow_R_pos; exact Hba]).
    rewrite !zpow_R_mul by exact Hba.
    set (r_new := (s * a - (q0 * m0 + dot_z qms ms) - ql * c)%Z).
    set (p_mid := list_mprod bms ms).
    transitivity
      (zpow_R bm0 m0 * p_mid * zpow_R bc c *
       (zpow_R ba (s * q0 * m0) * zpow_R ba (s * dot_z qms ms) *
        zpow_R ba (s * ql * c) * zpow_R ba (s * r_new)))%R;
      [unfold r_new, p_mid; fold s ql; ring |].
    rewrite <- !zpow_R_add by exact Hba.
    replace (s * q0 * m0 + s * dot_z qms ms + s * ql * c + s * r_new)%Z
      with ((s * s) * a)%Z by (unfold r_new; ring).
    rewrite Hs, Z.mul_1_l.
    ring.
Qed.

Theorem dkuttaka_rebase_op_log_form_inv : forall (op : dkuttaka_op) (b : dtuple_R) (e : dtuple),
  dtR_pos b ->
  (op_s op * op_s op = 1)%Z ->
  length (dtr_mid b) = length (dt_mid e) ->
  length (op_qmid op) = length (dt_mid e) ->
  dt_log_form (dkuttaka_rebase_op op b) (dkuttaka_op_fwd op e) = dt_log_form b e.
Proof.
  intros op b e Hpos Hs Hlb Hlq.
  rewrite <- (ln_dt_mprod b e) by assumption.
  rewrite <- ln_dt_mprod.
  - rewrite dkuttaka_rebase_op_mprod_inv by assumption. reflexivity.
  - apply dkuttaka_rebase_op_pos; exact Hpos.
  - rewrite dkuttaka_rebase_op_mid_len by lia.
    rewrite Hlb.
    unfold dkuttaka_op_fwd, dt_shift.
    destruct (dt_mid e) as [| m0 ms]; cbn [dt_mid length]; [reflexivity |].
    rewrite length_app. cbn [length]. lia.
Qed.

(* ============================================================================
 * Section 3: Iterated Chain Rebase & Master Theorem
 * ============================================================================ *)

Fixpoint dkuttaka_rebase_chain (ch : list dkuttaka_op) (b : dtuple_R) : dtuple_R :=
  match ch with
  | [] => b
  | op :: rest => dkuttaka_rebase_op op (dkuttaka_rebase_chain rest b)
  end.

Lemma dt_shift_mid_length : forall (t : dtuple) (r : Z),
  length (dt_mid (dt_shift t r)) = length (dt_mid t).
Proof.
  intros [a mid c] r. unfold dt_shift. cbn [dt_mid].
  destruct mid as [| m ms]; [reflexivity |].
  cbn [dt_mid]. rewrite length_app. cbn [length]. lia.
Qed.

Lemma dkuttaka_rebase_chain_inv :
  forall (ch : list dkuttaka_op) (b : dtuple_R) (e : dtuple),
    dtR_pos b ->
    dchain_valid ch ->
    Forall (fun op => length (op_qmid op) = length (dt_mid e)) ch ->
    length (dtr_mid b) = length (dt_mid e) ->
    dtR_pos (dkuttaka_rebase_chain ch b) /\
    length (dt_mid (dchain_fwd ch e)) = length (dt_mid e) /\
    length (dtr_mid (dkuttaka_rebase_chain ch b)) = length (dt_mid (dchain_fwd ch e)) /\
    dt_mprod (dkuttaka_rebase_chain ch b) (dchain_fwd ch e) = dt_mprod b e /\
    dt_log_form (dkuttaka_rebase_chain ch b) (dchain_fwd ch e) = dt_log_form b e.
Proof.
  induction ch as [| op rest IH]; intros b e Hpos Hval Hqlen Hblen.
  - cbn [dkuttaka_rebase_chain dchain_fwd].
    split; [exact Hpos | split; [reflexivity | split; [exact Hblen | split; reflexivity]]].
  - inversion Hval as [| ? ? Hs Hval_rest]; subst.
    inversion Hqlen as [| ? ? Hq Hqlen_rest]; subst.
    destruct (IH b e Hpos Hval_rest Hqlen_rest Hblen)
      as [Hpos_r [Hmid_r [Hblen_r [Hmprod_r Hlog_r]]]].
    cbn [dkuttaka_rebase_chain dchain_fwd].
    assert (Hmid_fwd : length (dt_mid (dkuttaka_op_fwd op (dchain_fwd rest e))) = length (dt_mid e)).
    { unfold dkuttaka_op_fwd. rewrite dt_shift_mid_length. exact Hmid_r. }
    assert (Hq_cur : length (op_qmid op) = length (dt_mid (dchain_fwd rest e))) by lia.
    split; [| split; [| split; [| split]]].
    + apply dkuttaka_rebase_op_pos; exact Hpos_r.
    + exact Hmid_fwd.
    + rewrite dkuttaka_rebase_op_mid_len by lia. lia.
    + rewrite dkuttaka_rebase_op_mprod_inv by assumption. exact Hmprod_r.
    + rewrite dkuttaka_rebase_op_log_form_inv by assumption. exact Hlog_r.
Qed.

Lemma dkuttaka_ext_iter_inv : forall (k : nat) (e : dtuple),
  let st := dkuttaka_ext_iter k e in
  dke_t st = dkuttaka_iter k e /\
  Forall (fun op => length (op_qmid op) = length (dt_mid e)) (dke_chain st) /\
  length (dt_mid (dke_t st)) = length (dt_mid e).
Proof.
  induction k as [| k' IH]; intro e.
  - cbn [dkuttaka_ext_iter dkuttaka_iter dke_t dke_chain].
    repeat split; try reflexivity; constructor.
  - cbn [dkuttaka_ext_iter dkuttaka_iter].
    destruct (IH e) as [Ht [Hqlen Hmid]].
    set (st := dkuttaka_ext_iter k' e) in *.
    unfold dkuttaka_ext_step, dkuttaka_step.
    rewrite Ht in *.
    destruct (Z.eqb (dt_c (dkuttaka_iter k' e)) 0).
    + split; [exact Ht | split; [exact Hqlen | rewrite Ht; exact Hmid]].
    + pose proof (dkuttaka_reduce_mid_spec (dt_a (dkuttaka_iter k' e)) (dt_mid (dkuttaka_iter k' e)))
        as [Hrem Hq_len].
      destruct (dkuttaka_reduce_mid (dt_a (dkuttaka_iter k' e)) (dt_mid (dkuttaka_iter k' e)))
        as [qs r_mid]; cbn [fst snd dke_t dke_chain] in *.
      split; [| split].
      * reflexivity.
      * constructor; [cbn [op_qmid]; lia | exact Hqlen].
      * rewrite dt_shift_mid_length. exact Hmid.
Qed.

Lemma dkuttaka_ext_iter_t_eq : forall (k : nat) (e : dtuple),
  dke_t (dkuttaka_ext_iter k e) = dkuttaka_iter k e.
Proof.
  intros k e. exact (proj1 (dkuttaka_ext_iter_inv k e)).
Qed.

Lemma dkuttaka_ext_iter_qmid_len : forall (k : nat) (e : dtuple),
  Forall (fun op => length (op_qmid op) = length (dt_mid e)) (dke_chain (dkuttaka_ext_iter k e)).
Proof.
  intros k e. exact (proj1 (proj2 (dkuttaka_ext_iter_inv k e))).
Qed.

Theorem dkuttaka_nonlinear_rebase_chain_master :
  forall (k : nat) (b : dtuple_R) (e : dtuple),
    dtR_pos b ->
    length (dtr_mid b) = length (dt_mid e) ->
    let st := dkuttaka_ext_iter k e in
    let b' := dkuttaka_rebase_chain (dke_chain st) b in
    dtR_pos b' /\
    length (dtr_mid b') = length (dt_mid (dke_t st)) /\
    dt_mprod b' (dke_t st) = dt_mprod b e /\
    dt_log_form b' (dke_t st) = dt_log_form b e /\
    2 ^ Z.of_nat k * Z.abs (dt_c (dke_t st)) <= Z.abs (dt_c e) /\
    list_gcd (dt_to_list (dke_t st)) = list_gcd (dt_to_list e).
Proof.
  intros k b e Hpos Hlen st b'.
  destruct (dkuttaka_bezout_unimodular_inv k e) as [Hfwd [_ _]].
  pose proof (dkuttaka_ext_iter_valid k e) as Hval.
  pose proof (dkuttaka_ext_iter_qmid_len k e) as Hqlen.
  fold st in Hfwd, Hval, Hqlen.
  destruct (dkuttaka_rebase_chain_inv (dke_chain st) b e Hpos Hval Hqlen Hlen)
    as [Hpos' [_ [Hlen' [Hmprod Hlog]]]].
  fold b' in Hpos', Hlen', Hmprod, Hlog.
  rewrite <- Hfwd in Hlen', Hmprod, Hlog.
  split; [exact Hpos' | split; [exact Hlen' | split; [exact Hmprod | split; [exact Hlog | split]]]].
  - unfold st. rewrite dkuttaka_ext_iter_t_eq. apply dkuttaka_halving.
  - unfold st. rewrite dkuttaka_ext_iter_t_eq. apply dkuttaka_gcd_inv.
Qed.

(* ============================================================================
 * Section 4: Constructive d-Variable Linear Diophantine Solver
 * ============================================================================ *)

Lemma dot_z_scale_l : forall (m : Z) (cs xs : list Z),
  dot_z (map (Z.mul m) cs) xs = m * dot_z cs xs.
Proof.
  intros m cs.
  induction cs as [| c cs' IH]; intros [| x xs']; cbn [map dot_z]; try ring.
  rewrite IH. ring.
Qed.

Lemma list_gcd_divides_dot_z : forall (cs xs : list Z),
  Z.divide (list_gcd xs) (dot_z cs xs).
Proof.
  intros cs xs; revert cs.
  induction xs as [| x xs' IH]; intros [| c cs']; cbn [list_gcd dot_z].
  - apply Z.divide_0_r.
  - apply Z.divide_0_r.
  - apply Z.divide_0_r.
  - apply Z.divide_add_r.
    + apply Z.divide_mul_r. apply Z.gcd_divide_l.
    + apply Z.divide_trans with (list_gcd xs'); [apply Z.gcd_divide_r | apply IH].
Qed.

Lemma list_bezout_witness : forall (xs : list Z),
  exists cs : list Z, length cs = length xs /\ dot_z cs xs = list_gcd xs.
Proof.
  induction xs as [| x xs' [cs' [Hlen Hdot]]].
  - exists []. split; reflexivity.
  - destruct (kuttaka_bezout_gcd x (list_gcd xs')) as [_ [Habs Hlin]].
    set (st := kuttaka_ext_iter (Z.to_nat (Z.abs (list_gcd xs'))) x (list_gcd xs')) in *.
    cbn [list_gcd].
    destruct (Z_le_gt_dec 0 (ke_a st)) as [Hnn | Hneg].
    + exists (m11 (ke_M st) :: map (Z.mul (m12 (ke_M st))) cs').
      cbn [length dot_z]. split.
      * rewrite length_map, Hlen. reflexivity.
      * rewrite dot_z_scale_l, Hdot. lia.
    + exists (- m11 (ke_M st) :: map (Z.mul (- m12 (ke_M st))) cs').
      cbn [length dot_z]. split.
      * rewrite length_map, Hlen. reflexivity.
      * rewrite dot_z_scale_l, Hdot, !Z.mul_opp_l. lia.
Qed.

Theorem list_linear_diophantine_iff : forall (xs : list Z) (rhs : Z),
  (exists cs : list Z, length cs = length xs /\ dot_z cs xs = rhs) <->
  Z.divide (list_gcd xs) rhs.
Proof.
  intros xs rhs. split.
  - intros [cs [_ Hdot]]. rewrite <- Hdot. apply list_gcd_divides_dot_z.
  - intros [k Hk].
    destruct (list_bezout_witness xs) as [cs [Hlen Hdot]].
    exists (map (Z.mul k) cs).
    split.
    + rewrite length_map. exact Hlen.
    + rewrite dot_z_scale_l, Hdot. symmetry; exact Hk.
Qed.

Lemma dt_to_list_length : forall (t : dtuple),
  length (dt_to_list t) = dt_dim t.
Proof.
  intros [a mid c]. unfold dt_to_list, dt_dim. cbn [dt_a dt_mid dt_c length].
  rewrite length_app. cbn [length]. lia.
Qed.

Theorem dkuttaka_linear_diophantine_iff : forall (t : dtuple) (rhs : Z),
  (exists cs : list Z, length cs = dt_dim t /\ dot_z cs (dt_to_list t) = rhs) <->
  Z.divide (list_gcd (dt_to_list t)) rhs.
Proof.
  intros t rhs.
  rewrite <- (dt_to_list_length t).
  apply list_linear_diophantine_iff.
Qed.

Corollary dkuttaka_iter_diophantine_iff : forall (k : nat) (t : dtuple) (rhs : Z),
  (exists cs : list Z,
    length cs = dt_dim (dkuttaka_iter k t) /\ dot_z cs (dt_to_list (dkuttaka_iter k t)) = rhs) <->
  (exists cs : list Z, length cs = dt_dim t /\ dot_z cs (dt_to_list t) = rhs).
Proof.
  intros k t rhs.
  rewrite !dkuttaka_linear_diophantine_iff, dkuttaka_gcd_inv.
  reflexivity.
Qed.
