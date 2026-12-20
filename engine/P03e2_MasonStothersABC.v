(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P03e2_MasonStothersABC.v — Univariate Polynomials over R &
 *   Unconditional Mason-Stothers Polynomial ABC Theorem (lowered from P87af2)
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Ranalysis1 Bool.
From SBP Require Import N27_RebaseIntegralLine P03e_HalfSpacePolyhedron.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 6. UNIVARIATE POLYNOMIALS OVER R & UNCONDITIONAL MASON-STOTHERS ABC       *)
(** ========================================================================= *)

Module LocalForcePolyhedronDef.
  Definition local_force_polyhedron (F_plus F_minus B : R) : list HalfSpace :=
    [ mk_halfspace [1; -1] B;
      mk_halfspace [-1; 1] (F_minus - F_plus) ].
End LocalForcePolyhedronDef.
Export LocalForcePolyhedronDef.

Definition rpoly : Type := list R.

Fixpoint rpoly_eval (P : rpoly) (x : R) : R :=
  match P with
  | [] => 0
  | a :: rest => a + x * rpoly_eval rest x
  end.

Fixpoint rpoly_add (P Q : rpoly) : rpoly :=
  match P, Q with
  | [], _ => Q
  | _, [] => P
  | a :: Pr, b :: Qr => (a + b) :: rpoly_add Pr Qr
  end.

Fixpoint rpoly_scale (c : R) (P : rpoly) : rpoly :=
  match P with
  | [] => []
  | a :: Pr => (c * a) :: rpoly_scale c Pr
  end.

Definition rpoly_sub (P Q : rpoly) : rpoly :=
  rpoly_add P (rpoly_scale (- 1) Q).

Fixpoint rpoly_mul_aux (P Q : rpoly) : rpoly :=
  match P with
  | [] => []
  | [a] => rpoly_scale a Q
  | a :: Ar => rpoly_add (rpoly_scale a Q) (0 :: rpoly_mul_aux Ar Q)
  end.

Definition rpoly_mul (P Q : rpoly) : rpoly :=
  match Q with
  | [] => []
  | _ => rpoly_mul_aux P Q
  end.

Fixpoint rpoly_deriv_shift (k : nat) (P : rpoly) : rpoly :=
  match P with
  | [] => []
  | a :: rest => (INR k * a) :: rpoly_deriv_shift (S k) rest
  end.

Definition rpoly_deriv (P : rpoly) : rpoly :=
  match P with
  | [] => []
  | _ :: rest => rpoly_deriv_shift 1%nat rest
  end.

Fixpoint rpoly_pow (P : rpoly) (n : nat) : rpoly :=
  match n with
  | O => [1]
  | S k => rpoly_mul P (rpoly_pow P k)
  end.

Definition rpoly_eq (P Q : rpoly) : Prop :=
  forall x : R, rpoly_eval P x = rpoly_eval Q x.

Definition rpoly_divides (D P : rpoly) : Prop :=
  exists Q : rpoly, rpoly_eq P (rpoly_mul D Q).

Lemma rpoly_eval_add : forall P Q x,
  rpoly_eval (rpoly_add P Q) x = rpoly_eval P x + rpoly_eval Q x.
Proof.
  induction P as [| a Pr IH]; intros [| b Qr] x; simpl; try ring.
  rewrite IH; ring.
Qed.

Lemma rpoly_eval_scale : forall c P x,
  rpoly_eval (rpoly_scale c P) x = c * rpoly_eval P x.
Proof.
  intros c P. induction P as [| a Pr IH]; intro x; simpl; [ring | rewrite IH; ring].
Qed.

Lemma rpoly_eval_sub : forall P Q x,
  rpoly_eval (rpoly_sub P Q) x = rpoly_eval P x - rpoly_eval Q x.
Proof.
  intros P Q x. unfold rpoly_sub.
  rewrite rpoly_eval_add, rpoly_eval_scale. ring.
Qed.

Lemma rpoly_eval_mul_aux : forall P Q x,
  rpoly_eval (rpoly_mul_aux P Q) x = rpoly_eval P x * rpoly_eval Q x.
Proof.
  induction P as [| a [| b Br] IH]; intros Q x.
  - simpl; ring.
  - cbn [rpoly_mul_aux rpoly_eval]. rewrite rpoly_eval_scale. ring.
  - change (rpoly_mul_aux (a :: b :: Br) Q)
      with (rpoly_add (rpoly_scale a Q) (0 :: rpoly_mul_aux (b :: Br) Q)).
    rewrite rpoly_eval_add, rpoly_eval_scale.
    cbn [rpoly_eval]. rewrite IH. cbn [rpoly_eval]. ring.
Qed.

Lemma rpoly_eval_mul : forall P Q x,
  rpoly_eval (rpoly_mul P Q) x = rpoly_eval P x * rpoly_eval Q x.
Proof.
  intros P [| b Qr] x.
  - unfold rpoly_mul; cbn [rpoly_eval]; ring.
  - unfold rpoly_mul; apply rpoly_eval_mul_aux.
Qed.

Lemma rpoly_eval_pow : forall P n x,
  rpoly_eval (rpoly_pow P n) x = pow (rpoly_eval P x) n.
Proof.
  intros P n x. induction n as [| k IH].
  - cbn [rpoly_pow rpoly_eval pow]. ring.
  - cbn [rpoly_pow pow]. rewrite rpoly_eval_mul, IH. reflexivity.
Qed.

Lemma rpoly_add_length : forall P Q,
  length (rpoly_add P Q) = Nat.max (length P) (length Q).
Proof.
  induction P as [| a Pr IH]; intros [| b Qr]; simpl; try lia.
  rewrite IH. lia.
Qed.

Lemma rpoly_scale_length : forall c P,
  length (rpoly_scale c P) = length P.
Proof.
  intros c P. induction P as [| a Pr IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma rpoly_sub_length : forall P Q,
  length (rpoly_sub P Q) = Nat.max (length P) (length Q).
Proof.
  intros P Q. unfold rpoly_sub.
  rewrite rpoly_add_length, rpoly_scale_length. reflexivity.
Qed.

Lemma rpoly_deriv_shift_length : forall k P,
  length (rpoly_deriv_shift k P) = length P.
Proof.
  intros k P. revert k. induction P as [| a rest IH]; intro k; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma rpoly_deriv_length : forall P,
  length (rpoly_deriv P) = (length P - 1)%nat.
Proof.
  intros [| a rest]; simpl; [reflexivity | rewrite rpoly_deriv_shift_length; lia].
Qed.

Lemma rpoly_mul_nil_l : forall Q, rpoly_mul [] Q = [].
Proof.
  intros [| b Qr]; reflexivity.
Qed.

Lemma rpoly_mul_nil_r : forall P, rpoly_mul P [] = [].
Proof.
  intro P; reflexivity.
Qed.

Lemma rpoly_mul_nonnil : forall P Q,
  P <> [] -> Q <> [] -> rpoly_mul P Q <> [].
Proof.
  intros [| a [| b Br]] [| q Qr] HP HQ; try congruence; unfold rpoly_mul; simpl; congruence.
Qed.

Lemma rpoly_mul_length : forall P Q,
  P <> [] -> Q <> [] ->
  (length (rpoly_mul P Q) <= length P + length Q - 1)%nat.
Proof.
  intros P Q HP HQ. destruct Q as [| q Qr]; [contradiction |].
  unfold rpoly_mul.
  induction P as [| a Pr IH]; [contradiction |].
  destruct Pr as [| b Br].
  - cbn [rpoly_mul_aux]. rewrite rpoly_scale_length. simpl; lia.
  - change (rpoly_mul_aux (a :: b :: Br) (q :: Qr))
      with (rpoly_add (rpoly_scale a (q :: Qr)) (0 :: rpoly_mul_aux (b :: Br) (q :: Qr))).
    rewrite rpoly_add_length, rpoly_scale_length.
    cbn [length].
    assert (Hsub : (length (rpoly_mul_aux (b :: Br) (q :: Qr)) <=
                    length (b :: Br) + length (q :: Qr) - 1)%nat)
      by (apply IH; discriminate).
    cbn [length] in Hsub. lia.
Qed.

Lemma rpoly_mul_length_any : forall P Q,
  (length (rpoly_mul P Q) <= length P + length Q - 1)%nat.
Proof.
  intros [| a Pr] [| b Qr];
    [rewrite rpoly_mul_nil_l; simpl; lia
    | rewrite rpoly_mul_nil_l; simpl; lia
    | rewrite rpoly_mul_nil_r; simpl; lia
    | apply rpoly_mul_length; discriminate].
Qed.

Lemma rpoly_deriv_shift_S : forall k P x,
  rpoly_eval (rpoly_deriv_shift (S k) P) x =
  rpoly_eval (rpoly_deriv_shift k P) x + rpoly_eval P x.
Proof.
  intros k P. revert k. induction P as [| a rest IH]; intros k x;
    cbn [rpoly_deriv_shift rpoly_eval]; [ring |].
  rewrite IH, S_INR. ring.
Qed.

Lemma rpoly_deriv_shift_0 : forall P x,
  rpoly_eval (rpoly_deriv_shift 0 P) x = x * rpoly_eval (rpoly_deriv P) x.
Proof.
  intros [| a rest] x; simpl; [ring | ring].
Qed.

Lemma rpoly_deriv_cons : forall a rest x,
  rpoly_eval (rpoly_deriv (a :: rest)) x =
  rpoly_eval rest x + x * rpoly_eval (rpoly_deriv rest) x.
Proof.
  intros a rest x. cbn [rpoly_deriv].
  rewrite rpoly_deriv_shift_S, rpoly_deriv_shift_0. ring.
Qed.

Theorem rpoly_deriv_lim : forall P x,
  derivable_pt_lim (rpoly_eval P) x (rpoly_eval (rpoly_deriv P) x).
Proof.
  induction P as [| a rest IH]; intro x.
  - cbn [rpoly_eval rpoly_deriv].
    apply (derivable_pt_lim_ext_eq (fct_cte 0) _ x 0);
      [intro t; reflexivity | apply derivable_pt_lim_const].
  - rewrite rpoly_deriv_cons.
    assert (Hmul : derivable_pt_lim (fun t => t * rpoly_eval rest t) x
                     (1 * rpoly_eval rest x + x * rpoly_eval (rpoly_deriv rest) x)).
    { apply (derivable_pt_lim_ext_eq (mult_fct id (rpoly_eval rest))).
      - intro t; reflexivity.
      - apply derivable_pt_lim_mult; [apply derivable_pt_lim_id | apply IH]. }
    assert (Hadd : derivable_pt_lim (fun t => a + t * rpoly_eval rest t) x
                     (0 + (1 * rpoly_eval rest x + x * rpoly_eval (rpoly_deriv rest) x))).
    { apply (derivable_pt_lim_ext_eq (plus_fct (fct_cte a) (fun t => t * rpoly_eval rest t))).
      - intro t; reflexivity.
      - apply derivable_pt_lim_plus; [apply derivable_pt_lim_const | exact Hmul]. }
    apply (derivable_pt_lim_ext_eq (fun t => a + t * rpoly_eval rest t) (rpoly_eval (a :: rest)) x _).
    + intro t; reflexivity.
    + replace (rpoly_eval rest x + x * rpoly_eval (rpoly_deriv rest) x)
        with (0 + (1 * rpoly_eval rest x + x * rpoly_eval (rpoly_deriv rest) x)) by ring.
      exact Hadd.
Qed.

(** Horner synthetic division by `(X - r)`. *)
Fixpoint rpoly_div_lin (P : rpoly) (r : R) : rpoly * R :=
  match P with
  | [] => ([], 0)
  | [a] => ([], a)
  | a :: ((_ :: _) as rest) =>
      let '(Q', rem') := rpoly_div_lin rest r in
      (rem' :: Q', a + r * rem')
  end.

Theorem rpoly_div_lin_spec : forall P r,
  let (Q, rem) := rpoly_div_lin P r in
  (forall x, rpoly_eval P x = (x - r) * rpoly_eval Q x + rem) /\
  rem = rpoly_eval P r /\
  (length Q <= length P - 1)%nat.
Proof.
  induction P as [| a rest IH]; intro r.
  - cbn. split; [intro; ring | split; [ring | lia]].
  - destruct rest as [| b rest'].
    + cbn. split; [intro; ring | split; [ring | lia]].
    + change (rpoly_div_lin (a :: b :: rest') r)
        with (let '(Q', rem') := rpoly_div_lin (b :: rest') r in
              (rem' :: Q', a + r * rem')).
      specialize (IH r).
      destruct (rpoly_div_lin (b :: rest') r) as [Q' rem'].
      destruct IH as [Heval [Hrem Hlen]].
      split; [| split].
      * intro x.
        change (rpoly_eval (a :: b :: rest') x) with (a + x * rpoly_eval (b :: rest') x).
        change (rpoly_eval (rem' :: Q') x) with (rem' + x * rpoly_eval Q' x).
        rewrite Heval. ring.
      * change (rpoly_eval (a :: b :: rest') r) with (a + r * rpoly_eval (b :: rest') r).
        rewrite Hrem. reflexivity.
      * cbn [length] in *. lia.
Qed.

Corollary rpoly_root_factor : forall P r d,
  rpoly_eval P r = 0 ->
  (length P <= S d)%nat ->
  exists Q : rpoly,
    (length Q <= d)%nat /\
    forall x : R, rpoly_eval P x = (x - r) * rpoly_eval Q x.
Proof.
  intros P r d Hroot Hlen.
  pose proof (rpoly_div_lin_spec P r) as Hspec.
  destruct (rpoly_div_lin P r) as [Q rem].
  destruct Hspec as [Heval [Hrem Hqlen]].
  exists Q. split; [lia |].
  intro x. rewrite Heval, Hrem, Hroot. ring.
Qed.

Corollary rpoly_const_root_zero : forall P r,
  rpoly_eval P r = 0 ->
  (length P <= 1)%nat ->
  rpoly_eq P [].
Proof.
  intros P r Hroot Hlen x.
  destruct (rpoly_root_factor P r 0%nat Hroot Hlen) as [Q [Hqlen Heval]].
  destruct Q; simpl in Hqlen; [| lia].
  rewrite Heval. cbn [rpoly_eval]. ring.
Qed.

(** Constructive split polynomials, derivatives, Wronskian, and
    continuity-based coprime factor extraction. *)
Definition split_roots : Type := list (R * nat).

Definition split_deg (R_P : split_roots) : nat :=
  fold_right (fun '(_, m) acc => (m + acc)%nat) 0%nat R_P.

Definition split_rad_deg (R_P : split_roots) : nat :=
  length R_P.

Fixpoint split_poly (c : R) (R_P : split_roots) : rpoly :=
  match R_P with
  | [] => [c]
  | (r, m) :: rest => rpoly_mul (rpoly_pow [-r; 1] m) (split_poly c rest)
  end.

Definition rpoly_wronskian (A B : rpoly) : rpoly :=
  rpoly_sub (rpoly_mul (rpoly_deriv A) B) (rpoly_mul A (rpoly_deriv B)).

Lemma rpoly_pow_lin_nonnil : forall r m,
  rpoly_pow [-r; 1] m <> [].
Proof.
  intros r m. induction m as [| k IH]; [discriminate |].
  cbn [rpoly_pow]. apply rpoly_mul_nonnil; [discriminate | exact IH].
Qed.

Lemma rpoly_pow_lin_length : forall r m,
  (length (rpoly_pow ([-r; 1]%R) m) <= m + 1)%nat.
Proof.
  intros r m. induction m as [| k IH]; simpl; [lia |].
  pose proof (rpoly_mul_length [-r; 1] (rpoly_pow [-r; 1] k)
                ltac:(discriminate) (rpoly_pow_lin_nonnil r k)) as Hm.
  cbn [length] in Hm. lia.
Qed.

Lemma split_poly_nonnil : forall c R_P,
  split_poly c R_P <> [].
Proof.
  intros c R_P. induction R_P as [| [r m] rest IH]; simpl; [discriminate |].
  apply rpoly_mul_nonnil; [apply rpoly_pow_lin_nonnil | exact IH].
Qed.

Lemma split_poly_length : forall c R_P,
  (length (split_poly c R_P) <= split_deg R_P + 1)%nat.
Proof.
  intros c R_P. induction R_P as [| [r m] rest IH]; simpl; [lia |].
  pose proof (rpoly_mul_length (rpoly_pow [-r; 1] m) (split_poly c rest)
                (rpoly_pow_lin_nonnil r m) (split_poly_nonnil c rest)) as Hm.
  pose proof (rpoly_pow_lin_length r m) as Hp.
  lia.
Qed.

Lemma split_poly_deriv_length : forall c R_P,
  (length (rpoly_deriv (split_poly c R_P)) <= split_deg R_P)%nat.
Proof.
  intros c R_P. rewrite rpoly_deriv_length.
  pose proof (split_poly_length c R_P). lia.
Qed.

Lemma rpoly_wronskian_split_length : forall c_A c_B R_A R_B,
  (1 <= split_deg R_A + split_deg R_B)%nat ->
  (length (rpoly_wronskian (split_poly c_A R_A) (split_poly c_B R_B)) <=
   split_deg R_A + split_deg R_B)%nat.
Proof.
  intros c_A c_B R_A R_B _.
  unfold rpoly_wronskian. rewrite rpoly_sub_length.
  pose proof (split_poly_length c_A R_A) as HA.
  pose proof (split_poly_length c_B R_B) as HB.
  pose proof (split_poly_deriv_length c_A R_A) as HdA.
  pose proof (split_poly_deriv_length c_B R_B) as HdB.
  assert (H1 : (length (rpoly_mul (rpoly_deriv (split_poly c_A R_A)) (split_poly c_B R_B)) <=
                split_deg R_A + split_deg R_B)%nat).
  { destruct (rpoly_deriv (split_poly c_A R_A)) as [| a ar] eqn:E.
    - rewrite rpoly_mul_nil_l; simpl; lia.
    - pose proof (rpoly_mul_length (a :: ar) (split_poly c_B R_B)
                    ltac:(discriminate) (split_poly_nonnil c_B R_B)) as Hm.
      cbn [length] in *. lia. }
  assert (H2 : (length (rpoly_mul (split_poly c_A R_A) (rpoly_deriv (split_poly c_B R_B))) <=
                split_deg R_A + split_deg R_B)%nat).
  { destruct (rpoly_deriv (split_poly c_B R_B)) as [| b br] eqn:E.
    - rewrite rpoly_mul_nil_r; simpl; lia.
    - pose proof (rpoly_mul_length (split_poly c_A R_A) (b :: br)
                    (split_poly_nonnil c_A R_A) ltac:(discriminate)) as Hm.
      cbn [length] in *. lia. }
  lia.
Qed.

Lemma rpoly_eq_away_from_r : forall P Q r,
  (forall x, x <> r -> rpoly_eval P x = rpoly_eval Q x) ->
  rpoly_eq P Q.
Proof.
  intros P Q r Haway x.
  destruct (Req_dec_T x r) as [-> | Hneq]; [| apply Haway; exact Hneq].
  set (D := rpoly_sub P Q).
  assert (HD_away : forall y, y <> r -> rpoly_eval D y = 0).
  { intros y Hy. unfold D. rewrite rpoly_eval_sub, Haway by exact Hy. ring. }
  assert (HD_cont : continuity_pt (rpoly_eval D) r).
  { apply derivable_continuous_pt. eexists. apply rpoly_deriv_lim. }
  assert (HD_r : rpoly_eval D r = 0).
  { destruct (Req_dec_T (rpoly_eval D r) 0) as [Hz | Hnz]; [exact Hz |].
    exfalso.
    set (eps := Rabs (rpoly_eval D r) / 2).
    assert (Heps : 0 < eps) by (unfold eps; pose proof (Rabs_pos_lt _ Hnz); lra).
    destruct (HD_cont eps Heps) as [alp [Halp Hball]].
    unfold D_x, no_cond in Hball.
    change (dist R_met) with R_dist in Hball.
    set (y := r + alp / 2).
    assert (Hy_neq : y <> r) by (unfold y; lra).
    assert (Hy_dist : R_dist y r < alp).
    { unfold R_dist, y. replace (r + alp / 2 - r) with (alp / 2) by ring.
      rewrite Rabs_pos_eq by lra. lra. }
    pose proof (Hball y (conj (conj I (not_eq_sym Hy_neq)) Hy_dist)) as Hlt.
    unfold R_dist in Hlt. rewrite (HD_away y Hy_neq) in Hlt.
    replace (0 - rpoly_eval D r) with (- rpoly_eval D r) in Hlt by ring.
    rewrite Rabs_Ropp in Hlt. unfold eps in Hlt.
    pose proof (Rabs_pos_lt _ Hnz). lra. }
  unfold D in HD_r. rewrite rpoly_eval_sub in HD_r. lra.
Qed.

Lemma rpoly_eval_lin : forall r x,
  rpoly_eval [-r; 1] x = x - r.
Proof.
  intros r x. cbn [rpoly_eval]. ring.
Qed.

Lemma rpoly_extract_pow : forall W r k,
  rpoly_divides (rpoly_pow [-r; 1] k) W ->
  exists W',
    (length W' <= length W - k)%nat /\
    rpoly_eq W (rpoly_mul (rpoly_pow [-r; 1] k) W').
Proof.
  intros W r k. revert W.
  induction k as [| k' IH]; intros W [Q HQ].
  - exists W. split; [lia |].
    intro x. rewrite rpoly_eval_mul. cbn [rpoly_pow rpoly_eval]. ring.
  - assert (Hroot : rpoly_eval W r = 0).
    { rewrite HQ, rpoly_eval_mul, rpoly_eval_pow, rpoly_eval_lin.
      cbn [pow]. ring. }
    pose proof (rpoly_div_lin_spec W r) as Hdiv.
    destruct (rpoly_div_lin W r) as [W1 rem].
    destruct Hdiv as [Heval [Hrem Hlen1]].
    rewrite Hroot in Hrem. subst rem.
    assert (HW1_eq : forall x, rpoly_eval W x = (x - r) * rpoly_eval W1 x).
    { intro x. rewrite Heval. ring. }
    assert (HW1_div : rpoly_divides (rpoly_pow [-r; 1] k') W1).
    { exists Q. apply (rpoly_eq_away_from_r _ _ r).
      intros x Hxr.
      pose proof (HQ x) as HQx.
      rewrite rpoly_eval_mul, rpoly_eval_pow, rpoly_eval_lin in HQx.
      cbn [pow] in HQx.
      rewrite HW1_eq in HQx.
      rewrite rpoly_eval_mul, rpoly_eval_pow, rpoly_eval_lin.
      rewrite Rmult_assoc in HQx.
      apply Rmult_eq_reg_l with (x - r); [exact HQx | lra]. }
    destruct (IH W1 HW1_div) as [W' [Hlen' HW']].
    exists W'. split; [lia |].
    intro x. rewrite HW1_eq, HW'.
    rewrite !rpoly_eval_mul, !rpoly_eval_pow, !rpoly_eval_lin.
    cbn [pow]. ring.
Qed.

Lemma rpoly_divides_coprime_pow : forall r r' k k' W W',
  r' <> r ->
  rpoly_eq W (rpoly_mul (rpoly_pow [-r; 1] k) W') ->
  rpoly_divides (rpoly_pow [-r'; 1] k') W ->
  rpoly_divides (rpoly_pow [-r'; 1] k') W'.
Proof.
  intros r r' k k'. revert r r' k.
  induction k' as [| m IH]; intros r r' k W W' Hneq Hfac [Q HQ].
  - exists W'. intro x. rewrite rpoly_eval_mul. cbn [rpoly_pow rpoly_eval]. ring.
  - assert (HW_root : rpoly_eval W r' = 0).
    { rewrite HQ, rpoly_eval_mul, rpoly_eval_pow, rpoly_eval_lin.
      cbn [pow]. ring. }
    assert (HW'_root : rpoly_eval W' r' = 0).
    { pose proof (Hfac r') as Hfr.
      rewrite HW_root, rpoly_eval_mul, rpoly_eval_pow, rpoly_eval_lin in Hfr.
      pose proof (pow_nonzero (r' - r) k ltac:(lra)) as Hnz.
      nra. }
    pose proof (rpoly_div_lin_spec W' r') as Hdiv.
    destruct (rpoly_div_lin W' r') as [W1' rem'].
    destruct Hdiv as [Heval' [Hrem' _]].
    rewrite HW'_root in Hrem'. subst rem'.
    assert (HW'_eq : forall x, rpoly_eval W' x = (x - r') * rpoly_eval W1' x).
    { intro x. rewrite Heval'. ring. }
    set (W_next := rpoly_mul (rpoly_pow [-r; 1] k) W1').
    assert (Hnext_div : rpoly_divides (rpoly_pow [-r'; 1] m) W_next).
    { exists Q. apply (rpoly_eq_away_from_r _ _ r').
      intros x Hxr.
      pose proof (HQ x) as HQx.
      rewrite Hfac, rpoly_eval_mul, HW'_eq in HQx.
      rewrite !rpoly_eval_mul, !rpoly_eval_pow, !rpoly_eval_lin in HQx.
      cbn [pow] in HQx.
      unfold W_next. rewrite !rpoly_eval_mul, !rpoly_eval_pow, !rpoly_eval_lin.
      apply Rmult_eq_reg_l with (x - r'); [| lra].
      transitivity ((x - r) ^ k * ((x - r') * rpoly_eval W1' x)); [ring |].
      rewrite HQx. ring. }
    destruct (IH r r' k W_next W1' Hneq (fun _ => eq_refl) Hnext_div) as [Q' HQ'].
    exists Q'. intro x.
    rewrite HW'_eq, (HQ' x).
    rewrite !rpoly_eval_mul, !rpoly_eval_pow, !rpoly_eval_lin.
    cbn [pow]. ring.
Qed.

Theorem rpoly_multiplicity_bound : forall (rks : split_roots) (W : rpoly),
  NoDup (map fst rks) ->
  (forall r k, In (r, k) rks -> rpoly_divides (rpoly_pow [-r; 1] k) W) ->
  (exists x0, rpoly_eval W x0 <> 0) ->
  (fold_right (fun '(_, k) acc => (k + acc)%nat) 0%nat rks <= length W - 1)%nat.
Proof.
  induction rks as [| [r k] rest IH]; intros W Hnd Hdiv [x0 Hnz].
  - simpl; lia.
  - inversion Hnd as [| ? ? HnotIn Hnd_rest]; subst.
    assert (Hkdiv : rpoly_divides (rpoly_pow [-r; 1] k) W)
      by (apply Hdiv; left; reflexivity).
    destruct (rpoly_extract_pow W r k Hkdiv) as [W' [Hlen' HW']].
    assert (Hx0' : rpoly_eval W' x0 <> 0).
    { intro Hz. apply Hnz. rewrite HW', rpoly_eval_mul, Hz. ring. }
    assert (HW'_nonnil : (1 <= length W')%nat).
    { destruct W'; [exfalso; apply Hx0'; reflexivity | simpl; lia]. }
    assert (Hrest_div : forall r' k', In (r', k') rest -> rpoly_divides (rpoly_pow [-r'; 1] k') W').
    { intros r' k' Hin.
      assert (Hrneq : r' <> r).
      { intro Heq; subst r'. apply HnotIn.
        change r with (fst (r, k')). apply in_map. exact Hin. }
      apply (rpoly_divides_coprime_pow r r' k k' W W' Hrneq HW').
      apply Hdiv. right. exact Hin. }
    pose proof (IH W' Hnd_rest Hrest_div (ex_intro _ x0 Hx0')) as Hrest_bd.
    simpl. lia.
Qed.

Lemma rpoly_divides_morph : forall D P1 P2,
  rpoly_eq P1 P2 -> rpoly_divides D P1 -> rpoly_divides D P2.
Proof.
  intros D P1 P2 Heq [Q HQ]. exists Q. intro x. rewrite <- Heq. apply HQ.
Qed.

Lemma rpoly_divides_mul_r : forall D P Q,
  rpoly_divides D P -> rpoly_divides D (rpoly_mul P Q).
Proof.
  intros D P Q [M HM]. exists (rpoly_mul M Q). intro x.
  rewrite !rpoly_eval_mul, HM, rpoly_eval_mul. ring.
Qed.

Lemma rpoly_divides_mul_l : forall D P Q,
  rpoly_divides D P -> rpoly_divides D (rpoly_mul Q P).
Proof.
  intros D P Q [M HM]. exists (rpoly_mul Q M). intro x.
  rewrite !rpoly_eval_mul, HM, rpoly_eval_mul. ring.
Qed.

Lemma rpoly_divides_sub : forall D P Q,
  rpoly_divides D P -> rpoly_divides D Q -> rpoly_divides D (rpoly_sub P Q).
Proof.
  intros D P Q [M1 HM1] [M2 HM2].
  exists (rpoly_sub M1 M2). intro x.
  rewrite rpoly_eval_sub, HM1, HM2, !rpoly_eval_mul, rpoly_eval_sub. ring.
Qed.

Lemma rpoly_divides_pow_le : forall D k m P,
  (k <= m)%nat ->
  rpoly_divides (rpoly_pow D m) P ->
  rpoly_divides (rpoly_pow D k) P.
Proof.
  intros D k m P Hkm [Q HQ].
  exists (rpoly_mul (rpoly_pow D (m - k)) Q).
  intro x. rewrite HQ, !rpoly_eval_mul, !rpoly_eval_pow.
  replace (rpoly_eval D x ^ m) with (rpoly_eval D x ^ (k + (m - k)))
    by (f_equal; lia).
  rewrite pow_add. ring.
Qed.

Lemma split_poly_root_divides : forall c R_P r m,
  In (r, m) R_P ->
  rpoly_divides (rpoly_pow [-r; 1] m) (split_poly c R_P).
Proof.
  intros c R_P r m Hin. induction R_P as [| [r0 m0] rest IH].
  - destruct Hin.
  - destruct Hin as [Heq | Hrest].
    + inversion Heq; subst. simpl. exists (split_poly c rest). intro x; reflexivity.
    + simpl. apply rpoly_divides_mul_l. apply IH. exact Hrest.
Qed.

Lemma derivable_pt_lim_pow_lin : forall r k x,
  derivable_pt_lim (fun t => pow (t - r) (S k)) x (INR (S k) * pow (x - r) k).
Proof.
  intros r k. induction k as [| k' IH]; intro x.
  - apply (derivable_pt_lim_ext_eq (plus_fct id (fct_cte (- r)))).
    + intro t; unfold plus_fct, id, fct_cte; cbn [pow]; ring.
    + replace (INR 1 * (x - r) ^ 0) with (1 + 0) by (unfold INR; cbn [pow]; ring).
      apply derivable_pt_lim_plus; [apply derivable_pt_lim_id | apply derivable_pt_lim_const].
  - assert (Hlin : derivable_pt_lim (fun t => t - r) x 1).
    { apply (derivable_pt_lim_ext_eq (plus_fct id (fct_cte (- r)))).
      - intro t; unfold plus_fct, id, fct_cte; ring.
      - replace 1 with (1 + 0) by ring.
        apply derivable_pt_lim_plus; [apply derivable_pt_lim_id | apply derivable_pt_lim_const]. }
    apply (derivable_pt_lim_ext_eq (mult_fct (fun t => t - r) (fun t => pow (t - r) (S k')))).
    + intro t; unfold mult_fct; cbn [pow]; reflexivity.
    + replace (INR (S (S k')) * (x - r) ^ S k')
        with (1 * (x - r) ^ S k' + (x - r) * (INR (S k') * (x - r) ^ k'))
        by (rewrite (S_INR (S k')); cbn [pow]; ring).
      exact (derivable_pt_lim_mult
               (fun t => t - r) (fun t => pow (t - r) (S k'))
               x 1 (INR (S k') * pow (x - r) k') Hlin (IH x)).
Qed.

Lemma rpoly_divides_deriv_pow : forall P r m,
  rpoly_divides (rpoly_pow [-r; 1] m) P ->
  rpoly_divides (rpoly_pow [-r; 1] (m - 1)) (rpoly_deriv P).
Proof.
  intros P r [| k] [Q HQ].
  - replace (0 - 1)%nat with 0%nat by lia.
    exists (rpoly_deriv P). intro x.
    rewrite rpoly_eval_mul; cbn [rpoly_pow rpoly_eval]; ring.
  - replace (S k - 1)%nat with k by lia.
    exists (rpoly_add (rpoly_scale (INR (S k)) Q) (rpoly_mul [-r; 1] (rpoly_deriv Q))).
    intro x.
    assert (H1 : derivable_pt_lim (rpoly_eval P) x (rpoly_eval (rpoly_deriv P) x))
      by apply rpoly_deriv_lim.
    assert (H2 : derivable_pt_lim (rpoly_eval P) x
                   (INR (S k) * pow (x - r) k * rpoly_eval Q x +
                    pow (x - r) (S k) * rpoly_eval (rpoly_deriv Q) x)).
    { apply (derivable_pt_lim_ext_eq
               (mult_fct (fun t => pow (t - r) (S k)) (rpoly_eval Q))).
      - intro t. unfold mult_fct. rewrite HQ, rpoly_eval_mul, rpoly_eval_pow, rpoly_eval_lin.
        reflexivity.
      - exact (derivable_pt_lim_mult
                 (fun t => pow (t - r) (S k)) (rpoly_eval Q)
                 x (INR (S k) * pow (x - r) k) (rpoly_eval (rpoly_deriv Q) x)
                 (derivable_pt_lim_pow_lin r k x) (rpoly_deriv_lim Q x)). }
    pose proof (uniqueness_limite _ x _ _ H1 H2) as Heq.
    rewrite Heq, rpoly_eval_mul, rpoly_eval_add, rpoly_eval_scale,
            rpoly_eval_mul, rpoly_eval_pow, !rpoly_eval_lin.
    cbn [pow]. ring.
Qed.

Lemma split_poly_deriv_divides : forall c R_P r m,
  Forall (fun '(_, k) => (1 <= k)%nat) R_P ->
  In (r, m) R_P ->
  rpoly_divides (rpoly_pow [-r; 1] (m - 1)) (split_poly c R_P) /\
  rpoly_divides (rpoly_pow [-r; 1] (m - 1)) (rpoly_deriv (split_poly c R_P)).
Proof.
  intros c R_P r m _ Hin.
  pose proof (split_poly_root_divides c R_P r m Hin) as Hdiv.
  split.
  - apply rpoly_divides_pow_le with m; [lia | exact Hdiv].
  - apply rpoly_divides_deriv_pow. exact Hdiv.
Qed.

Lemma rpoly_deriv_add_eq : forall A B C,
  rpoly_eq (rpoly_add A B) C ->
  rpoly_eq (rpoly_deriv C) (rpoly_add (rpoly_deriv A) (rpoly_deriv B)).
Proof.
  intros A B C Hsum x.
  assert (H1 : derivable_pt_lim (rpoly_eval C) x (rpoly_eval (rpoly_deriv C) x))
    by apply rpoly_deriv_lim.
  assert (H2 : derivable_pt_lim (rpoly_eval C) x
                 (rpoly_eval (rpoly_deriv A) x + rpoly_eval (rpoly_deriv B) x)).
  { apply (derivable_pt_lim_ext_eq (plus_fct (rpoly_eval A) (rpoly_eval B))).
    - intro t. unfold plus_fct. rewrite <- rpoly_eval_add. apply Hsum.
    - apply derivable_pt_lim_plus; apply rpoly_deriv_lim. }
  rewrite rpoly_eval_add.
  exact (uniqueness_limite _ x _ _ H1 H2).
Qed.

Lemma rpoly_wronskian_add_r : forall A B C,
  rpoly_eq (rpoly_add A B) C ->
  rpoly_eq (rpoly_wronskian A B) (rpoly_wronskian A C).
Proof.
  intros A B C Hsum x.
  pose proof (rpoly_deriv_add_eq A B C Hsum x) as HdC.
  rewrite rpoly_eval_add in HdC.
  pose proof (Hsum x) as HC.
  rewrite rpoly_eval_add in HC.
  unfold rpoly_wronskian.
  rewrite !rpoly_eval_sub, !rpoly_eval_mul, <- HC, HdC.
  ring.
Qed.

Lemma rpoly_wronskian_add_l : forall A B C,
  rpoly_eq (rpoly_add A B) C ->
  rpoly_eq (rpoly_wronskian A B) (rpoly_wronskian C B).
Proof.
  intros A B C Hsum x.
  pose proof (rpoly_deriv_add_eq A B C Hsum x) as HdC.
  rewrite rpoly_eval_add in HdC.
  pose proof (Hsum x) as HC.
  rewrite rpoly_eval_add in HC.
  unfold rpoly_wronskian.
  rewrite !rpoly_eval_sub, !rpoly_eval_mul, <- HC, HdC.
  ring.
Qed.

Lemma rpoly_wronskian_split_divides : forall c_A c_B c_C R_A R_B R_C r m,
  Forall (fun '(_, k) => (1 <= k)%nat) (R_A ++ R_B ++ R_C) ->
  rpoly_eq (rpoly_add (split_poly c_A R_A) (split_poly c_B R_B)) (split_poly c_C R_C) ->
  In (r, m) (R_A ++ R_B ++ R_C) ->
  rpoly_divides (rpoly_pow [-r; 1] (m - 1))
                (rpoly_wronskian (split_poly c_A R_A) (split_poly c_B R_B)).
Proof.
  intros c_A c_B c_C R_A R_B R_C r m Hpos Hsum Hin.
  rewrite Forall_app in Hpos. destruct Hpos as [HpA HposBC].
  rewrite Forall_app in HposBC. destruct HposBC as [HpB HpC].
  apply in_app_or in Hin. destruct Hin as [HA | HBC].
  - destruct (split_poly_deriv_divides c_A R_A r m HpA HA) as [H1 H2].
    unfold rpoly_wronskian. apply rpoly_divides_sub.
    + apply rpoly_divides_mul_r; exact H2.
    + apply rpoly_divides_mul_r; exact H1.
  - apply in_app_or in HBC. destruct HBC as [HB | HC].
    + destruct (split_poly_deriv_divides c_B R_B r m HpB HB) as [H1 H2].
      unfold rpoly_wronskian. apply rpoly_divides_sub.
      * apply rpoly_divides_mul_l; exact H1.
      * apply rpoly_divides_mul_l; exact H2.
    + destruct (split_poly_deriv_divides c_C R_C r m HpC HC) as [H1 H2].
      apply (rpoly_divides_morph _ (rpoly_wronskian (split_poly c_A R_A) (split_poly c_C R_C))).
      * intro x. symmetry. apply (rpoly_wronskian_add_r _ _ _ Hsum x).
      * unfold rpoly_wronskian. apply rpoly_divides_sub.
        -- apply rpoly_divides_mul_l; exact H1.
        -- apply rpoly_divides_mul_l; exact H2.
Qed.

Lemma split_deg_app : forall L1 L2,
  split_deg (L1 ++ L2) = (split_deg L1 + split_deg L2)%nat.
Proof.
  induction L1 as [| [r m] rest IH]; intro L2; simpl; [reflexivity | rewrite IH; lia].
Qed.

Lemma split_deg_pred_sum : forall L,
  Forall (fun '(_, m) => (1 <= m)%nat) L ->
  (split_deg (map (fun '(r, m) => (r, (m - 1)%nat)) L) + length L = split_deg L)%nat.
Proof.
  induction L as [| [r m] rest IH]; intro Hpos; simpl; [reflexivity |].
  inversion Hpos as [| ? ? Hm Hrest]; subst.
  specialize (IH Hrest).
  change (fold_right (fun '(_, m0) acc => (m0 + acc)%nat) 0%nat
            (map (fun '(r0, m0) => (r0, (m0 - 1)%nat)) rest))
    with (split_deg (map (fun '(r0, m0) => (r0, (m0 - 1)%nat)) rest)) in *.
  change (fold_right (fun '(_, m0) acc => (m0 + acc)%nat) 0%nat rest)
    with (split_deg rest) in *.
  lia.
Qed.

Lemma map_fst_pred : forall (L : split_roots),
  map fst (map (fun '(r, m) => (r, (m - 1)%nat)) L) = map fst L.
Proof.
  induction L as [| [r m] rest IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma split_deg_pos_rad_pos : forall L,
  (1 <= split_deg L)%nat -> (1 <= split_rad_deg L)%nat.
Proof.
  intros [| [r m] rest] H; simpl in *; lia.
Qed.

Lemma rpoly_wronskian_nonnil_deg : forall c1 c2 R1 R2,
  (1 <= length (rpoly_wronskian (split_poly c1 R1) (split_poly c2 R2)))%nat ->
  (1 <= split_deg R1 + split_deg R2)%nat.
Proof.
  intros c1 c2 R1 R2 Hlen.
  destruct (split_deg R1 + split_deg R2)%nat eqn:E; [| lia].
  assert (H1 : split_deg R1 = 0%nat) by lia.
  assert (H2 : split_deg R2 = 0%nat) by lia.
  pose proof (split_poly_deriv_length c1 R1) as Hd1.
  pose proof (split_poly_deriv_length c2 R2) as Hd2.
  rewrite H1 in Hd1; rewrite H2 in Hd2.
  assert (Hd1_nil : rpoly_deriv (split_poly c1 R1) = [])
    by (destruct (rpoly_deriv (split_poly c1 R1)); simpl in *; lia || reflexivity).
  assert (Hd2_nil : rpoly_deriv (split_poly c2 R2) = [])
    by (destruct (rpoly_deriv (split_poly c2 R2)); simpl in *; lia || reflexivity).
  unfold rpoly_wronskian in Hlen.
  rewrite Hd1_nil, Hd2_nil, rpoly_mul_nil_l, rpoly_mul_nil_r in Hlen.
  simpl in Hlen; lia.
Qed.

Theorem mason_stothers_polynomial_abc :
  forall (c_A c_B c_C : R) (R_A R_B R_C : split_roots),
  NoDup (map fst (R_A ++ R_B ++ R_C)) ->
  Forall (fun '(_, m) => (1 <= m)%nat) (R_A ++ R_B ++ R_C) ->
  (1 <= split_deg R_A + split_deg R_B)%nat ->
  let A := split_poly c_A R_A in
  let B := split_poly c_B R_B in
  let C := split_poly c_C R_C in
  rpoly_eq (rpoly_add A B) C ->
  (exists x0 : R, rpoly_eval (rpoly_wronskian A B) x0 <> 0) ->
  (split_deg R_C <= split_rad_deg R_A + split_rad_deg R_B + split_rad_deg R_C - 1)%nat /\
  (split_deg R_A <= split_rad_deg R_A + split_rad_deg R_B + split_rad_deg R_C - 1)%nat /\
  (split_deg R_B <= split_rad_deg R_A + split_rad_deg R_B + split_rad_deg R_C - 1)%nat /\
  exists u_p u_m,
    in_polyhedron
      (local_force_polyhedron
         (INR (split_deg R_C))
         (INR (split_rad_deg R_A + split_rad_deg R_B + split_rad_deg R_C))
         (- 1))
      [u_p; u_m].
Proof.
  intros c_A c_B c_C R_A R_B R_C Hnd Hpos HdegAB A B C Hsum [x0 Hnz].
  set (R_all := R_A ++ R_B ++ R_C).
  set (rks := map (fun '(r, m) => (r, (m - 1)%nat)) R_all).
  assert (Hrks_nd : NoDup (map fst rks))
    by (unfold rks; rewrite map_fst_pred; exact Hnd).
  assert (Hrks_div_AB : forall r k, In (r, k) rks ->
            rpoly_divides (rpoly_pow [-r; 1] k) (rpoly_wronskian A B)).
  { intros r k Hin. unfold rks in Hin.
    apply in_map_iff in Hin. destruct Hin as [[r' m] [Heq Hin']].
    inversion Heq; subst r' k.
    apply (rpoly_wronskian_split_divides c_A c_B c_C R_A R_B R_C r m Hpos Hsum Hin'). }
  assert (Hrks_sum : (split_deg rks + (split_rad_deg R_A + split_rad_deg R_B + split_rad_deg R_C) =
                      split_deg R_A + split_deg R_B + split_deg R_C)%nat).
  { pose proof (split_deg_pred_sum R_all Hpos) as Hs.
    unfold rks, R_all in *.
    rewrite !length_app, !split_deg_app in Hs.
    unfold split_rad_deg. lia. }
  assert (Hbd_W : forall W,
    rpoly_eq (rpoly_wronskian A B) W ->
    (split_deg rks <= length W - 1)%nat /\ (1 <= length W)%nat).
  { intros W HW.
    assert (HnzW : exists y0, rpoly_eval W y0 <> 0).
    { exists x0. rewrite <- HW. exact Hnz. }
    assert (HlenW : (1 <= length W)%nat).
    { destruct HnzW as [y0 Hy0]. destruct W; [exfalso; apply Hy0; reflexivity | simpl; lia]. }
    split; [| exact HlenW].
    apply (rpoly_multiplicity_bound rks W Hrks_nd).
    - intros r k Hin. apply (rpoly_divides_morph _ (rpoly_wronskian A B)); [exact HW |].
      apply Hrks_div_AB; exact Hin.
    - exact HnzW. }
  destruct (Hbd_W (rpoly_wronskian A B) (fun _ => eq_refl)) as [Hbd_AB Hlen_AB].
  pose proof (rpoly_wronskian_split_length c_A c_B R_A R_B HdegAB) as Hwlen_AB.
  fold A B in Hwlen_AB.
  assert (HC_bd : (split_deg R_C <= split_rad_deg R_A + split_rad_deg R_B + split_rad_deg R_C - 1)%nat)
    by lia.
  destruct (Hbd_W (rpoly_wronskian A C) (rpoly_wronskian_add_r A B C Hsum)) as [Hbd_AC Hlen_AC].
  assert (HdegAC : (1 <= split_deg R_A + split_deg R_C)%nat)
    by (apply (rpoly_wronskian_nonnil_deg c_A c_C R_A R_C); exact Hlen_AC).
  pose proof (rpoly_wronskian_split_length c_A c_C R_A R_C HdegAC) as Hwlen_AC.
  fold A C in Hwlen_AC.
  assert (HB_bd : (split_deg R_B <= split_rad_deg R_A + split_rad_deg R_B + split_rad_deg R_C - 1)%nat)
    by lia.
  destruct (Hbd_W (rpoly_wronskian C B) (rpoly_wronskian_add_l A B C Hsum)) as [Hbd_CB Hlen_CB].
  assert (HdegCB : (1 <= split_deg R_C + split_deg R_B)%nat)
    by (apply (rpoly_wronskian_nonnil_deg c_C c_B R_C R_B); exact Hlen_CB).
  pose proof (rpoly_wronskian_split_length c_C c_B R_C R_B HdegCB) as Hwlen_CB.
  fold C B in Hwlen_CB.
  assert (HA_bd : (split_deg R_A <= split_rad_deg R_A + split_rad_deg R_B + split_rad_deg R_C - 1)%nat)
    by lia.
  assert (Hrad_pos : (1 <= split_rad_deg R_A + split_rad_deg R_B + split_rad_deg R_C)%nat).
  { assert (Hsplit : (1 <= split_deg R_A \/ 1 <= split_deg R_B)%nat) by lia.
    destruct Hsplit as [Ha | Hb].
    - pose proof (split_deg_pos_rad_pos R_A Ha). lia.
    - pose proof (split_deg_pos_rad_pos R_B Hb). lia. }
  repeat split; [exact HC_bd | exact HA_bd | exact HB_bd |].
  exists (INR (split_deg R_C)),
         (INR (split_rad_deg R_A + split_rad_deg R_B + split_rad_deg R_C)).
  assert (Hineq_nat : (split_deg R_C + 1 <= split_rad_deg R_A + split_rad_deg R_B + split_rad_deg R_C)%nat)
    by lia.
  apply le_INR in Hineq_nat.
  rewrite plus_INR in Hineq_nat.
  change (INR 1) with 1 in Hineq_nat.
  unfold local_force_polyhedron, in_polyhedron.
  constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
  constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
  constructor.
Qed.
