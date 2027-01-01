(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12C_RebaseSoftmax.v — softmax on the SBP line.

    An SBP position is a log magnitude. A logit is a P12A sum, a distance on
    the line, so e^logit is that distance read as a position in base e: no
    exponential is evaluated. Dividing by the total is a position subtract.

      gap       each logit's distance below the largest, rebased by sn / sd
                (the temperature) into SBP16 codes, 2^11 per neper
      total     the positions add in pairs, a tree: the larger position plus
                corr gap, corr gap = ln(1 + e^-gap) in codes (P12B1 sum16)
      result    position - total, a distance below 1.0, as an SBP16 word on
                the positive side; enc_block chooses the output's base

      softmax_is_subtract   the identity the algorithm rests on
      logp_le_0             no result is above 1.0
      logp_err              each result is within depth * E + 1 codes of the
                            log of the real softmax, E the error of corr and
                            depth = log2_up n; E is a hypothesis
      sbp_softmax_nan       an infinity or NaN logit gives NaN everywhere

      softmax_good          finite logits give finite words

    E for sum16 is measured, 0.59 codes over every gap from 0 to 40000, and
    not proved.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra List Bool.
From SBP Require Import N36_RebaseAccLine P12A_RebaseAccWord P12B_RebaseGemmWord
                        P12B1_RebaseWord16 P85s_HeterodyneSum.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. The algorithm *)

Section Alg.
Variable corr : Z -> Z.

(** The sum of two positions. *)
Definition lsum (p q : Z) : Z := Z.max p q + Z.max 0 (corr (Z.abs (p - q))).

Fixpoint pairs (l : list Z) : list Z :=
  match l with p :: q :: r => lsum p q :: pairs r | _ => l end.

Fixpoint tree (d : nat) (l : list Z) : list Z :=
  match d with O => l | S d' => tree d' (pairs l) end.

Definition depth (l : list Z) : nat := Z.to_nat (Z.log2_up (Z.of_nat (length l))).

Definition total (l : list Z) : Z := hd 0 (tree (depth l) l).

Definition top (l : list Z) : Z := fold_right Z.max (hd 0 l) l.

(** Positions at or below 1.0, the largest logit at 1.0. *)
Definition poss (sn sd : Z) (ns : list Z) : list Z :=
  let t := top ns in map (fun n => - rdiv ((t - n) * sn) sd) ns.

Definition logp (sn sd : Z) (ns : list Z) : list Z :=
  let ps := poss sn sd ns in let t := total ps in map (fun p => p - t) ps.

(** fa the logits' split, fp the output's. A zero logit is the number 0. *)
Definition softmax (fa fp : fmt) (sn sd budget b : Z) (cands : list Z)
  (xs : list acc) : list opnd :=
  if existsb (bad fa) xs then map (fun _ : acc => nan fp) xs
  else enc_block sbp16 fp budget b cands
         (map (wput true) (logp sn sd (map (anum fa) xs))).
End Alg.

(** SBP16 sums to SBP16 or SBP8 words. At sn / sd = 1 / 32 one step of the
    SBP8 product line is one neper. *)
Definition softmax_16 := softmax sum16 sbp16 sbp16.
Definition softmax_8 := softmax sum16 sbp16 sbp8.

(** ** 2. The tree *)

Section Tree.
Variable corr : Z -> Z.

Lemma two_step : forall (P : list Z -> Prop), P [] -> (forall p, P [p]) ->
  (forall p q r, P r -> P (p :: q :: r)) -> forall l, P l.
Proof.
  intros P H0 H1 H2 l. assert (H : P l /\ forall p, P (p :: l)); [| apply H].
  induction l as [| q l [IH1 IH2]]; split; auto.
Qed.

Lemma pairs_length : forall l, (2 * length (pairs corr l) <= length l + 1)%nat.
Proof. apply two_step; simpl; intros; lia. Qed.

Lemma tree_length : forall d l, (length l <= 2 ^ d)%nat -> (length (tree corr d l) <= 1)%nat.
Proof.
  induction d as [| d IH]; intros l H; [exact H |]. cbn [tree]. apply IH.
  pose proof (pairs_length l). cbn [Nat.pow] in H. lia.
Qed.

Lemma depth_enough : forall l, (length l <= 2 ^ depth l)%nat.
Proof.
  intros l. unfold depth. destruct l as [| x l]; [simpl; lia |].
  set (n := length (x :: l)). assert (Hn : (1 <= n)%nat) by (unfold n; simpl; lia).
  apply Nat2Z.inj_le. rewrite Nat2Z.inj_pow, Z2Nat.id by apply Z.log2_up_nonneg.
  change (Z.of_nat 2) with 2. destruct (Nat.eq_dec n 1) as [-> | E]; [simpl; lia |].
  apply Z.log2_up_spec. lia.
Qed.

Lemma pairs_ge : forall l p, In p l -> exists q, In q (pairs corr l) /\ p <= q.
Proof.
  intros l. pattern l. apply two_step; clear l.
  - intros p [].
  - intros p q H. exists q. split; [exact H | lia].
  - intros p q r IH s [<- | [<- | H]].
    + exists (lsum corr p q). split; [left; reflexivity | unfold lsum; lia].
    + exists (lsum corr p q). split; [left; reflexivity | unfold lsum; lia].
    + destruct (IH s H) as [t [T1 T2]]. exists t. split; [right; exact T1 | exact T2].
Qed.

Lemma tree_ge : forall d l p, In p l -> exists q, In q (tree corr d l) /\ p <= q.
Proof.
  induction d as [| d IH]; intros l p H; [exists p; split; [exact H | lia] |].
  destruct (pairs_ge l p H) as [q [Q1 Q2]]. destruct (IH _ q Q1) as [s [S1 S2]].
  exists s. split; [exact S1 | lia].
Qed.

Lemma tree_one : forall l, l <> [] -> tree corr (depth l) l = [total corr l].
Proof.
  intros l H. pose proof (tree_length _ l (depth_enough l)) as L.
  destruct l as [| x l]; [contradiction |].
  destruct (tree_ge (depth (x :: l)) (x :: l) x (or_introl eq_refl)) as [q [Q _]].
  unfold total. destruct (tree corr _ _) as [| y [| z t]]; [destruct Q | reflexivity |].
  simpl in L. lia.
Qed.

Theorem logp_le_0 : forall sn sd ns p, In p (logp corr sn sd ns) -> p <= 0.
Proof.
  intros sn sd ns p H. unfold logp in H. cbv zeta in H. apply in_map_iff in H.
  destruct H as [q [<- H]].
  destruct (tree_ge (depth (poss sn sd ns)) _ q H) as [s [S1 S2]].
  rewrite tree_one in S1 by (intros E; rewrite E in H; destruct H).
  destruct S1 as [<- | []]. lia.
Qed.
End Tree.

(** ** 3. Against the real softmax *)

Open Scope R_scope.

Definition NP : R := IZR Q11.
Lemma NP_pos : 0 < NP. Proof. unfold NP. apply IZR_lt. reflexivity. Qed.

Definition esum (l : list R) : R := rsum (map exp l).
Definition rsoft (x : R) (l : list R) : R := exp x / esum l.

(** e^(x - ln total) is the softmax: the divide is a subtract. *)
Theorem softmax_is_subtract : forall x l, 0 < esum l ->
  rsoft x l = exp (x - ln (esum l)).
Proof.
  intros x l H. unfold rsoft, Rminus. rewrite exp_plus, exp_Ropp, exp_ln by exact H. reflexivity.
Qed.

Lemma esum_nonneg : forall l, 0 <= esum l.
Proof.
  unfold esum. induction l as [| x l IH]; simpl; [lra |]. pose proof (exp_pos x). lra.
Qed.

Lemma esum_pos : forall l, l <> [] -> 0 < esum l.
Proof.
  intros [| x l] H; [contradiction |]. pose proof (esum_nonneg l). pose proof (exp_pos x).
  unfold esum in *. simpl. lra.
Qed.

Definition nep (p : Z) : R := IZR p / NP.
Definition esz (l : list Z) : R := esum (map nep l).

(** Two sums within a factor e^e of each other. *)
Definition near (e a b : R) : Prop := a <= exp e * b /\ b <= exp e * a.

Lemma near_add : forall e a b c d, near e a b -> near e c d -> near e (a + c) (b + d).
Proof. unfold near. intros. split; lra. Qed.

Lemma near_refl : forall e a, 0 <= e -> 0 <= a -> near e a a.
Proof.
  intros e a He Ha. assert (1 <= exp e).
  { rewrite <- exp_0. destruct He as [He | <-]; [left; apply exp_increasing; exact He | lra]. }
  unfold near. split; nra.
Qed.

Lemma exp_le_mono : forall x y, x <= y -> exp x <= exp y.
Proof. intros x y [H | ->]; [left; apply exp_increasing; exact H | lra]. Qed.

Lemma near_exp : forall e x y, Rabs (x - y) <= e -> near e (exp x) (exp y).
Proof.
  intros e x y H. pose proof (Rle_abs (x - y)). pose proof (Rle_abs (- (x - y))) as H1.
  rewrite Rabs_Ropp in H1. unfold near. rewrite <- !exp_plus.
  split; apply exp_le_mono; lra.
Qed.

Lemma near_trans : forall e f a b c, near e a b -> near f b c -> near (e + f) a c.
Proof.
  unfold near. intros e f a b c [H1 H2] [H3 H4]. rewrite exp_plus.
  pose proof (exp_pos e). pose proof (exp_pos f). split.
  - eapply Rle_trans; [exact H1 |]. rewrite Rmult_assoc. apply Rmult_le_compat_l; lra.
  - eapply Rle_trans; [exact H4 |]. rewrite (Rmult_comm (exp e)), Rmult_assoc.
    apply Rmult_le_compat_l; lra.
Qed.

Lemma near_ln : forall e a b, 0 < a -> 0 < b -> near e a b -> Rabs (ln a - ln b) <= e.
Proof.
  assert (H : forall e a b, 0 < a -> 0 < b -> a <= exp e * b -> ln a <= e + ln b).
  { intros e a b Ha Hb L. rewrite <- (ln_exp e) at 1.
    rewrite <- ln_mult by (try apply exp_pos; assumption).
    destruct L as [L | ->]; [left; apply ln_increasing; assumption | lra]. }
  intros e a b Ha Hb [H1 H2]. apply Rabs_le.
  pose proof (H e a b Ha Hb H1). pose proof (H e b a Hb Ha H2). lra.
Qed.

Section Err.
Variable corr : Z -> Z.
Variable E : R.
Hypothesis HE : 0 <= E.
(** The correction's error in codes, at every gap. *)
Hypothesis Hcorr : forall g, (0 <= g)%Z -> Rabs (IZR (corr g) - NP * corr_sum (nep g)) <= E.

Lemma lsum_near : forall p q,
  near (E / NP) (exp (nep (lsum corr p q))) (exp (nep p) + exp (nep q)).
Proof.
  assert (W : forall p q, (q <= p)%Z ->
    near (E / NP) (exp (nep (lsum corr p q))) (exp (nep p) + exp (nep q))).
  { intros p q H. pose proof NP_pos as HN. unfold lsum.
    rewrite Z.max_l, Z.abs_eq by lia. set (g := (p - q)%Z).
    pose proof (Hcorr g ltac:(unfold g; lia)) as C. unfold corr_sum in C.
    pose proof (exp_pos (- nep g)) as Hp.
    replace (exp (nep p) + exp (nep q)) with (exp (nep p + ln (1 + exp (- nep g)))).
    2: { rewrite exp_plus, exp_ln by lra. rewrite Rmult_plus_distr_l, Rmult_1_r, <- exp_plus.
         f_equal. f_equal. unfold nep, g. rewrite minus_IZR. field. lra. }
    apply near_exp. assert (L0 : 0 < ln (1 + exp (- nep g))).
    { rewrite <- ln_1. apply ln_increasing; lra. }
    set (L := ln (1 + exp (- nep g))) in *.
    assert (C' : Rabs (IZR (Z.max 0 (corr g)) - NP * L) <= E).
    { assert (0 < NP * L) by (apply Rmult_lt_0_compat; assumption).
      destruct (Z.max_spec 0 (corr g)) as [[_ ->] | [Hc ->]]; [exact C |].
      apply IZR_le in Hc. apply Rabs_le. pose proof (Rle_abs (- (IZR (corr g) - NP * L))) as A.
      rewrite Rabs_Ropp in A. lra. }
    unfold nep at 1 2. rewrite plus_IZR.
    replace ((IZR p + IZR (Z.max 0 (corr g))) / NP - (IZR p / NP + L))
      with ((IZR (Z.max 0 (corr g)) - NP * L) * / NP) by (field; lra).
    rewrite Rabs_mult, (Rabs_pos_eq (/ NP)) by (left; apply Rinv_0_lt_compat; exact HN).
    apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact HN | exact C']. }
  intros p q. destruct (Z.le_ge_cases q p) as [H | H]; [apply W; exact H |].
  replace (lsum corr p q) with (lsum corr q p).
  - rewrite Rplus_comm. apply W. exact H.
  - unfold lsum. rewrite (Z.max_comm q p), <- (Z.abs_opp (q - p)).
    replace (- (q - p))%Z with (p - q)%Z by ring. reflexivity.
Qed.

Lemma EN : 0 <= E / NP.
Proof. apply Rmult_le_pos; [exact HE | left; apply Rinv_0_lt_compat, NP_pos]. Qed.

Lemma pairs_near : forall l, near (E / NP) (esz (pairs corr l)) (esz l).
Proof.
  apply two_step.
  - apply near_refl; [exact EN | apply esum_nonneg].
  - intros p. apply near_refl; [exact EN | apply esum_nonneg].
  - intros p q r IH. unfold esz, esum in *. cbn [pairs map rsum].
    rewrite <- Rplus_assoc. apply near_add; [apply lsum_near | exact IH].
Qed.

Lemma tree_near : forall d l, near (INR d * (E / NP)) (esz (tree corr d l)) (esz l).
Proof.
  induction d as [| d IH]; intros l.
  - simpl. rewrite Rmult_0_l. apply near_refl; [lra | apply esum_nonneg].
  - rewrite S_INR, Rmult_plus_distr_r, Rmult_1_l. cbn [tree].
    eapply near_trans; [apply IH | apply pairs_near].
Qed.

Theorem total_err : forall l, l <> [] ->
  Rabs (nep (total corr l) - ln (esz l)) <= INR (depth l) * (E / NP).
Proof.
  intros l H. pose proof (tree_near (depth l) l) as N. rewrite tree_one in N by exact H.
  apply near_ln in N.
  - unfold esz at 1, esum in N. cbn [map rsum] in N. rewrite Rplus_0_r, ln_exp in N. exact N.
  - unfold esz. apply esum_pos. discriminate.
  - unfold esz. apply esum_pos. destruct l; [contradiction | discriminate].
Qed.

(** The logits in nepers. *)
Definition lx (sn sd n : Z) : R := IZR (n * sn) / IZR sd / NP.

Lemma pos_err : forall sn sd t m, (0 < sd)%Z ->
  Rabs (nep (- rdiv ((t - m) * sn) sd) - (lx sn sd m - lx sn sd t)) <= / 2 / NP.
Proof.
  intros sn sd t m Hsd. pose proof NP_pos as HN.
  pose proof (rdiv_err ((t - m) * sn) sd Hsd) as R. apply IZR_lt in Hsd.
  replace (nep (- rdiv ((t - m) * sn) sd) - (lx sn sd m - lx sn sd t))
    with (- (IZR (rdiv ((t - m) * sn) sd) - IZR ((t - m) * sn) / IZR sd) * / NP)
    by (unfold nep, lx; rewrite opp_IZR, !mult_IZR, minus_IZR; field; split; lra).
  rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq (/ NP))
    by (left; apply Rinv_0_lt_compat; exact HN).
  apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact HN | lra].
Qed.

Lemma poss_near : forall sn sd t ns, (0 < sd)%Z ->
  near (/ 2 / NP) (esz (map (fun n => (- rdiv ((t - n) * sn) sd)%Z) ns))
       (exp (- lx sn sd t) * esum (map (lx sn sd) ns)).
Proof.
  intros sn sd t ns Hsd. induction ns as [| m l IH].
  - unfold esz, esum, near. simpl. split; lra.
  - unfold esz, esum in *. cbn [map rsum]. rewrite Rmult_plus_distr_l, <- exp_plus.
    apply near_add; [| exact IH]. apply near_exp.
    replace (- lx sn sd t + lx sn sd m) with (lx sn sd m - lx sn sd t) by ring.
    apply pos_err. exact Hsd.
Qed.

Theorem logp_err : forall sn sd ns n, (0 < sd)%Z -> In n ns ->
  let ps := poss sn sd ns in
  let r := (- rdiv ((top ns - n) * sn) sd - total corr ps)%Z in
  In r (logp corr sn sd ns) /\
  Rabs (IZR r - NP * ln (rsoft (lx sn sd n) (map (lx sn sd) ns))) <= INR (depth ps) * E + 1.
Proof.
  intros sn sd ns n Hsd Hn ps r. pose proof NP_pos as HN.
  set (p := (- rdiv ((top ns - n) * sn) sd)%Z) in *.
  assert (Hps : In p ps) by (unfold ps, poss; apply in_map_iff; exists n; auto).
  split; [unfold logp; cbv zeta; fold ps; apply in_map_iff; exists p; auto |].
  assert (Hne : ps <> []) by (intros C; rewrite C in Hps; destruct Hps).
  assert (Hs : 0 < esum (map (lx sn sd) ns))
    by (apply esum_pos; destruct ns; [destruct Hn | discriminate]).
  pose proof (poss_near sn sd (top ns) ns Hsd) as S.
  change (map _ ns) with ps in S at 1. apply near_ln in S.
  2: { unfold esz. apply esum_pos. destruct ps; [contradiction | discriminate]. }
  2: { apply Rmult_lt_0_compat; [apply exp_pos | exact Hs]. }
  rewrite ln_mult, ln_exp in S by (try apply exp_pos; exact Hs).
  pose proof (total_err ps Hne) as T. pose proof (pos_err sn sd (top ns) n Hsd) as P.
  fold p in P. rewrite softmax_is_subtract, ln_exp by exact Hs.
  set (Lg := ln (esum _)) in *. set (x := lx sn sd n) in *. set (M := lx sn sd (top ns)) in *.
  set (A := nep p - (x - M)) in *. set (B := nep (total corr ps) - ln (esz ps)) in *.
  set (C := ln (esz ps) - (- M + Lg)) in *.
  replace (IZR r - NP * (x - Lg)) with ((A - B - C) * NP)
    by (unfold A, B, C, r, nep; rewrite minus_IZR; field; lra).
  rewrite Rabs_mult, (Rabs_pos_eq NP) by lra.
  replace (INR (depth ps) * E + 1) with ((/ 2 / NP + INR (depth ps) * (E / NP) + / 2 / NP) * NP)
    by (field; lra).
  apply Rmult_le_compat_r; [lra |].
  pose proof (Rabs_triang (A - B) (- C)) as T1. pose proof (Rabs_triang A (- B)) as T2.
  rewrite Rabs_Ropp in T1, T2. unfold Rminus in *. lra.
Qed.
End Err.

Close Scope R_scope.

Theorem sbp_softmax_nan : forall corr fa fp sn sd budget b cands xs,
  existsb (bad fa) xs = true ->
  softmax corr fa fp sn sd budget b cands xs = map (fun _ => nan fp) xs.
Proof. intros. unfold softmax. rewrite H. reflexivity. Qed.

Lemma enc_block_good : forall fs f budget b cands ws, fmt_ok f ->
  Forall (fun w => bad fs w = false) ws ->
  Forall (fun w => bad f w = false) (enc_block fs f budget b cands ws).
Proof.
  intros fs f budget b cands ws Hf H. unfold enc_block. cbv zeta. apply Forall_map.
  eapply Forall_impl; [| exact H]. intros w W. apply (enc_good f Hf). exact W.
Qed.

(** Finite logits give finite words. *)
Theorem softmax_good : forall corr fa fp sn sd budget b cands xs, fmt_ok fp ->
  existsb (bad fa) xs = false ->
  Forall (fun w => bad fp w = false) (softmax corr fa fp sn sd budget b cands xs).
Proof.
  intros corr fa fp sn sd budget b cands xs Hf H. unfold softmax. rewrite H.
  apply enc_block_good; [exact Hf |]. apply Forall_map, Forall_forall.
  intros p _. apply fin_bad, wput_fin.
Qed.
