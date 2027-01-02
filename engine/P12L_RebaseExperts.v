(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12L_RebaseExperts.v — choosing experts on the number line.

    A mixture of experts runs a few of its experts for each token. A router
    gives each expert a logit, an SBP16 word. The words are on one line, so
    the largest logits are the ones farthest up it, and choosing them is a
    comparison of positions: no exponential and no division.

      above     one word is farther up the line: its side of the sign mirror
                first, then its distance from the mirror. The zero sentinel
                lies between the sides
      top_k     the k words farthest up; of equal words the earlier one
      route     the softmax (P12G wsoft) of the chosen logits alone, or of all
                of them read at the chosen ones. The rest get the sentinel

    The output is wdot of the routes and the experts' outputs.

    Proved: min k n experts are chosen (top_k_length); none left out is above
    a chosen one (top_k_above); an expert whose route is the sentinel adds
    nothing to wdot, so it need not run (wdot_skip); every route is finite.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List Bool.
From SBP Require Import P12A_RebaseAccWord P12B1_RebaseWord16 P12G_RebaseInfer.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. The algorithm *)

(** The side of the mirror, and the position up the line on that side. *)
Definition side (w : word) : Z :=
  match w with Sent _ => 0 | On c _ => if up16 c then 1 else -1 end.
Definition height (w : word) : Z :=
  match w with Sent _ => 0 | On c b => if up16 c then disp16 c b else - disp16 c b end.

Definition above (a b : word) : bool :=
  (side b <? side a) || ((side a =? side b) && (height b <? height a)).

(** An expert's number and its logit. *)
Definition entry : Type := nat * word.

(** s runs down the line; e goes after its equals. *)
Fixpoint insert (e : entry) (s : list entry) : list entry :=
  match s with
  | [] => [e]
  | f :: r => if above (snd e) (snd f) then e :: s else f :: insert e r
  end.

Definition top_k (k : nat) (l : list entry) : list entry :=
  fold_left (fun s e => firstn k (insert e s)) l [].

Definition number (l : list word) : list entry := combine (seq 0 (length l)) l.

Definition look (i : nat) (l : list entry) : word :=
  match find (fun e => Nat.eqb (fst e) i) l with Some e => snd e | None => zero end.

(** own: the softmax is over the chosen logits alone. g is the temperature. *)
Definition route (own : bool) (k : nat) (g : word) (l : list word) : list word :=
  let s := top_k k (number l) in
  let p := if own then combine (map fst s) (wsoft g (map snd s))
           else let all := wsoft g l in map (fun e => (fst e, nth (fst e) all zero)) s in
  map (fun e => look (fst e) p) (number l).

(** ** 2. The choice *)

Lemma above_irrefl : forall a, above a a = false.
Proof. intros a. unfold above. rewrite Z.eqb_refl, !Z.ltb_irrefl. reflexivity. Qed.

Ltac order := unfold above in *;
  repeat match goal with
  | H : context [?x <? ?y] |- _ => destruct (Z.ltb_spec x y)
  | H : context [?x =? ?y] |- _ => destruct (Z.eqb_spec x y)
  | |- context [?x <? ?y] => destruct (Z.ltb_spec x y)
  | |- context [?x =? ?y] => destruct (Z.eqb_spec x y)
  end; cbn in *; try congruence; try lia.

Lemma above_asym : forall a b, above a b = true -> above b a = false.
Proof. intros a b H. order. Qed.

(** "Not above" goes from word to word. *)
Lemma not_above_trans : forall a b c, above a b = false -> above b c = false -> above a c = false.
Proof. intros a b c H1 H2. order. Qed.

(** s runs down the line: nothing in it is above an earlier entry. *)
Fixpoint down (s : list entry) : Prop :=
  match s with
  | [] => True
  | e :: r => Forall (fun f => above (snd f) (snd e) = false) r /\ down r
  end.

Lemma insert_in : forall e s x, In x (insert e s) <-> x = e \/ In x s.
Proof.
  intros e s x. induction s as [| f r IH]; cbn [insert]; [cbn; intuition |].
  destruct (above (snd e) (snd f)); cbn [In]; [intuition | rewrite IH; intuition].
Qed.

Lemma insert_length : forall e s, length (insert e s) = S (length s).
Proof.
  intros e s. induction s as [| f r IH]; [reflexivity |]. cbn [insert].
  destruct (above (snd e) (snd f)); cbn [length]; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma insert_down : forall e s, down s -> down (insert e s).
Proof.
  intros e s. induction s as [| f r IH]; cbn [insert]; intros H; [cbn; auto |].
  destruct H as [H1 H2]. destruct (above (snd e) (snd f)) eqn:E; cbn [down].
  - split; [| split; assumption]. constructor; [apply above_asym; exact E |].
    eapply Forall_impl; [| exact H1]. intros g G. cbn in G.
    eapply not_above_trans; [exact G | apply above_asym; exact E].
  - split; [| apply IH; exact H2]. apply Forall_forall. intros g G.
    apply insert_in in G. destruct G as [-> | G]; [exact E |].
    rewrite Forall_forall in H1. apply H1. exact G.
Qed.

Lemma firstn_in : forall k (s : list entry) x, In x (firstn k s) -> In x s.
Proof.
  intros k s x H. rewrite <- (firstn_skipn k s). apply in_or_app. left. exact H.
Qed.

Lemma firstn_down : forall k s, down s -> down (firstn k s).
Proof.
  induction k as [| k IH]; intros [| e r] H; cbn [firstn down]; auto.
  destruct H as [H1 H2]. split; [| apply IH; exact H2].
  apply Forall_forall. intros x X. rewrite Forall_forall in H1. apply H1.
  eapply firstn_in. exact X.
Qed.

(** What the cut takes off is not above what it leaves. *)
Lemma cut_below : forall k s x y, down s -> In x (skipn k s) -> In y (firstn k s) ->
  above (snd x) (snd y) = false.
Proof.
  induction k as [| k IH]; intros [| e r] x y H X Y; try (destruct Y; fail).
  destruct H as [H1 H2]. cbn [skipn firstn] in X, Y. destruct Y as [<- | Y].
  - rewrite Forall_forall in H1. apply H1.
    rewrite <- (firstn_skipn k r). apply in_or_app. right. exact X.
  - apply (IH r); assumption.
Qed.

(** One step of top_k, on any entries s holds so far. *)
Lemma step_length : forall k e s n, length s = Nat.min k n ->
  length (firstn k (insert e s)) = Nat.min k (S n).
Proof. intros k e s n H. rewrite length_firstn, insert_length, H. lia. Qed.

Lemma fold_length : forall k l s n, length s = Nat.min k n ->
  length (fold_left (fun s e => firstn k (insert e s)) l s) = Nat.min k (n + length l).
Proof.
  intros k l. induction l as [| e l IH]; intros s n H; cbn [fold_left length].
  - rewrite H. f_equal. lia.
  - rewrite (IH _ (S n)) by (apply step_length; exact H). f_equal. lia.
Qed.

Theorem top_k_length : forall k l, length (top_k k l) = Nat.min k (length l).
Proof. intros k l. unfold top_k. rewrite (fold_length k l [] 0%nat); cbn; lia. Qed.

(** Of the entries seen, each is in s or not above any in s. *)
Definition best (seen s : list entry) : Prop :=
  down s /\ (forall x, In x s -> In x seen) /\
  forall x, In x seen -> In x s \/ forall y, In y s -> above (snd x) (snd y) = false.

(** An entry left out was left out of a full list, so it is not above what
    comes in either, which then pushes out one that is not above it. *)
Lemma best_step : forall k e seen s, (length s = Nat.min k (length seen))%nat ->
  ((length seen <= k)%nat -> forall x, In x seen -> In x s) ->
  best seen s -> best (e :: seen) (firstn k (insert e s)).
Proof.
  intros k e seen s L Full [D [Sub B]].
  pose proof (insert_down e s D) as D'. split; [apply firstn_down; exact D' |]. split.
  { intros x X. apply firstn_in, insert_in in X. destruct X as [-> | X]; [left | right]; auto. }
  assert (Cut : forall x, In x (insert e s) ->
            In x (firstn k (insert e s)) \/
            forall y, In y (firstn k (insert e s)) -> above (snd x) (snd y) = false).
  { intros x X. rewrite <- (firstn_skipn k (insert e s)) in X. apply in_app_or in X.
    destruct X as [X | X]; [left; exact X | right].
    intros y Y. exact (cut_below k _ x y D' X Y). }
  intros x [<- | X]; [apply Cut, insert_in; left; reflexivity |].
  destruct (B x X) as [X' | X']; [apply Cut, insert_in; right; exact X' |].
  destruct (Nat.le_gt_cases (length seen) k) as [F | F].
  { apply Cut, insert_in. right. apply Full; assumption. }
  right. intros y Y. pose proof Y as Y0. apply firstn_in, insert_in in Y.
  destruct Y as [-> | Y]; [| apply X'; exact Y].
  (* e came in; one of s went out, and x is not above it. *)
  destruct (skipn k (insert e s)) as [| z r] eqn:E.
  { pose proof (length_skipn k (insert e s)) as Q. rewrite E, insert_length in Q.
    change (length (@nil entry)) with 0%nat in Q. lia. }
  assert (Z0 : In z (skipn k (insert e s))) by (rewrite E; left; reflexivity).
  assert (Zi : In z (insert e s)).
  { rewrite <- (firstn_skipn k (insert e s)). apply in_or_app. right. exact Z0. }
  pose proof (cut_below k _ z e D' Z0 Y0) as Ze.
  apply insert_in in Zi. destruct Zi as [-> | Zi].
  - (* an entry equal to e is both in and out: compare with the last one in *)
    destruct s as [| f t]; [change (length (@nil entry)) with 0%nat in L; destruct k; [destruct Y0 | lia] |].
    destruct (above (snd x) (snd e)) eqn:A; [| reflexivity]. exfalso.
    assert (G : forall g, In g (f :: t) -> above (snd e) (snd g) = false ).
    { intros g G. destruct (above (snd e) (snd g)) eqn:Q; [| reflexivity]. exfalso.
      pose proof (X' g G) as P. pose proof (not_above_trans _ _ _ P (above_asym _ _ Q)). congruence. }
    assert (I : forall s0, (forall g, In g s0 -> above (snd e) (snd g) = false) -> insert e s0 = s0 ++ [e]).
    { clear. induction s0 as [| h u IHu]; intros H; [reflexivity |]. cbn [insert app].
      rewrite (H h) by (left; reflexivity). rewrite IHu; [reflexivity |].
      intros g G. apply H. right. exact G. }
    assert (K : length (f :: t) = k) by lia.
    assert (Q : firstn k ((f :: t) ++ [e]) = f :: t).
    { rewrite <- K, firstn_app, Nat.sub_diag, firstn_all. apply app_nil_r. }
    rewrite (I _ G) in Y0. change (In e (firstn k ((f :: t) ++ [e]))) in Y0. rewrite Q in Y0.
    specialize (X' e Y0). congruence.
  - eapply not_above_trans; [apply X'; exact Zi | exact Ze].
Qed.

Lemma fold_best : forall k l seen s, length s = Nat.min k (length seen) ->
  ((length seen <= k)%nat -> forall x, In x seen -> In x s) -> best seen s ->
  best (rev l ++ seen) (fold_left (fun s e => firstn k (insert e s)) l s).
Proof.
  intros k l. induction l as [| e l IH]; intros seen s L F B; [exact B |].
  cbn [fold_left rev]. rewrite <- app_assoc. cbn [app]. apply IH.
  - cbn [length]. apply step_length. exact L.
  - cbn [length]. intros H x X. rewrite firstn_all2 by (rewrite insert_length, L; lia).
    apply insert_in. destruct X as [-> | X]; [left; reflexivity | right].
    apply F; [lia | exact X].
  - apply best_step; assumption.
Qed.

(** No entry left out is above one that is chosen. *)
Theorem top_k_above : forall k l x y, In x l -> ~ In x (top_k k l) -> In y (top_k k l) ->
  above (snd x) (snd y) = false.
Proof.
  intros k l x y X N Y.
  assert (B : best (rev l ++ []) (top_k k l)).
  { apply fold_best; [cbn; lia | intros _ z [] |].
    split; [exact I | split; intros z []]. }
  destruct B as [_ [_ B]]. destruct (B x) as [H | H].
  - apply in_or_app. left. apply -> in_rev. exact X.
  - contradiction.
  - apply H. exact Y.
Qed.

(** ** 3. The routes *)

Theorem route_length : forall own k g l, length (route own k g l) = length l.
Proof.
  intros. unfold route. cbv zeta. rewrite length_map. unfold number.
  rewrite length_combine, length_seq. lia.
Qed.

Lemma look_fin : forall i l, Forall (fun e => fin (snd e)) l -> fin (look i l).
Proof.
  intros i l H. unfold look. destruct (find _ l) as [e |] eqn:E; [| reflexivity].
  apply find_some in E. rewrite Forall_forall in H. apply H. apply E.
Qed.

Theorem route_fin : forall own k g l, Forall fin (route own k g l).
Proof.
  intros own k g l. unfold route. cbv zeta. apply Forall_map, Forall_forall.
  intros e _. apply look_fin, Forall_forall. intros x X. destruct own.
  - destruct x as [i w]. apply in_combine_r in X. cbn.
    pose proof (wsoft_fin g (map snd (top_k k (number l)))) as F.
    rewrite Forall_forall in F. apply F. exact X.
  - apply in_map_iff in X. destruct X as [f [<- _]]. cbn.
    pose proof (wsoft_fin g l) as F. rewrite Forall_forall in F.
    destruct (nth_in_or_default (fst f) (wsoft g l) zero) as [N | N];
      [apply F; exact N | rewrite N; reflexivity].
Qed.

(** ** 4. Experts that need not run *)

Definition chosen (p : word * word) : bool := match fst p with Sent _ => false | On _ _ => true end.
Definition weigh (a : word) (p : word * word) : word := wadd a (wmul (fst p) (snd p)).

Lemma weigh_fin : forall a p, fin a -> fin (fst p) -> fin (snd p) -> fin (weigh a p).
Proof. intros. apply wadd_fin; [assumption | apply wmul_fin; assumption]. Qed.

Lemma weigh_skip : forall a p, fin a -> fin (fst p) -> fin (snd p) -> chosen p = false ->
  weigh a p = a.
Proof.
  intros a [[c | c b] v] A P V H; [| discriminate]. unfold weigh. cbn [fst snd] in *.
  assert (E : wmul (Sent c) v = zero).
  { destruct v as [d | d e]; cbn in P, V; subst; reflexivity. }
  rewrite E. apply wadd_zero. exact A.
Qed.

Theorem wdot_skip : forall ps vs, Forall fin ps -> Forall fin vs ->
  wdot ps vs = fold_left weigh (filter chosen (combine ps vs)) zero.
Proof.
  intros ps vs P V. unfold wdot. change (fun a p => wadd a (wmul (fst p) (snd p))) with weigh.
  assert (H : Forall (fun p => fin (fst p) /\ fin (snd p)) (combine ps vs)).
  { apply Forall_forall. intros [p v] I. rewrite Forall_forall in P, V.
    split; [apply P; eapply in_combine_l | apply V; eapply in_combine_r]; exact I. }
  assert (Z : fin zero) by reflexivity. revert Z H. generalize zero.
  induction (combine ps vs) as [| p l IH]; intros a A H; [reflexivity |].
  inversion_clear H as [| ? ? [H1 H2] H3]. cbn [fold_left filter].
  destruct (chosen p) eqn:C; cbn [fold_left]; [apply IH; [apply weigh_fin |]; assumption |].
  rewrite weigh_skip by assumption. apply IH; assumption.
Qed.
