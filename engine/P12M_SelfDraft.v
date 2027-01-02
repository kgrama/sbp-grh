(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12M_SelfDraft.v — kept rows, self draft and the oracle of the last matrix.

    Three ways to run a model over fewer words, and why the text stays the same.

      tree      attention keeps a row of keys and values for each token. A row
                depends on the tokens up to its own and on nothing after them,
                so texts that begin alike share rows. The tree holds them: below
                a token are the tokens that followed it, next to it the others
                that could have stood there
      accept    the model guesses its own next tokens, runs all guesses as one
                block and keeps the answers as long as the guess before each
                was what the model said
      masked    the last matrix has a row for every token of the vocabulary. A
                narrower copy chooses rows; the others get a word far below

    Proved: the tree gives back the rows of a text that was put in it
    (fetch_insert) and never a row of another text (fetch_rows); what accept
    keeps is what the model says one token at a time, for any guesses
    (accept_spoken), and at least one token (accept_some); the largest word is
    the same with the masked rows if its own row was chosen (masked_top).

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List Bool.
From SBP Require Import P12A_RebaseAccWord P12L_RebaseExperts.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Rows shared by texts that begin alike *)

Section Rows.
Variable R : Type.
(** The row of the last token of a text. *)
Variable row : list Z -> R.

(** The rows of l when it follows p. *)
Fixpoint rows (p l : list Z) : list R :=
  match l with [] => [] | x :: r => row (p ++ [x]) :: rows (p ++ [x]) r end.

Theorem rows_app : forall a b p, rows p (a ++ b) = rows p a ++ rows (p ++ a) b.
Proof.
  induction a as [| x a IH]; intros b p; cbn [rows app]; [rewrite app_nil_r; reflexivity |].
  rewrite IH, <- app_assoc. reflexivity.
Qed.

(** A token, its row, what followed it, and the others in its place. *)
Inductive tree : Type := Leaf | Kid (x : Z) (r : R) (below beside : tree).

Fixpoint insert (l : list (Z * R)) : tree -> tree :=
  match l with
  | [] => fun t => t
  | (x, r) :: l' =>
      fix at_ (t : tree) : tree :=
        match t with
        | Leaf => Kid x r (insert l' Leaf) Leaf
        | Kid y s b n => if x =? y then Kid y s (insert l' b) n else Kid y s b (at_ n)
        end
  end.

(** The rows of the longest beginning of l that the tree has. *)
Fixpoint fetch (l : list Z) : tree -> list R :=
  match l with
  | [] => fun _ => []
  | x :: l' =>
      fix at_ (t : tree) : list R :=
        match t with
        | Leaf => []
        | Kid y s b n => if x =? y then s :: fetch l' b else at_ n
        end
  end.

(** Every row in the tree is the row of its path. *)
Fixpoint good (p : list Z) (t : tree) : Prop :=
  match t with
  | Leaf => True
  | Kid y s b n => s = row (p ++ [y]) /\ good (p ++ [y]) b /\ good p n
  end.

Definition text (p l : list Z) : list (Z * R) := combine l (rows p l).

Theorem insert_good : forall l p t, good p t -> good p (insert (text p l) t).
Proof.
  induction l as [| x l IH]; intros p t G; [exact G |].
  unfold text. cbn [rows combine insert]. fold (text (p ++ [x]) l).
  induction t as [| y s b _ n IHn]; cbn [good].
  - split; [reflexivity |]. split; [apply IH; exact I | exact I].
  - destruct G as [S [B N]]. destruct (Z.eqb_spec x y) as [-> | H]; cbn [good].
    + split; [exact S |]. split; [apply IH; exact B | exact N].
    + split; [exact S |]. split; [exact B | apply IHn; exact N].
Qed.

Theorem fetch_rows : forall l p t, good p t ->
  exists a b, l = a ++ b /\ fetch l t = rows p a.
Proof.
  induction l as [| x l IH]; intros p t G; [exists [], []; split; reflexivity |].
  induction t as [| y s b _ n IHn]; cbn [fetch].
  - exists [], (x :: l). split; reflexivity.
  - destruct G as [S [B N]]. destruct (Z.eqb_spec x y) as [-> | H].
    + destruct (IH _ _ B) as [a [c [-> E]]]. exists (y :: a), c.
      split; [reflexivity |]. cbn [rows]. rewrite S, E. reflexivity.
    + apply IHn. exact N.
Qed.

Theorem fetch_insert : forall l p t, good p t -> fetch l (insert (text p l) t) = rows p l.
Proof.
  induction l as [| x l IH]; intros p t G; [reflexivity |].
  unfold text. cbn [rows combine insert]. fold (text (p ++ [x]) l).
  induction t as [| y s b _ n IHn].
  - cbn [fetch]. rewrite Z.eqb_refl. rewrite IH by exact I. reflexivity.
  - destruct G as [S [B N]]. destruct (Z.eqb_spec x y) as [-> | H].
    + cbn [fetch]. rewrite Z.eqb_refl, S. rewrite IH by exact B. reflexivity.
    + cbn [fetch]. destruct (Z.eqb_spec x y) as [E | _]; [contradiction |]. apply IHn. exact N.
Qed.
End Rows.

(** ** 2. Self draft *)

Section Draft.
(** What the model says after a text. *)
Variable says : list Z -> Z.

(** What it says one token at a time after p. *)
Inductive spoken : list Z -> list Z -> Prop :=
  | quiet : forall p, spoken p []
  | then_ : forall p l, spoken (p ++ [says p]) l -> spoken p (says p :: l).

(** A block: the answers after p, and after each guess of d. *)
Fixpoint answers (p d : list Z) : list Z :=
  says p :: match d with [] => [] | x :: d' => answers (p ++ [x]) d' end.

Fixpoint accept (d a : list Z) : list Z :=
  match a with
  | [] => []
  | x :: a' => x :: match d with [] => [] | g :: d' => if g =? x then accept d' a' else [] end
  end.

Theorem accept_spoken : forall d p, spoken p (accept d (answers p d)).
Proof.
  induction d as [| g d IH]; intros p; cbn [answers accept]; apply then_; [apply quiet |].
  destruct (Z.eqb_spec g (says p)) as [-> | _]; [apply IH | apply quiet].
Qed.

Theorem accept_some : forall d p, accept d (answers p d) <> [].
Proof. intros [| g d] p; cbn [answers accept]; discriminate. Qed.

(** One token at a time leaves no choice. *)
Theorem spoken_one : forall p a b, spoken p a -> spoken p b -> length a = length b -> a = b.
Proof.
  intros p a b A. revert b. induction A as [p | p l A IH]; intros b B L.
  - destruct b; [reflexivity | discriminate].
  - inversion B as [| ? r B']; subst; [discriminate |]. f_equal. apply IH; [exact B' |].
    cbn [length] in L. lia.
Qed.
End Draft.

(** ** 3. The oracle *)

(** The entry farthest up the line, the first of equals. *)
Definition higher (b e : entry) : entry := if above (snd e) (snd b) then e else b.
Definition top (e : entry) (l : list entry) : entry := fold_left higher l e.

(** m is above all before it, and nothing after it is above m. *)
Definition topmost (m : entry) (a b : list entry) : Prop :=
  Forall (fun x => above (snd m) (snd x) = true) a /\
  Forall (fun x => above (snd x) (snd m) = false) b.

Lemma top_keep : forall b m, Forall (fun x => above (snd x) (snd m) = false) b -> top m b = m.
Proof.
  induction b as [| x b IH]; intros m H; [reflexivity |]. inversion_clear H as [| ? ? H1 H2].
  unfold top, higher. cbn [fold_left]. rewrite H1. apply IH. exact H2.
Qed.

Lemma top_reach : forall a m b e, topmost m (e :: a) b -> top e (a ++ m :: b) = m.
Proof.
  induction a as [| x a IH]; intros m b e [H1 H2].
  - inversion_clear H1 as [| ? ? E _]. cbn [app]. unfold top. cbn [fold_left].
    replace (higher e m) with m by (unfold higher; rewrite E; reflexivity).
    apply top_keep. exact H2.
  - inversion_clear H1 as [| ? ? E H3]. inversion_clear H3 as [| ? ? X H4].
    cbn [app]. unfold top. cbn [fold_left]. apply IH. split; [| exact H2].
    constructor; [| exact H4]. unfold higher. destruct (above (snd x) (snd e)); assumption.
Qed.

(** What top gives for a whole list. *)
Definition finds (l : list entry) (m : entry) : Prop :=
  match l with [] => False | e :: r => top e r = m end.

(** top finds the topmost entry, wherever it stands. *)
Theorem top_finds : forall a m b, topmost m a b -> finds (a ++ m :: b) m.
Proof.
  intros [| e a] m b H; cbn [app finds]; [apply top_keep; apply H | apply top_reach; exact H].
Qed.

(** Rows that are not chosen get the word f. *)
Definition masked (f : word) (chosen : entry -> bool) (e : entry) : entry :=
  if chosen e then e else (fst e, f).

Theorem masked_top : forall f chosen a m b, topmost m a b ->
  chosen m = true -> above (snd m) f = true ->
  finds (map (masked f chosen) (a ++ m :: b)) m.
Proof.
  intros f chosen a m b [H1 H2] C F. rewrite map_app. cbn [map].
  assert (M : masked f chosen m = m) by (unfold masked; rewrite C; reflexivity).
  rewrite M. apply top_finds. split; apply Forall_map.
  - eapply Forall_impl; [| exact H1]. intros x X. unfold masked. destruct (chosen x); assumption.
  - eapply Forall_impl; [| exact H2]. intros x X. unfold masked.
    destruct (chosen x); [exact X | apply above_asym; exact F].
Qed.
