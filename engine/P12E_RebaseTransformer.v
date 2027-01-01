(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12E_RebaseTransformer.v — a decoder transformer on the SBP line.

    Weights are SBP4, operands SBP8, sums SBP16 (P12B). One token at a time:
      stream     the residual stream is a list of sums; a residual add is the
                 GEMV's own start value, y + M x
      requant    a sum to an operand, through its log (P12D lin16)
      rope       each pair of positions turned by a given (cos, sin); the two
                 products add as SBP16 words (P12B1 wadd, wneg)
      attend     scores by SBP8 dots, softmax (P12C), weighted sum of values
      cache      keys and values appended; a token sees itself and the past
      ffn        SwiGLU between three GEMVs
      block      norm, heads, residual, norm, ffn, residual

    Proved:
      wadd_same, wadd_opp   the add against the real one from the same and from
                       opposite sides, with the errors of the corrections as
                       hypotheses
      rot_norm         a rotation keeps x^2 + y^2 (real)
      kv_causal        the cached run gives token i the attention over
                       entries 0 .. i, and no later one
      block_ok         finite words in, finite words out: no infinity or NaN
                       arises anywhere in a block, whatever its size
      layers_ok, step_ok   the same for a stack and for the logits

    The sums are P12A sums of sign-mirror distances. Sums and the words
    between them are SBP16; a word's sign is its side of the sign mirror, and
    zero is a sentinel with no base.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra List Bool.
From SBP Require Import N36_RebaseAccLine P12A_RebaseAccWord P12B_RebaseGemmWord
                        P12B1_RebaseWord16 P85s_HeterodyneSum P85d_HeterodyneDifference
                        P12C_RebaseSoftmax P12D_RebaseNonlin.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Rotation *)

(** cs = (cos, sin): x cos - y sin, x sin + y cos. *)
Definition rot (cs : word * word) (x y : word) : word * word :=
  (wadd (wmul x (fst cs)) (wneg (wmul y (snd cs))),
   wadd (wmul x (snd cs)) (wmul y (fst cs))).

Fixpoint rope16 (cs : list (word * word)) (l : list word) : list word :=
  match cs, l with
  | c :: cs', x :: y :: r => let p := rot c x y in fst p :: snd p :: rope16 cs' r
  | _, _ => l
  end.

(** ** 2. Words *)

(** Linear scale sn / sd, attention temperature tn / td, and the base choice. *)
Record cfg : Type := mk_cfg {
  c_sn : Z; c_sd : Z; c_tn : Z; c_td : Z;
  c_budget : Z; c_base : Z; c_cands : list Z; c_eps : list Z }.

Definition dot_8_8 := sbp_dot sbp8 sbp16 sbp8 sbp8 sbp16.

Definition enc8 (c : cfg) (ps : list word) : list opnd :=
  enc_block sbp16 sbp8 (c_budget c) (c_base c) (c_cands c) ps.

(** An SBP8 operand as an SBP16 word on the same side. *)
Definition op16 (o : opnd) : word :=
  if bad sbp8 o then nan sbp16
  else match o with Sent _ => zero | On c b => wput (up sbp8 c) (disp sbp8 c b) end.

Definition vin16 (c : cfg) (a : acc) : Z := num sbp16 (c_sn c) a.

Definition requant (c : cfg) (xs : list acc) : list opnd :=
  act_8 lin16 (c_sn c) (c_sd c) (c_budget c) (c_base c) (c_cands c) xs.

Fixpoint gain (gs ps : list word) : list word :=
  match gs, ps with g :: gs', p :: ps' => wmul p g :: gain gs' ps' | _, _ => ps end.

Definition norm8 (c : cfg) (gs : list word) (xs : list acc) : list opnd :=
  norm_8 (fun vs => gain gs (rmsnorm16 (c_eps c) vs)) (c_budget c) (c_base c) (c_cands c) xs.

Definition rope (c : cfg) (cs : list (word * word)) (xs : list opnd) : list opnd :=
  enc8 c (rope16 cs (map op16 xs)).

Definition gate (c : cfg) (xs ys : list acc) : list opnd :=
  enc8 c (map (fun p => if bad sbp16 (fst p) || bad sbp16 (snd p) then nan sbp16
                        else swiglu16 (c_sd c) (vin16 c (fst p)) (vin16 c (snd p)))
              (combine xs ys)).

(** ** 3. Attention and its cache *)

(** One cached token: its key and its value. *)
Definition entry : Type := (list opnd * list opnd)%type.

Definition attend (c : cfg) (q : list opnd) (kv : list entry) : list acc :=
  let p := softmax_8 (c_tn c) (c_td c) (c_budget c) (c_base c) (c_cands c)
                     (map (fun e => dot_8_8 zero q (fst e)) kv) in
  map (fun j => dot_8_8 zero p (map (fun e => nth j (snd e) zero) kv))
      (seq 0 (length (snd (hd ([], []) kv)))).

Definition mat : Type := list (list opnd).
Record head : Type := mk_head { h_q : mat; h_k : mat; h_v : mat }.

Definition proj (w : mat) (x : list opnd) : list acc :=
  gemv_4_8 w x (map (fun _ => zero) w).

Definition head_step (c : cfg) (cs : list (word * word)) (h : head) (x : list opnd)
  (kv : list entry) : list acc * list entry :=
  let q := rope c cs (requant c (proj (h_q h) x)) in
  let k := rope c cs (requant c (proj (h_k h) x)) in
  let kv' := kv ++ [(k, requant c (proj (h_v h) x))] in
  (attend c q kv', kv').

(** ** 4. A block, a stack, a model *)

Record layer : Type := mk_layer {
  l_g1 : list word; l_heads : list head; l_wo : mat;
  l_g2 : list word; l_w1 : mat; l_w2 : mat; l_w3 : mat }.

Definition ffn (c : cfg) (l : layer) (x : list acc) : list acc :=
  let h := norm8 c (l_g2 l) x in
  gemv_4_8 (l_w3 l) (gate c (proj (l_w1 l) h) (proj (l_w2 l) h)) x.

Definition block (c : cfg) (cs : list (word * word)) (l : layer)
  (caches : list (list entry)) (x : list acc) : list acc * list (list entry) :=
  let h := norm8 c (l_g1 l) x in
  let r := map (fun p => head_step c cs (fst p) h (snd p)) (combine (l_heads l) caches) in
  let x1 := gemv_4_8 (l_wo l) (requant c (concat (map fst r))) x in
  (ffn c l x1, map snd r).

Fixpoint layers (c : cfg) (cs : list (word * word)) (ls : list layer)
  (caches : list (list (list entry))) (x : list acc)
  : list acc * list (list (list entry)) :=
  match ls, caches with
  | l :: ls', k :: ks => let r := block c cs l k x in
                         let s := layers c cs ls' ks (fst r) in (fst s, snd r :: snd s)
  | _, _ => (x, caches)
  end.

Record model : Type := mk_model {
  m_emb : list (list acc); m_layers : list layer; m_g : list word; m_out : mat }.

(** An empty cache for every head of every layer. *)
Definition empty (m : model) : list (list (list entry)) :=
  map (fun l => map (fun _ => []) (l_heads l)) (m_layers m).

(** One token: its logits and the new caches. *)
Definition step (c : cfg) (m : model) (cs : list (word * word)) (t : nat)
  (caches : list (list (list entry))) : list acc * list (list (list entry)) :=
  let r := layers c cs (m_layers m) caches (nth t (m_emb m) []) in
  (proj (m_out m) (norm8 c (m_g m) (fst r)), snd r).

(** The index of the largest sum. *)
Fixpoint argmax (i best : nat) (v : Z) (l : list acc) : nat :=
  match l with
  | [] => best
  | a :: r => if v <? anum sbp16 a then argmax (S i) i (anum sbp16 a) r
              else argmax (S i) best v r
  end.

Definition greedy (l : list acc) : nat :=
  match l with [] => O | a :: r => argmax 1 O (anum sbp16 a) r end.

(** ** 5. Every word stays finite *)

Definition good (f : fmt) (o : opnd) : Prop := bad f o = false.
Definition good8 := Forall (good sbp8).
Definition ok16 := Forall (acc_ok sbp16).
Definition fins := Forall fin.
Definition rots_ok := Forall (fun c : word * word => fin (fst c) /\ fin (snd c)).
Definition goodm (m : mat) : Prop := Forall (Forall (good sbp4)) m.

Lemma enc8_good : forall c ps, fins ps -> good8 (enc8 c ps).
Proof.
  intros c ps H. apply enc_block_good; [apply ok_4_8 |].
  eapply Forall_impl; [| exact H]. intros a A. apply fin_bad. exact A.
Qed.

Lemma ok_not_bad : forall xs, ok16 xs -> existsb (bad sbp16) xs = false.
Proof.
  induction 1 as [| a l H _ IH]; [reflexivity |]. cbn [existsb].
  rewrite IH, (ok_good sbp16 a H). reflexivity.
Qed.

Lemma requant_good : forall c xs, ok16 xs -> good8 (requant c xs).
Proof.
  intros c xs H. apply act_good; [apply ok_4_8 | | apply ok_not_bad; exact H].
  intros sd n. apply lin_fin.
Qed.

Lemma gain_fin : forall gs ps, fins gs -> fins ps -> fins (gain gs ps).
Proof.
  intros gs ps Hg. revert ps. induction Hg as [| g gs G _ IH]; intros ps Hp; [exact Hp |].
  destruct Hp as [| p ps P Hp]; [constructor |]. cbn [gain].
  constructor; [apply wmul_fin; assumption | apply IH; exact Hp].
Qed.

Lemma norm8_good : forall c gs xs, fins gs -> ok16 xs -> good8 (norm8 c gs xs).
Proof.
  intros c gs xs G H. apply norm_good; [apply ok_4_8 | | apply ok_not_bad; exact H].
  intros ns. apply gain_fin; [exact G | apply rmsnorm_fin].
Qed.

Lemma op16_fin : forall o, good sbp8 o -> fin (op16 o).
Proof.
  intros o H. unfold op16. unfold good in H. rewrite H.
  destruct o; [reflexivity | apply wput_fin].
Qed.

Lemma rope16_fin : forall cs l, rots_ok cs -> fins l -> fins (rope16 cs l).
Proof.
  intros cs l Hc. revert l. induction Hc as [| k cs [K1 K2] _ IH]; intros l Hl; [exact Hl |].
  destruct Hl as [| x l X Hl]; [constructor |].
  destruct Hl as [| y l Y Hl]; [constructor; [exact X | constructor] |].
  cbn [rope16]. cbv zeta. unfold rot. cbn [fst snd].
  constructor; [| constructor; [| apply IH; exact Hl]].
  - apply wadd_fin; [| apply wneg_fin]; apply wmul_fin; assumption.
  - apply wadd_fin; apply wmul_fin; assumption.
Qed.

Lemma rope_good : forall c cs xs, rots_ok cs -> good8 xs -> good8 (rope c cs xs).
Proof.
  intros c cs xs Hc H. apply enc8_good, rope16_fin; [exact Hc |]. apply Forall_map.
  eapply Forall_impl; [| exact H]. exact op16_fin.
Qed.

Lemma gate_good : forall c xs ys, ok16 xs -> ok16 ys -> good8 (gate c xs ys).
Proof.
  intros c xs ys H1 H2. apply enc8_good. apply Forall_map, Forall_forall. intros [a b] I.
  cbn [fst snd]. unfold ok16 in *. rewrite Forall_forall in H1, H2.
  rewrite (ok_good sbp16 a), (ok_good sbp16 b)
    by ((apply H1; eapply in_combine_l; exact I) || (apply H2; eapply in_combine_r; exact I)).
  cbn [orb]. exact (proj1 (glu_fin sum16 ln16 (c_sd c) (vin16 c a) (vin16 c b))).
Qed.

Lemma pairs_good : forall fw ws xs, Forall (good fw) ws -> good8 xs ->
  existsb (pair_bad fw sbp8) (combine ws xs) = false.
Proof.
  intros fw. induction ws as [| w ws IH]; intros [| x xs] H1 H2; try reflexivity.
  inversion H1; inversion H2; subst. cbn [combine existsb]. rewrite IH by assumption.
  unfold pair_bad. cbn [fst snd]. unfold good in *. rewrite H3, H7. reflexivity.
Qed.

Lemma dot_ok : forall fw a ws xs, fmt_ok fw -> acc_ok sbp16 a ->
  Forall (good fw) ws -> good8 xs -> acc_ok sbp16 (sbp_dot sbp8 sbp16 fw sbp8 sbp16 a ws xs).
Proof.
  intros fw a ws xs Hw Ha H1 H2. destruct ok_4_8 as [_ [H8 [H16 [HD HR]]]].
  pose proof (pairs_good fw ws xs H1 H2) as P.
  eapply proj1. apply sbp_dot_spec; assumption.
Qed.

Lemma zero_ok : acc_ok sbp16 zero.
Proof. reflexivity. Qed.

Lemma gemv_ok : forall w x y, goodm w -> good8 x -> ok16 y -> ok16 (gemv_4_8 w x y).
Proof.
  intros w x y Hw Hx. revert y. unfold gemv_4_8, sbp_gemv, lgemv.
  induction Hw as [| r w Hr _ IH]; intros [| a y] Hy; try constructor.
  - inversion Hy; subst. cbn [fst snd]. apply dot_ok; try assumption. apply ok_4_8.
  - inversion Hy; subst. apply IH. assumption.
Qed.

Lemma proj_ok : forall w x, goodm w -> good8 x -> ok16 (proj w x).
Proof.
  intros w x Hw Hx. apply gemv_ok; try assumption. apply Forall_map, Forall_forall.
  intros. exact zero_ok.
Qed.

Definition entry_ok (e : entry) : Prop := good8 (fst e) /\ good8 (snd e).
Definition cache_ok := Forall entry_ok.

Lemma nth_good : forall l j, good8 l -> good sbp8 (nth j l zero).
Proof.
  intros l j H. destruct (nth_in_or_default j l zero) as [I | ->]; [| reflexivity].
  unfold good8 in H. rewrite Forall_forall in H. apply H. exact I.
Qed.

Theorem attend_ok : forall c q kv, good8 q -> cache_ok kv -> ok16 (attend c q kv).
Proof.
  intros c q kv Hq Hk. unfold attend. cbv zeta. apply Forall_map, Forall_forall.
  intros j _. apply dot_ok; [apply ok_4_8 | exact zero_ok | |].
  - apply softmax_good; [apply ok_4_8 |]. apply ok_not_bad. apply Forall_map. eapply Forall_impl; [| exact Hk].
    intros e [E _]. apply dot_ok; [apply ok_4_8 | exact zero_ok | exact Hq | exact E].
  - apply Forall_map. eapply Forall_impl; [| exact Hk]. intros e [_ E].
    apply nth_good. exact E.
Qed.

Definition head_ok (h : head) : Prop := goodm (h_q h) /\ goodm (h_k h) /\ goodm (h_v h).

Lemma head_step_ok : forall c cs h x kv, rots_ok cs -> head_ok h -> good8 x -> cache_ok kv ->
  ok16 (fst (head_step c cs h x kv)) /\ cache_ok (snd (head_step c cs h x kv)).
Proof.
  intros c cs h x kv Hc [Q [K V]] Hx Hk. unfold head_step. cbv zeta. cbn [fst snd].
  assert (C : cache_ok (kv ++ [(rope c cs (requant c (proj (h_k h) x)),
                                requant c (proj (h_v h) x))])).
  { apply Forall_app. split; [exact Hk |]. constructor; [| constructor]. split; cbn [fst snd].
    - apply rope_good; [exact Hc |]. apply requant_good, proj_ok; assumption.
    - apply requant_good, proj_ok; assumption. }
  split; [| exact C]. apply attend_ok; [| exact C].
  apply rope_good; [exact Hc |]. apply requant_good, proj_ok; assumption.
Qed.

Definition layer_ok (l : layer) : Prop :=
  Forall head_ok (l_heads l) /\ goodm (l_wo l) /\ fins (l_g1 l) /\ fins (l_g2 l) /\
  goodm (l_w1 l) /\ goodm (l_w2 l) /\ goodm (l_w3 l).

Lemma ffn_ok : forall c l x, layer_ok l -> ok16 x -> ok16 (ffn c l x).
Proof.
  intros c l x [_ [_ [_ [G2 [W1 [W2 W3]]]]]] Hx. unfold ffn. cbv zeta.
  pose proof (norm8_good c (l_g2 l) x G2 Hx) as N.
  apply gemv_ok; [exact W3 | | exact Hx]. apply gate_good; apply proj_ok; assumption.
Qed.

Theorem block_ok : forall c cs l caches x, rots_ok cs -> layer_ok l -> Forall cache_ok caches -> ok16 x ->
  ok16 (fst (block c cs l caches x)) /\ Forall cache_ok (snd (block c cs l caches x)).
Proof.
  intros c cs l caches x Hc Hl Hk Hx. pose proof Hl as [Hh [Wo [G1 _]]]. unfold block. cbv zeta.
  cbn [fst snd]. pose proof (norm8_good c (l_g1 l) x G1 Hx) as N.
  set (h := norm8 c (l_g1 l) x) in *.
  assert (R : Forall (fun r => ok16 (fst r) /\ cache_ok (snd r))
    (map (fun p => head_step c cs (fst p) h (snd p)) (combine (l_heads l) caches))).
  { apply Forall_map, Forall_forall. intros [hd kv] I.
    pose proof (in_combine_l _ _ _ _ I) as I1. pose proof (in_combine_r _ _ _ _ I) as I2.
    rewrite Forall_forall in Hh, Hk. apply head_step_ok; auto. }
  split.
  - apply ffn_ok; [exact Hl |]. apply gemv_ok; [exact Wo | | exact Hx].
    apply requant_good. apply Forall_concat, Forall_map.
    eapply Forall_impl; [| exact R]. intros r [A _]. exact A.
  - apply Forall_map. eapply Forall_impl; [| exact R]. intros r [_ A]. exact A.
Qed.

Theorem layers_ok : forall c cs ls caches x, rots_ok cs -> Forall layer_ok ls ->
  Forall (Forall cache_ok) caches -> ok16 x ->
  ok16 (fst (layers c cs ls caches x)) /\
  Forall (Forall cache_ok) (snd (layers c cs ls caches x)).
Proof.
  intros c cs ls caches x Hc. revert caches x.
  induction ls as [| l ls IH]; intros [| k ks] x Hl Hk Hx;
    try (split; assumption).
  inversion Hl; inversion Hk; subst. cbn [layers]. cbv zeta. cbn [fst snd].
  destruct (block_ok c cs l k x) as [B1 B2]; try assumption.
  destruct (IH ks (fst (block c cs l k x))) as [L1 L2]; try assumption.
  split; [exact L1 | constructor; assumption].
Qed.

Definition model_ok (m : model) : Prop :=
  Forall ok16 (m_emb m) /\ Forall layer_ok (m_layers m) /\ fins (m_g m) /\ goodm (m_out m).

Theorem step_ok : forall c m cs t caches, rots_ok cs -> model_ok m -> Forall (Forall cache_ok) caches ->
  ok16 (fst (step c m cs t caches)) /\ Forall (Forall cache_ok) (snd (step c m cs t caches)).
Proof.
  intros c m cs t caches Hc [E [L [G O]]] Hk. unfold step. cbv zeta. cbn [fst snd].
  assert (X : ok16 (nth t (m_emb m) [])).
  { destruct (nth_in_or_default t (m_emb m) []) as [I | ->]; [| constructor].
    rewrite Forall_forall in E. apply E. exact I. }
  destruct (layers_ok c cs (m_layers m) caches _ Hc L Hk X) as [R1 R2].
  split; [| exact R2]. apply proj_ok; [exact O | apply norm8_good; assumption].
Qed.

Lemma empty_ok : forall m, Forall (Forall cache_ok) (empty m).
Proof.
  intros m. apply Forall_map, Forall_forall. intros l _.
  apply Forall_map, Forall_forall. intros h _. constructor.
Qed.

(** ** 6. The cache is causal *)

(** The cached run of one head: token i appends entry i, then attends. *)
Fixpoint run_head (c : cfg) (qs : list (list opnd)) (es kv : list entry) : list (list acc) :=
  match qs, es with
  | q :: qs', e :: es' => attend c q (kv ++ [e]) :: run_head c qs' es' (kv ++ [e])
  | _, _ => []
  end.

Theorem kv_causal : forall c qs es kv i q, nth_error qs i = Some q -> (i < length es)%nat ->
  nth_error (run_head c qs es kv) i = Some (attend c q (kv ++ firstn (S i) es)).
Proof.
  intros c. induction qs as [| q0 qs IH]; intros es kv i q Hq Hi; [destruct i; discriminate |].
  destruct es as [| e es]; [simpl in Hi; lia |]. destruct i as [| i]; cbn [run_head nth_error].
  - cbn [nth_error] in Hq. injection Hq as <-. reflexivity.
  - cbn [nth_error length] in Hq, Hi. rewrite (IH es (kv ++ [e]) i q Hq) by lia.
    rewrite <- app_assoc. reflexivity.
Qed.

(** ** 7. The add against the real one *)

Open Scope R_scope.

Theorem rot_norm : forall c s x y, c * c + s * s = 1 ->
  (x * c - y * s) * (x * c - y * s) + (x * s + y * c) * (x * s + y * c) = x * x + y * y.
Proof.
  intros c s x y H.
  replace (x * x + y * y) with ((c * c + s * s) * (x * x + y * y)) by (rewrite H; ring). ring.
Qed.

Section Err.
Local Opaque sum16 dif16.
Variables En Ed : R.
Hypothesis Hn : forall g, (0 <= g)%Z -> Rabs (IZR (sum16 g) - NP * corr_sum (nep g)) <= En.
Hypothesis Hd : forall g, (0 < g)%Z -> Rabs (IZR (dif16 g) - NP * corr_diff (nep g)) <= Ed.

Lemma sum_pos : forall p q, (q <= p)%Z ->
  Rabs (IZR (p + sum16 (p - q)) - NP * ln (exp (nep p) + exp (nep q))) <= En.
Proof.
  intros p q H. pose proof NP_pos as HN. set (g := (p - q)%Z).
  pose proof (Hn g ltac:(unfold g; lia)) as C. pose proof (exp_pos (- nep g)) as P.
  replace (exp (nep p) + exp (nep q)) with (exp (nep p) * (1 + exp (- nep g))).
  2: { rewrite Rmult_plus_distr_l, Rmult_1_r, <- exp_plus. f_equal. f_equal.
       unfold g. rewrite nep_sub. ring. }
  rewrite ln_mult, ln_exp by (try apply exp_pos; lra). fold (corr_sum (nep g)).
  revert C. generalize (sum16 g). intros z C. rewrite plus_IZR.
  replace (IZR p + IZR z - NP * (nep p + corr_sum (nep g)))
    with (IZR z - NP * corr_sum (nep g)) by (unfold nep at 2; field; lra).
  exact C.
Qed.

Lemma dif_pos : forall p q, (q < p)%Z ->
  Rabs (IZR (p + dif16 (p - q)) - NP * ln (exp (nep p) - exp (nep q))) <= Ed.
Proof.
  intros p q H. pose proof NP_pos as HN. set (g := (p - q)%Z).
  pose proof (Hd g ltac:(unfold g; lia)) as C.
  assert (P : 0 < nep g).
  { unfold nep. apply Rdiv_lt_0_compat; [apply IZR_lt; unfold g; lia | exact HN]. }
  assert (E1 : exp (- nep g) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  replace (exp (nep p) - exp (nep q)) with (exp (nep p) * (1 - exp (- nep g))).
  2: { unfold Rminus. rewrite Rmult_plus_distr_l, Rmult_1_r, Ropp_mult_distr_r_reverse, <- exp_plus.
       do 3 f_equal. unfold g. rewrite nep_sub. ring. }
  rewrite ln_mult, ln_exp by (try apply exp_pos; lra). fold (corr_diff (nep g)).
  revert C. generalize (dif16 g). intros z C. rewrite plus_IZR.
  replace (IZR p + IZR z - NP * (nep p + corr_diff (nep g)))
    with (IZR z - NP * corr_diff (nep g)) by (unfold nep at 2; field; lra).
  exact C.
Qed.

(** The word put at r, while r is in the range of base e. *)
Lemma put_at : forall s r, (Z.abs r <= room)%Z ->
  exists k b, wput s r = On k b /\ up16 k = s /\ disp16 k b = r.
Proof.
  intros s r H. destruct (wput_spec s r) as [k [b [E [_ [U _]]]]].
  exists k, b. split; [exact E |]. split; [exact U | exact (disp_put s r k b H E)].
Qed.

(** One side: e^p + e^q, on that side. *)
Theorem wadd_same : forall c b d e, up16 c = up16 d ->
  let p := disp16 c b in let q := disp16 d e in
  (Z.abs (Z.max p q + sum16 (Z.abs (p - q))) <= room)%Z ->
  exists k r, wadd (On c b) (On d e) = On k r /\ up16 k = up16 c /\
    Rabs (IZR (disp16 k r) - NP * ln (exp (nep p) + exp (nep q))) <= En.
Proof.
  intros c b d e S p q H. cbn [wadd]. cbv zeta. fold p q. rewrite S, eqb_reflx.
  destruct (put_at (up16 (if (q <=? p)%Z then c else d)) _ H) as [k [r [E [U D]]]].
  exists k, r. split; [exact E |]. split; [rewrite U; destruct (q <=? p)%Z; congruence |].
  rewrite D. destruct (Z.le_ge_cases q p) as [L | L].
  - rewrite Z.max_l, Z.abs_eq by lia. apply sum_pos. exact L.
  - rewrite Z.max_r, Z.abs_neq by lia. replace (- (p - q))%Z with (q - p)%Z by ring.
    rewrite Rplus_comm. apply sum_pos. exact L.
Qed.

(** Opposite sides, p above q: e^p - e^q, on p's side. *)
Theorem wadd_opp : forall c b d e, up16 c = negb (up16 d) ->
  let p := disp16 c b in let q := disp16 d e in (q < p)%Z ->
  (Z.abs (p + dif16 (p - q)) <= room)%Z ->
  exists k r, wadd (On c b) (On d e) = On k r /\ up16 k = up16 c /\
    Rabs (IZR (disp16 k r) - NP * ln (exp (nep p) - exp (nep q))) <= Ed.
Proof.
  intros c b d e S p q L H. cbn [wadd]. cbv zeta. fold p q.
  replace (eqb (up16 c) (up16 d)) with false by (rewrite S; destruct (up16 d); reflexivity).
  rewrite Z.max_l, Z.abs_eq by lia. destruct (Z.eqb_spec (p - q) 0); [lia |].
  destruct (Z.leb_spec q p); [| lia].
  destruct (put_at (up16 c) _ H) as [k [r [E [U D]]]].
  exists k, r. split; [exact E |]. split; [exact U |]. rewrite D. apply dif_pos. exact L.
Qed.
End Err.
