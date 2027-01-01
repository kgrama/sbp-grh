(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12F_RebaseDiffusion.v — the diffusion stack on the SBP line.

    Weights SBP4, operands SBP8, sums SBP16, as in P12E. An image is rows of
    pixels, a pixel a list of channels.
      conv        one GEMV per output pixel; the start image sets the output
                  shape and is added in, so a residual or a time embedding is
                  the start value
      gn_silu     GroupNorm then SiLU: the norm is a position subtract, and
                  the same shift scales the sigmoid's argument
      resblock    norm, SiLU, conv from the time embedding; norm, SiLU, conv
                  from the input pixel
      mha         attention over a given context: the image's own tokens, or a
                  prompt's for cross attention
      dit         adaLN-Zero: shift, scale and gate from the condition
      axpby       k1 x + k2 e on SBP16 words: a DDIM step, an Euler flow step
                  and classifier-free guidance are each one of these

    Proved:
      conv_ok, resblock_ok, cross_ok, dit_ok   finite words in, finite words
                                               out, at any size
      up2_ok, cat_ok                           the same for the reshapes
      ddim_real, euler_real, guide_real        the steps as k1 x + k2 e (real)
      sample_nan                               a bad word from the network
                                               stops the run (None)
      sample_fin                               a run that is not stopped ends
                                               in finite words
    The sampler keeps x as SBP16 words between steps. Padding is the zero
    sentinel.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra List Bool.
From SBP Require Import P96c_CFChain P12A_RebaseAccWord P12B_RebaseGemmWord P12B1_RebaseWord16
                        P12C_RebaseSoftmax P12D_RebaseNonlin P12E_RebaseTransformer.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Images *)

Definition img (A : Type) : Type := list (list (list A)).

(** The pixel at (i, j) of the image padded by p; zeros outside. *)
Definition pix (ch p : nat) (x : img opnd) (i j : nat) : list opnd :=
  if (Nat.ltb i p || Nat.ltb j p)%bool then repeat zero ch
  else nth (j - p) (nth (i - p) x []) (repeat zero ch).

Definition patch (ch k p : nat) (x : img opnd) (i j : nat) : list opnd :=
  flat_map (fun di => flat_map (fun dj => pix ch p x (i + di) (j + dj)) (seq 0 k)) (seq 0 k).

(** Kernel k, stride s, padding p, ch input channels; w has one row per
    output channel, each of k * k * ch weights. *)
Definition conv (w : mat) (ch k s p : nat) (x : img opnd) (start : img acc) : img acc :=
  map (fun r => map (fun q => gemv_4_8 w (patch ch k p x (s * fst r) (s * fst q)) (snd q))
                    (combine (seq 0 (length (snd r))) (snd r)))
      (combine (seq 0 (length start)) start).

(** Nearest upsampling by two. *)
Definition up2 {A : Type} (x : img A) : img A :=
  flat_map (fun r => let r' := flat_map (fun q => [q; q]) r in [r'; r']) x.

(** Channels of two images side by side, the U-Net skip. *)
Definition cat {A : Type} (x y : img A) : img A :=
  map (fun r => map (fun q => fst q ++ snd q) (combine (fst r) (snd r))) (combine x y).

Fixpoint chunks {A : Type} (fuel m : nat) (l : list A) : list (list A) :=
  match fuel, l with
  | O, _ => []
  | _, [] => []
  | S f, _ => firstn m l :: chunks f m (skipn m l)
  end.

Definition split {A : Type} (m : nat) (l : list A) : list (list A) := chunks (length l) m l.

(** ** 2. GroupNorm with SiLU *)

(** e^(p / 2^11) in codes, for p on either side of 0; past the last
    halving of exp16 the sigmoid is already at its end. *)
Definition unlog (p : Z) : Z :=
  if p <=? 0 then kdiv (exp16 (- p)) 16 else kdiv (Q11 * Q15) (Z.max 1 (exp16 p)).

(** The normalised entry y = v / rms at position p, and y * sigmoid y. *)
Definition ln_silu (ext vs : list Z) : list word :=
  let cs := center vs in let h := half_rms sum16 ln16 ext cs in
  map (fun v => if v =? 0 then zero
                else let p := ln16 (Z.abs v) - h in
                     wput (0 <? v) (p + logsig sum16 (Z.sgn v * unlog p))) cs.

Definition norm_silu (c : cfg) (xs : list acc) : list opnd :=
  norm_8 (ln_silu (c_eps c)) (c_budget c) (c_base c) (c_cands c) xs.

(** g groups of m channels; each group is normalised over the whole image. *)
Definition gn_silu (c : cfg) (g m : nat) (x : img acc) : img opnd :=
  let px := concat x in
  let outs := map (fun i => split m (norm_silu c
                     (flat_map (fun q => nth i (split m q) []) px))) (seq 0 g) in
  split (length (hd [] x))
        (map (fun n => flat_map (fun o => nth n o []) outs) (seq 0 (length px))).

(** ** 3. ResBlock *)

Record res : Type := mk_res { r_g : nat; r_m : nat; r_w1 : mat; r_wt : mat; r_w2 : mat }.

(** temb: the time embedding as operands. 3 x 3 convolutions, r_g * r_m
    channels in and out. *)
Definition resblock (c : cfg) (r : res) (temb : list opnd) (x : img acc) : img acc :=
  let ch := (r_g r * r_m r)%nat in
  let t := proj (r_wt r) temb in
  let h := conv (r_w1 r) ch 3 1 1 (gn_silu c (r_g r) (r_m r) x) (map (map (fun _ => t)) x) in
  conv (r_w2 r) ch 3 1 1 (gn_silu c (r_g r) (r_m r) h) x.

(** ** 4. Attention over a context, and the DiT block *)

Definition ctx_entry (c : cfg) (h : head) (t : list opnd) : entry :=
  (requant c (proj (h_k h) t), requant c (proj (h_v h) t)).

(** One output per query token, the heads side by side. *)
Definition mha (c : cfg) (hs : list head) (ctx qs : list (list opnd)) : list (list acc) :=
  let es := map (fun h => (h, map (ctx_entry c h) ctx)) hs in
  map (fun q => flat_map (fun e => attend c (requant c (proj (h_q (fst e)) q)) (snd e)) es) qs.

(** Cross attention on tokens xs, added into the stream. *)
Definition cross (c : cfg) (hs : list head) (wo : mat) (gs : list word)
  (ctx : list (list opnd)) (xs : list (list acc)) : list (list acc) :=
  map (fun p => gemv_4_8 wo (requant c (fst p)) (snd p))
      (combine (mha c hs ctx (map (norm8 c gs) xs)) xs).

(** The word 1.0. *)
Definition one16 : word := wput true 0.

(** LayerNorm, then y (1 + scale) + shift. *)
Definition mod_norm (c : cfg) (shift scale : list acc) (x : list acc) : list opnd :=
  if existsb (bad sbp16) (shift ++ scale ++ x) then map (fun _ : acc => nan sbp8) x
  else enc8 c
    (map (fun p => wadd (wmul (fst p) (wadd one16 (lin16 (c_sd c) (vin16 c (snd (snd p))))))
                        (lin16 (c_sd c) (vin16 c (fst (snd p)))))
         (combine (layernorm16 (c_eps c) (map (anum sbp16) x)) (combine shift scale))).

(** x + gate * y, entry by entry. *)
Definition gate_add (g y : list opnd) (x : list acc) : list acc :=
  map (fun p => dot_8_8 (fst p) [fst (snd p)] [snd (snd p)]) (combine x (combine g y)).

Record ditw : Type := mk_ditw {
  d_dim : nat; d_mod : mat; d_heads : list head; d_wo : mat; d_w1 : mat; d_w2 : mat }.

(** The condition's GEMV gives six vectors: shift, scale, gate, twice. *)
Definition dit (c : cfg) (w : ditw) (cond : list opnd) (xs : list (list acc))
  : list (list acc) :=
  let m := split (d_dim w) (proj (d_mod w) cond) in
  let at_ i := nth i m [] in
  let hs := map (mod_norm c (at_ 0%nat) (at_ 1%nat)) xs in
  let g1 := requant c (at_ 2%nat) in let g2 := requant c (at_ 5%nat) in
  let x1 := map (fun p => gate_add g1 (requant c (proj (d_wo w) (requant c (fst p)))) (snd p))
                (combine (mha c (d_heads w) hs hs) xs) in
  map (fun x => let h := mod_norm c (at_ 3%nat) (at_ 4%nat) x in
                let u := act_8 gelu16 (c_sn c) (c_sd c) (c_budget c) (c_base c) (c_cands c)
                               (proj (d_w1 w) h) in
                gate_add g2 (requant c (proj (d_w2 w) u)) x) x1.

(** ** 5. The sampler *)

Definition axpby (k1 k2 x e : word) : word := wadd (wmul k1 x) (wmul k2 e).

(** The network's sums as words; None if one is an infinity or NaN. *)
Definition net_words (c : cfg) (es : list acc) : option (list word) :=
  if existsb (bad sbp16) es then None
  else Some (map (fun a => lin16 (c_sd c) (vin16 c a)) es).

(** g * conditional + (1 - g) * unconditional; ng is 1 - g. *)
Definition guide (g ng : word) (ec eu : list word) : list word :=
  map (fun p => axpby g ng (fst p) (snd p)) (combine ec eu).

Definition sample_step (k1 k2 : word) (x e : list word) : list word :=
  map (fun p => axpby k1 k2 (fst p) (snd p)) (combine x e).

Section Sample.
Variable T : Type.
(** The network at a time t, on operands. *)
Variable net : T -> list opnd -> list acc.

Fixpoint sample (c : cfg) (sched : list (T * (word * word))) (x : list word)
  : option (list word) :=
  match sched with
  | [] => Some x
  | (t, (k1, k2)) :: r =>
      match net_words c (net t (enc8 c x)) with
      | None => None
      | Some e => sample c r (sample_step k1 k2 x e)
      end
  end.

Theorem sample_nan : forall c t k r x, existsb (bad sbp16) (net t (enc8 c x)) = true ->
  sample c ((t, k) :: r) x = None.
Proof.
  intros c t [k1 k2] r x H. cbn [sample]. unfold net_words. rewrite H. reflexivity.
Qed.

Lemma axpby_fin : forall k1 k2 x e, fin k1 -> fin k2 -> fin x -> fin e -> fin (axpby k1 k2 x e).
Proof. intros. apply wadd_fin; apply wmul_fin; assumption. Qed.

(** Finite constants and a finite start give finite words at the end. *)
Theorem sample_fin : forall c sched x y,
  Forall (fun s => fin (fst (snd s)) /\ fin (snd (snd s))) sched -> fins x ->
  sample c sched x = Some y -> fins y.
Proof.
  intros c sched x y H. revert x. induction H as [| [t [k1 k2]] r [K1 K2] _ IH]; intros x Hx E.
  - cbn [sample] in E. injection E as <-. exact Hx.
  - cbn [sample] in E. cbn [fst snd] in K1, K2. unfold net_words in E.
    destruct (existsb _ _); [discriminate |]. eapply IH; [| exact E].
    unfold sample_step. apply Forall_map, Forall_forall. intros [a b] I. cbn [fst snd].
    apply axpby_fin; try assumption.
    + unfold fins in Hx. rewrite Forall_forall in Hx. apply Hx. eapply in_combine_l. exact I.
    + apply in_combine_r in I. apply in_map_iff in I. destruct I as [u [<- _]]. apply lin_fin.
Qed.
End Sample.

(** ** 6. Every word stays finite *)

Definition iok (x : img acc) : Prop := Forall (Forall ok16) x.
Definition igood (x : img opnd) : Prop := Forall (Forall good8) x.

Lemma nth_ok : forall (A : Type) (P : A -> Prop) l i d, Forall P l -> P d -> P (nth i l d).
Proof.
  intros A P l i d H Hd. destruct (nth_in_or_default i l d) as [I | ->]; [| exact Hd].
  rewrite Forall_forall in H. apply H. exact I.
Qed.

Lemma flat_ok : forall (A B : Type) (P : B -> Prop) (f : A -> list B) l,
  (forall a, In a l -> Forall P (f a)) -> Forall P (flat_map f l).
Proof.
  intros A B P f l H. apply Forall_flat_map, Forall_forall. exact H.
Qed.

Lemma firstn_ok : forall (A : Type) (P : A -> Prop) n l,
  Forall P l -> Forall P (firstn n l) /\ Forall P (skipn n l).
Proof. intros A P n l H. rewrite <- (firstn_skipn n l) in H. apply Forall_app. exact H. Qed.

Lemma split_ok : forall (A : Type) (P : A -> Prop) m l,
  Forall P l -> Forall (Forall P) (split m l).
Proof.
  intros A P m l. unfold split. generalize (length l) as f. intros f. revert l.
  induction f as [| f IH]; intros [| a l] H; cbn [chunks]; try constructor.
  - apply firstn_ok. exact H.
  - apply IH. apply firstn_ok. exact H.
Qed.

Lemma combine_ok : forall (A B : Type) (P : A -> Prop) (Q : B -> Prop) l m,
  Forall P l -> Forall Q m -> Forall (fun p => P (fst p) /\ Q (snd p)) (combine l m).
Proof.
  intros A B P Q l m H1 H2. apply Forall_forall. intros [a b] I. cbn [fst snd].
  rewrite Forall_forall in H1, H2.
  split; [apply H1; eapply in_combine_l; exact I | apply H2; eapply in_combine_r; exact I].
Qed.

Lemma patch_good : forall ch k p x i j, igood x -> good8 (patch ch k p x i j).
Proof.
  intros ch k p x i j H. apply flat_ok. intros di _. apply flat_ok. intros dj _.
  assert (Z0 : good8 (repeat zero ch)).
  { apply Forall_forall. intros o I. apply repeat_spec in I. subst o. reflexivity. }
  unfold pix. destruct (_ || _)%bool; [exact Z0 |].
  apply (nth_ok _ good8); [| exact Z0]. apply (nth_ok _ (Forall good8)); [exact H | constructor].
Qed.

Theorem conv_ok : forall w ch k s p x start, goodm w -> igood x -> iok start ->
  iok (conv w ch k s p x start).
Proof.
  intros w ch k s p x start Hw Hx Hs. unfold conv. apply Forall_map, Forall_forall.
  intros [i r] I. apply in_combine_r in I. unfold iok in Hs. rewrite Forall_forall in Hs.
  specialize (Hs r I). cbn [fst snd]. apply Forall_map, Forall_forall.
  intros [j q] J. apply in_combine_r in J. rewrite Forall_forall in Hs. cbn [fst snd].
  apply gemv_ok; [exact Hw | apply patch_good; exact Hx | apply Hs; exact J].
Qed.

Theorem up2_ok : forall (A : Type) (P : list A -> Prop) (x : img A),
  Forall (Forall P) x -> Forall (Forall P) (up2 x).
Proof.
  intros A P x H. unfold up2. apply flat_ok. intros r I. rewrite Forall_forall in H.
  specialize (H r I). assert (R : Forall P (flat_map (fun q => [q; q]) r)).
  { apply flat_ok. intros q J. rewrite Forall_forall in H. repeat constructor; apply H; exact J. }
  cbv zeta. repeat constructor; exact R.
Qed.

Theorem cat_ok : forall (A : Type) (P : A -> Prop) (x y : img A),
  Forall (Forall (Forall P)) x -> Forall (Forall (Forall P)) y ->
  Forall (Forall (Forall P)) (cat x y).
Proof.
  intros A P x y Hx Hy. unfold cat. apply Forall_map.
  eapply Forall_impl; [| apply combine_ok; [exact Hx | exact Hy]].
  intros [r s] [R S]. cbn [fst snd] in *. apply Forall_map.
  eapply Forall_impl; [| apply combine_ok; [exact R | exact S]].
  intros [a b] [A1 B1]. cbn [fst snd] in *. apply Forall_app. split; assumption.
Qed.

Lemma norm_silu_good : forall c xs, ok16 xs -> good8 (norm_silu c xs).
Proof.
  intros c xs H. apply norm_good; [apply ok_4_8 | | apply ok_not_bad; exact H].
  intros ns. unfold ln_silu. cbv zeta. apply Forall_map, Forall_forall. intros v _.
  destruct (v =? 0); [reflexivity | apply wput_fin].
Qed.

Lemma gn_silu_good : forall c g m x, iok x -> igood (gn_silu c g m x).
Proof.
  intros c g m x H. unfold gn_silu. cbv zeta. apply split_ok. apply Forall_map, Forall_forall.
  intros n _. apply flat_ok. intros o I. apply in_map_iff in I. destruct I as [i [<- _]].
  apply (nth_ok _ good8); [| constructor]. apply split_ok. apply norm_silu_good.
  apply flat_ok. intros q J. apply (nth_ok _ ok16); [| constructor]. apply split_ok.
  apply in_concat in J. destruct J as [r [R1 R2]]. unfold iok in H.
  rewrite Forall_forall in H. specialize (H r R1). rewrite Forall_forall in H. apply H. exact R2.
Qed.

Theorem resblock_ok : forall c r temb x,
  goodm (r_w1 r) -> goodm (r_wt r) -> goodm (r_w2 r) -> good8 temb -> iok x ->
  iok (resblock c r temb x).
Proof.
  intros c r temb x W1 Wt W2 Ht Hx. unfold resblock. cbv zeta.
  apply conv_ok; [exact W2 | | exact Hx]. apply gn_silu_good.
  apply conv_ok; [exact W1 | apply gn_silu_good; exact Hx |].
  apply Forall_map, Forall_forall. intros q _. apply Forall_map, Forall_forall. intros u _.
  apply proj_ok; assumption.
Qed.

Lemma mha_ok : forall c hs ctx qs, Forall head_ok hs -> Forall good8 ctx -> Forall good8 qs ->
  Forall ok16 (mha c hs ctx qs).
Proof.
  intros c hs ctx qs Hh Hc Hq. unfold mha. cbv zeta. apply Forall_map.
  eapply Forall_impl; [| exact Hq]. intros q Q. apply flat_ok. intros e I.
  apply in_map_iff in I. destruct I as [h [<- I]]. cbn [fst snd].
  rewrite Forall_forall in Hh. destruct (Hh h I) as [H1 [H2 H3]].
  apply attend_ok; [apply requant_good, proj_ok; assumption |].
  apply Forall_map. eapply Forall_impl; [| exact Hc]. intros t T.
  split; cbn [ctx_entry fst snd]; apply requant_good, proj_ok; assumption.
Qed.

Theorem cross_ok : forall c hs wo gs ctx xs, fins gs -> Forall head_ok hs -> goodm wo ->
  Forall good8 ctx -> Forall ok16 xs -> Forall ok16 (cross c hs wo gs ctx xs).
Proof.
  intros c hs wo gs ctx xs Hg Hh Hw Hc Hx. unfold cross. apply Forall_map.
  assert (Q : Forall good8 (map (norm8 c gs) xs)).
  { apply Forall_map. eapply Forall_impl; [| exact Hx]. intros x X. apply norm8_good; assumption. }
  eapply Forall_impl; [| apply combine_ok; [apply (mha_ok c hs ctx _ Hh Hc Q) | exact Hx]].
  intros [a x] [A X]. cbn [fst snd] in *. apply gemv_ok; [exact Hw | | exact X].
  apply requant_good. exact A.
Qed.

Lemma mod_norm_good : forall c a b x, ok16 a -> ok16 b -> ok16 x -> good8 (mod_norm c a b x).
Proof.
  intros c a b x Ha Hb Hx. unfold mod_norm. rewrite ok_not_bad.
  { apply enc8_good. apply Forall_map, Forall_forall. intros [n [u v]] I. cbn [fst snd].
    apply in_combine_l in I. apply wadd_fin; [| apply lin_fin]. apply wmul_fin.
    - pose proof (rmsnorm_fin sum16 ln16 (c_eps c) (center (map (anum sbp16) x))) as F.
      rewrite Forall_forall in F. apply F. exact I.
    - apply wadd_fin; [apply wput_fin | apply lin_fin]. }
  apply Forall_app. split; [exact Ha |]. apply Forall_app. split; assumption.
Qed.

Lemma gate_add_ok : forall g y x, good8 g -> good8 y -> ok16 x -> ok16 (gate_add g y x).
Proof.
  intros g y x Hg Hy Hx. unfold gate_add. apply Forall_map.
  eapply Forall_impl; [| apply combine_ok; [exact Hx | apply combine_ok; [exact Hg | exact Hy]]].
  intros [a [u v]] [A [U V]]. cbn [fst snd] in *.
  apply dot_ok; [apply ok_4_8 | exact A | |]; constructor; try assumption; constructor.
Qed.

Theorem dit_ok : forall c w cond xs, goodm (d_mod w) -> Forall head_ok (d_heads w) ->
  goodm (d_wo w) -> goodm (d_w1 w) -> goodm (d_w2 w) -> good8 cond -> Forall ok16 xs ->
  Forall ok16 (dit c w cond xs).
Proof.
  intros c w cond xs Wm Hh Wo W1 W2 Hc Hx. unfold dit. cbv zeta.
  set (m := split _ _).
  assert (M : forall i, ok16 (nth i m [])).
  { intros i. apply (nth_ok _ ok16); [| constructor]. apply split_ok. apply proj_ok; assumption. }
  set (hs := map _ xs).
  assert (Hs : Forall good8 hs).
  { apply Forall_map. eapply Forall_impl; [| exact Hx]. intros x X.
    apply mod_norm_good; auto. }
  apply Forall_map, Forall_map.
  eapply Forall_impl; [| apply combine_ok; [apply (mha_ok c _ hs hs Hh Hs Hs) | exact Hx]].
  intros [a x] [A X]. cbn [fst snd] in *.
  assert (X1 : ok16 (gate_add (requant c (nth 2 m []))
                              (requant c (proj (d_wo w) (requant c a))) x)).
  { apply gate_add_ok; [apply requant_good, M | | exact X].
    apply requant_good, proj_ok; [exact Wo | apply requant_good; exact A]. }
  apply gate_add_ok; [apply requant_good, M | | exact X1].
  apply requant_good, proj_ok; [exact W2 |].
  apply act_good; [apply ok_4_8 | intros sd n; apply swish_fin |].
  apply ok_not_bad, proj_ok; [exact W1 | apply mod_norm_good; auto].
Qed.

(** ** 7. The steps are k1 x + k2 e *)

Open Scope R_scope.

(** DDIM from (a, s) to (a', s'): predict x0, then move to the next level. *)
Theorem ddim_real : forall a s a' s' x e, a <> 0 ->
  a' * ((x - s * e) / a) + s' * e = a' / a * x + (s' - a' * s / a) * e.
Proof. intros. field. assumption. Qed.

(** An Euler step of a flow: k1 = 1, k2 = dt. *)
Theorem euler_real : forall x v dt, x + dt * v = 1 * x + dt * v.
Proof. intros. ring. Qed.

Theorem guide_real : forall g ec eu, eu + g * (ec - eu) = g * ec + (1 - g) * eu.
Proof. intros. ring. Qed.

(** The two words axpby adds, while both keep base e. *)
Theorem axpby_products : forall c b d e c' b' d' e',
  (Z.abs (disp16 c b + disp16 d e) <= room)%Z ->
  (Z.abs (disp16 c' b' + disp16 d' e') <= room)%Z ->
  wval (wmul (On c b) (On d e)) + wval (wmul (On c' b') (On d' e'))
  = wval (On c b) * wval (On d e) + wval (On c' b') * wval (On d' e').
Proof. intros. rewrite !wmul_val by assumption. reflexivity. Qed.
