(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12D_RebaseNonlin.v — activations and norms on the SBP line.

    Input: a P12A sum, read as a linear number n / sd codes, 2^11 to a unit.
    Output: an SBP16 word (P12B1). Its side of the sign mirror is the sign and
    zero is the sentinel; P12B enc_block turns words into the next operands.
      lin        the number as a word: its log is the displacement from 1.0
      sigmoid    - n v, or v - n (-v) below 0, n g = ln(1 + e^-g)
      tanh       d (2 |v|) - n (2 |v|), d g = ln(1 - e^-g); below 1/32 it is
                 the number itself
      SiLU       the number times its sigmoid; swish puts a gain inside
      ReLU       the number above 0, else zero
      RMSNorm    ln |n| - half (total of the doubled logs - ln count)
      LayerNorm  RMSNorm of n v - sum v: the factor n cancels

    Proved, with the errors En, Ed, El (codes) of n, d and ln as hypotheses:
      lnx_err       the log of the number within 2 El
      logsig_err    sigmoid within En
      tanh_err      tanh of v codes within Ed + En, used from 1/2 up
      tanh_rel_err  ln (tanh x / x) within Ed + En + 2 El, used from 1/32
      wmul_val      a product of words that keeps base e is exact
      rmsnorm_err   RMSNorm within 5/2 El + depth/2 En + 1/2
      center_real, norm_scale   the LayerNorm identity
      act_good, norm_good       finite sums give finite words
      act_nan       an infinity or NaN entry gives NaN in its place
    The three errors are measured (P12B1), not proved.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra List Bool.
From SBP Require Import N36_RebaseAccLine P12A_RebaseAccWord P12B_RebaseGemmWord
                        P12B1_RebaseWord16 P85s_HeterodyneSum P85d_HeterodyneDifference
                        P12C_RebaseSoftmax.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. The functions *)

Section Alg.
Variables corr_n corr_d lnp : Z -> Z.

(** ln |n / sd| in codes, n / sd itself in codes. *)
Definition lnx (sd n : Z) : Z := lnp (Z.abs n) - lnp (sd * Q11).

Definition lin (sd n : Z) : word := if n =? 0 then zero else wput (0 <? n) (lnx sd n).

Definition logsig (v : Z) : Z := if 0 <=? v then - corr_n v else v - corr_n (- v).

Definition sigmoid (sd n : Z) : word := wput true (logsig (rdiv n sd)).

(** ln (tanh x / x) at x = v codes: it varies slowly, so a rounded v serves. *)
Definition tanh_rel (v : Z) : Z := corr_d (2 * v) - corr_n (2 * v) - (lnp v - lnp Q11).

(** 64 codes is 1/32: under it x - tanh x is less than one code of x. Up to
    1/2 the number keeps its own log and tanh_rel is added. *)
Definition stanh (sd n : Z) : word :=
  let v := Z.abs (rdiv n sd) in
  if v <? 64 then lin sd n
  else if v <? 1024 then wput (0 <? n) (lnx sd n + tanh_rel v)
  else wput (0 <? n) (corr_d (2 * v) - corr_n (2 * v)).

Definition relu (sd n : Z) : word := if 0 <? n then lin sd n else zero.

(** x * sigmoid (x * bn / bd). *)
Definition swish (bn bd sd n : Z) : word :=
  wmul (lin sd n) (sigmoid (sd * bd) (n * bn)).

Definition silu (sd n : Z) : word := swish 1 1 sd n.

(** x sigmoid (1.702 x), the sigmoid form of GELU: an approximation of it. *)
Definition gelu (sd n : Z) : word := swish 1702 1000 sd n.

Definition swiglu (sd a b : Z) : word := wmul (silu sd a) (lin sd b).
Definition geglu (sd a b : Z) : word := wmul (gelu sd a) (lin sd b).

(** The doubled positions of the nonzero entries. *)
Definition squares (vs : list Z) : list Z :=
  map (fun v => 2 * lnp (Z.abs v)) (filter (fun v => negb (v =? 0)) vs).

(** ext: positions added under the root, for an epsilon the one of n * eps. *)
Definition half_rms (ext vs : list Z) : Z :=
  rdiv (total corr_n (ext ++ squares vs) - lnp (Z.of_nat (length vs) * Q11)) 2.

Definition rmsnorm (ext vs : list Z) : list word :=
  match ext ++ squares vs with
  | [] => map (fun _ : Z => zero) vs
  | _ => let h := half_rms ext vs in
         map (fun v => if v =? 0 then zero else wput (0 <? v) (lnp (Z.abs v) - h)) vs
  end.

Definition zsum (vs : list Z) : Z := fold_right Z.add 0 vs.

(** n times the distance from the mean. *)
Definition center (vs : list Z) : list Z :=
  let n := Z.of_nat (length vs) in let s := zsum vs in map (fun v => n * v - s) vs.

Definition layernorm (ext vs : list Z) : list word := rmsnorm ext (center vs).
End Alg.

(** ** 2. Words in, words out *)

(** The sum's number scaled by sn / sd: the numerator. *)
Definition num (fa : fmt) (sn : Z) (a : acc) : Z := anum fa a * sn.

(** One base for the block; a bad entry is NaN in its own place. *)
Definition act (f : Z -> Z -> word) (fa fp : fmt) (sn sd budget b : Z) (cands : list Z)
  (xs : list acc) : list opnd :=
  enc_block sbp16 fp budget b cands
    (map (fun a => if bad fa a then nan sbp16 else f sd (num fa sn a)) xs).

(** A norm mixes the block, so one bad entry makes all of it NaN. The scale
    of the input cancels. *)
Definition norm (f : list Z -> list word) (fa fp : fmt) (budget b : Z) (cands : list Z)
  (xs : list acc) : list opnd :=
  if existsb (bad fa) xs then map (fun _ : acc => nan fp) xs
  else enc_block sbp16 fp budget b cands (f (map (anum fa) xs)).

Definition lin16 := lin ln16.
Definition sigmoid16 := sigmoid sum16.
Definition tanh16 := stanh sum16 dif16 ln16.
Definition relu16 := relu ln16.
Definition silu16 := silu sum16 ln16.
Definition gelu16 := gelu sum16 ln16.
Definition swiglu16 := swiglu sum16 ln16.
Definition geglu16 := geglu sum16 ln16.
Definition rmsnorm16 := rmsnorm sum16 ln16.
Definition layernorm16 := layernorm sum16 ln16.

Definition act_8 f := act f sbp16 sbp8.
Definition norm_8 f := norm f sbp16 sbp8.

Lemma lin_fin : forall lnp sd n, fin (lin lnp sd n).
Proof. intros. unfold lin. destruct (n =? 0); [reflexivity | apply wput_fin]. Qed.

Lemma swish_fin : forall cn lnp bn bd sd n, fin (swish cn lnp bn bd sd n).
Proof. intros. apply wmul_fin; [apply lin_fin | apply wput_fin]. Qed.

Lemma glu_fin : forall cn lnp sd a b,
  fin (swiglu cn lnp sd a b) /\ fin (geglu cn lnp sd a b).
Proof. intros. split; (apply wmul_fin; [apply swish_fin | apply lin_fin]). Qed.

Lemma tanh_fin : forall cn cd lnp sd n, fin (stanh cn cd lnp sd n).
Proof. intros. unfold stanh. cbv zeta. destruct (_ <? _); [apply lin_fin |].
  destruct (_ <? _); apply wput_fin. Qed.

Lemma relu_fin : forall lnp sd n, fin (relu lnp sd n).
Proof. intros. unfold relu. destruct (_ <? _); [apply lin_fin | reflexivity]. Qed.

Lemma rmsnorm_fin : forall cn lnp ext ns, Forall fin (rmsnorm cn lnp ext ns).
Proof.
  intros. unfold rmsnorm. destruct (ext ++ _); cbv zeta; apply Forall_map, Forall_forall;
    intros v _; [reflexivity |]. destruct (v =? 0); [reflexivity | apply wput_fin].
Qed.

Theorem act_good : forall f fa fp sn sd budget b cands xs, fmt_ok fp ->
  (forall s n, fin (f s n)) -> existsb (bad fa) xs = false ->
  Forall (fun w => bad fp w = false) (act f fa fp sn sd budget b cands xs).
Proof.
  intros f fa fp sn sd budget b cands xs Hf F H. unfold act. apply enc_block_good; [exact Hf |].
  apply Forall_map, Forall_forall. intros a I. destruct (bad fa a) eqn:B.
  - assert (X : existsb (bad fa) xs = true) by (apply existsb_exists; exists a; auto). congruence.
  - apply fin_bad, F.
Qed.

Theorem norm_good : forall f fa fp budget b cands xs, fmt_ok fp ->
  (forall ns, Forall fin (f ns)) -> existsb (bad fa) xs = false ->
  Forall (fun w => bad fp w = false) (norm f fa fp budget b cands xs).
Proof.
  intros f fa fp budget b cands xs Hf F H. unfold norm. rewrite H.
  apply enc_block_good; [exact Hf |]. eapply Forall_impl; [| apply F].
  intros a A. apply fin_bad. exact A.
Qed.

Theorem act_nan : forall f fa fp sn sd budget b cands xs i a,
  nth_error xs i = Some a -> bad fa a = true ->
  nth_error (act f fa fp sn sd budget b cands xs) i = Some (nan fp).
Proof.
  intros f fa fp sn sd budget b cands xs i a H B. unfold act, enc_block. cbv zeta.
  rewrite !nth_error_map, H. cbn [option_map]. rewrite B. reflexivity.
Qed.

Theorem norm_nan : forall f fa fp budget b cands xs, existsb (bad fa) xs = true ->
  norm f fa fp budget b cands xs = map (fun _ => nan fp) xs.
Proof. intros. unfold norm. rewrite H. reflexivity. Qed.

(** ** 3. The value of a word *)

(** In base e the word gives its displacement back. *)
Lemma disp_put : forall s p c b, Z.abs p <= room -> wput s p = On c b -> disp16 c b = p.
Proof.
  intros s p c b H E. destruct (wput_spec s p) as [c' [b' [E' [R [U _]]]]].
  rewrite E' in E. injection E as -> ->. unfold wput in E'.
  destruct (Z.leb_spec (Z.abs p) room); [| lia]. cbv zeta in E'.
  pose proof (f_equal code E') as Ec. pose proof (f_equal wb E') as Eb. cbn [code wb] in Ec, Eb.
  destruct facts16 as [F1 [F2 [F3 F4]]]. rewrite F2, F3 in Ec. rewrite F3 in Eb.
  assert (X : forall z, rdiv (z * 2048) 2048 = z)
    by (intros z; pose proof (rdiv_bounds (z * 2048) 2048 ltac:(lia)); lia).
  rewrite X in Ec. unfold disp16, disp, code_mag. change (fmsb sbp16 <=? c) with (up16 c).
  rewrite U, F1, F2, F3, <- Eb. unfold flip in Ec. rewrite F1 in Ec.
  transitivity (rdiv (p * 2048) 2048); [f_equal; destruct s; lia | apply X].
Qed.

Open Scope R_scope.

Definition side (c : Z) : R := if up16 c then 1 else -1.

Definition wval (a : word) : R :=
  match a with Sent _ => 0 | On c b => side c * exp (nep (disp16 c b)) end.

Lemma nep_add : forall a b, nep (a + b) = nep a + nep b.
Proof. intros. pose proof NP_pos. unfold nep. rewrite plus_IZR. field. lra. Qed.

Lemma nep_sub : forall a b, nep (a - b) = nep a - nep b.
Proof. intros. pose proof NP_pos. unfold nep. rewrite minus_IZR. field. lra. Qed.

Lemma nep_opp : forall a, nep (- a) = - nep a.
Proof. intros. pose proof NP_pos. unfold nep. rewrite opp_IZR. field. lra. Qed.

Lemma nep_mul : forall a b, nep (a * b) = IZR a * nep b.
Proof. intros. pose proof NP_pos. unfold nep. rewrite mult_IZR. field. lra. Qed.

Theorem wmul_val : forall c b d e, (Z.abs (disp16 c b + disp16 d e) <= room)%Z ->
  wval (wmul (On c b) (On d e)) = wval (On c b) * wval (On d e).
Proof.
  intros c b d e H. cbn [wmul].
  destruct (wput_spec (eqb (up16 c) (up16 d)) (disp16 c b + disp16 d e))
    as [k [r [E [_ [U _]]]]].
  pose proof (disp_put _ _ k r H E) as D. rewrite E. cbn [wval]. rewrite D, nep_add, exp_plus.
  unfold side. rewrite U. destruct (up16 c), (up16 d); cbn [eqb]; ring.
Qed.

Theorem wneg_val : forall c b, (2 <= c <= 65533)%Z -> wval (wneg (On c b)) = - wval (On c b).
Proof.
  intros c b H. destruct (wneg_mirror c b H) as [-> [U [D _]]]. cbn [wval]. rewrite D.
  unfold side. rewrite U. destruct (up16 c); cbn [negb]; ring.
Qed.

(** ** 4. The activations *)

Definition rsig (x : R) : R := / (1 + exp (- x)).

Lemma rsig_pos : forall x, 0 < rsig x.
Proof. intros x. unfold rsig. apply Rinv_0_lt_compat. pose proof (exp_pos (- x)). lra. Qed.

Lemma ln_rsig : forall x, ln (rsig x) = - corr_sum x.
Proof.
  intros x. unfold rsig, corr_sum. pose proof (exp_pos (- x)). apply ln_Rinv. lra.
Qed.

Lemma ln_rsig_neg : forall x, ln (rsig x) = x - corr_sum (- x).
Proof.
  intros x. rewrite ln_rsig. unfold corr_sum. rewrite Ropp_involutive.
  pose proof (exp_pos x). pose proof (exp_pos (- x)).
  replace (1 + exp x) with (exp x * (1 + exp (- x))).
  - rewrite ln_mult, ln_exp by lra. ring.
  - rewrite Rmult_plus_distr_l, <- exp_plus, Rplus_opp_r, exp_0. ring.
Qed.

Lemma abs_le_inv : forall x a, Rabs x <= a -> - a <= x <= a.
Proof.
  intros x a H. pose proof (Rle_abs x). pose proof (Rle_abs (- x)) as H1.
  rewrite Rabs_Ropp in H1. lra.
Qed.

Section Err.
Variables corr_n corr_d lnp : Z -> Z.
Variables En Ed El : R.
Hypothesis HEn : 0 <= En.
Hypothesis HEl : 0 <= El.
Hypothesis Hn : forall g, (0 <= g)%Z -> Rabs (IZR (corr_n g) - NP * corr_sum (nep g)) <= En.
Hypothesis Hd : forall g, (0 < g)%Z -> Rabs (IZR (corr_d g) - NP * corr_diff (nep g)) <= Ed.
Hypothesis Hl : forall g, (0 < g)%Z -> Rabs (IZR (lnp g) - NP * ln (nep g)) <= El.

Theorem logsig_err : forall v,
  Rabs (IZR (logsig corr_n v) - NP * ln (rsig (nep v))) <= En.
Proof.
  intros v. pose proof NP_pos as HN. unfold logsig. destruct (Z.leb_spec 0 v) as [H | H].
  - rewrite ln_rsig, opp_IZR. pose proof (Hn v H) as E.
    rewrite <- Rabs_Ropp. replace (- (- IZR (corr_n v) - NP * - corr_sum (nep v)))
      with (IZR (corr_n v) - NP * corr_sum (nep v)) by ring. exact E.
  - rewrite ln_rsig_neg, minus_IZR. pose proof (Hn (- v)%Z ltac:(lia)) as E.
    rewrite nep_opp in E. rewrite <- Rabs_Ropp.
    replace (- (IZR v - IZR (corr_n (- v)) - NP * (nep v - corr_sum (- nep v))))
      with (IZR (corr_n (- v)) - NP * corr_sum (- nep v)) by (unfold nep; field; lra).
    exact E.
Qed.

Lemma nep_pos : forall v, (0 < v)%Z -> 0 < nep v.
Proof. intros v H. apply IZR_lt in H. apply Rdiv_lt_0_compat; [exact H | apply NP_pos]. Qed.

Lemma nep_abs : forall v, nep (Z.abs v) = Rabs (nep v).
Proof.
  intros v. unfold nep. rewrite abs_IZR. unfold Rdiv.
  rewrite Rabs_mult, (Rabs_pos_eq (/ NP)); [reflexivity |].
  left. apply Rinv_0_lt_compat, NP_pos.
Qed.

Lemma ln_tanh : forall x, 0 < x -> ln (tanh x) = corr_diff (2 * x) - corr_sum (2 * x).
Proof.
  intros x Hx. unfold corr_diff, corr_sum.
  pose proof (exp_pos (- (2 * x))) as P. pose proof (exp_pos x) as Px.
  pose proof (exp_pos (- x)) as Pm.
  assert (L : exp (- (2 * x)) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  assert (Q : exp (- x) = exp x * exp (- (2 * x))) by (rewrite <- exp_plus; f_equal; ring).
  replace (tanh x) with ((1 - exp (- (2 * x))) * / (1 + exp (- (2 * x)))).
  - rewrite ln_mult, ln_Rinv by (try apply Rinv_0_lt_compat; lra). ring.
  - unfold tanh, sinh, cosh. rewrite Q. field. split; nra.
Qed.

Theorem tanh_err : forall v, (0 < v)%Z ->
  Rabs (IZR (corr_d (2 * v) - corr_n (2 * v)) - NP * ln (tanh (nep v))) <= Ed + En.
Proof.
  intros v H. rewrite ln_tanh by (apply nep_pos; exact H).
  pose proof (Hd (2 * v)%Z ltac:(lia)) as D. pose proof (Hn (2 * v)%Z ltac:(lia)) as S.
  rewrite nep_mul in D, S. rewrite minus_IZR.
  apply abs_le_inv in D. apply abs_le_inv in S. apply Rabs_le. lra.
Qed.

Theorem tanh_rel_err : forall v, (0 < v)%Z ->
  Rabs (IZR (tanh_rel corr_n corr_d lnp v) - NP * ln (tanh (nep v) / nep v)) <= Ed + En + 2 * El.
Proof.
  intros v H. pose proof (nep_pos v H) as P. pose proof (tanh_err v H) as A.
  pose proof (Hl v H) as B. pose proof (Hl Q11 ltac:(reflexivity)) as C.
  replace (nep Q11) with 1 in C by (unfold nep, NP; field; apply Rgt_not_eq, NP_pos).
  rewrite ln_1, Rmult_0_r in C.
  assert (TP : 0 < tanh (nep v)).
  { unfold tanh, sinh, cosh. pose proof (exp_increasing (- nep v) (nep v) ltac:(lra)).
    pose proof (exp_pos (- nep v)). apply Rdiv_lt_0_compat; lra. }
  unfold Rdiv. rewrite ln_mult, ln_Rinv by (try apply Rinv_0_lt_compat; assumption).
  unfold tanh_rel. rewrite (minus_IZR (corr_d (2 * v) - corr_n (2 * v))), (minus_IZR (lnp v)).
  apply abs_le_inv in A. apply abs_le_inv in B. apply abs_le_inv in C. apply Rabs_le. lra.
Qed.

Theorem lnx_err : forall sd n, (0 < sd)%Z -> n <> 0%Z ->
  Rabs (IZR (lnx lnp sd n) - NP * ln (IZR (Z.abs n) / IZR sd / NP)) <= 2 * El.
Proof.
  intros sd n Hs H0. pose proof NP_pos as HN. unfold lnx. rewrite minus_IZR.
  assert (Ha : (0 < Z.abs n)%Z) by lia.
  assert (Hq : (0 < sd * Q11)%Z) by (apply Z.mul_pos_pos; [exact Hs | reflexivity]).
  pose proof (Hl _ Ha) as A. pose proof (Hl _ Hq) as B.
  pose proof (nep_pos _ Ha) as PA. pose proof (nep_pos _ Hq) as PB.
  assert (S0 : 0 < IZR sd) by (apply IZR_lt; exact Hs).
  replace (IZR (Z.abs n) / IZR sd / NP) with (nep (Z.abs n) * / nep (sd * Q11)).
  - rewrite ln_mult, ln_Rinv by (try apply Rinv_0_lt_compat; assumption).
    apply abs_le_inv in A. apply abs_le_inv in B. apply Rabs_le. lra.
  - unfold nep. rewrite mult_IZR. fold NP. field. split; lra.
Qed.

(** ** 5. The norms *)

Definition sqsum (vs : list Z) : R := rsum (map (fun v => nep v * nep v) vs).

Lemma sqsum_nonneg : forall vs, 0 <= sqsum vs.
Proof. unfold sqsum. induction vs as [| v l IH]; simpl; [lra |]. nra. Qed.

Lemma squares_near : forall vs, near (2 * (El / NP)) (esz (squares lnp vs)) (sqsum vs).
Proof.
  pose proof NP_pos as HN.
  induction vs as [| v l IH].
  - unfold esz, esum, sqsum, near. simpl. split; lra.
  - unfold squares, sqsum in *. cbn [filter map rsum].
    destruct (Z.eqb_spec v 0) as [-> | Hv]; cbn [negb].
    + replace (nep 0 * nep 0 + _) with (rsum (map (fun v => nep v * nep v) l))
        by (unfold nep; field; lra). exact IH.
    + unfold esz, esum in *. cbn [map rsum]. apply near_add; [| exact IH].
      assert (H : (0 < Z.abs v)%Z) by lia. pose proof (nep_pos _ H) as P.
      replace (nep v * nep v) with (exp (2 * ln (nep (Z.abs v)))).
      * apply near_exp. rewrite nep_mul.
        pose proof (Hl _ H) as L. set (a := IZR (lnp (Z.abs v))) in *.
        set (p := ln (nep (Z.abs v))) in *. unfold nep. fold a.
        replace (2 * (a / NP) - 2 * p) with ((2 * / NP) * (a - NP * p)) by (field; lra).
        assert (I : 0 < / NP) by (apply Rinv_0_lt_compat; exact HN).
        rewrite Rabs_mult, (Rabs_pos_eq (2 * / NP)) by lra.
        replace (2 * (El / NP)) with (2 * / NP * El) by (field; lra).
        apply Rmult_le_compat_l; lra.
      * replace (2 * ln (nep (Z.abs v))) with (ln (nep (Z.abs v)) + ln (nep (Z.abs v))) by ring.
        rewrite exp_plus, exp_ln by exact P. rewrite nep_abs.
        rewrite <- Rabs_mult. apply Rabs_pos_eq. nra.
Qed.

Lemma esz_app : forall a b, esz (a ++ b) = esz a + esz b.
Proof. intros. unfold esz, esum. rewrite !map_app, rsum_app. reflexivity. Qed.

Theorem rmsnorm_err : forall ext vs v, In v vs -> v <> 0%Z ->
  let r := (lnp (Z.abs v) - half_rms corr_n lnp ext vs)%Z in
  let ms := (esz ext + sqsum vs) / INR (length vs) in
  In (wput (0 <? v) r) (rmsnorm corr_n lnp ext vs) /\
  Rabs (IZR r - NP * ln (Rabs (nep v) / sqrt ms))
  <= 5 / 2 * El + INR (depth (ext ++ squares lnp vs)) / 2 * En + 1 / 2.
Proof.
  intros ext vs v Hin Hv r ms. pose proof NP_pos as HN.
  assert (Hs : In (2 * lnp (Z.abs v))%Z (squares lnp vs)).
  { unfold squares. apply in_map_iff. exists v. split; [reflexivity |].
    apply filter_In. split; [exact Hin |]. destruct (Z.eqb_spec v 0); [contradiction | reflexivity]. }
  assert (Hne : ext ++ squares lnp vs <> []).
  { intros C. apply app_eq_nil in C. destruct C as [_ C]. rewrite C in Hs. destruct Hs. }
  split.
  { unfold rmsnorm. destruct (ext ++ squares lnp vs) eqn:Q; [contradiction |]. cbv zeta.
    apply in_map_iff. exists v. destruct (Z.eqb_spec v 0); [contradiction |]. auto. }
  set (l := ext ++ squares lnp vs) in *.
  assert (Hav : (0 < Z.abs v)%Z) by lia. pose proof (nep_pos _ Hav) as Pv.
  assert (Lpos : (0 < length vs)%nat) by (destruct vs; [destruct Hin | simpl; lia]).
  assert (PL : 0 < INR (length vs)) by (apply lt_0_INR; exact Lpos).
  assert (PS : 0 < esz ext + sqsum vs).
  { assert (0 <= esz ext) by apply esum_nonneg.
    assert (0 < sqsum vs); [| lra]. clear - Hin Hv. unfold sqsum.
    induction vs as [| w t IH]; [destruct Hin |]. cbn [map rsum].
    pose proof (sqsum_nonneg t) as N. unfold sqsum in N. destruct Hin as [-> | Hin].
    - assert (nep v <> 0).
      { unfold nep, Rdiv. apply Rmult_integral_contrapositive. split.
        - apply not_0_IZR. exact Hv.
        - apply Rinv_neq_0_compat. pose proof NP_pos. lra. }
      assert (0 < nep v * nep v) by (apply Rsqr_pos_lt; assumption). lra.
    - specialize (IH Hin). assert (0 <= nep w * nep w) by nra. lra. }
  assert (N : near (2 * (El / NP)) (esz l) (esz ext + sqsum vs)).
  { unfold l. rewrite esz_app. apply near_add; [| apply squares_near].
    apply near_refl; [| apply esum_nonneg].
    assert (0 <= El / NP) by (apply Rmult_le_pos; [exact HEl | left; apply Rinv_0_lt_compat; exact HN]).
    lra. }
  apply near_ln in N; [| apply esum_pos; destruct l; [contradiction | discriminate] | exact PS].
  pose proof (total_err corr_n En HEn Hn l Hne) as T.
  assert (Gn : (0 < Z.of_nat (length vs) * Q11)%Z)
    by (apply Z.mul_pos_pos; [lia | reflexivity]).
  pose proof (Hl _ Gn) as Ln. rewrite nep_mul, <- INR_IZR_INZ in Ln.
  replace (nep Q11) with 1 in Ln by (unfold nep, NP; field; unfold NP in HN; lra).
  rewrite Rmult_1_r in Ln. pose proof (Hl _ Hav) as Lv.
  pose proof (rdiv_err (total corr_n l - lnp (Z.of_nat (length vs) * Q11)) 2 ltac:(lia)) as Rd.
  fold (half_rms corr_n lnp ext vs) in Rd. rewrite minus_IZR in Rd.
  assert (Pms : 0 < ms) by (apply Rdiv_lt_0_compat; assumption).
  assert (Ems : ln (Rabs (nep v) / sqrt ms)
                = ln (nep (Z.abs v)) - (ln (esz ext + sqsum vs) - ln (INR (length vs))) / 2).
  { rewrite <- nep_abs. unfold Rdiv at 1.
    rewrite ln_mult, ln_Rinv by (try apply Rinv_0_lt_compat; try apply sqrt_lt_R0; assumption).
    assert (H2 : ln ms = 2 * ln (sqrt ms)).
    { rewrite <- (sqrt_sqrt ms) at 1 by lra. rewrite ln_mult by (apply sqrt_lt_R0; exact Pms). ring. }
    assert (H3 : ln ms = ln (esz ext + sqsum vs) - ln (INR (length vs))).
    { unfold ms, Rdiv. rewrite ln_mult, ln_Rinv by (try apply Rinv_0_lt_compat; assumption). ring. }
    lra. }
  rewrite Ems. unfold r. rewrite minus_IZR.
  set (H := IZR (half_rms _ _ _ _)) in *. set (a := IZR (lnp (Z.abs v))) in *.
  set (t := total corr_n l) in *. set (c := IZR (lnp (Z.of_nat _ * _))) in *.
  set (S1 := ln (esz l)) in *. set (S2 := ln (esz ext + sqsum vs)) in *.
  set (Nn := ln (INR _)) in *. set (x := ln (nep _)) in *.
  assert (T' : Rabs (IZR t - NP * S1) <= INR (depth l) * En).
  { replace (IZR t - NP * S1) with (NP * (nep t - S1)) by (unfold nep; field; lra).
    rewrite Rabs_mult, (Rabs_pos_eq NP) by lra.
    replace (INR (depth l) * En) with (NP * (INR (depth l) * (En / NP))) by (field; lra).
    apply Rmult_le_compat_l; lra. }
  assert (N' : Rabs (NP * S1 - NP * S2) <= 2 * El).
  { replace (NP * S1 - NP * S2) with (NP * (S1 - S2)) by ring.
    rewrite Rabs_mult, (Rabs_pos_eq NP) by lra.
    replace (2 * El) with (NP * (2 * (El / NP))) by (field; lra).
    apply Rmult_le_compat_l; lra. }
  change (IZR (rdiv (t - lnp (Z.of_nat (length vs) * Q11)) 2)) with H in Rd.
  clear - T' N' Ln Lv Rd.
  apply abs_le_inv in T'. apply abs_le_inv in N'. apply abs_le_inv in Ln.
  apply abs_le_inv in Lv. apply abs_le_inv in Rd. apply Rabs_le. lra.
Qed.

(** ** 6. LayerNorm *)

Definition mean (xs : list R) : R := rsum xs / INR (length xs).

Lemma nep_zsum : forall vs, nep (zsum vs) = rsum (map nep vs).
Proof.
  induction vs as [| v l IH]; cbn [zsum fold_right map rsum].
  - unfold nep. field. pose proof NP_pos. lra.
  - fold (zsum l). rewrite nep_add, IH. reflexivity.
Qed.

(** A centred entry is n times its distance from the mean. *)
Theorem center_real : forall vs, vs <> [] ->
  map nep (center vs) = map (fun v => INR (length vs) * (nep v - mean (map nep vs))) vs.
Proof.
  intros vs H. unfold center. cbv zeta. rewrite map_map. apply map_ext. intros v.
  rewrite nep_sub, nep_mul, nep_zsum, <- INR_IZR_INZ. unfold mean. rewrite length_map.
  field. apply not_0_INR. destruct vs; [contradiction | discriminate].
Qed.

(** That factor does not reach the norm. *)
Theorem norm_scale : forall c x s n, 0 < c -> 0 < s -> 0 < n ->
  Rabs (c * x) / sqrt (c * c * s / n) = Rabs x / sqrt (s / n).
Proof.
  intros c x s n Hc Hs H. assert (P : 0 < s / n) by (apply Rdiv_lt_0_compat; assumption).
  replace (c * c * s / n) with (c * c * (s / n)) by (field; lra).
  rewrite sqrt_mult, sqrt_square, Rabs_mult, (Rabs_pos_eq c) by nra.
  pose proof (sqrt_lt_R0 _ P). field. split; lra.
Qed.
End Err.
