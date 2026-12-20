(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P96a_ChordPieceError.v — the error of one piece of P96_ChainCorrection.v.

    A piece reads a curve f between two endpoints at idx slots k c and
    (k + 1) c of a stage base (c = ln B / ln e), after a floor rebase of the
    gap into the stage and before a floor rebase of the result back. Against
    2^23 f(g / 2^23) the piece is off by at most

      1 + 1/1000 + c (3/2 + 2M) + 2^23 K/2 (y - kc)((k+1)c - y)    codes,

    y the rebased gap in nepers, |f''| <= K on the slot, |f'| <= M near the
    gap (piece_error). The terms are the back rebase floor, the interpolation
    floor, the endpoint rounding, the chord, and the gap rebase floor.

    Proved here, without admissions. Print Assumptions lists the axioms the
    Stdlib reals bring: classic, functional_extensionality_dep,
    sig_forall_dec, sig_not_dec.
      zdiv_real, rb_real      floor division and rb read in R
      concave_nonneg          u'' <= 0 on [a, b], u a = u b = 0 -> u >= 0
                              (two mean value steps, MVT_cor2)
      chord_bound             |chord - f| <= K/2 (y - a)(b - y)
      mvt_lip                 |f p - f q| <= M |p - q|
      piece_error             the bound above, for any stage meeting
                              stage_spec: |to c - 2^128| <= c,
                              |back - c 2^128| <= 1, endpoints within 1/2
                              stage code of 2^23 f(k c) / c
      d_fs, d_fs', d_fdf,
      d_fdf'                  derivatives of ln(1 + e^-x), ln(1 - e^-x)
      fs''_bound, fdf''_bound |f''| <= u/(1 + u)^2, u/(1 - u)^2 when
                              e^-x <= u
      exp_neg_le              e^-q <= u from 1 <= u (1 + q/n)^n

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List Bool Reals Lra Psatz.
From SBP Require Import P06_ScaleNumerators P96_ChainCorrection.
Import ListNotations.
Open Scope R_scope.

Definition T128 : R := IZR (2 ^ SCALE_BITS).
Definition CR : R := IZR CH_R.

Lemma T128_pos : 0 < T128.
Proof. unfold T128. apply IZR_lt. apply Z.pow_pos_nonneg; unfold SCALE_BITS; lia. Qed.

Lemma CR_val : CR = 8388608.
Proof. unfold CR, CH_R, CH_L. reflexivity. Qed.

(** floor division read in R *)
Lemma zdiv_real : forall x d, (0 < d)%Z ->
  IZR (x / d) <= IZR x / IZR d < IZR (x / d) + 1.
Proof.
  intros x d Hd.
  pose proof (Z.div_mod x d ltac:(lia)) as E.
  pose proof (Z.mod_pos_bound x d Hd) as B.
  assert (Hd' : 0 < IZR d) by (apply IZR_lt; exact Hd).
  assert (Ex : IZR x = IZR d * IZR (x / d) + IZR (x mod d)).
  { rewrite E at 1. rewrite plus_IZR, mult_IZR. reflexivity. }
  assert (0 <= IZR (x mod d)) by (apply IZR_le; lia).
  assert (IZR (x mod d) < IZR d) by (apply IZR_lt; lia).
  rewrite Ex. split.
  - apply (Rmult_le_reg_r (IZR d)); [lra |].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. nra.
  - apply (Rmult_lt_reg_r (IZR d)); [lra |].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. nra.
Qed.

Lemma rb_real : forall x s,
  IZR (rb x s) <= IZR x * IZR s / T128 < IZR (rb x s) + 1.
Proof.
  intros x s. unfold rb, T128.
  rewrite Z.shiftr_div_pow2 by (unfold SCALE_BITS; lia).
  rewrite <- mult_IZR. apply zdiv_real.
  apply Z.pow_pos_nonneg; unfold SCALE_BITS; lia.
Qed.

Lemma concave_nonneg : forall u u' u'' a b,
  a < b ->
  (forall x, a <= x <= b -> derivable_pt_lim u x (u' x)) ->
  (forall x, a <= x <= b -> derivable_pt_lim u' x (u'' x)) ->
  (forall x, a <= x <= b -> u'' x <= 0) ->
  u a = 0 -> u b = 0 -> forall y, a <= y <= b -> 0 <= u y.
Proof.
  intros u u' u'' a b Hab Hd1 Hd2 Hn Ha Hb y Hy.
  destruct (Rle_or_lt 0 (u y)) as [H | H]; [exact H | exfalso].
  assert (Hya : a < y).
  { destruct (Req_dec y a) as [E | E]; [subst; lra | lra]. }
  assert (Hyb : y < b).
  { destruct (Req_dec y b) as [E | E]; [subst; lra | lra]. }
  destruct (MVT_cor2 u u' a y Hya (fun c Hc => Hd1 c ltac:(lra))) as [c1 [E1 H1]].
  destruct (MVT_cor2 u u' y b Hyb (fun c Hc => Hd1 c ltac:(lra))) as [c2 [E2 H2]].
  assert (N1 : u' c1 < 0).
  { destruct (Rle_or_lt 0 (u' c1)) as [P | P]; [| exact P].
    assert (0 <= u' c1 * (y - a)) by (apply Rmult_le_pos; lra). lra. }
  assert (N2 : 0 < u' c2).
  { destruct (Rle_or_lt (u' c2) 0) as [P | P]; [| exact P].
    assert (u' c2 * (b - y) <= 0) by nra.
    lra. }
  assert (H12 : c1 < c2) by lra.
  destruct (MVT_cor2 u' u'' c1 c2 H12 (fun c Hc => Hd2 c ltac:(lra))) as [c3 [E3 H3]].
  assert (u'' c3 <= 0) by (apply Hn; lra).
  assert (u'' c3 * (c2 - c1) <= 0) by nra.
  lra.
Qed.

Section Chord.
  Variables (f f' f'' : R -> R) (K a b : R).
  Hypothesis Hab : a < b.
  Hypothesis Hd1 : forall x, a <= x <= b -> derivable_pt_lim f x (f' x).
  Hypothesis Hd2 : forall x, a <= x <= b -> derivable_pt_lim f' x (f'' x).
  Hypothesis HK : forall x, a <= x <= b -> Rabs (f'' x) <= K.

  Let s := (f b - f a) / (b - a).
  Let chord := (fct_cte (f a) + mult_real_fct s (id - fct_cte a))%F.
  Let p := ((id - fct_cte a) * (fct_cte b - id))%F.

  Lemma d_chord : forall x, derivable_pt_lim chord x (0 + s * (1 - 0)).
  Proof.
    intros x. apply derivable_pt_lim_plus; [apply derivable_pt_lim_const |].
    apply derivable_pt_lim_scal, derivable_pt_lim_minus;
      [apply derivable_pt_lim_id | apply derivable_pt_lim_const].
  Qed.

  Lemma d_p : forall x, derivable_pt_lim p x ((1 - 0) * (b - x) + (x - a) * (0 - 1)).
  Proof.
    intros x.
    change ((1 - 0) * (b - x) + (x - a) * (0 - 1))
      with ((1 - 0) * (fct_cte b - id)%F x + (id - fct_cte a)%F x * (0 - 1)).
    apply derivable_pt_lim_mult.
    - apply derivable_pt_lim_minus; [apply derivable_pt_lim_id | apply derivable_pt_lim_const].
    - apply derivable_pt_lim_minus; [apply derivable_pt_lim_const | apply derivable_pt_lim_id].
  Qed.

  Let p1 := (mult_real_fct (-1) (fct_cte (a + b)) + mult_real_fct 2 (- id))%F.
  (* derivative of p is a + b - 2x; of that, -2 *)
  Lemma d_p' : forall x, derivable_pt_lim (fun y => (1 - 0) * (b - y) + (y - a) * (0 - 1)) x (-2).
  Proof.
    intros x.
    assert (H : derivable_pt_lim (fct_cte (a + b) - mult_real_fct 2 id)%F x (0 - 2 * 1)).
    { apply derivable_pt_lim_minus; [apply derivable_pt_lim_const |].
      apply derivable_pt_lim_scal, derivable_pt_lim_id. }
    replace (-2) with (0 - 2 * 1) by ring.
    intros eps He. destruct (H eps He) as [d Hd]. exists d. intros h Hh0 Hh.
    specialize (Hd h Hh0 Hh). unfold fct_cte, mult_real_fct, minus_fct, id in Hd.
    replace ((1 - 0) * (b - (x + h)) + (x + h - a) * (0 - 1) - ((1 - 0) * (b - x) + (x - a) * (0 - 1)))
      with (a + b - 2 * (x + h) - (a + b - 2 * x)) by ring.
    exact Hd.
  Qed.

  Theorem chord_bound : forall y, a <= y <= b ->
    Rabs (f a + s * (y - a) - f y) <= K / 2 * ((y - a) * (b - y)).
  Proof.
    intros y Hy.
    assert (Hfa : chord a = f a) by (unfold chord, s, plus_fct, fct_cte, mult_real_fct, minus_fct, id; ring).
    assert (Hfb : chord b = f b) by (unfold chord, s, plus_fct, fct_cte, mult_real_fct, minus_fct, id; field; lra).
    set (u := (f - chord + mult_real_fct (K / 2) p)%F).
    set (u' := fun x => f' x - (0 + s * (1 - 0)) + K / 2 * ((1 - 0) * (b - x) + (x - a) * (0 - 1))).
    set (v := (chord - f + mult_real_fct (K / 2) p)%F).
    set (v' := fun x => (0 + s * (1 - 0)) - f' x + K / 2 * ((1 - 0) * (b - x) + (x - a) * (0 - 1))).
    assert (Du : forall x, a <= x <= b -> derivable_pt_lim u x (u' x)).
    { intros x Hx. unfold u, u'. apply derivable_pt_lim_plus;
        [apply derivable_pt_lim_minus; [apply Hd1, Hx | apply d_chord] |
         apply derivable_pt_lim_scal, d_p]. }
    assert (Dv : forall x, a <= x <= b -> derivable_pt_lim v x (v' x)).
    { intros x Hx. unfold v, v'. apply derivable_pt_lim_plus;
        [apply derivable_pt_lim_minus; [apply d_chord | apply Hd1, Hx] |
         apply derivable_pt_lim_scal, d_p]. }
    assert (Du' : forall x, a <= x <= b -> derivable_pt_lim u' x (f'' x - 0 + K / 2 * (-2))).
    { intros x Hx. unfold u'.
      apply (derivable_pt_lim_plus (fun y => f' y - (0 + s * (1 - 0)))
               (fun y => K / 2 * ((1 - 0) * (b - y) + (y - a) * (0 - 1)))).
      - apply (derivable_pt_lim_minus f' (fct_cte (0 + s * (1 - 0)))); [apply Hd2, Hx | apply derivable_pt_lim_const].
      - apply (derivable_pt_lim_scal (fun y => (1 - 0) * (b - y) + (y - a) * (0 - 1))), d_p'. }
    assert (Dv' : forall x, a <= x <= b -> derivable_pt_lim v' x (0 - f'' x + K / 2 * (-2))).
    { intros x Hx. unfold v'.
      apply (derivable_pt_lim_plus (fun y => (0 + s * (1 - 0)) - f' y)
               (fun y => K / 2 * ((1 - 0) * (b - y) + (y - a) * (0 - 1)))).
      - apply (derivable_pt_lim_minus (fct_cte (0 + s * (1 - 0))) f'); [apply derivable_pt_lim_const | apply Hd2, Hx].
      - apply (derivable_pt_lim_scal (fun y => (1 - 0) * (b - y) + (y - a) * (0 - 1))), d_p'. }
    assert (Hu : 0 <= u y).
    { apply (concave_nonneg u u' (fun x => f'' x - 0 + K / 2 * (-2)) a b); auto.
      - intros x Hx. specialize (HK x Hx). pose proof (Rle_abs (f'' x)). pose proof (Rle_abs (- f'' x)). rewrite Rabs_Ropp in *. lra.  
      - unfold u, minus_fct, plus_fct, mult_real_fct, p, mult_fct, minus_fct, id, fct_cte.
        rewrite Hfa. ring.
      - unfold u, minus_fct, plus_fct, mult_real_fct, p, mult_fct, minus_fct, id, fct_cte.
        rewrite Hfb. ring. }
    assert (Hv : 0 <= v y).
    { apply (concave_nonneg v v' (fun x => 0 - f'' x + K / 2 * (-2)) a b); auto.
      - intros x Hx. specialize (HK x Hx). pose proof (Rle_abs (f'' x)). pose proof (Rle_abs (- f'' x)). rewrite Rabs_Ropp in *. lra.
      - unfold v, minus_fct, plus_fct, mult_real_fct, p, mult_fct, minus_fct, id, fct_cte.
        rewrite Hfa. ring.
      - unfold v, minus_fct, plus_fct, mult_real_fct, p, mult_fct, minus_fct, id, fct_cte.
        rewrite Hfb. ring. }
    unfold u, v, minus_fct, plus_fct, mult_real_fct, p, mult_fct, id, fct_cte, chord in Hu, Hv.
    unfold plus_fct, fct_cte, mult_real_fct, minus_fct, id in Hu, Hv.
    apply Rabs_le. split; lra.
  Qed.
End Chord.


Lemma Rabs_between : forall x e, Rabs x <= e <-> - e <= x <= e.
Proof.
  intros x e. split.
  - intros H. pose proof (Rle_abs x). pose proof (Rle_abs (- x)). rewrite Rabs_Ropp in *. lra.
  - intros H. apply Rabs_le. lra.
Qed.

Lemma mvt_lip : forall f f' M p q,
  (forall x, Rmin p q <= x <= Rmax p q -> derivable_pt_lim f x (f' x) /\ Rabs (f' x) <= M) ->
  Rabs (f p - f q) <= M * Rabs (p - q).
Proof.
  intros f f' M p q H.
  destruct (Rtotal_order p q) as [Hlt | [Heq | Hgt]].
  - destruct (MVT_cor2 f f' p q Hlt) as [c [E Hc]].
    { intros x Hx. apply H. unfold Rmin, Rmax. destruct (Rle_dec p q); lra. }
    assert (Hm : Rabs (f' c) <= M) by (apply H; unfold Rmin, Rmax; destruct (Rle_dec p q); lra).
    rewrite Rabs_minus_sym, E, (Rabs_minus_sym p q), Rabs_mult.
    apply Rmult_le_compat_r; [apply Rabs_pos | exact Hm].
  - subst. unfold Rminus. rewrite !Rplus_opp_r, Rabs_R0. lra.
  - destruct (MVT_cor2 f f' q p Hgt) as [c [E Hc]].
    { intros x Hx. apply H. unfold Rmin, Rmax. destruct (Rle_dec p q); lra. }
    assert (Hm : Rabs (f' c) <= M) by (apply H; unfold Rmin, Rmax; destruct (Rle_dec p q); lra).
    rewrite E, Rabs_mult. apply Rmult_le_compat_r; [apply Rabs_pos | exact Hm].
Qed.

(** ========================================================================= *)
(** THE PIECE                                                                 *)
(** ========================================================================= *)

Definition stage_spec (f : R -> R) (st : Stage) (c : R) : Prop :=
  0 < c /\
  Rabs (IZR (st_to st) * c - T128) <= c /\
  Rabs (IZR (st_back st) - c * T128) <= 1 /\
  (forall j, (j < 6)%nat ->
     Rabs (IZR (nth j (st_pts st) 0%Z) * c / CR
           - f (IZR (st_k0 st + Z.of_nat j) * c)) <= c / (2 * CR)).

Lemma nth_small : forall l j B,
  forallb (fun y => Z.abs y <=? B)%Z l = true -> (0 <= B)%Z -> (Z.abs (nth j l 0%Z) <= B)%Z.
Proof.
  induction l as [|y l IH]; intros j B H HB.
  - destruct j; simpl; lia.
  - simpl in H. apply andb_prop in H as [H0 H1]. apply Z.leb_le in H0.
    destruct j; simpl; [exact H0 | apply IH; assumption].
Qed.

Theorem piece_error : forall f f' f'' st c g K M,
  stage_spec f st c ->
  forallb (fun y => Z.abs y <=? 2 ^ 30)%Z (st_pts st) = true ->
  (0 <= st_k0 st)%Z ->
  (0 <= g <= 2 ^ 32)%Z ->
  (st_k0 st * CH_R <= rb g (st_to st) <= (st_k0 st + CH_PIECES) * CH_R - 1)%Z ->
  (forall x, IZR (Z.shiftr (rb g (st_to st)) CH_L) * c <= x
             <= (IZR (Z.shiftr (rb g (st_to st)) CH_L) + 1) * c ->
     derivable_pt_lim f x (f' x) /\ derivable_pt_lim f' x (f'' x) /\ Rabs (f'' x) <= K) ->
  (forall x, IZR g / CR - 2 * c / CR <= x <= IZR g / CR + 2 * c / CR ->
     derivable_pt_lim f x (f' x) /\ Rabs (f' x) <= M) ->
  let psw := IZR (rb g (st_to st)) * c / CR in
  let a := IZR (Z.shiftr (rb g (st_to st)) CH_L) * c in
  Rabs (IZR (piece st g) - CR * f (IZR g / CR))
  <= 1 + 1 / 1000 + c * (3 / 2 + 2 * M) + CR * (K / 2 * ((psw - a) * (a + c - psw))).
Proof.
  intros f f' f'' st c g K M [Hc [Hto [Hback Hpts]]] Hsmall Hk0 Hg Hclamp Hcurv Hslope psw a.
  assert (HCR : CR = 8388608) by apply CR_val.
  pose proof T128_pos as HT.
  set (w := rb g (st_to st)) in *.
  set (kz := Z.shiftr w CH_L) in *.
  set (m := Z.land w (CH_R - 1)).
  assert (Hkz : kz = (w / CH_R)%Z).
  { unfold kz, CH_R. rewrite Z.shiftr_div_pow2 by (unfold CH_L; lia). reflexivity. }
  assert (Hm : m = (w mod CH_R)%Z).
  { unfold m, CH_R, CH_L. replace (2 ^ 23 - 1)%Z with (Z.ones 23) by reflexivity.
    rewrite Z.land_ones by lia. reflexivity. }
  assert (HR : CH_R = 8388608%Z) by reflexivity.
  assert (Hdm : w = (CH_R * kz + m)%Z).
  { rewrite Hkz, Hm. apply Z.div_mod. lia. }
  assert (Hmb : (0 <= m < CH_R)%Z) by (rewrite Hm; apply Z.mod_pos_bound; lia).
  unfold CH_PIECES in Hclamp.
  assert (Hi : (st_k0 st <= kz <= st_k0 st + 4)%Z) by nia.
  set (j := Z.to_nat (kz - st_k0 st)).
  assert (Hj : (j < 5)%nat) by lia.
  assert (Hjz : (st_k0 st + Z.of_nat j)%Z = kz) by lia.
  assert (Hjz1 : (st_k0 st + Z.of_nat (S j))%Z = (kz + 1)%Z) by lia.
  set (y0 := nth j (st_pts st) 0%Z).
  set (y1 := nth (S j) (st_pts st) 0%Z).
  pose proof (Hpts j ltac:(lia)) as E0. pose proof (Hpts (S j) ltac:(lia)) as E1.
  fold y0 in E0. fold y1 in E1. rewrite Hjz in E0. rewrite Hjz1, plus_IZR in E1.
  (* the integer pipeline *)
  set (ii := interp y0 y1 m CH_R).
  assert (Hpiece : piece st g = rb ii (st_back st)).
  { unfold piece. cbv zeta. fold w.
    replace (Z.max (st_k0 st * CH_R) (Z.min ((st_k0 st + CH_PIECES) * CH_R - 1) w)) with w
      by (unfold CH_PIECES; lia).
    fold kz. fold m. unfold pick.
    replace (Z.to_nat (kz - st_k0 st + 1)) with (S j) by lia. reflexivity. }
  rewrite Hpiece.
  (* bounds on |ii| *)
  pose proof (nth_small _ j _ Hsmall ltac:(lia)) as S0. fold y0 in S0.
  pose proof (nth_small _ (S j) _ Hsmall ltac:(lia)) as S1. fold y1 in S1.
  pose proof (interp_between y0 y1 m CH_R ltac:(lia) Hmb) as Hib. fold ii in Hib.
  assert (Hiabs : Rabs (IZR ii) <= IZR (2 ^ 30)).
  { rewrite <- abs_IZR. apply IZR_le. lia. }
  (* reals *)
  set (phi := IZR m / CR).
  assert (Hphi : 0 <= phi < 1).
  { unfold phi. rewrite HCR. assert (0 <= IZR m) by (apply IZR_le; lia).
    assert (IZR m < 8388608) by (apply IZR_lt; lia). split.
    - apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra].
    - apply (Rmult_lt_reg_r 8388608); [lra |]. unfold Rdiv.
      rewrite Rmult_assoc, Rinv_l by lra. lra. }
  assert (Hw : IZR w = CR * IZR kz + IZR m).
  { rewrite Hdm, plus_IZR, mult_IZR. reflexivity. }
  assert (Hpsw : psw = a + phi * c).
  { unfold psw, a, phi. rewrite Hw. field. rewrite HCR. lra. }
  (* interp in R *)
  assert (Hii : IZR y0 + (IZR y1 - IZR y0) * phi - 1 < IZR ii <= IZR y0 + (IZR y1 - IZR y0) * phi).
  { unfold ii, interp. rewrite plus_IZR.
    pose proof (zdiv_real ((y1 - y0) * m) CH_R ltac:(lia)) as Z1.
    rewrite mult_IZR, minus_IZR in Z1. fold CR in Z1.
    unfold phi. replace ((IZR y1 - IZR y0) * IZR m / CR) with ((IZR y1 - IZR y0) * (IZR m / CR)) in Z1
      by (unfold Rdiv; ring).
    lra. }
  (* chord *)
  assert (Hab : a < a + c) by lra.
  pose proof (chord_bound f f' f'' K a (a + c) Hab
                (fun x Hx => proj1 (Hcurv x ltac:(unfold a in *; lra)))
                (fun x Hx => proj1 (proj2 (Hcurv x ltac:(unfold a in *; lra))))
                (fun x Hx => proj2 (proj2 (Hcurv x ltac:(unfold a in *; lra))))
                psw ltac:(rewrite Hpsw; nra)) as Hch.
  replace ((f (a + c) - f a) / (a + c - a) * (psw - a)) with ((f (a + c) - f a) * phi) in Hch
    by (rewrite Hpsw; field; lra).
  replace (IZR kz * c) with a in E0 by reflexivity.
  replace ((IZR kz + 1) * c) with (a + c) in E1 by (unfold a; ring).
  (* endpoints *)
  assert (Hend : Rabs (c / CR * (IZR y0 + (IZR y1 - IZR y0) * phi) - (f a + (f (a + c) - f a) * phi))
                 <= c / (2 * CR)).
  { replace (c / CR * (IZR y0 + (IZR y1 - IZR y0) * phi) - (f a + (f (a + c) - f a) * phi))
      with ((1 - phi) * (IZR y0 * c / CR - f a) + phi * (IZR y1 * c / CR - f (a + c)))
      by (field; rewrite HCR; lra).
    apply Rabs_between in E0. apply Rabs_between in E1. apply Rabs_between.
    assert (0 < c / (2 * CR)) by (rewrite HCR; apply Rdiv_lt_0_compat; lra).
    split; nra. }
  (* gap shift *)
  pose proof (rb_real g (st_to st)) as Hrg. fold w in Hrg.
  assert (Hgz : 0 <= IZR g <= IZR (2 ^ 32)) by (split; apply IZR_le; lia).
  assert (HgT : IZR (2 ^ 32) <= T128) by (unfold T128, SCALE_BITS; apply IZR_le; lia).
  apply Rabs_between in Hto.
  assert (Hwc : IZR g - 2 * c <= IZR w * c <= IZR g + c).
  { set (X := IZR g * IZR (st_to st) / T128) in *.
    assert (HXc : X * c = IZR g * (IZR (st_to st) * c) / T128) by (unfold X; field; lra).
    assert (Hgc : IZR g * (IZR (st_to st) * c) / T128 <= IZR g + c).
    { apply (Rmult_le_reg_r T128); [lra |]. unfold Rdiv.
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. nra. }
    assert (Hgc' : IZR g - c <= IZR g * (IZR (st_to st) * c) / T128).
    { apply (Rmult_le_reg_r T128); [lra |]. unfold Rdiv.
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. nra. }
    split; nra. }
  assert (Hshift : Rabs (f psw - f (IZR g / CR)) <= M * (2 * c / CR)).
  { assert (Hd : Rabs (psw - IZR g / CR) <= 2 * c / CR).
    { apply Rabs_between. unfold psw. rewrite HCR in *.
      split; apply (Rmult_le_reg_r 8388608); try lra; unfold Rdiv;
        field_simplify; lra. }
    eapply Rle_trans.
    - apply (mvt_lip f f' M psw (IZR g / CR)).
      intros x Hx. apply Hslope.
      apply Rabs_between in Hd. unfold Rmin, Rmax in Hx.
      destruct (Rle_dec psw (IZR g / CR)); lra.
    - assert (0 <= M).
      { destruct (Hslope (IZR g / CR)) as [_ HM]; [rewrite HCR; split;
          apply Rplus_le_compat_l || idtac; unfold Rdiv; nra |].
        pose proof (Rabs_pos (f' (IZR g / CR))). lra. }
      apply Rmult_le_compat_l; assumption. }
  (* back rebase *)
  pose proof (rb_real ii (st_back st)) as Hrb.
  apply Rabs_between in Hback.
  assert (Hout : Rabs (IZR (rb ii (st_back st)) - c * IZR ii) <= 1 + 1 / 1000).
  { assert (H30 : IZR (2 ^ 30) * 1000 <= T128) by (unfold T128, SCALE_BITS; rewrite <- mult_IZR; apply IZR_le; lia).
    apply Rabs_between in Hiabs.
    assert (Hq : Rabs (IZR ii * IZR (st_back st) / T128 - c * IZR ii) <= 1 / 1000).
    { replace (IZR ii * IZR (st_back st) / T128 - c * IZR ii)
        with (IZR ii * (IZR (st_back st) - c * T128) / T128) by (field; lra).
      apply Rabs_between. split; apply (Rmult_le_reg_r T128); try lra; unfold Rdiv;
        rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; nra. }
    apply Rabs_between in Hq. apply Rabs_between. lra. }
  (* total *)
  apply Rabs_between in Hch. apply Rabs_between in Hend. apply Rabs_between in Hshift.
  apply Rabs_between in Hout. apply Rabs_between.
  assert (Hcr : 0 < CR) by lra.
  assert (E : IZR (rb ii (st_back st)) - CR * f (IZR g / CR)
    = (IZR (rb ii (st_back st)) - c * IZR ii)
      + c * (IZR ii - (IZR y0 + (IZR y1 - IZR y0) * phi))
      + CR * (c / CR * (IZR y0 + (IZR y1 - IZR y0) * phi) - (f a + (f (a + c) - f a) * phi))
      + CR * (f a + (f (a + c) - f a) * phi - f psw)
      + CR * (f psw - f (IZR g / CR))) by (field; lra).
  rewrite E.
  assert (B1 : - c <= c * (IZR ii - (IZR y0 + (IZR y1 - IZR y0) * phi)) <= 0) by nra.
  assert (B2 : CR * (c / (2 * CR)) = c / 2) by (field; lra).
  assert (B3 : CR * (M * (2 * c / CR)) = 2 * M * c) by (field; lra).
  assert (Hpa : psw - a = phi * c) by lra.
  replace (a + c - psw) with ((1 - phi) * c) by lra. rewrite Hpa.
  assert (Hch' : - (K / 2 * (phi * c * ((1 - phi) * c))) <=
                 f a + (f (a + c) - f a) * phi - f psw <= K / 2 * (phi * c * ((1 - phi) * c))).
  { replace (a + c - psw) with ((1 - phi) * c) in Hch by lra. rewrite Hpa in Hch. lra. }
  split; nra.
Qed.


Definition fs (x : R) : R := ln (1 + exp (- x)).
Definition fs' (x : R) : R := 1 / (1 + exp (- x)) - 1.
Definition fs'' (x : R) : R := exp (- x) / Rsqr (1 + exp (- x)).
Definition fdf (x : R) : R := ln (1 - exp (- x)).
Definition fdf' (x : R) : R := 1 / (1 - exp (- x)) - 1.
Definition fdf'' (x : R) : R := - (exp (- x) / Rsqr (1 - exp (- x))).

Lemma d_negexp : forall x, derivable_pt_lim (comp exp (- id))%F x (exp (- x) * (- 1)).
Proof.
  intros x. apply (derivable_pt_lim_comp (- id)%F exp x (-1) (exp (- x))).
  - apply derivable_pt_lim_opp, derivable_pt_lim_id.
  - apply derivable_pt_lim_exp.
Qed.

Lemma d_fs : forall x, derivable_pt_lim fs x (fs' x).
Proof.
  intros x. pose proof (exp_pos (- x)) as He.
  assert (H : derivable_pt_lim (comp ln (fct_cte 1 + comp exp (- id)))%F x
                (/ (1 + exp (- x)) * (0 + exp (- x) * (-1)))).
  { apply (derivable_pt_lim_comp (fct_cte 1 + comp exp (- id))%F ln x).
    - apply derivable_pt_lim_plus; [apply derivable_pt_lim_const | apply d_negexp].
    - apply (derivable_pt_lim_ln (1 + exp (- x))). lra. }
  replace (fs' x) with (/ (1 + exp (- x)) * (0 + exp (- x) * (-1)))
    by (unfold fs'; field; lra).
  exact H.
Qed.

Lemma d_fs' : forall x, derivable_pt_lim fs' x (fs'' x).
Proof.
  intros x. pose proof (exp_pos (- x)) as He.
  assert (H : derivable_pt_lim (fct_cte 1 / (fct_cte 1 + comp exp (- id)) - fct_cte 1)%F x
                ((0 * (1 + exp (- x)) - (0 + exp (- x) * (-1)) * 1) / Rsqr (1 + exp (- x)) - 0)).
  { apply derivable_pt_lim_minus; [| apply derivable_pt_lim_const].
    apply (derivable_pt_lim_div (fct_cte 1) (fct_cte 1 + comp exp (- id))%F x 0).
    - apply derivable_pt_lim_const.
    - apply derivable_pt_lim_plus; [apply derivable_pt_lim_const | apply d_negexp].
    - unfold plus_fct, fct_cte, comp, opp_fct, id. lra. }
  replace (fs'' x) with ((0 * (1 + exp (- x)) - (0 + exp (- x) * (-1)) * 1) / Rsqr (1 + exp (- x)) - 0)
    by (unfold fs''; unfold Rsqr; field; lra).
  exact H.
Qed.

Lemma d_fdf : forall x, 0 < x -> derivable_pt_lim fdf x (fdf' x).
Proof.
  intros x Hx. assert (He : exp (- x) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  pose proof (exp_pos (- x)) as Hp.
  assert (H : derivable_pt_lim (comp ln (fct_cte 1 - comp exp (- id)))%F x
                (/ (1 - exp (- x)) * (0 - exp (- x) * (-1)))).
  { apply (derivable_pt_lim_comp (fct_cte 1 - comp exp (- id))%F ln x).
    - apply derivable_pt_lim_minus; [apply derivable_pt_lim_const | apply d_negexp].
    - apply (derivable_pt_lim_ln (1 - exp (- x))). lra. }
  replace (fdf' x) with (/ (1 - exp (- x)) * (0 - exp (- x) * (-1)))
    by (unfold fdf'; field; lra).
  exact H.
Qed.

Lemma d_fdf' : forall x, 0 < x -> derivable_pt_lim fdf' x (fdf'' x).
Proof.
  intros x Hx. assert (He : exp (- x) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  pose proof (exp_pos (- x)) as Hp.
  assert (H : derivable_pt_lim (fct_cte 1 / (fct_cte 1 - comp exp (- id)) - fct_cte 1)%F x
                ((0 * (1 - exp (- x)) - (0 - exp (- x) * (-1)) * 1) / Rsqr (1 - exp (- x)) - 0)).
  { apply derivable_pt_lim_minus; [| apply derivable_pt_lim_const].
    apply (derivable_pt_lim_div (fct_cte 1) (fct_cte 1 - comp exp (- id))%F x 0).
    - apply derivable_pt_lim_const.
    - apply derivable_pt_lim_minus; [apply derivable_pt_lim_const | apply d_negexp].
    - unfold minus_fct, fct_cte, comp, opp_fct, id. lra. }
  replace (fdf'' x) with ((0 * (1 - exp (- x)) - (0 - exp (- x) * (-1)) * 1) / Rsqr (1 - exp (- x)) - 0)
    by (unfold fdf''; unfold Rsqr; field; lra).
  exact H.
Qed.

Lemma exp_pow_nat : forall x n, exp x ^ n = exp (INR n * x).
Proof.
  intros x n. induction n as [|n IH]; simpl.
  - rewrite Rmult_0_l, exp_0. reflexivity.
  - rewrite IH, <- exp_plus. f_equal. destruct n; simpl; ring.
Qed.

Lemma exp_neg_le : forall q u n, 0 <= q -> 0 < u -> (0 < n)%nat ->
  1 <= u * (1 + q / INR n) ^ n -> exp (- q) <= u.
Proof.
  intros q u n Hq Hu Hn H.
  assert (Hn' : 0 < INR n) by (apply lt_0_INR; lia).
  assert (Hb : (1 + q / INR n) ^ n <= exp q).
  { replace q with (INR n * (q / INR n)) at 2 by (field; lra).
    rewrite <- exp_pow_nat. apply pow_incr. split.
    - assert (0 <= q / INR n) by (apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]). lra.
    - apply exp_ineq1_le. }
  rewrite exp_Ropp. pose proof (exp_pos q).
  apply (Rmult_le_reg_r (exp q)); [lra |]. rewrite Rinv_l by lra. nra.
Qed.

Lemma fs''_bound : forall x u, 0 <= u <= 1 -> exp (- x) <= u ->
  Rabs (fs'' x) <= u / Rsqr (1 + u).
Proof.
  intros x u Hu Hx. pose proof (exp_pos (- x)) as He. unfold fs'', Rsqr.
  set (t := exp (- x)) in *.
  assert (HA : 0 < (1 + t) * (1 + t)) by nra.
  assert (HB : 0 < (1 + u) * (1 + u)) by nra.
  rewrite Rabs_right.
  - assert (Hp : 0 <= (u - t) * (1 - u * t)) by (apply Rmult_le_pos; nra).
    assert (Hc : t * ((1 + u) * (1 + u)) <= u * ((1 + t) * (1 + t))).
    { replace (u * ((1 + t) * (1 + t))) with (t * ((1 + u) * (1 + u)) + (u - t) * (1 - u * t)) by ring. lra. }
    replace (t / ((1 + t) * (1 + t))) with (t * ((1 + u) * (1 + u)) / (((1 + t) * (1 + t)) * ((1 + u) * (1 + u)))) by (field; lra).
    replace (u / ((1 + u) * (1 + u))) with (u * ((1 + t) * (1 + t)) / (((1 + t) * (1 + t)) * ((1 + u) * (1 + u)))) by (field; lra).
    apply Rmult_le_compat_r; [apply Rlt_le, Rinv_0_lt_compat; nra | exact Hc].
  - apply Rle_ge, Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; nra].
Qed.

Lemma fs'_bound : forall x, Rabs (fs' x) <= 1.
Proof.
  intros x. pose proof (exp_pos (- x)). unfold fs'. apply Rabs_le. split.
  - assert (0 < 1 / (1 + exp (- x))) by (apply Rdiv_lt_0_compat; lra). lra.
  - assert (1 / (1 + exp (- x)) <= 1).
    { apply (Rmult_le_reg_r (1 + exp (- x))); [lra |]. field_simplify; lra. }
    lra.
Qed.

Lemma fdf''_bound : forall x u, 0 < x -> 0 <= u < 1 -> exp (- x) <= u ->
  Rabs (fdf'' x) <= u / Rsqr (1 - u).
Proof.
  intros x u Hx Hu Hxu. pose proof (exp_pos (- x)) as He. unfold fdf'', Rsqr.
  set (t := exp (- x)) in *.
  assert (Ht1 : t < 1) by (unfold t; rewrite <- exp_0; apply exp_increasing; lra).
  assert (HA : 0 < (1 - t) * (1 - t)) by nra.
  assert (HB : 0 < (1 - u) * (1 - u)) by nra.
  rewrite Rabs_Ropp, Rabs_right.
  - assert (Hp : 0 <= (u - t) * (1 - u * t)) by (apply Rmult_le_pos; nra).
    assert (Hc : t * ((1 - u) * (1 - u)) <= u * ((1 - t) * (1 - t))).
    { replace (u * ((1 - t) * (1 - t))) with (t * ((1 - u) * (1 - u)) + (u - t) * (1 - u * t)) by ring. lra. }
    replace (t / ((1 - t) * (1 - t))) with (t * ((1 - u) * (1 - u)) / (((1 - t) * (1 - t)) * ((1 - u) * (1 - u)))) by (field; lra).
    replace (u / ((1 - u) * (1 - u))) with (u * ((1 - t) * (1 - t)) / (((1 - t) * (1 - t)) * ((1 - u) * (1 - u)))) by (field; lra).
    apply Rmult_le_compat_r; [apply Rlt_le, Rinv_0_lt_compat; nra | exact Hc].
  - apply Rle_ge, Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; nra].
Qed.

Lemma fdf'_bound : forall x u, 0 < x -> 0 <= u <= 1/2 -> exp (- x) <= u -> Rabs (fdf' x) <= 1.
Proof.
  intros x u Hx Hu Hxu. pose proof (exp_pos (- x)). unfold fdf'. apply Rabs_le.
  assert (1 <= 1 / (1 - exp (- x))).
  { apply (Rmult_le_reg_r (1 - exp (- x))); [lra |]. field_simplify; lra. }
  assert (1 / (1 - exp (- x)) <= 2).
  { apply (Rmult_le_reg_r (1 - exp (- x))); [lra |]. field_simplify; lra. }
  lra.
Qed.

