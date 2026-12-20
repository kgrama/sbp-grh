(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap2a_HolomorphicBoxCore.v — Complex Box Holomorphicity, Closure
    Laws, Series Limits, Finite Product Log-Derivative, Horizontal
    Differentiability & Quotient Estimates (P87 composed analysis series,
    strictly below P108/P117).

    Zero admits, zero custom axioms, zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat List Lia Reals Lra Rseries SeqProp Ranalysis1.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P87d_EtaZeroMirror P87ao1a_FiniteComplexSums P87ao2a_TwistedThetaCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. COMPLEX ARITHMETIC & MODULUS HELPERS                                   *)
(** ========================================================================= *)

Lemma c_abs_zero : c_abs c_zero = 0.
Proof.
  unfold c_abs, c_norm2, c_zero; cbn [fst snd].
  replace (0 * 0 + 0 * 0) with 0 by ring; apply sqrt_0.
Qed.

Lemma c_abs_one : c_abs c_one = 1.
Proof.
  unfold c_abs, c_norm2, c_one; cbn [fst snd].
  replace (1 * 1 + 0 * 0) with 1 by ring; apply sqrt_1.
Qed.

Lemma c_abs_nonneg' : forall z : C, 0 <= c_abs z.
Proof.
  intro z; unfold c_abs; apply sqrt_pos.
Qed.

Lemma c_abs_opp : forall z : C, c_abs (c_sub c_zero z) = c_abs z.
Proof.
  intros [x y]; unfold c_abs, c_norm2, c_sub, c_zero; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_abs_sub_rev : forall x y : C, c_abs (c_sub x y) = c_abs (c_sub y x).
Proof.
  intros [x1 x2] [y1 y2]; unfold c_abs, c_norm2, c_sub; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_abs_inv_eq : forall z : C, z <> c_zero -> c_abs (c_inv z) = / c_abs z.
Proof.
  intros [x y] Hz.
  assert (Hnorm_pos : 0 < x * x + y * y).
  { destruct (Req_dec x 0) as [Hx | Hx]; destruct (Req_dec y 0) as [Hy | Hy].
    - exfalso; apply Hz; subst; reflexivity.
    - pose proof (Rle_0_sqr y); unfold Rsqr in *; nra.
    - pose proof (Rle_0_sqr x); unfold Rsqr in *; nra.
    - nra. }
  unfold c_inv, c_abs, c_norm2; cbn [fst snd].
  set (r2 := x * x + y * y) in *.
  assert (Hr2_nz : x * x + y * y <> 0) by (unfold r2 in *; lra).
  replace ((x / r2) * (x / r2) + (- y / r2) * (- y / r2))
    with (/ r2) by (unfold r2; field; exact Hr2_nz).
  apply Rsqr_inj; [apply sqrt_pos | left; apply Rinv_0_lt_compat, sqrt_lt_R0; exact Hnorm_pos |].
  unfold Rsqr; rewrite sqrt_sqrt by (left; apply Rinv_0_lt_compat; exact Hnorm_pos).
  assert (Hsqrt_nz : sqrt r2 <> 0) by (pose proof (sqrt_lt_R0 r2 Hnorm_pos); lra).
  replace (/ sqrt r2 * / sqrt r2) with (/ (sqrt r2 * sqrt r2)) by (field; exact Hsqrt_nz).
  rewrite sqrt_sqrt by lra; reflexivity.
Qed.

Lemma c_mul_inv_cancel_l : forall z : C, z <> c_zero -> c_mul z (c_inv z) = c_one.
Proof.
  intros [x y] Hz.
  assert (Hn : x * x + y * y <> 0).
  { intro H0. apply Hz. destruct (Req_dec x 0), (Req_dec y 0); subst; try reflexivity; nra. }
  unfold c_mul, c_inv, c_norm2, c_one; cbn [fst snd]; f_equal; field; exact Hn.
Qed.

Lemma c_inv_nz : forall z : C, 0 < c_abs z -> z <> c_zero.
Proof.
  intros z Hpos Hz. rewrite Hz, c_abs_zero in Hpos; lra.
Qed.

Lemma c_mul_1_l : forall z : C, c_mul c_one z = z.
Proof.
  intros [x y]; unfold c_mul, c_one; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_mul_1_r : forall z : C, c_mul z c_one = z.
Proof.
  intros [x y]; unfold c_mul, c_one; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_mul_assoc_p2a : forall x y z : C, c_mul (c_mul x y) z = c_mul x (c_mul y z).
Proof.
  intros [x1 x2] [y1 y2] [z1 z2]; unfold c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_mul_comm_p2a : forall x y : C, c_mul x y = c_mul y x.
Proof.
  intros [x1 x2] [y1 y2]; unfold c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_mul_sub_distr_r : forall x y z : C,
  c_sub (c_mul x z) (c_mul y z) = c_mul (c_sub x y) z.
Proof.
  intros [x1 x2] [y1 y2] [z1 z2]; unfold c_sub, c_mul; cbn [fst snd]; f_equal; ring.
Qed.

(** ========================================================================= *)
(** 2. BOX HOLOMORPHICITY AND CLOSURE LAWS                                    *)
(** ========================================================================= *)

Definition in_box (a b c d : R) (z : C) : Prop :=
  a <= fst z <= b /\ c <= snd z <= d.

Definition is_hol_box (F F' : C -> C) (a b c d : R) : Prop :=
  exists K : R, 0 <= K /\
    (forall z, in_box a b c d z -> c_abs (F z) <= K /\ c_abs (F' z) <= K) /\
    (forall z h, in_box a b c d z -> in_box a b c d (c_add z h) ->
       c_abs (c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h)) <= K * (c_abs h * c_abs h) /\
       c_abs (c_sub (F' (c_add z h)) (F' z)) <= K * c_abs h).

Definition is_hol_halfplane (sig0 : R) (F F' : C -> C) : Prop :=
  forall a b c d, sig0 < a -> a <= b -> c <= d -> is_hol_box F F' a b c d.

Lemma hol_box_const : forall (w : C) a b c d,
  is_hol_box (fun _ => w) (fun _ => c_zero) a b c d.
Proof.
  intros w a b c d. exists (c_abs w).
  split; [apply c_abs_nonneg' | split].
  - intros z _; split; [lra | rewrite c_abs_zero; apply c_abs_nonneg'].
  - intros z h _ _.
    replace (c_sub (c_sub w w) (c_mul c_zero h)) with c_zero
      by (destruct w, h; unfold c_sub, c_mul, c_zero; cbn [fst snd]; f_equal; ring).
    replace (c_sub c_zero c_zero) with c_zero
      by (unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
    rewrite c_abs_zero.
    split; [apply Rmult_le_pos; [apply c_abs_nonneg' | apply Rmult_le_pos; apply c_abs_nonneg']
           | apply Rmult_le_pos; apply c_abs_nonneg'].
Qed.

Lemma hol_halfplane_const : forall sig0 (w : C),
  is_hol_halfplane sig0 (fun _ => w) (fun _ => c_zero).
Proof.
  intros sig0 w a b c d _ _ _. apply hol_box_const.
Qed.

Lemma hol_box_id : forall a b c d,
  is_hol_box (fun z => z) (fun _ => c_one) a b c d.
Proof.
  intros a b c d.
  set (B := Rmax (Rabs a) (Rabs b) + Rmax (Rabs c) (Rabs d) + 1).
  assert (HB : 1 <= B).
  { unfold B. pose proof (Rabs_pos a); pose proof (Rabs_pos c);
    pose proof (Rmax_l (Rabs a) (Rabs b)); pose proof (Rmax_l (Rabs c) (Rabs d)); lra. }
  exists B; split; [lra | split].
  - intros [x y] [[Hx1 Hx2] [Hy1 Hy2]]. cbn [fst snd] in *.
    split; [| rewrite c_abs_one; exact HB].
    eapply Rle_trans; [apply c_abs_le_re_im | cbn [fst snd]].
    assert (Hax : Rabs x <= Rmax (Rabs a) (Rabs b)).
    { apply Rabs_le; pose proof (Rmax_l (Rabs a) (Rabs b)); pose proof (Rmax_r (Rabs a) (Rabs b)).
      split; [eapply Rle_trans; [| exact Hx1]; pose proof (Rle_abs (- a)); rewrite Rabs_Ropp in *; lra
             | eapply Rle_trans; [exact Hx2 |]; pose proof (Rle_abs b); lra]. }
    assert (Hay : Rabs y <= Rmax (Rabs c) (Rabs d)).
    { apply Rabs_le; pose proof (Rmax_l (Rabs c) (Rabs d)); pose proof (Rmax_r (Rabs c) (Rabs d)).
      split; [eapply Rle_trans; [| exact Hy1]; pose proof (Rle_abs (- c)); rewrite Rabs_Ropp in *; lra
             | eapply Rle_trans; [exact Hy2 |]; pose proof (Rle_abs d); lra]. }
    unfold B; lra.
  - intros z h _ _.
    replace (c_sub (c_sub (c_add z h) z) (c_mul c_one h)) with c_zero
      by (destruct z, h; unfold c_sub, c_add, c_mul, c_one, c_zero; cbn [fst snd]; f_equal; ring).
    replace (c_sub c_one c_one) with c_zero
      by (unfold c_sub, c_one, c_zero; cbn [fst snd]; f_equal; ring).
    rewrite c_abs_zero.
    split; [apply Rmult_le_pos; [lra | apply Rmult_le_pos; apply c_abs_nonneg']
           | apply Rmult_le_pos; [lra | apply c_abs_nonneg']].
Qed.

Lemma hol_halfplane_id : forall sig0,
  is_hol_halfplane sig0 (fun z => z) (fun _ => c_one).
Proof.
  intros sig0 a b c d _ _ _. apply hol_box_id.
Qed.

Lemma hol_box_add : forall F F' G G' a b c d,
  is_hol_box F F' a b c d -> is_hol_box G G' a b c d ->
  is_hol_box (fun z => c_add (F z) (G z)) (fun z => c_add (F' z) (G' z)) a b c d.
Proof.
  intros F F' G G' a b c d [KF [HKF0 [HbdF HderF]]] [KG [HKG0 [HbdG HderG]]].
  exists (KF + KG). split; [lra | split].
  - intros z Hz. destruct (HbdF z Hz) as [HF1 HF2], (HbdG z Hz) as [HG1 HG2].
    split; eapply Rle_trans; [apply c_abs_triang | lra | apply c_abs_triang | lra].
  - intros z h Hz Hzh.
    destruct (HderF z h Hz Hzh) as [HF1 HF2], (HderG z h Hz Hzh) as [HG1 HG2].
    split.
    + replace (c_sub (c_sub (c_add (F (c_add z h)) (G (c_add z h))) (c_add (F z) (G z)))
                     (c_mul (c_add (F' z) (G' z)) h))
        with (c_add (c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h))
                    (c_sub (c_sub (G (c_add z h)) (G z)) (c_mul (G' z) h)))
        by (destruct (F (c_add z h)), (G (c_add z h)), (F z), (G z), (F' z), (G' z), h;
            unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring).
      eapply Rle_trans; [apply c_abs_triang | lra].
    + replace (c_sub (c_add (F' (c_add z h)) (G' (c_add z h))) (c_add (F' z) (G' z)))
        with (c_add (c_sub (F' (c_add z h)) (F' z)) (c_sub (G' (c_add z h)) (G' z)))
        by (destruct (F' (c_add z h)), (G' (c_add z h)), (F' z), (G' z);
            unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
      eapply Rle_trans; [apply c_abs_triang | lra].
Qed.

Lemma hol_box_scale_c : forall (w : C) F F' a b c d,
  is_hol_box F F' a b c d ->
  is_hol_box (fun z => c_mul w (F z)) (fun z => c_mul w (F' z)) a b c d.
Proof.
  intros w F F' a b c d [K [HK0 [Hbd Hder]]].
  exists (c_abs w * K).
  assert (Hw0 : 0 <= c_abs w) by apply c_abs_nonneg'.
  split; [apply Rmult_le_pos; assumption | split].
  - intros z Hz. destruct (Hbd z Hz) as [H1 H2].
    rewrite !c_abs_mul. split; apply Rmult_le_compat_l; assumption.
  - intros z h Hz Hzh. destruct (Hder z h Hz Hzh) as [H1 H2]. split.
    + replace (c_sub (c_sub (c_mul w (F (c_add z h))) (c_mul w (F z))) (c_mul (c_mul w (F' z)) h))
        with (c_mul w (c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h)))
        by (destruct w, (F (c_add z h)), (F z), (F' z), h; unfold c_sub, c_mul; cbn [fst snd]; f_equal; ring).
      rewrite c_abs_mul.
      eapply Rle_trans; [apply Rmult_le_compat_l; [exact Hw0 | exact H1] | right; ring].
    + replace (c_sub (c_mul w (F' (c_add z h))) (c_mul w (F' z)))
        with (c_mul w (c_sub (F' (c_add z h)) (F' z)))
        by (destruct w, (F' (c_add z h)), (F' z); unfold c_sub, c_mul; cbn [fst snd]; f_equal; ring).
      rewrite c_abs_mul.
      eapply Rle_trans; [apply Rmult_le_compat_l; [exact Hw0 | exact H2] | right; ring].
Qed.

Lemma hol_box_sub : forall F F' G G' a b c d,
  is_hol_box F F' a b c d -> is_hol_box G G' a b c d ->
  is_hol_box (fun z => c_sub (F z) (G z)) (fun z => c_sub (F' z) (G' z)) a b c d.
Proof.
  intros F F' G G' a b c d HF HG.
  assert (Hadd := hol_box_add F F' (fun z => c_mul (c_sub c_zero c_one) (G z))
                              (fun z => c_mul (c_sub c_zero c_one) (G' z)) a b c d HF
                              (hol_box_scale_c (c_sub c_zero c_one) G G' a b c d HG)).
  destruct Hadd as [K [HK0 [Hbd Hder]]].
  assert (Hext1 : forall z, c_add (F z) (c_mul (c_sub c_zero c_one) (G z)) = c_sub (F z) (G z))
    by (intro z; destruct (F z), (G z); unfold c_add, c_sub, c_mul, c_one, c_zero; cbn [fst snd]; f_equal; ring).
  assert (Hext2 : forall z, c_add (F' z) (c_mul (c_sub c_zero c_one) (G' z)) = c_sub (F' z) (G' z))
    by (intro z; destruct (F' z), (G' z); unfold c_add, c_sub, c_mul, c_one, c_zero; cbn [fst snd]; f_equal; ring).
  exists K; split; [exact HK0 | split].
  - intros z Hz. rewrite <- Hext1, <- Hext2. exact (Hbd z Hz).
  - intros z h Hz Hzh. rewrite <- !Hext1, <- !Hext2. exact (Hder z h Hz Hzh).
Qed.

Lemma hol_box_diff_lip : forall F F' a b c d K,
  0 <= K ->
  (forall z, in_box a b c d z -> c_abs (F z) <= K /\ c_abs (F' z) <= K) ->
  (forall z h, in_box a b c d z -> in_box a b c d (c_add z h) ->
     c_abs (c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h)) <= K * (c_abs h * c_abs h) /\
     c_abs (c_sub (F' (c_add z h)) (F' z)) <= K * c_abs h) ->
  forall z h, in_box a b c d z -> in_box a b c d (c_add z h) ->
  c_abs (c_sub (F (c_add z h)) (F z)) <= 2 * K * c_abs h.
Proof.
  intros F F' a b c d K HK Hbd Hder z h Hz Hzh.
  destruct (Rle_lt_dec (c_abs h) 1) as [Hle1 | Hgt1].
  - set (r := c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h)).
    replace (c_sub (F (c_add z h)) (F z)) with (c_add r (c_mul (F' z) h))
      by (unfold r; destruct (F (c_add z h)), (F z), (F' z), h; unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring).
    eapply Rle_trans; [apply c_abs_triang |].
    rewrite c_abs_mul.
    pose proof (proj1 (Hder z h Hz Hzh)) as Hr.
    pose proof (proj2 (Hbd z Hz)) as HF'.
    pose proof (c_abs_nonneg' h) as Hh0.
    assert (H1 : c_abs r <= K * c_abs h)
      by (eapply Rle_trans; [exact Hr | apply Rmult_le_compat_l; [exact HK | nra]]).
    assert (H2 : c_abs (F' z) * c_abs h <= K * c_abs h)
      by (apply Rmult_le_compat_r; [exact Hh0 | exact HF']).
    lra.
  - eapply Rle_trans; [apply c_abs_sub_triang |].
    pose proof (proj1 (Hbd (c_add z h) Hzh)) as H1.
    pose proof (proj1 (Hbd z Hz)) as H2.
    assert (H3 : 2 * K <= 2 * K * c_abs h) by nra. lra.
Qed.

Lemma hol_box_mul : forall F F' G G' a b c d,
  is_hol_box F F' a b c d -> is_hol_box G G' a b c d ->
  is_hol_box (fun z => c_mul (F z) (G z))
             (fun z => c_add (c_mul (F' z) (G z)) (c_mul (F z) (G' z))) a b c d.
Proof.
  intros F F' G G' a b c d [KF [HKF0 [HbdF HderF]]] [KG [HKG0 [HbdG HderG]]].
  set (K := 6 * (KF + 1) * (KG + 1)).
  assert (HK0 : 0 <= K) by (unfold K; nra).
  exists K; split; [exact HK0 | split].
  - intros z Hz. destruct (HbdF z Hz) as [HF1 HF2], (HbdG z Hz) as [HG1 HG2].
    split.
    + rewrite c_abs_mul.
      assert (H1 : c_abs (F z) * c_abs (G z) <= KF * KG)
        by (apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HF1 | exact HG1]).
      unfold K; nra.
    + eapply Rle_trans; [apply c_abs_triang | rewrite !c_abs_mul].
      assert (H1 : c_abs (F' z) * c_abs (G z) <= KF * KG)
        by (apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HF2 | exact HG1]).
      assert (H2 : c_abs (F z) * c_abs (G' z) <= KF * KG)
        by (apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HF1 | exact HG2]).
      unfold K; nra.
  - intros z h Hz Hzh.
    destruct (HbdF z Hz) as [HF1z HF2z], (HbdF (c_add z h) Hzh) as [HF1zh HF2zh].
    destruct (HbdG z Hz) as [HG1z HG2z], (HbdG (c_add z h) Hzh) as [HG1zh HG2zh].
    destruct (HderF z h Hz Hzh) as [HdF1 HdF2], (HderG z h Hz Hzh) as [HdG1 HdG2].
    pose proof (hol_box_diff_lip F F' a b c d KF HKF0 HbdF HderF z h Hz Hzh) as HlipF.
    pose proof (hol_box_diff_lip G G' a b c d KG HKG0 HbdG HderG z h Hz Hzh) as HlipG.
    set (dF := c_sub (F (c_add z h)) (F z)).
    set (dG := c_sub (G (c_add z h)) (G z)).
    set (rF := c_sub dF (c_mul (F' z) h)).
    set (rG := c_sub dG (c_mul (G' z) h)).
    pose proof (c_abs_nonneg' h) as Hh0.
    split.
    + replace (c_sub (c_sub (c_mul (F (c_add z h)) (G (c_add z h))) (c_mul (F z) (G z)))
                     (c_mul (c_add (c_mul (F' z) (G z)) (c_mul (F z) (G' z))) h))
        with (c_add (c_add (c_mul rF (G (c_add z h))) (c_mul (F z) rG))
                    (c_mul (c_mul (F' z) h) dG))
        by (unfold rF, rG, dF, dG;
            destruct (F (c_add z h)), (G (c_add z h)), (F z), (G z), (F' z), (G' z), h;
            unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring).
      eapply Rle_trans; [apply c_abs_triang |].
      eapply Rle_trans; [apply Rplus_le_compat_r; apply c_abs_triang |].
      rewrite !c_abs_mul.
      assert (H1 : c_abs rF * c_abs (G (c_add z h)) <= KF * KG * (c_abs h * c_abs h)).
      { apply Rle_trans with ((KF * (c_abs h * c_abs h)) * KG);
          [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HdF1 | exact HG1zh] | right; ring]. }
      assert (H2 : c_abs (F z) * c_abs rG <= KF * KG * (c_abs h * c_abs h)).
      { apply Rle_trans with (KF * (KG * (c_abs h * c_abs h)));
          [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HF1z | exact HdG1] | right; ring]. }
      assert (H3 : c_abs (F' z) * c_abs h * c_abs dG <= 2 * KF * KG * (c_abs h * c_abs h)).
      { apply Rle_trans with ((KF * c_abs h) * (2 * KG * c_abs h));
          [apply Rmult_le_compat; [apply Rmult_le_pos; apply c_abs_nonneg' | apply c_abs_nonneg'
            | apply Rmult_le_compat_r; [exact Hh0 | exact HF2z] | exact HlipG] | right; ring]. }
      assert (HleK : 4 * KF * KG <= K) by (unfold K; nra).
      assert (Hh2_0 : 0 <= c_abs h * c_abs h) by nra.
      assert (H4 : 4 * KF * KG * (c_abs h * c_abs h) <= K * (c_abs h * c_abs h))
        by (apply Rmult_le_compat_r; assumption).
      lra.
    + replace (c_sub (c_add (c_mul (F' (c_add z h)) (G (c_add z h))) (c_mul (F (c_add z h)) (G' (c_add z h))))
                     (c_add (c_mul (F' z) (G z)) (c_mul (F z) (G' z))))
        with (c_add (c_add (c_mul (c_sub (F' (c_add z h)) (F' z)) (G (c_add z h))) (c_mul (F' z) dG))
                    (c_add (c_mul dF (G' (c_add z h))) (c_mul (F z) (c_sub (G' (c_add z h)) (G' z)))))
        by (unfold dF, dG;
            destruct (F (c_add z h)), (G (c_add z h)), (F z), (G z), (F' (c_add z h)), (G' (c_add z h)), (F' z), (G' z);
            unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring).
      eapply Rle_trans; [apply c_abs_triang |].
      eapply Rle_trans; [apply Rplus_le_compat; apply c_abs_triang |].
      rewrite !c_abs_mul.
      assert (H1 : c_abs (c_sub (F' (c_add z h)) (F' z)) * c_abs (G (c_add z h)) <= KF * KG * c_abs h).
      { apply Rle_trans with ((KF * c_abs h) * KG);
          [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HdF2 | exact HG1zh] | right; ring]. }
      assert (H2 : c_abs (F' z) * c_abs dG <= 2 * KF * KG * c_abs h).
      { apply Rle_trans with (KF * (2 * KG * c_abs h));
          [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HF2z | exact HlipG] | right; ring]. }
      assert (H3 : c_abs dF * c_abs (G' (c_add z h)) <= 2 * KF * KG * c_abs h).
      { apply Rle_trans with ((2 * KF * c_abs h) * KG);
          [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HlipF | exact HG2zh] | right; ring]. }
      assert (H4 : c_abs (F z) * c_abs (c_sub (G' (c_add z h)) (G' z)) <= KF * KG * c_abs h).
      { apply Rle_trans with (KF * (KG * c_abs h));
          [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HF1z | exact HdG2] | right; ring]. }
      assert (HleK : 6 * KF * KG <= K) by (unfold K; nra).
      assert (H5 : 6 * KF * KG * c_abs h <= K * c_abs h) by (apply Rmult_le_compat_r; assumption).
      lra.
Qed.

Lemma hol_halfplane_add : forall sig0 F F' G G',
  is_hol_halfplane sig0 F F' -> is_hol_halfplane sig0 G G' ->
  is_hol_halfplane sig0 (fun z => c_add (F z) (G z)) (fun z => c_add (F' z) (G' z)).
Proof.
  intros sig0 F F' G G' HF HG a b c d Ha Hab Hcd.
  apply hol_box_add; [apply HF | apply HG]; assumption.
Qed.

Lemma hol_halfplane_sub : forall sig0 F F' G G',
  is_hol_halfplane sig0 F F' -> is_hol_halfplane sig0 G G' ->
  is_hol_halfplane sig0 (fun z => c_sub (F z) (G z)) (fun z => c_sub (F' z) (G' z)).
Proof.
  intros sig0 F F' G G' HF HG a b c d Ha Hab Hcd.
  apply hol_box_sub; [apply HF | apply HG]; assumption.
Qed.

Lemma hol_halfplane_scale_c : forall sig0 (w : C) F F',
  is_hol_halfplane sig0 F F' ->
  is_hol_halfplane sig0 (fun z => c_mul w (F z)) (fun z => c_mul w (F' z)).
Proof.
  intros sig0 w F F' HF a b c d Ha Hab Hcd.
  apply hol_box_scale_c, HF; assumption.
Qed.

Lemma hol_halfplane_scale : forall sig0 (r : R) F F',
  is_hol_halfplane sig0 F F' ->
  is_hol_halfplane sig0 (fun z => c_scale r (F z)) (fun z => c_scale r (F' z)).
Proof.
  intros sig0 r F F' HF a b c d Ha Hab Hcd.
  destruct (hol_box_scale_c (r, 0) F F' a b c d (HF a b c d Ha Hab Hcd)) as [K [HK [H1 H2]]].
  assert (Hext1 : forall z, c_mul (r, 0) (F z) = c_scale r (F z))
    by (intro z; destruct (F z); unfold c_mul, c_scale; cbn [fst snd]; f_equal; ring).
  assert (Hext2 : forall z, c_mul (r, 0) (F' z) = c_scale r (F' z))
    by (intro z; destruct (F' z); unfold c_mul, c_scale; cbn [fst snd]; f_equal; ring).
  exists K; split; [exact HK | split];
    [intros z Hz; rewrite <- Hext1, <- Hext2; exact (H1 z Hz)
    | intros z h Hz Hzh; rewrite <- !Hext1, <- !Hext2; exact (H2 z h Hz Hzh)].
Qed.

Lemma hol_halfplane_mul : forall sig0 F F' G G',
  is_hol_halfplane sig0 F F' -> is_hol_halfplane sig0 G G' ->
  is_hol_halfplane sig0 (fun z => c_mul (F z) (G z))
                        (fun z => c_add (c_mul (F' z) (G z)) (c_mul (F z) (G' z))).
Proof.
  intros sig0 F F' G G' HF HG a b c d Ha Hab Hcd.
  apply hol_box_mul; [apply HF | apply HG]; assumption.
Qed.

(** ========================================================================= *)
(** 3. FINITE LIST PRODUCTS & LOG-DERIVATIVE RULE                             *)
(** ========================================================================= *)

Fixpoint c_hol_prod (l : list ((C -> C) * (C -> C))) (z : C) : C :=
  match l with
  | [] => c_one
  | (F, _) :: tl => c_mul (F z) (c_hol_prod tl z)
  end.

Fixpoint c_hol_prod_deriv (l : list ((C -> C) * (C -> C))) (z : C) : C :=
  match l with
  | [] => c_zero
  | (F, F') :: tl =>
      c_add (c_mul (F' z) (c_hol_prod tl z))
            (c_mul (F z) (c_hol_prod_deriv tl z))
  end.

Lemma hol_halfplane_list_prod : forall sig0 (l : list ((C -> C) * (C -> C))),
  (forall p, In p l -> is_hol_halfplane sig0 (fst p) (snd p)) ->
  is_hol_halfplane sig0 (c_hol_prod l) (c_hol_prod_deriv l).
Proof.
  intros sig0 l. induction l as [| [F F'] tl IH]; intros Hall.
  - cbn [c_hol_prod c_hol_prod_deriv]. apply hol_halfplane_const.
  - cbn [c_hol_prod c_hol_prod_deriv].
    apply hol_halfplane_mul;
      [exact (Hall (F, F') (or_introl eq_refl)) | exact (IH (fun p Hp => Hall p (or_intror Hp)))].
Qed.

Lemma c_hol_prod_deriv_log : forall (l : list ((C -> C) * (C -> C))) (negV : ((C -> C) * (C -> C)) -> C -> C) z,
  (forall p, In p l -> snd p z = c_mul (negV p z) (fst p z)) ->
  c_hol_prod_deriv l z =
  c_mul (c_sum_l (map (fun p => negV p z) l)) (c_hol_prod l z).
Proof.
  intros l negV z. induction l as [| [F F'] tl IH]; intros Hlog.
  - cbn [c_hol_prod c_hol_prod_deriv map c_sum_l].
    unfold c_mul, c_zero, c_one; cbn [fst snd]; f_equal; ring.
  - cbn [c_hol_prod c_hol_prod_deriv map c_sum_l].
    rewrite (IH (fun p Hp => Hlog p (or_intror Hp))).
    pose proof (Hlog (F, F') (or_introl eq_refl)) as Hhd; cbn [fst snd] in Hhd.
    rewrite Hhd.
    destruct (negV (F, F') z), (F z), (c_hol_prod tl z),
             (c_sum_l (map (fun p => negV p z) tl));
      unfold c_add, c_mul; cbn [fst snd]; f_equal; ring.
Qed.

(** ========================================================================= *)
(** 4. UNIFORM WEIERSTRASS SERIES LIMIT & HORIZONTAL DIFFERENTIABILITY        *)
(** ========================================================================= *)

Lemma c_lim_le_const : forall (u : nat -> C) (L : C) (M : R),
  c_lim u L -> (forall N, c_abs (u N) <= M) -> c_abs L <= M.
Proof.
  intros u L M [Hre Him] Hbd.
  destruct (Rle_lt_dec (c_abs L) M) as [Hle | Hgt]; [exact Hle | exfalso].
  set (gap := c_abs L - M).
  destruct (Hre (gap / 3) ltac:(unfold gap; lra)) as [N1 HN1].
  destruct (Him (gap / 3) ltac:(unfold gap; lra)) as [N2 HN2].
  set (n := Nat.max N1 N2).
  pose proof (HN1 n ltac:(unfold n; lia)) as H1; pose proof (HN2 n ltac:(unfold n; lia)) as H2.
  unfold R_dist in H1, H2; cbn beta in H1, H2.
  assert (Hsub : c_abs (c_sub L (u n)) < gap).
  { eapply Rle_lt_trans; [apply c_abs_le_re_im |].
    unfold c_sub; cbn [fst snd].
    rewrite (Rabs_minus_sym (fst L)), (Rabs_minus_sym (snd L)); unfold gap in *; lra. }
  assert (Htri : c_abs L <= c_abs (u n) + c_abs (c_sub L (u n))).
  { replace L with (c_add (u n) (c_sub L (u n))) at 1
      by (destruct L, (u n); unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
    apply c_abs_triang. }
  pose proof (Hbd n); unfold gap in *; lra.
Qed.

Lemma c_sum_sub_ext : forall (f g : nat -> C) N,
  c_sub (c_sum f N) (c_sum g N) = c_sum (fun k => c_sub (f k) (g k)) N.
Proof.
  intros f g. induction N as [| k IH]; simpl.
  - unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring.
  - rewrite <- IH.
    destruct (c_sum f k), (c_sum g k), (f k), (g k);
      unfold c_add, c_sub; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_sum_mul_r : forall (f : nat -> C) w N,
  c_mul (c_sum f N) w = c_sum (fun k => c_mul (f k) w) N.
Proof.
  intros f w. induction N as [| k IH]; simpl.
  - destruct w; unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring.
  - rewrite <- IH.
    destruct (c_sum f k), (f k), w; unfold c_add, c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Theorem hol_box_series_limit :
  forall (fn fn' : nat -> C -> C) (F F' : C -> C) (M : nat -> R) (SM a b c d : R),
    (forall k, 0 <= M k) ->
    Un_cv (Rsum_nat M) SM ->
    (forall k z, in_box a b c d z -> c_abs (fn k z) <= M k /\ c_abs (fn' k z) <= M k) ->
    (forall k z h, in_box a b c d z -> in_box a b c d (c_add z h) ->
       c_abs (c_sub (c_sub (fn k (c_add z h)) (fn k z)) (c_mul (fn' k z) h)) <= M k * (c_abs h * c_abs h) /\
       c_abs (c_sub (fn' k (c_add z h)) (fn' k z)) <= M k * c_abs h) ->
    (forall z, in_box a b c d z ->
       c_lim (fun N => c_sum (fun k => fn k z) N) (F z) /\
       c_lim (fun N => c_sum (fun k => fn' k z) N) (F' z)) ->
    is_hol_box F F' a b c d.
Proof.
  intros fn fn' F F' M SM a b c d HM HSM Hbd Hder Hlim.
  assert (HSM0 : 0 <= SM).
  { destruct (Rle_lt_dec 0 SM) as [Hle | Hgt]; [exact Hle | exfalso].
    destruct (HSM (- SM / 2) ltac:(lra)) as [N HN].
    pose proof (HN N ltac:(lia)) as Hd; unfold R_dist in Hd; apply Rabs_def2 in Hd.
    assert (Hnn : forall k, 0 <= Rsum_nat M k).
    { induction k as [| k' IH]; cbn [Rsum_nat]; [lra | pose proof (HM k'); lra]. }
    pose proof (Hnn N); lra. }
  assert (Hsum_bd : forall N, Rsum_nat M N <= SM).
  { intro N. destruct (Rle_lt_dec (Rsum_nat M N) SM) as [Hle | Hgt]; [exact Hle | exfalso].
    assert (Hinc : forall m, (N <= m)%nat -> Rsum_nat M N <= Rsum_nat M m).
    { intros m Hm. induction m as [| m' IH]; [assert (N = O) by lia; subst; lra |].
      destruct (le_lt_dec N m') as [Hle' | Hgt']; [cbn [Rsum_nat]; pose proof (HM m'); specialize (IH Hle'); lra | assert (N = S m') by lia; subst; lra]. }
    destruct (HSM ((Rsum_nat M N - SM) / 2) ltac:(lra)) as [N1 HN1].
    set (m := Nat.max N N1).
    pose proof (HN1 m ltac:(unfold m; lia)) as Hd; unfold R_dist in Hd; apply Rabs_def2 in Hd.
    pose proof (Hinc m ltac:(unfold m; lia)); lra. }
  exists SM; split; [exact HSM0 | split].
  - intros z Hz. destruct (Hlim z Hz) as [HFz HF'z]. split.
    + apply (c_lim_le_const (fun N => c_sum (fun k => fn k z) N) (F z) SM HFz).
      intro N. eapply Rle_trans; [apply c_sum_triangle |].
      eapply Rle_trans; [| exact (Hsum_bd N)].
      clear -Hbd Hz. induction N as [| k IH]; cbn [Rsum_nat]; [lra | pose proof (proj1 (Hbd k z Hz)); lra].
    + apply (c_lim_le_const (fun N => c_sum (fun k => fn' k z) N) (F' z) SM HF'z).
      intro N. eapply Rle_trans; [apply c_sum_triangle |].
      eapply Rle_trans; [| exact (Hsum_bd N)].
      clear -Hbd Hz. induction N as [| k IH]; cbn [Rsum_nat]; [lra | pose proof (proj2 (Hbd k z Hz)); lra].
  - intros z h Hz Hzh.
    destruct (Hlim z Hz) as [HFz HF'z], (Hlim (c_add z h) Hzh) as [HFzh HF'zh].
    assert (Hc_mul_h : forall (u : nat -> C) Lu,
      c_lim u Lu -> c_lim (fun N => c_mul (u N) h) (c_mul Lu h)).
    { intros u Lu Hu.
      replace (c_mul Lu h) with (c_mul h Lu) by (destruct Lu, h; unfold c_mul; cbn [fst snd]; f_equal; ring).
      assert (Hext : forall N, c_mul (u N) h = c_mul h (u N))
        by (intro N; destruct (u N), h; unfold c_mul; cbn [fst snd]; f_equal; ring).
      destruct (c_lim_mul_l u h Lu Hu) as [Hre Him].
      split; intros e He; [destruct (Hre e He) as [N HN] | destruct (Him e He) as [N HN]];
        exists N; intros n Hn; rewrite Hext; exact (HN n Hn). }
    split.
    + apply (c_lim_le_const
               (fun N => c_sub (c_sub (c_sum (fun k => fn k (c_add z h)) N)
                                       (c_sum (fun k => fn k z) N))
                               (c_mul (c_sum (fun k => fn' k z) N) h))
               (c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h))
               (SM * (c_abs h * c_abs h))).
      * apply c_lim_sub; [apply c_lim_sub; assumption | apply Hc_mul_h; exact HF'z].
      * intro N. rewrite c_sum_sub_ext, c_sum_mul_r, c_sum_sub_ext.
        eapply Rle_trans; [apply c_sum_triangle |].
        eapply Rle_trans with (Rsum_nat M N * (c_abs h * c_abs h)).
        -- clear -Hder Hz Hzh. induction N as [| k IH]; cbn [Rsum_nat]; [lra |].
           pose proof (proj1 (Hder k z h Hz Hzh)); lra.
        -- apply Rmult_le_compat_r; [pose proof (c_abs_nonneg' h); nra | exact (Hsum_bd N)].
    + apply (c_lim_le_const
               (fun N => c_sub (c_sum (fun k => fn' k (c_add z h)) N)
                               (c_sum (fun k => fn' k z) N))
               (c_sub (F' (c_add z h)) (F' z))
               (SM * c_abs h)).
      * apply c_lim_sub; assumption.
      * intro N. rewrite c_sum_sub_ext.
        eapply Rle_trans; [apply c_sum_triangle |].
        eapply Rle_trans with (Rsum_nat M N * c_abs h).
        -- clear -Hder Hz Hzh. induction N as [| k IH]; cbn [Rsum_nat]; [lra |].
           pose proof (proj2 (Hder k z h Hz Hzh)); lra.
        -- apply Rmult_le_compat_r; [apply c_abs_nonneg' | exact (Hsum_bd N)].
Qed.

Theorem hol_box_horiz_deriv : forall F F' a b c d sg t,
  is_hol_box F F' a b c d ->
  a < sg -> sg < b -> c <= t <= d ->
  derivable_pt_lim (fun u => fst (F (u, t))) sg (fst (F' (sg, t))) /\
  derivable_pt_lim (fun u => snd (F (u, t))) sg (snd (F' (sg, t))).
Proof.
  intros F F' a b c d sg t [K [HK [_ Hder]]] Hlt1 Hlt2 Ht.
  set (gap := Rmin (sg - a) (b - sg)).
  assert (Hgap : 0 < gap) by (unfold gap; apply Rmin_pos; lra).
  assert (Hstep : forall eps, 0 < eps -> exists del : posreal,
    forall h : R, h <> 0 -> Rabs h < del ->
      c_abs (c_sub (c_sub (F (sg + h, t)) (F (sg, t))) (c_mul (F' (sg, t)) (h, 0))) / Rabs h < eps).
  { intros eps Heps.
    set (del := Rmin gap (eps / (2 * (K + 1)))).
    assert (Hdel : 0 < del) by (unfold del; apply Rmin_pos; [exact Hgap | apply Rdiv_lt_0_compat; lra]).
    exists (mkposreal del Hdel). intros h Hh Hhd.
    assert (Hz : in_box a b c d (sg, t)) by (unfold in_box; cbn [fst snd]; lra).
    assert (Hzh : in_box a b c d (c_add (sg, t) (h, 0))).
    { unfold in_box, c_add; cbn [fst snd].
      assert (Habs_gap : Rabs h < gap) by (eapply Rlt_le_trans; [exact Hhd | unfold del; apply Rmin_l]).
      apply Rabs_def2 in Habs_gap. unfold gap in Habs_gap.
      pose proof (Rmin_l (sg - a) (b - sg)); pose proof (Rmin_r (sg - a) (b - sg)); lra. }
    pose proof (proj1 (Hder (sg, t) (h, 0) Hz Hzh)) as Hq.
    replace (c_add (sg, t) (h, 0)) with (sg + h, t) in Hq by (unfold c_add; cbn [fst snd]; f_equal; ring).
    assert (Habs_h : c_abs (h, 0) = Rabs h).
    { unfold c_abs, c_norm2; cbn [fst snd]. rewrite Rmult_0_l, Rplus_0_r. apply sqrt_Rsqr_abs. }
    rewrite Habs_h in Hq.
    assert (Hrh0 : 0 < Rabs h) by (apply Rabs_pos_lt; exact Hh).
    apply (Rmult_lt_reg_r (Rabs h)); [exact Hrh0 |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
    eapply Rle_lt_trans; [exact Hq |].
    assert (Hhe : Rabs h < eps / (2 * (K + 1))) by (eapply Rlt_le_trans; [exact Hhd | unfold del; apply Rmin_r]).
    assert (HK_lt : K * Rabs h < eps / 2).
    { apply (Rmult_lt_reg_r (/ (K + 1))); [apply Rinv_0_lt_compat; lra |].
      eapply Rle_lt_trans with (Rabs h).
      - replace (K * Rabs h * / (K + 1)) with ((K / (K + 1)) * Rabs h) by (field; lra).
        assert (Hfrac : K / (K + 1) <= 1) by (apply (Rmult_le_reg_r (K + 1)); [lra | replace (K / (K + 1) * (K + 1)) with K by (field; lra); lra]).
        nra.
      - replace (eps / 2 * / (K + 1)) with (eps / (2 * (K + 1))) by (field; lra). exact Hhe. }
    nra. }
  split; intros eps Heps; destruct (Hstep eps Heps) as [del Hd]; exists del; intros h Hh Hhd;
    pose proof (Hd h Hh Hhd) as Hc;
    set (W := c_sub (c_sub (F (sg + h, t)) (F (sg, t))) (c_mul (F' (sg, t)) (h, 0))) in *;
    assert (Hcomp : c_abs W = Rabs (fst W) \/ True) by (right; exact I);
    destruct (c_abs_comp_le W) as [Hr Hi].
  - replace ((fst (F (sg + h, t)) - fst (F (sg, t))) / h - fst (F' (sg, t)))
      with (fst W / h) by (unfold W, c_sub, c_mul; cbn [fst snd]; field; exact Hh).
    unfold Rdiv; rewrite Rabs_mult, Rabs_inv;
      eapply Rle_lt_trans; [apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat, Rabs_pos_lt; exact Hh | exact Hr] | exact Hc].
  - replace ((snd (F (sg + h, t)) - snd (F (sg, t))) / h - snd (F' (sg, t)))
      with (snd W / h) by (unfold W, c_sub, c_mul; cbn [fst snd]; field; exact Hh).
    unfold Rdiv; rewrite Rabs_mult, Rabs_inv;
      eapply Rle_lt_trans; [apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat, Rabs_pos_lt; exact Hh | exact Hi] | exact Hc].
Qed.

Theorem hol_halfplane_horiz_deriv : forall sig0 F F' a b t,
  sig0 < a -> a <= b ->
  is_hol_halfplane sig0 F F' ->
  (forall u, a <= u <= b ->
     derivable_pt_lim (fun x => fst (F (x, t))) u (fst (F' (u, t))) /\
     derivable_pt_lim (fun x => snd (F (x, t))) u (snd (F' (u, t)))) /\
  (exists M, forall u, a <= u <= b -> - M <= fst (F (u, t))).
Proof.
  intros sig0 F F' a b t Ha Hab Hhol.
  set (a' := (sig0 + a) / 2).
  assert (Ha' : sig0 < a') by (unfold a'; lra).
  assert (Hbox : is_hol_box F F' a' (b + 1) (t - 1) (t + 1))
    by (apply Hhol; unfold a'; lra).
  split.
  - intros u Hu. apply (hol_box_horiz_deriv F F' a' (b + 1) (t - 1) (t + 1) u t Hbox); unfold a'; lra.
  - destruct Hbox as [K [HK [Hbd _]]]. exists K. intros u Hu.
    assert (Hin : in_box a' (b + 1) (t - 1) (t + 1) (u, t)) by (unfold in_box, a'; cbn [fst snd]; lra).
    pose proof (proj1 (Hbd (u, t) Hin)) as HKu.
    pose proof (proj1 (c_abs_comp_le (F (u, t)))) as Hre.
    pose proof (Rle_abs (- fst (F (u, t)))); rewrite Rabs_Ropp in *; lra.
Qed.

(** ========================================================================= *)
(** 5. QUOTIENT BY (z - w) QUADRATIC ESTIMATE FOR CAUCHY INTEGRAL FORMULA     *)
(** ========================================================================= *)

Lemma inv_shift_quad_bound : forall F F' a b c d K w r0,
  0 <= K -> 0 < r0 ->
  (forall z, in_box a b c d z -> c_abs (F z) <= K /\ c_abs (F' z) <= K) ->
  (forall z h, in_box a b c d z -> in_box a b c d (c_add z h) ->
     c_abs (c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h)) <= K * (c_abs h * c_abs h) /\
     c_abs (c_sub (F' (c_add z h)) (F' z)) <= K * c_abs h) ->
  exists K_q : R, 0 <= K_q /\
  forall z h,
    in_box a b c d z -> in_box a b c d (c_add z h) ->
    r0 <= c_abs (c_sub z w) -> r0 <= c_abs (c_sub (c_add z h) w) ->
    let G := fun u => c_mul (F u) (c_inv (c_sub u w)) in
    let G' := fun u => c_mul (c_sub (c_mul (F' u) (c_sub u w)) (F u))
                             (c_inv (c_mul (c_sub u w) (c_sub u w))) in
    c_abs (G z) <= K / r0 /\
    c_abs (c_sub (c_sub (G (c_add z h)) (G z)) (c_mul (G' z) h)) <= K_q * (c_abs h * c_abs h) /\
    c_abs (c_sub (G (c_add z h)) (G z)) <= K_q * c_abs h.
Proof.
  intros F F' a b c d K w r0 HK Hr0 Hbd Hder.
  destruct (hol_box_id a b c d) as [KB [HKB0 [HbdB _]]].
  set (Umax := KB + c_abs w + 1).
  assert (HUmax : 1 <= Umax) by (unfold Umax; pose proof (c_abs_nonneg' w); lra).
  set (K_q1 := (K * Umax * Umax + K * Umax + K) / (r0 * r0 * r0)).
  set (K_q2 := (K * Umax + K) / (r0 * r0)).
  set (K_q3 := 2 * K / r0).
  set (K_q := K_q1 + K_q2 + K_q3).
  assert (HKq1 : 0 <= K_q1).
  { unfold K_q1, Rdiv. apply Rmult_le_pos;
      [repeat apply Rplus_le_le_0_compat; repeat apply Rmult_le_pos; lra
      | left; apply Rinv_0_lt_compat; repeat apply Rmult_lt_0_compat; exact Hr0]. }
  assert (HKq2 : 0 <= K_q2).
  { unfold K_q2, Rdiv. apply Rmult_le_pos;
      [apply Rplus_le_le_0_compat; [apply Rmult_le_pos; lra | lra]
      | left; apply Rinv_0_lt_compat; apply Rmult_lt_0_compat; exact Hr0]. }
  assert (HKq3 : 0 <= K_q3).
  { unfold K_q3, Rdiv. apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; exact Hr0]. }
  assert (HKq0 : 0 <= K_q) by (unfold K_q; lra).
  exists K_q; split; [exact HKq0 |].
  intros z h Hz Hzh Hru Hruh G G'.
  assert (Hu_bd : c_abs (c_sub z w) <= Umax).
  { eapply Rle_trans; [apply c_abs_sub_triang |].
    pose proof (proj1 (HbdB z Hz)) as Hzb; unfold Umax; lra. }
  assert (Hu_nz : c_sub z w <> c_zero) by (apply c_inv_nz; lra).
  assert (Huh_nz : c_sub (c_add z h) w <> c_zero) by (apply c_inv_nz; lra).
  assert (Hinv_u : c_abs (c_inv (c_sub z w)) <= / r0).
  { rewrite c_abs_inv_eq by exact Hu_nz. apply Rinv_le_contravar; assumption. }
  assert (Hinv_uh : c_abs (c_inv (c_sub (c_add z h) w)) <= / r0).
  { rewrite c_abs_inv_eq by exact Huh_nz. apply Rinv_le_contravar; assumption. }
  destruct (Hbd z Hz) as [HFz HF'z], (Hbd (c_add z h) Hzh) as [HFzh _].
  destruct (Hder z h Hz Hzh) as [HrF _].
  assert (HGz : c_abs (G z) <= K / r0).
  { unfold G. rewrite c_abs_mul. unfold Rdiv.
    apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HFz | exact Hinv_u]. }
  assert (HGzh : c_abs (G (c_add z h)) <= K / r0).
  { unfold G. rewrite c_abs_mul. unfold Rdiv.
    apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HFzh | exact Hinv_uh]. }
  assert (Hquad1 : c_abs (c_sub (c_sub (G (c_add z h)) (G z)) (c_mul (G' z) h)) <= K_q1 * (c_abs h * c_abs h)).
  { set (u := c_sub z w).
    set (uh := c_sub (c_add z h) w).
    set (rF := c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h)).
    assert (Hu_uu : c_mul (c_mul uh u) u <> c_zero).
    { intro H0. apply (proj1 (c_mul_zero_iff _ _)) in H0. destruct H0 as [H0 | H0]; [| apply Hu_nz; exact H0].
      apply (proj1 (c_mul_zero_iff _ _)) in H0. destruct H0; contradiction. }
    assert (Halg : c_sub (c_sub (G (c_add z h)) (G z)) (c_mul (G' z) h) =
                   c_mul (c_sub (c_mul rF (c_mul u u))
                                (c_mul (c_sub (c_mul (F' z) u) (F z)) (c_mul h h)))
                         (c_inv (c_mul (c_mul uh u) u))).
    { unfold G, G', rF, uh, u.
      set (inv_u := c_inv (c_sub z w)).
      set (inv_uh := c_inv (c_sub (c_add z h) w)).
      set (inv_u2 := c_inv (c_mul (c_sub z w) (c_sub z w))).
      set (inv_uu := c_inv (c_mul (c_mul (c_sub (c_add z h) w) (c_sub z w)) (c_sub z w))).
      assert (Hc1 : c_mul (c_sub (c_add z h) w) inv_uh = c_one) by (apply c_mul_inv_cancel_l; exact Huh_nz).
      assert (Hc2 : c_mul (c_sub z w) inv_u = c_one) by (apply c_mul_inv_cancel_l; exact Hu_nz).
      assert (Hc3 : c_mul (c_mul (c_sub z w) (c_sub z w)) inv_u2 = c_one).
      { apply c_mul_inv_cancel_l. intro H0; apply (proj1 (c_mul_zero_iff _ _)) in H0; destruct H0; contradiction. }
      assert (Hc4 : c_mul (c_mul (c_mul (c_sub (c_add z h) w) (c_sub z w)) (c_sub z w)) inv_uu = c_one)
        by (apply c_mul_inv_cancel_l; exact Hu_uu).
      assert (Hinv_rel1 : inv_uh = c_mul (c_mul (c_sub z w) (c_sub z w)) inv_uu).
      { rewrite <- (c_mul_1_r inv_uh) at 1.
        rewrite <- Hc4.
        rewrite <- c_mul_assoc_p2a.
        replace (c_mul inv_uh (c_mul (c_mul (c_sub (c_add z h) w) (c_sub z w)) (c_sub z w)))
          with (c_mul (c_mul (c_sub (c_add z h) w) inv_uh) (c_mul (c_sub z w) (c_sub z w)))
          by (destruct inv_uh, (c_sub (c_add z h) w), (c_sub z w); unfold c_mul; cbn [fst snd]; f_equal; ring).
        rewrite Hc1, c_mul_1_l; reflexivity. }
      assert (Hinv_rel2 : inv_u = c_mul (c_mul (c_sub (c_add z h) w) (c_sub z w)) inv_uu).
      { rewrite <- (c_mul_1_r inv_u) at 1.
        rewrite <- Hc4.
        rewrite <- c_mul_assoc_p2a.
        replace (c_mul inv_u (c_mul (c_mul (c_sub (c_add z h) w) (c_sub z w)) (c_sub z w)))
          with (c_mul (c_mul (c_sub z w) inv_u) (c_mul (c_sub (c_add z h) w) (c_sub z w)))
          by (destruct inv_u, (c_sub (c_add z h) w), (c_sub z w); unfold c_mul; cbn [fst snd]; f_equal; ring).
        rewrite Hc2, c_mul_1_l; reflexivity. }
      assert (Hinv_rel3 : inv_u2 = c_mul (c_sub (c_add z h) w) inv_uu).
      { rewrite <- (c_mul_1_r inv_u2) at 1.
        rewrite <- Hc4.
        rewrite <- c_mul_assoc_p2a.
        replace (c_mul inv_u2 (c_mul (c_mul (c_sub (c_add z h) w) (c_sub z w)) (c_sub z w)))
          with (c_mul (c_mul (c_mul (c_sub z w) (c_sub z w)) inv_u2) (c_sub (c_add z h) w))
          by (destruct inv_u2, (c_sub (c_add z h) w), (c_sub z w); unfold c_mul; cbn [fst snd]; f_equal; ring).
        rewrite Hc3, c_mul_1_l; reflexivity. }
      rewrite Hinv_rel1, Hinv_rel2, Hinv_rel3.
      replace (c_sub (c_add z h) w) with (c_add u h)
        by (unfold u; destruct z, h, w; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
      change (c_sub z w) with u.
      replace (F (c_add z h)) with (c_add rF (c_add (F z) (c_mul (F' z) h)))
        by (unfold rF; destruct (F (c_add z h)), (F z), (F' z), h; unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring).
      rewrite <- !c_mul_assoc_p2a.
      rewrite (c_mul_assoc_p2a (c_mul (c_sub (c_mul (F' z) u) (F z)) (c_add u h)) inv_uu h).
      rewrite (c_mul_comm_p2a inv_uu h), <- c_mul_assoc_p2a.
      rewrite !c_mul_sub_distr_r. f_equal.
      destruct rF, (F z), (F' z), u, h; unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring. }
    rewrite Halg, c_abs_mul, c_abs_inv_eq by exact Hu_uu.
    rewrite !c_abs_mul.
    assert (Hden_le : / (c_abs uh * c_abs u * c_abs u) <= / (r0 * r0 * r0)).
    { apply Rinv_le_contravar; [repeat apply Rmult_lt_0_compat; exact Hr0 |].
      apply Rmult_le_compat; [left; apply Rmult_lt_0_compat; exact Hr0 | left; exact Hr0
        | apply Rmult_le_compat; [left; exact Hr0 | left; exact Hr0 | exact Hruh | exact Hru]
        | exact Hru]. }
    assert (Hnum : c_abs (c_sub (c_mul rF (c_mul u u)) (c_mul (c_sub (c_mul (F' z) u) (F z)) (c_mul h h))) <=
                   (K * Umax * Umax + K * Umax + K) * (c_abs h * c_abs h)).
    { eapply Rle_trans; [apply c_abs_sub_triang | rewrite !c_abs_mul].
      assert (Hu2 : c_abs u * c_abs u <= Umax * Umax).
      { apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact Hu_bd | exact Hu_bd]. }
      assert (Ht1 : c_abs rF * (c_abs u * c_abs u) <= K * Umax * Umax * (c_abs h * c_abs h)).
      { apply Rle_trans with ((K * (c_abs h * c_abs h)) * (Umax * Umax));
          [apply Rmult_le_compat; [apply c_abs_nonneg' | apply Rmult_le_pos; apply c_abs_nonneg' | exact HrF | exact Hu2] | right; ring]. }
      assert (Ht2 : c_abs (c_sub (c_mul (F' z) u) (F z)) <= K * Umax + K).
      { eapply Rle_trans; [apply c_abs_sub_triang | rewrite c_abs_mul].
        assert (Hu1 : c_abs (F' z) * c_abs u <= K * Umax)
          by (apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HF'z | exact Hu_bd]).
        lra. }
      assert (Ht3 : c_abs (c_sub (c_mul (F' z) u) (F z)) * (c_abs h * c_abs h) <= (K * Umax + K) * (c_abs h * c_abs h))
        by (apply Rmult_le_compat_r; [apply Rmult_le_pos; apply c_abs_nonneg' | exact Ht2]).
      lra. }
    eapply Rle_trans;
      [apply Rmult_le_compat;
        [apply c_abs_nonneg'
        | left; apply Rinv_0_lt_compat; apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [unfold uh; lra | unfold u; lra] | unfold u; lra]
        | exact Hnum | exact Hden_le] |].
    unfold K_q1, Rdiv; right; ring. }
  assert (Hquad : c_abs (c_sub (c_sub (G (c_add z h)) (G z)) (c_mul (G' z) h)) <= K_q * (c_abs h * c_abs h)).
  { eapply Rle_trans; [exact Hquad1 |]. apply Rmult_le_compat_r; [apply Rmult_le_pos; apply c_abs_nonneg' | unfold K_q; lra]. }
  repeat split; [exact HGz | exact Hquad |].
  destruct (Rle_lt_dec (c_abs h) 1) as [Hle1 | Hgt1].
  - set (r := c_sub (c_sub (G (c_add z h)) (G z)) (c_mul (G' z) h)).
    replace (c_sub (G (c_add z h)) (G z)) with (c_add r (c_mul (G' z) h))
      by (unfold r; destruct (G (c_add z h)), (G z), (G' z), h; unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring).
    eapply Rle_trans; [apply c_abs_triang | rewrite c_abs_mul].
    assert (HG'z : c_abs (G' z) <= K_q2).
    { unfold G'. rewrite c_abs_mul, c_abs_inv_eq, c_abs_mul by (intro H0; apply (proj1 (c_mul_zero_iff _ _)) in H0; destruct H0; contradiction).
      assert (Hn1 : c_abs (c_sub (c_mul (F' z) (c_sub z w)) (F z)) <= K * Umax + K).
      { eapply Rle_trans; [apply c_abs_sub_triang | rewrite c_abs_mul].
        assert (Hu1 : c_abs (F' z) * c_abs (c_sub z w) <= K * Umax)
          by (apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HF'z | exact Hu_bd]).
        lra. }
      assert (Hd1 : / (c_abs (c_sub z w) * c_abs (c_sub z w)) <= / (r0 * r0)).
      { apply Rinv_le_contravar; [apply Rmult_lt_0_compat; exact Hr0 |].
        apply Rmult_le_compat; [left; exact Hr0 | left; exact Hr0 | exact Hru | exact Hru]. }
      unfold K_q2, Rdiv; apply Rmult_le_compat; [apply c_abs_nonneg' | left; apply Rinv_0_lt_compat; apply Rmult_lt_0_compat; lra | exact Hn1 | exact Hd1]. }
    pose proof (c_abs_nonneg' h) as Hh0.
    assert (H1 : c_abs r <= K_q1 * c_abs h).
    { eapply Rle_trans; [exact Hquad1 | rewrite <- Rmult_assoc; apply Rmult_le_compat_r; [exact Hh0 |]].
      rewrite <- (Rmult_1_r K_q1) at 2. apply Rmult_le_compat_l; [exact HKq1 | exact Hle1]. }
    assert (H2 : c_abs (G' z) * c_abs h <= K_q2 * c_abs h)
      by (apply Rmult_le_compat_r; [exact Hh0 | exact HG'z]).
    assert (H12 : (K_q1 + K_q2) * c_abs h <= K_q * c_abs h)
      by (apply Rmult_le_compat_r; [exact Hh0 | unfold K_q; lra]).
    lra.
  - eapply Rle_trans; [apply c_abs_sub_triang |].
    assert (H1 : c_abs (G (c_add z h)) + c_abs (G z) <= K_q3) by (unfold K_q3, Rdiv; lra).
    assert (H2 : K_q3 <= K_q) by (unfold K_q; lra).
    apply Rle_trans with K_q3; [exact H1 |].
    rewrite <- (Rmult_1_r K_q3) at 1.
    apply Rmult_le_compat; [exact HKq3 | lra | exact H2 | lra].
Qed.
