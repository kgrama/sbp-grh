(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap2a_HolomorphicBoxBase.v — Complex Arithmetic Helpers, Box
    Holomorphicity Closure Laws, and Finite List Product Log-Derivative
    (P87 composed analysis series, strictly below P108/P117).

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
