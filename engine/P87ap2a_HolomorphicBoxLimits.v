(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap2a_HolomorphicBoxLimits.v — Uniform Weierstrass Series Limits,
    Horizontal Differentiability, and Quotient Quadratic Estimates
    (P87 composed analysis series, strictly below P108/P117).

    Zero admits, zero custom axioms, zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat List Lia Reals Lra Rseries SeqProp Ranalysis1.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P87d_EtaZeroMirror P87ao1a_FiniteComplexSums
                        P87ao2a_TwistedThetaCore P87ap2a_HolomorphicBoxBase.
Import ListNotations.

Open Scope R_scope.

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
