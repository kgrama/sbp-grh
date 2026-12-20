(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ao1a_FiniteComplexSums.v — Finite Complex Sums, Character Parity,
    Euler Totient Positivity & Character Orthogonality on Z/qZ
    (P87 composed analysis series, strictly below P108/P117).

    Provides foundational finite-sum and primitive-character algebra:
      - [phase_char_c], [e_q], [c_sum_l], [euler_totient], [gauss_sum], [tau_chi]
      - [primitive_char_neg1_dichotomy] & [phase_char_c_neg]
      - [euler_totient_pos] & [e_q_box_sum]

    Zero admits, zero custom axioms, zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra.
From SBP Require Import N05_ContinuousLine N13a_KuttakaSolverLine
                        N15_VonMangoldtLine N19_ResidueModLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet P87d_EtaZeroMirror.
Import ListNotations.

Open Scope R_scope.

Definition phase_char_c (q : Z) (phi : Z -> R) (n : Z) : C :=
  (phase_char_re q phi n, phase_char_im q phi n).

Definition e_q (q m : Z) : C :=
  (cos (2 * PI * IZR m / IZR q), sin (2 * PI * IZR m / IZR q)).

Fixpoint c_sum_l (l : list C) : C :=
  match l with
  | [] => c_zero
  | x :: xs => c_add x (c_sum_l xs)
  end.

Definition euler_totient (q : Z) : nat :=
  length (filter (fun a => Z.eqb (Z.gcd a q) 1%Z) (res_box q)).

Definition gauss_sum (q : Z) (phi : Z -> R) (k : Z) : C :=
  c_sum_l (map (fun a => c_mul (phase_char_c q phi a) (e_q q (k * a))) (res_box q)).

Definition tau_chi (q : Z) (phi : Z -> R) : C :=
  gauss_sum q phi 1%Z.

Lemma phase_char_c_red : forall q phi,
  is_phase_dirichlet_char q phi ->
  forall n, phase_char_c q phi (res_red q n) = phase_char_c q phi n.
Proof.
  intros q phi Hc n. unfold phase_char_c.
  destruct (phase_char_res_red q phi Hc n) as [Hr Hi].
  rewrite Hr, Hi. reflexivity.
Qed.

Lemma phase_char_c_one : forall q phi,
  is_phase_dirichlet_char q phi ->
  phase_char_c q phi 1%Z = c_one.
Proof.
  intros q phi [_ [_ [_ [H1r H1i]]]].
  unfold phase_char_c, phase_char_re, phase_char_im, c_one.
  rewrite Z.gcd_1_l, Z.eqb_refl, H1r, H1i. reflexivity.
Qed.

Lemma phase_char_c_mul : forall q phi,
  is_phase_dirichlet_char q phi ->
  forall a r, res_unit q a ->
    phase_char_c q phi (a * r)%Z = c_mul (phase_char_c q phi a) (phase_char_c q phi r).
Proof.
  intros q phi Hc a r Ha. unfold phase_char_c.
  destruct (phase_char_mul_eq q phi Hc a r Ha) as [Hr Hi].
  rewrite Hr, Hi. unfold c_mul; cbn [fst snd]; reflexivity.
Qed.

Lemma phase_char_c_norm2_unit : forall q phi a,
  res_unit q a -> c_norm2 (phase_char_c q phi a) = 1.
Proof.
  intros q phi a Ha. unfold phase_char_c, phase_char_re, phase_char_im.
  rewrite (proj2 (Z.eqb_eq _ _) Ha), !ccx_unit_re, !ccx_unit_im.
  unfold c_norm2; cbn [fst snd].
  pose proof (sin2_cos2 (phi a)) as Hsc; unfold Rsqr in Hsc; lra.
Qed.

Lemma phase_char_c_nonunit_zero : forall q phi k,
  Z.gcd k q <> 1%Z -> phase_char_c q phi k = c_zero.
Proof.
  intros q phi k Hnu. unfold phase_char_c, phase_char_re, phase_char_im.
  rewrite (proj2 (Z.eqb_neq _ _) Hnu); reflexivity.
Qed.

Lemma phase_char_c_conj : forall q phi a,
  phase_char_c q (fun n => - phi n) a = c_conj (phase_char_c q phi a).
Proof.
  intros q phi a. unfold phase_char_c, phase_char_re, phase_char_im, c_conj; cbn [fst snd].
  destruct (Z.eqb (Z.gcd a q) 1%Z).
  - rewrite !ccx_unit_re, !ccx_unit_im, cos_neg, sin_neg; reflexivity.
  - f_equal; ring.
Qed.

Theorem primitive_char_neg1_dichotomy : forall q phi,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  phase_char_im q phi (- 1)%Z = 0 /\
  (phase_char_re q phi (- 1)%Z = 1 \/ phase_char_re q phi (- 1)%Z = - 1).
Proof.
  intros q phi Hq [Hc _].
  pose proof (phase_char_c_mul q phi Hc (- 1)%Z (- 1)%Z (res_unit_neg_1 q)) as Hmul.
  replace ((- 1 * - 1)%Z) with 1%Z in Hmul by ring.
  rewrite (phase_char_c_one q phi Hc) in Hmul.
  unfold phase_char_c, c_mul, c_one in Hmul.
  injection Hmul as Hre Him.
  set (x := phase_char_re q phi (- 1)%Z) in *.
  set (y := phase_char_im q phi (- 1)%Z) in *.
  pose proof (phase_char_c_norm2_unit q phi (- 1)%Z (res_unit_neg_1 q)) as Hn.
  unfold phase_char_c, c_norm2 in Hn; cbn [fst snd] in Hn.
  fold x y in Hn.
  assert (Hx2 : x * x - y * y + (x * x + y * y) = 2 * (x * x)) by ring.
  rewrite <- Hre, Hn in Hx2.
  assert (Hx_eq : x * x = 1) by lra.
  assert (Hy0 : y = 0) by nra.
  split; [exact Hy0 |].
  assert (Hfac : (x - 1) * (x + 1) = 0) by lra.
  destruct (Rmult_integral _ _ Hfac); [left; lra | right; lra].
Qed.

Theorem phase_char_c_neg : forall q phi,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  forall n, phase_char_c q phi (- n)%Z = c_scale (phase_char_re q phi (- 1)%Z) (phase_char_c q phi n).
Proof.
  intros q phi Hq Hprim n.
  destruct (primitive_char_neg1_dichotomy q phi Hq Hprim) as [Him _].
  destruct Hprim as [Hc _].
  replace (- n)%Z with ((- 1 * n)%Z) by ring.
  rewrite (phase_char_c_mul q phi Hc (- 1)%Z n (res_unit_neg_1 q)).
  unfold phase_char_c at 1, c_mul, c_scale; cbn [fst snd].
  rewrite Him. unfold phase_char_c; f_equal; ring.
Qed.

Lemma euler_totient_pos : forall q,
  (1 < q)%Z -> (1 <= euler_totient q)%nat.
Proof.
  intros q Hq. unfold euler_totient.
  assert (Hin : In 1%Z (filter (fun a => Z.eqb (Z.gcd a q) 1%Z) (res_box q))).
  { apply filter_In. split.
    - unfold res_box. apply in_map_iff. exists 1%nat. split; [reflexivity | apply in_seq; lia].
    - apply Z.eqb_eq, Z.gcd_1_l. }
  destruct (filter (fun a => Z.eqb (Z.gcd a q) 1%Z) (res_box q)) eqn:Ef; [inversion Hin | simpl; lia].
Qed.

Lemma cos_sin_period_nat : forall x (n : nat),
  cos (x + INR n * (2 * PI)) = cos x /\ sin (x + INR n * (2 * PI)) = sin x.
Proof.
  intros x. induction n as [| k [IHc IHs]].
  - cbn [INR]. rewrite Rmult_0_l, Rplus_0_r; split; reflexivity.
  - rewrite S_INR.
    replace (x + (INR k + 1) * (2 * PI)) with ((x + INR k * (2 * PI)) + (PI + PI)) by ring.
    assert (Hc2p : cos (PI + PI) = 1) by (rewrite cos_plus, cos_PI, sin_PI; ring).
    assert (Hs2p : sin (PI + PI) = 0) by (rewrite sin_plus, cos_PI, sin_PI; ring).
    split; [rewrite cos_plus, Hc2p, Hs2p, IHc, IHs; ring | rewrite sin_plus, Hc2p, Hs2p, IHc, IHs; ring].
Qed.

Lemma cos_sin_period_Z : forall x (z : Z),
  cos (x + IZR z * (2 * PI)) = cos x /\ sin (x + IZR z * (2 * PI)) = sin x.
Proof.
  intros x z.
  destruct (Z.le_gt_cases 0%Z z) as [Hz | Hz].
  - rewrite <- (Z2Nat.id z Hz), <- INR_IZR_INZ. apply cos_sin_period_nat.
  - set (n := Z.to_nat (- z)).
    assert (Hz_eq : z = (- Z.of_nat n)%Z) by (unfold n; lia).
    rewrite Hz_eq, opp_IZR, <- INR_IZR_INZ.
    destruct (cos_sin_period_nat (x + - INR n * (2 * PI)) n) as [Hc Hs].
    replace (x + - INR n * (2 * PI) + INR n * (2 * PI)) with x in Hc, Hs by ring.
    split; symmetry; assumption.
Qed.

Lemma e_q_mod : forall q m,
  (0 < q)%Z -> e_q q (m mod q) = e_q q m.
Proof.
  intros q m Hq. unfold e_q.
  pose proof (Z.div_mod m q ltac:(lia)) as Hdm.
  assert (HqR : IZR q <> 0) by (apply not_0_IZR; lia).
  assert (Harg : 2 * PI * IZR m / IZR q = 2 * PI * IZR (m mod q) / IZR q + IZR (m / q) * (2 * PI)).
  { rewrite Hdm at 1. rewrite plus_IZR, mult_IZR. field; exact HqR. }
  rewrite Harg.
  destruct (cos_sin_period_Z (2 * PI * IZR (m mod q) / IZR q) (m / q)) as [Hc Hs].
  rewrite Hc, Hs; reflexivity.
Qed.

Lemma e_q_add : forall q a b,
  (0 < q)%Z -> e_q q (a + b) = c_mul (e_q q a) (e_q q b).
Proof.
  intros q a b Hq. unfold e_q, c_mul; cbn [fst snd].
  assert (HqR : IZR q <> 0) by (apply not_0_IZR; lia).
  rewrite plus_IZR.
  replace (2 * PI * (IZR a + IZR b) / IZR q)
    with (2 * PI * IZR a / IZR q + 2 * PI * IZR b / IZR q) by (field; exact HqR).
  rewrite cos_plus, sin_plus; f_equal; ring.
Qed.

Lemma e_q_neg : forall q m, e_q q (- m) = c_conj (e_q q m).
Proof.
  intros q m. unfold e_q, c_conj; cbn [fst snd].
  rewrite opp_IZR.
  replace (2 * PI * - IZR m / IZR q) with (- (2 * PI * IZR m / IZR q)) by (unfold Rdiv; ring).
  rewrite cos_neg, sin_neg; reflexivity.
Qed.

Lemma e_q_0 : forall q, e_q q 0%Z = c_one.
Proof.
  intros q. unfold e_q, c_one.
  replace (2 * PI * IZR 0 / IZR q) with 0 by (simpl; unfold Rdiv; ring).
  rewrite cos_0, sin_0; reflexivity.
Qed.

Lemma c_sum_l_components : forall l,
  c_sum_l l = (Rsum_l (map fst l), Rsum_l (map snd l)).
Proof.
  induction l as [| [x y] xs IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma c_sum_l_perm_eq : forall (f : Z -> C) l1 l2,
  NoDup l1 -> NoDup l2 -> (forall z, In z l1 <-> In z l2) ->
  c_sum_l (map f l1) = c_sum_l (map f l2).
Proof.
  intros f l1 l2 Hnd1 Hnd2 Hiff.
  rewrite !c_sum_l_components, !map_map.
  f_equal; apply Rsum_l_perm_eq; assumption.
Qed.

Lemma c_sum_l_scale_mul : forall w (l : list C),
  c_mul w (c_sum_l l) = c_sum_l (map (c_mul w) l).
Proof.
  intros [w1 w2]. induction l as [| [x y] xs IH]; simpl.
  - unfold c_mul, c_zero; simpl; f_equal; ring.
  - rewrite <- IH. unfold c_mul, c_add; simpl; f_equal; ring.
Qed.

Lemma c_sum_l_add_ext : forall {A : Type} (f g : A -> C) l,
  c_sum_l (map (fun x => c_add (f x) (g x)) l) =
  c_add (c_sum_l (map f l)) (c_sum_l (map g l)).
Proof.
  intros A f g. induction l as [| x xs IH]; simpl.
  - unfold c_add, c_zero; simpl; f_equal; ring.
  - rewrite IH. destruct (f x), (g x), (c_sum_l (map f xs)), (c_sum_l (map g xs));
      unfold c_add; simpl; f_equal; ring.
Qed.

Lemma e_q_nonzero_of_mod_nz : forall q k,
  (0 < q)%Z -> (k mod q <> 0)%Z -> e_q q k <> c_one.
Proof.
  intros q k Hq Hk Heq.
  rewrite <- e_q_mod in Heq by exact Hq.
  pose proof (Z.mod_pos_bound k q Hq) as [Hlo Hhi].
  assert (Hpos_m : (1 <= k mod q)%Z) by lia.
  pose proof (IZR_le 1 (k mod q) Hpos_m) as Hr1.
  pose proof (IZR_lt (k mod q) q ltac:(lia)) as Hrq.
  assert (Hq_pos : 0 < IZR q) by (exact (IZR_lt 0 q Hq)).
  set (ang := 2 * PI * IZR (k mod q) / IZR q).
  assert (Hang_lo : 0 < ang) by (unfold ang; pose proof PI_RGT_0; apply Rdiv_lt_0_compat; nra).
  assert (Hang_hi : ang < 2 * PI).
  { unfold ang. apply Rmult_lt_reg_r with (IZR q); [exact Hq_pos |].
    replace (2 * PI * IZR (k mod q) / IZR q * IZR q) with (2 * PI * IZR (k mod q)) by (field; lra).
    pose proof PI_RGT_0; nra. }
  unfold e_q, c_one in Heq; fold ang in Heq.
  injection Heq as Hcos Hsin.
  destruct (Rtotal_order ang PI) as [Hlt | [Heqpi | Hgt]].
  - pose proof (sin_gt_0 ang Hang_lo Hlt); lra.
  - rewrite Heqpi, cos_PI in Hcos; lra.
  - assert (Hs_pi : 0 < sin (ang - PI)) by (apply sin_gt_0; lra).
    assert (Hs : sin ang = - sin (ang - PI)).
    { replace ang with ((ang - PI) + PI) at 1 by ring.
      rewrite sin_plus, cos_PI, sin_PI; ring. }
    lra.
Qed.

Lemma res_box_shift_1_perm : forall q,
  (0 < q)%Z ->
  NoDup (map (fun a => res_red q (a + 1)%Z) (res_box q)) /\
  (forall r, In r (map (fun a => res_red q (a + 1)%Z) (res_box q)) <-> In r (res_box q)).
Proof.
  intros q Hq. split.
  - assert (Hnd_map : forall (f : Z -> Z) l, NoDup l ->
      (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup (map f l)).
    { intros f l Hnd Hinj. induction l as [| x xs IH]; [constructor |].
      inversion Hnd as [| ? ? Hnot Hndxs]; subst.
      simpl. constructor; [| apply IH; [exact Hndxs | intros ? ? H1 H2; apply Hinj; right; assumption]].
      intros Hin. apply in_map_iff in Hin. destruct Hin as [y [Hy Hiny]].
      assert (x = y) by (apply Hinj; [left; reflexivity | right; exact Hiny | symmetry; exact Hy]).
      subst; contradiction. }
    apply Hnd_map; [apply res_box_NoDup |].
    intros x y Hx Hy Heq.
    unfold res_box in Hx, Hy.
    apply in_map_iff in Hx; destruct Hx as [nx [<- Hnx]]; apply in_seq in Hnx.
    apply in_map_iff in Hy; destruct Hy as [ny [<- Hny]]; apply in_seq in Hny.
    unfold res_red in Heq.
    assert (Hz : ((Z.of_nat nx + 1 - (Z.of_nat ny + 1)) mod q = 0)%Z).
    { rewrite Zminus_mod, Heq, Z.sub_diag; reflexivity. }
    replace (Z.of_nat nx + 1 - (Z.of_nat ny + 1))%Z with (Z.of_nat nx - Z.of_nat ny)%Z in Hz by ring.
    apply Z.mod_divide in Hz; [| lia].
    destruct Hz as [k Hk].
    assert (Hk0 : k = 0%Z) by nia. lia.
  - intros r; split.
    + intros Hin. apply in_map_iff in Hin. destruct Hin as [a [<- _]].
      apply res_red_in_box; exact Hq.
    + intros Hin.
      assert (Hr_rng : (0 <= r < q)%Z).
      { unfold res_box in Hin; apply in_map_iff in Hin; destruct Hin as [nr [<- Hnr]]; apply in_seq in Hnr; lia. }
      apply in_map_iff. exists (res_red q (r - 1)%Z).
      split; [| apply res_red_in_box; exact Hq].
      unfold res_red. rewrite Z.add_mod_idemp_l by lia.
      replace (r - 1 + 1)%Z with r by ring. apply Z.mod_small; exact Hr_rng.
Qed.

Lemma e_q_box_sum : forall q k,
  (0 < q)%Z ->
  c_sum_l (map (fun a => e_q q (k * a)) (res_box q)) =
  if Z.eqb (k mod q) 0%Z then (IZR q, 0) else c_zero.
Proof.
  intros q k Hq.
  destruct (Z.eqb_spec (k mod q) 0%Z) as [Hk0 | Hknz].
  - transitivity (c_sum_l (map (fun _ => c_one) (res_box q))).
    + f_equal; apply map_ext; intros a.
      rewrite <- e_q_mod by exact Hq.
      rewrite Z.mul_mod, Hk0, Z.mul_0_l, Z.mod_0_l by lia.
      exact (e_q_0 q).
    + unfold res_box; rewrite map_map.
      assert (Hsum_1 : forall n s : nat, c_sum_l (map (fun _ : nat => c_one) (seq s n)) = (INR n, 0)).
      { clear. induction n as [| m IH]; intros s; [reflexivity |].
        cbn [seq map c_sum_l]; rewrite (IH (S s)), S_INR; unfold c_add, c_one; cbn [fst snd]; f_equal; ring. }
      rewrite Hsum_1, INR_IZR_INZ, Z2Nat.id by lia; reflexivity.
  - set (S := c_sum_l (map (fun a => e_q q (k * a)) (res_box q))).
    assert (Hfix : c_mul (e_q q k) S = S).
    { unfold S at 1. rewrite c_sum_l_scale_mul, map_map.
      destruct (res_box_shift_1_perm q Hq) as [Hnd Hiff].
      assert (Hperm :
        c_sum_l (map (fun x => c_mul (e_q q k) (e_q q (k * x))) (res_box q)) =
        c_sum_l (map (fun a => e_q q (k * a)) (map (fun a => res_red q (a + 1)%Z) (res_box q)))).
      { transitivity (c_sum_l (map (fun x => e_q q (k * (x + 1))) (res_box q))).
        - f_equal; apply map_ext; intros a. rewrite <- e_q_add by exact Hq; f_equal; ring.
        - rewrite map_map. f_equal; apply map_ext; intros a.
          rewrite <- e_q_mod by exact Hq; symmetry; rewrite <- e_q_mod by exact Hq.
          f_equal; unfold res_red; rewrite Z.mul_mod_idemp_r by lia; reflexivity. }
      rewrite Hperm.
      symmetry; exact (c_sum_l_perm_eq (fun a => e_q q (k * a)) (res_box q)
                         (map (fun a => res_red q (a + 1)%Z) (res_box q))
                         (res_box_NoDup q) Hnd (fun r => iff_sym (Hiff r))). }
    assert (Hmul0 : c_mul (c_sub (e_q q k) c_one) S = c_zero).
    { replace (c_mul (c_sub (e_q q k) c_one) S)
        with (c_sub (c_mul (e_q q k) S) S)
        by (destruct (e_q q k), S; unfold c_mul, c_sub, c_one; simpl; f_equal; ring).
      rewrite Hfix. destruct S; unfold c_sub, c_zero; simpl; f_equal; ring. }
    apply c_mul_zero_iff in Hmul0.
    destruct Hmul0 as [Hsub0 | HS0]; [| exact HS0].
    exfalso; apply (e_q_nonzero_of_mod_nz q k Hq Hknz).
    destruct (e_q q k) as [ex ey]; unfold c_sub, c_one, c_zero in Hsub0; simpl in Hsub0;
      inversion Hsub0; unfold c_one; f_equal; lra.
Qed.
