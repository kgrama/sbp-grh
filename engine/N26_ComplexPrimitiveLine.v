(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N26_ComplexPrimitiveLine.v — Pure 1D Complex Primitive Dirichlet Line.
 *
 *  Derives complex primitive Dirichlet phase characters, complete period-sum
 *  cancellation, uniform partial-sum bounds, and unconditional half-line
 *  Abel-ray convergence strictly from existing N-series numberlines:
 *    - [N05_ContinuousLine] & [N07_ComplexLine] (`ccx_re`, `ccx_im`, `ccx_mul_div_recip_continuous`)
 *    - [N09_RadialDecayLine] (`radial_decay`, `Rsum_nat`)
 *    - [N12_QuadraticLine] (`qleg` real 2-torsion slice)
 *    - [N13_SignedCFLine] (`sdiv_z`, `srem_z`, `kuttaka_ext_iter`, Kuttaka halving & Bezout mirror)
 *    - [N15_VonMangoldtLine] (`Rsum_l`, `Rsum_l_app`, `Rsum_l_perm_eq`)
 *    - [N19_ResidueModLine] (`res_red`, `res_eq`, `res_unit`, `res_unit_cancel`, `res_box`)
 *    - [N25_LogDerivRayLine] (`abel_ray_converges_of_partial_decay`, `ray_linear_ode_no_zero_from_endpoint`)
 *
 *  Pure 1D N-series layer: ZERO P* imports, zero [vm_compute], zero [Admitted],
 *  zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp.
From SBP Require Import N05_ContinuousLine N07_ComplexLine N09_RadialDecayLine
                        N12_QuadraticLine N13_SignedCFLine N13a_KuttakaSolverLine
                        N15_VonMangoldtLine N19_ResidueModLine N25_LogDerivRayLine.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. UNIT-CIRCLE COMPLEX PHASE CHARACTERS ON N07 + N19                      *)
(** ========================================================================= *)

Lemma ccx_unit_re : forall th : R, ccx_re 0 1 0 th = cos th.
Proof.
  intros th. unfold ccx_re, cval_exp.
  replace ((0 - 0) / 1) with 0 by field. rewrite exp_0. ring.
Qed.

Lemma ccx_unit_im : forall th : R, ccx_im 0 1 0 th = sin th.
Proof.
  intros th. unfold ccx_im, cval_exp.
  replace ((0 - 0) / 1) with 0 by field. rewrite exp_0. ring.
Qed.

Lemma res_unit_neg_1 : forall q : Z, res_unit q (-1)%Z.
Proof.
  intros q. unfold res_unit. rewrite <- Z.gcd_abs_l. simpl. apply Z.gcd_1_l.
Qed.

Lemma res_unit_mod_iff : forall q n : Z,
  (0 < q)%Z -> (res_unit q (res_red q n) <-> res_unit q n).
Proof.
  intros q n Hq. unfold res_unit, res_red.
  rewrite Z.gcd_mod by lia. rewrite Z.gcd_comm. reflexivity.
Qed.

Lemma res_unit_mul_iff : forall q a b : Z,
  res_unit q a -> (res_unit q (a * b)%Z <-> res_unit q b).
Proof.
  intros q a b Ha. split; [| apply (res_unit_mul q a b Ha)].
  intros Hab. unfold res_unit in *.
  apply Z.divide_antisym_nonneg; [apply Z.gcd_nonneg | lia | | apply Z.divide_1_l].
  rewrite <- Hab. apply Z.gcd_greatest.
  - apply Z.divide_mul_r, Z.gcd_divide_l.
  - apply Z.gcd_divide_r.
Qed.

Definition phase_char_re (q : Z) (phi : Z -> R) (n : Z) : R :=
  if Z.eqb (Z.gcd n q) 1%Z then ccx_re 0 1 0 (phi n) else 0.

Definition phase_char_im (q : Z) (phi : Z -> R) (n : Z) : R :=
  if Z.eqb (Z.gcd n q) 1%Z then ccx_im 0 1 0 (phi n) else 0.

Lemma phase_char_abs_le_1 : forall q phi n,
  Rabs (phase_char_re q phi n) <= 1 /\ Rabs (phase_char_im q phi n) <= 1.
Proof.
  intros q phi n. unfold phase_char_re, phase_char_im.
  rewrite ccx_unit_re, ccx_unit_im.
  destruct (Z.eqb (Z.gcd n q) 1%Z).
  - pose proof (COS_bound (phi n)). pose proof (SIN_bound (phi n)).
    split; apply Rabs_le; lra.
  - rewrite Rabs_R0; lra.
Qed.

Definition is_phase_dirichlet_char (q : Z) (phi : Z -> R) : Prop :=
  (0 < q)%Z /\
  (forall n, res_unit q n ->
     ccx_re 0 1 0 (phi (res_red q n)) = ccx_re 0 1 0 (phi n) /\
     ccx_im 0 1 0 (phi (res_red q n)) = ccx_im 0 1 0 (phi n)) /\
  (forall a b, res_unit q a -> res_unit q b ->
     ccx_re 0 1 0 (phi (a * b)%Z) = ccx_re 0 1 0 (phi a + phi b) /\
     ccx_im 0 1 0 (phi (a * b)%Z) = ccx_im 0 1 0 (phi a + phi b)) /\
  (ccx_re 0 1 0 (phi 1%Z) = 1 /\ ccx_im 0 1 0 (phi 1%Z) = 0).

Definition is_nonprincipal_phase_char (q : Z) (phi : Z -> R) : Prop :=
  is_phase_dirichlet_char q phi /\
  exists a, res_unit q a /\ (ccx_re 0 1 0 (phi a) <> 1 \/ ccx_im 0 1 0 (phi a) <> 0).

Definition is_primitive_phase_char (q : Z) (phi : Z -> R) : Prop :=
  is_phase_dirichlet_char q phi /\
  forall d, (0 < d)%Z -> (d < q)%Z -> (d | q)%Z ->
    exists a, res_unit q a /\ res_eq d a 1%Z /\
      (ccx_re 0 1 0 (phi a) <> 1 \/ ccx_im 0 1 0 (phi a) <> 0).

Theorem primitive_gt1_is_nonprincipal : forall q phi,
  (1 < q)%Z -> is_primitive_phase_char q phi -> is_nonprincipal_phase_char q phi.
Proof.
  intros q phi Hq [Hc Hprim]. split; [exact Hc |].
  destruct (Hprim 1%Z ltac:(lia) Hq (Z.divide_1_l q)) as [a [Ha [_ Hne]]].
  exists a; split; assumption.
Qed.

Lemma phase_char_res_red : forall q phi,
  is_phase_dirichlet_char q phi ->
  forall n, phase_char_re q phi (res_red q n) = phase_char_re q phi n /\
            phase_char_im q phi (res_red q n) = phase_char_im q phi n.
Proof.
  intros q phi [Hq [Hred _]] n. unfold phase_char_re, phase_char_im.
  destruct (Z.eqb_spec (Z.gcd n q) 1%Z) as [Hu | Hnu].
  - pose proof (proj2 (res_unit_mod_iff q n Hq) Hu) as Hur.
    unfold res_unit in Hur. apply Z.eqb_eq in Hur. rewrite Hur.
    exact (Hred n Hu).
  - destruct (Z.eqb_spec (Z.gcd (res_red q n) q) 1%Z) as [Hur | _]; [| split; reflexivity].
    exfalso; apply Hnu, (proj1 (res_unit_mod_iff q n Hq)); exact Hur.
Qed.

Lemma phase_char_per : forall q phi,
  is_phase_dirichlet_char q phi ->
  forall n, phase_char_re q phi (n + q)%Z = phase_char_re q phi n /\
            phase_char_im q phi (n + q)%Z = phase_char_im q phi n.
Proof.
  intros q phi Hc n. pose proof (proj1 Hc) as Hq.
  destruct (phase_char_res_red q phi Hc (n + q)%Z) as [Hr1 Hi1].
  destruct (phase_char_res_red q phi Hc n) as [Hr2 Hi2].
  rewrite <- Hr1, <- Hi1, <- Hr2, <- Hi2.
  unfold res_red. replace (n + q)%Z with (n + 1 * q)%Z by ring.
  rewrite Z.mod_add by lia. split; reflexivity.
Qed.

(** Multiplicativity directly via N07's `ccx_mul_div_recip_continuous`. *)
Lemma phase_char_mul_eq : forall q phi,
  is_phase_dirichlet_char q phi ->
  forall a r, res_unit q a ->
    phase_char_re q phi (a * r)%Z =
      phase_char_re q phi a * phase_char_re q phi r -
      phase_char_im q phi a * phase_char_im q phi r /\
    phase_char_im q phi (a * r)%Z =
      phase_char_re q phi a * phase_char_im q phi r +
      phase_char_im q phi a * phase_char_re q phi r.
Proof.
  intros q phi [Hq [_ [Hmul _]]] a r Ha.
  unfold phase_char_re, phase_char_im.
  pose proof (Ha : Z.gcd a q = 1%Z) as Ha_eq.
  apply Z.eqb_eq in Ha_eq. rewrite Ha_eq.
  destruct (Z.eqb_spec (Z.gcd r q) 1%Z) as [Hr | Hnr].
  - pose proof (res_unit_mul q a r Ha Hr) as Har.
    unfold res_unit in Har. apply Z.eqb_eq in Har. rewrite Har.
    destruct (Hmul a r Ha Hr) as [Hre Him]. rewrite Hre, Him.
    destruct (ccx_mul_div_recip_continuous 0 1 ltac:(lra) 0 (phi a) 0 (phi r)) as [Cm [Cp _]].
    unfold cline_add in Cm, Cp. replace (0 + 0 - 0) with 0 in Cm, Cp by ring.
    split; [exact Cm | exact Cp].
  - destruct (Z.eqb_spec (Z.gcd (a * r)%Z q) 1%Z) as [Har | _].
    + exfalso; apply Hnr, (proj1 (res_unit_mul_iff q a r Ha)); exact Har.
    + split; ring.
Qed.

Theorem phase_char_conj_is_primitive : forall q phi,
  is_primitive_phase_char q phi ->
  is_primitive_phase_char q (fun n => - phi n).
Proof.
  intros q phi [[Hq [Hred [Hmul [H1r H1i]]]] Hprim]. split.
  - split; [exact Hq | split; [| split]].
    + intros n Hn. rewrite !ccx_unit_re, !ccx_unit_im, !cos_neg, !sin_neg.
      destruct (Hred n Hn) as [Hr Hi]. rewrite !ccx_unit_re in Hr. rewrite !ccx_unit_im in Hi.
      rewrite Hr, Hi. split; reflexivity.
    + intros a b Ha Hb. rewrite !ccx_unit_re, !ccx_unit_im.
      replace (- (phi a + phi b)) with (- phi a + - phi b) by ring.
      rewrite !cos_neg, !sin_neg.
      destruct (Hmul a b Ha Hb) as [Hr Hi]. rewrite !ccx_unit_re in Hr. rewrite !ccx_unit_im in Hi.
      rewrite Hr, Hi, !cos_plus, !sin_plus, !cos_neg, !sin_neg. split; ring.
    + rewrite !ccx_unit_re, !ccx_unit_im, !cos_neg, !sin_neg.
      rewrite ccx_unit_re in H1r. rewrite ccx_unit_im in H1i. rewrite H1r, H1i. split; ring.
  - intros d Hd1 Hd2 Hdiv.
    destruct (Hprim d Hd1 Hd2 Hdiv) as [a [Ha [Heq Hne]]].
    exists a. split; [exact Ha | split; [exact Heq |]].
    rewrite !ccx_unit_re, !ccx_unit_im, cos_neg, sin_neg.
    rewrite ?ccx_unit_re, ?ccx_unit_im in Hne.
    destruct Hne as [Hrc | Hsc]; [left; exact Hrc | right; lra].
Qed.

(** ========================================================================= *)
(** 2. REAL QUADRATIC SLICE (N12) & NON-REAL PRIMITIVE WITNESS (q = 5)        *)
(** ========================================================================= *)

Definition qleg_phase (p n : Z) : R :=
  if Z.eqb (qleg p n) 1%Z then 0 else PI.

Lemma qleg_unit_eval : forall p n,
  Z.prime p -> (2 < p)%Z -> res_unit p n ->
  ccx_re 0 1 0 (qleg_phase p n) = IZR (qleg p n) /\
  ccx_im 0 1 0 (qleg_phase p n) = 0.
Proof.
  intros p n Hp Hp2 Hn.
  assert (Hn0 : (n mod p <> 0)%Z).
  { intros H0. apply Z.mod_divide in H0; [| lia].
    assert (Hpdiv : (p | Z.gcd n p)%Z) by (apply Z.gcd_greatest; [exact H0 | apply Z.divide_refl]).
    unfold res_unit in Hn. rewrite Hn in Hpdiv. destruct Hpdiv as [k Hk].
    assert (Hk3 : (k <= -1 \/ k = 0 \/ 1 <= k)%Z) by lia; destruct Hk3 as [|[|]]; nia. }
  unfold qleg_phase. rewrite !ccx_unit_re, !ccx_unit_im.
  pose proof (qleg_range p n) as [Hr | [Hr | Hr]].
  - rewrite Hr. simpl. rewrite cos_PI, sin_PI. split; reflexivity.
  - exfalso. unfold qleg in Hr.
    destruct (Z.eqb_spec (n mod p) 0); [contradiction |].
    destruct (euler_dichotomy p n Hp Hp2 Hn0) as [H1 | Hm1].
    + rewrite H1, Z.eqb_refl in Hr. discriminate.
    + rewrite Hm1 in Hr. destruct (Z.eqb_spec (p - 1)%Z 1%Z); [lia |].
      rewrite Z.eqb_refl in Hr. discriminate.
  - rewrite Hr. simpl. rewrite cos_0, sin_0. split; reflexivity.
Qed.

Theorem qleg_phase_embeds_char : forall p,
  Z.prime p -> (2 < p)%Z -> is_phase_dirichlet_char p (qleg_phase p).
Proof.
  intros p Hp Hp2. split; [lia | split; [| split]].
  - intros n Hn.
    destruct (qleg_unit_eval p (res_red p n) Hp Hp2 (proj2 (res_unit_mod_iff p n ltac:(lia)) Hn)) as [Hr1 Hi1].
    destruct (qleg_unit_eval p n Hp Hp2 Hn) as [Hr2 Hi2].
    unfold res_red in *. rewrite qleg_mod in Hr1 by lia.
    rewrite Hr1, Hi1, Hr2, Hi2. split; reflexivity.
  - intros a b Ha Hb.
    destruct (qleg_unit_eval p (a * b)%Z Hp Hp2 (res_unit_mul p a b Ha Hb)) as [Habr Habi].
    destruct (qleg_unit_eval p a Hp Hp2 Ha) as [Har Hai].
    destruct (qleg_unit_eval p b Hp Hp2 Hb) as [Hbr Hbi].
    rewrite Habr, Habi, qleg_mul, mult_IZR by assumption.
    destruct (ccx_mul_div_recip_continuous 0 1 ltac:(lra) 0 (qleg_phase p a) 0 (qleg_phase p b)) as [Cm [Cp _]].
    unfold cline_add in Cm, Cp. replace (0 + 0 - 0) with 0 in Cm, Cp by ring.
    rewrite Cm, Cp, Har, Hai, Hbr, Hbi. split; ring.
  - destruct (qleg_unit_eval p 1%Z Hp Hp2 (res_unit_one p ltac:(lia))) as [Hr Hi].
    rewrite Hr, Hi, qleg_1 by lia. split; reflexivity.
Qed.

Theorem qleg_3mod4_is_primitive_phase_char : forall p,
  Z.prime p -> (2 < p)%Z -> (p mod 4 = 3)%Z ->
  is_primitive_phase_char p (qleg_phase p).
Proof.
  intros p Hp Hp2 Hp4. split; [apply qleg_phase_embeds_char; assumption |].
  intros d Hd1 Hdp Hddiv.
  assert (Hd_eq1 : d = 1%Z).
  { destruct (Z.eq_dec d 1%Z) as [-> | Hne1]; [reflexivity |].
    exfalso. destruct Hp as [_ Hrel]. exact (Hrel d ltac:(lia) Hddiv). }
  subst d. exists (-1)%Z. split; [apply res_unit_neg_1 | split].
  - unfold res_eq, res_red. reflexivity.
  - destruct (qleg_unit_eval p (-1)%Z Hp Hp2 (res_unit_neg_1 p)) as [Hr _].
    rewrite Hr, qleg_neg_one by assumption.
    assert (Hodd : Z.even ((p - 1) / 2) = false).
    { pose proof (Z.div_mod p 4 ltac:(lia)) as Hdm. rewrite Hp4 in Hdm.
      replace ((p - 1) / 2)%Z with (2 * (p / 4) + 1)%Z by (apply Z.div_unique_exact; lia).
      rewrite Z.even_add, Z.even_mul. reflexivity. }
    rewrite Hodd. left. simpl; lra.
Qed.

(** Explicit non-real complex primitive character witness modulo 5. *)
Definition chi5_phase (n : Z) : R :=
  match (n mod 5)%Z with
  | 2%Z => PI / 2
  | 3%Z => - (PI / 2)
  | 4%Z => PI
  | _   => 0
  end.

Lemma mod5_cases : forall n : Z,
  (n mod 5 = 0 \/ n mod 5 = 1 \/ n mod 5 = 2 \/ n mod 5 = 3 \/ n mod 5 = 4)%Z.
Proof. intros n. pose proof (Z.mod_pos_bound n 5 ltac:(lia)). lia. Qed.

Lemma chi5_eval : forall n,
  ccx_re 0 1 0 (chi5_phase n) =
    (match (n mod 5)%Z with 2%Z => 0 | 3%Z => 0 | 4%Z => -1 | _ => 1 end) /\
  ccx_im 0 1 0 (chi5_phase n) =
    (match (n mod 5)%Z with 2%Z => 1 | 3%Z => -1 | _ => 0 end).
Proof.
  intros n. rewrite !ccx_unit_re, !ccx_unit_im. unfold chi5_phase.
  destruct (mod5_cases n) as [->|[->|[->|[->| ->]]]];
    rewrite ?cos_neg, ?sin_neg, ?cos_0, ?sin_0, ?cos_PI2, ?sin_PI2, ?cos_PI, ?sin_PI;
    split; reflexivity || ring.
Qed.

Theorem chi5_is_primitive_phase_char : is_primitive_phase_char 5%Z chi5_phase.
Proof.
  split.
  - split; [lia | split; [| split]].
    + intros n _. unfold chi5_phase, res_red. rewrite Z.mod_mod by lia. split; reflexivity.
    + intros a b Ha Hb.
      destruct (ccx_mul_div_recip_continuous 0 1 ltac:(lra) 0 (chi5_phase a) 0 (chi5_phase b)) as [Cm [Cp _]].
      unfold cline_add in Cm, Cp. replace (0 + 0 - 0) with 0 in Cm, Cp by ring.
      rewrite Cm, Cp.
      destruct (chi5_eval (a * b)%Z) as [Har Hai].
      destruct (chi5_eval a) as [Ha1 Ha2].
      destruct (chi5_eval b) as [Hb1 Hb2].
      rewrite Har, Hai, Ha1, Ha2, Hb1, Hb2, Z.mul_mod by lia.
      unfold res_unit in Ha, Hb. rewrite Z.gcd_comm, <- Z.gcd_mod in Ha, Hb by lia.
      destruct (mod5_cases a) as [E1|[E1|[E1|[E1|E1]]]]; rewrite E1 in *; try discriminate;
      destruct (mod5_cases b) as [E2|[E2|[E2|[E2|E2]]]]; rewrite E2 in *; try discriminate;
      split; simpl; ring.
    + destruct (chi5_eval 1%Z) as [Hr Hi]. rewrite Hr, Hi. split; reflexivity.
  - intros d Hd1 Hd5 [k Hk].
    assert (Hd_eq : d = 1%Z).
    { assert (Hcs : (d = 1 \/ d = 2 \/ d = 3 \/ d = 4)%Z) by lia.
      destruct Hcs as [->|[->|[->| ->]]]; [reflexivity | lia | lia | lia]. }
    subst d. exists 2%Z. split; [unfold res_unit; reflexivity | split].
    + unfold res_eq, res_red. reflexivity.
    + right. destruct (chi5_eval 2%Z) as [_ Hi]. simpl in Hi. rewrite Hi. lra.
Qed.

Lemma chi5_nonreal : phase_char_im 5%Z chi5_phase 2%Z = 1.
Proof. unfold phase_char_im. destruct (chi5_eval 2%Z) as [_ Hi]. simpl. exact Hi. Qed.

(** ========================================================================= *)
(** 3. PERIOD SUM VANISHING & PARTIAL-SUM BOUND (N19.res_box + N15.Rsum_l)    *)
(** ========================================================================= *)

Lemma Rsum_l_add_ext : forall {A : Type} (f g : A -> R) l,
  Rsum_l (map (fun x => f x + g x) l) = Rsum_l (map f l) + Rsum_l (map g l).
Proof. intros A f g; induction l as [| x xs IH]; simpl; [ring | rewrite IH; ring]. Qed.

Lemma Rsum_l_sub_ext : forall {A : Type} (f g : A -> R) l,
  Rsum_l (map (fun x => f x - g x) l) = Rsum_l (map f l) - Rsum_l (map g l).
Proof. intros A f g; induction l as [| x xs IH]; simpl; [ring | rewrite IH; ring]. Qed.

Lemma Rsum_l_scale_ext : forall {A : Type} (c : R) (f : A -> R) l,
  Rsum_l (map (fun x => c * f x) l) = c * Rsum_l (map f l).
Proof. intros A c f; induction l as [| x xs IH]; simpl; [ring | rewrite IH; ring]. Qed.

(** Constructive Kuttaka modular inversion via [N13a_KuttakaSolverLine]. *)
Definition kuttaka_unit_inv (q a : Z) : Z :=
  kuttaka_mod_inv q a.

Theorem kuttaka_unit_inv_spec : forall q a,
  (0 < q)%Z -> res_unit q a ->
  res_eq q (a * kuttaka_unit_inv q a)%Z 1%Z.
Proof.
  intros q a Hq Ha.
  unfold kuttaka_unit_inv, res_eq, res_red.
  apply kuttaka_mod_inv_spec; [exact Hq | exact Ha].
Qed.

Lemma res_box_mul_unit_spec : forall q a,
  (0 < q)%Z -> res_unit q a ->
  NoDup (map (fun r => res_red q (a * r)%Z) (res_box q)) /\
  (forall r, In r (map (fun r => res_red q (a * r)%Z) (res_box q)) <-> In r (res_box q)).
Proof.
  intros q a Hq Ha.
  split.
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
    pose proof (res_unit_cancel q a (Z.of_nat nx) (Z.of_nat ny) Hq Ha Heq) as Hxy.
    unfold res_eq, res_red in Hxy. rewrite !Z.mod_small in Hxy by lia. exact Hxy.
  - intros r; split.
    + intros Hin. apply in_map_iff in Hin. destruct Hin as [x [<- _]].
      apply res_red_in_box; exact Hq.
    + intros Hin.
      assert (Hr_sm : res_red q r = r).
      { unfold res_box in Hin. apply in_map_iff in Hin.
        destruct Hin as [nr [<- Hnr]]; apply in_seq in Hnr.
        unfold res_red. apply Z.mod_small. lia. }
      apply in_map_iff. exists (res_red q (kuttaka_unit_inv q a * r)%Z).
      split; [| apply res_red_in_box; exact Hq].
      pose proof (kuttaka_unit_inv_spec q a Hq Ha) as Hinv.
      unfold res_eq, res_red in *.
      rewrite Z.mul_mod_idemp_r by lia.
      replace (a * (kuttaka_unit_inv q a * r))%Z with ((a * kuttaka_unit_inv q a) * r)%Z by ring.
      rewrite Z.mul_mod, Hinv, <- Z.mul_mod, Z.mul_1_l by lia. exact Hr_sm.
Qed.

Theorem nonprincipal_phase_period_sum_zero : forall q phi,
  is_nonprincipal_phase_char q phi ->
  Rsum_l (map (phase_char_re q phi) (res_box q)) = 0 /\
  Rsum_l (map (phase_char_im q phi) (res_box q)) = 0.
Proof.
  intros q phi [Hc [a [Ha Hne]]].
  pose proof (proj1 Hc) as Hq.
  set (box_mul := map (fun r => res_red q (a * r)%Z) (res_box q)).
  destruct (res_box_mul_unit_spec q a Hq Ha) as [Hnd_mul Hiff_mul].
  assert (Hperm_iff : forall r, In r (res_box q) <-> In r box_mul) by (intro r; symmetry; apply Hiff_mul).
  pose proof (Rsum_l_perm_eq (phase_char_re q phi) (res_box q) box_mul (res_box_NoDup q) Hnd_mul Hperm_iff) as Hpr.
  pose proof (Rsum_l_perm_eq (phase_char_im q phi) (res_box q) box_mul (res_box_NoDup q) Hnd_mul Hperm_iff) as Hpi.
  set (Sr := Rsum_l (map (phase_char_re q phi) (res_box q))) in *.
  set (Si := Rsum_l (map (phase_char_im q phi) (res_box q))) in *.
  set (ca := phase_char_re q phi a).
  set (sa := phase_char_im q phi a).
  assert (Hre_eq : Sr = ca * Sr - sa * Si).
  { rewrite Hpr at 1. unfold box_mul. rewrite map_map.
    transitivity (Rsum_l (map (fun r => ca * phase_char_re q phi r - sa * phase_char_im q phi r) (res_box q))).
    - f_equal. apply map_ext. intros r.
      rewrite (proj1 (phase_char_res_red q phi Hc (a * r)%Z)).
      exact (proj1 (phase_char_mul_eq q phi Hc a r Ha)).
    - rewrite Rsum_l_sub_ext, !Rsum_l_scale_ext. unfold Sr, Si. reflexivity. }
  assert (Him_eq : Si = ca * Si + sa * Sr).
  { rewrite Hpi at 1. unfold box_mul. rewrite map_map.
    transitivity (Rsum_l (map (fun r => ca * phase_char_im q phi r + sa * phase_char_re q phi r) (res_box q))).
    - f_equal. apply map_ext. intros r.
      rewrite (proj2 (phase_char_res_red q phi Hc (a * r)%Z)).
      exact (proj2 (phase_char_mul_eq q phi Hc a r Ha)).
    - rewrite Rsum_l_add_ext, !Rsum_l_scale_ext. unfold Sr, Si. reflexivity. }
  assert (Hnz : 0 < (ca - 1) * (ca - 1) + sa * sa).
  { assert (Hca : ca = ccx_re 0 1 0 (phi a))
      by (unfold ca, phase_char_re; rewrite (proj2 (Z.eqb_eq _ _) Ha); reflexivity).
    assert (Hsa : sa = ccx_im 0 1 0 (phi a))
      by (unfold sa, phase_char_im; rewrite (proj2 (Z.eqb_eq _ _) Ha); reflexivity).
    rewrite Hca, Hsa.
    set (dx := ccx_re 0 1 0 (phi a) - 1). set (dy := ccx_im 0 1 0 (phi a)).
    destruct Hne as [Hrc | Hsc].
    - assert (Hdx : dx <> 0) by (unfold dx; lra).
      destruct (Rtotal_order dx 0) as [? | [? | ?]]; [nra | contradiction | nra].
    - destruct (Rtotal_order dy 0) as [? | [? | ?]]; [nra | contradiction | nra]. }
  assert (Hsq : ((ca - 1) * (ca - 1) + sa * sa) * (Sr * Sr + Si * Si) = 0).
  { replace (((ca - 1) * (ca - 1) + sa * sa) * (Sr * Sr + Si * Si))
      with (((ca - 1) * Sr - sa * Si) * ((ca - 1) * Sr - sa * Si) +
            ((ca - 1) * Si + sa * Sr) * ((ca - 1) * Si + sa * Sr)) by ring.
    assert (H1 : (ca - 1) * Sr - sa * Si = 0) by lra.
    assert (H2 : (ca - 1) * Si + sa * Sr = 0) by lra.
    rewrite H1, H2. ring. }
  assert (Hss : Sr * Sr + Si * Si = 0) by nra.
  split; nra.
Qed.

Lemma Rsum_l_seq0_eq_Rsum_nat : forall f n,
  Rsum_l (map f (seq 0 n)) = Rsum_nat f n.
Proof.
  intros f. induction n as [| k IH]; [reflexivity |].
  rewrite seq_S, map_app, Rsum_l_app, IH. cbn [map Rsum_l Rsum_nat Nat.add]. ring.
Qed.

Lemma Rsum_nat_add : forall f m n,
  Rsum_nat f (m + n)%nat = Rsum_nat f m + Rsum_nat (fun k => f (m + k)%nat) n.
Proof.
  intros f m. induction n as [| k IH]; [rewrite Nat.add_0_r; simpl; ring |].
  replace (m + S k)%nat with (S (m + k))%nat by lia. cbn [Rsum_nat]; rewrite IH; ring.
Qed.

Lemma Rsum_nat_shift_periodic_zero : forall (g : nat -> R) (P : nat),
  (forall k, g (k + P)%nat = g k) -> Rsum_nat g P = 0 ->
  forall m, Rsum_nat (fun k => g (m + k)%nat) P = 0.
Proof.
  intros g P Hper H0 m. induction m as [| m' IH].
  - rewrite <- H0. clear. induction P as [| k IHk]; [reflexivity | cbn [Rsum_nat]; rewrite IHk; reflexivity].
  - destruct P as [| P']; [simpl; reflexivity |].
    assert (Hshift : forall h n, Rsum_nat h (S n) = h 0%nat + Rsum_nat (fun j => h (S j)) n).
    { intros h; induction n as [| n' IHn]; [simpl; ring |].
      change (Rsum_nat h (S (S n'))) with (Rsum_nat h (S n') + h (S n')).
      change (Rsum_nat (fun j => h (S j)) (S n')) with (Rsum_nat (fun j => h (S j)) n' + h (S n')).
      lra. }
    assert (Hmid : Rsum_nat (fun k => g (S m' + k)%nat) (S P') =
                   Rsum_nat (fun k => g (m' + k)%nat) (S P') - g m' + g (m' + S P')%nat).
    { rewrite (Hshift (fun k => g (m' + k)%nat) P'), Nat.add_0_r.
      cbn [Rsum_nat].
      replace (Rsum_nat (fun k => g (S m' + k)%nat) P') with (Rsum_nat (fun j => g (m' + S j)%nat) P')
        by (clear; induction P' as [| j IHj]; [reflexivity | cbn [Rsum_nat]; rewrite IHj; f_equal; f_equal; lia]).
      replace (S m' + P')%nat with (m' + S P')%nat by lia. lra. }
    rewrite Hmid, Hper, IH. ring.
Qed.

Lemma Rsum_nat_kuttaka_half_bound : forall (g : nat -> R) (q : Z) (qn : nat),
  (1 < q)%Z ->
  qn = Z.to_nat q ->
  (forall k, g (k + qn)%nat = g k) ->
  Rsum_nat g qn = 0 ->
  (forall k, Rabs (g k) <= 1) ->
  forall N : nat,
    Rabs (Rsum_nat g N) <= IZR (Z.abs (srem_z (Z.of_nat N) q)) /\
    Rabs (Rsum_nat g N) <= IZR q / 2.
Proof.
  intros g q qn Hq Hqn Hper H0 Hbd N.
  assert (Hqn_eq : Z.of_nat qn = q) by lia.
  assert (Hqn_pos : (0 < qn)%nat) by lia.
  assert (Hmul_zero : forall d, Rsum_nat g (d * qn)%nat = 0).
  { induction d as [| d' IHd]; [reflexivity |].
    replace (S d' * qn)%nat with (d' * qn + qn)%nat by lia.
    rewrite Rsum_nat_add, IHd, Rsum_nat_shift_periodic_zero by assumption. ring. }
  assert (Hper_mul : forall d k, g (d * qn + k)%nat = g k).
  { induction d as [| d' IHd]; intros k; [reflexivity |].
    replace (S d' * qn + k)%nat with (d' * qn + k + qn)%nat by lia.
    rewrite Hper. apply IHd. }
  assert (Hmod_eq : Rsum_nat g N = Rsum_nat g (N mod qn)%nat).
  { pose proof (Nat.div_mod N qn ltac:(lia)) as Hdm.
    rewrite Hdm at 1. replace (qn * (N / qn) + N mod qn)%nat with ((N / qn) * qn + N mod qn)%nat by lia.
    rewrite Rsum_nat_add, Hmul_zero, Rplus_0_l.
    clear - Hper_mul. induction (N mod qn)%nat as [| m IHm]; [reflexivity |].
    cbn [Rsum_nat]. rewrite IHm, Hper_mul. reflexivity. }
  assert (Hlen_bound : forall (h : nat -> R) m,
    (forall k, Rabs (h k) <= 1) -> Rabs (Rsum_nat h m) <= INR m).
  { intros h m Hh. induction m as [| m' IHm]; cbn [Rsum_nat].
    - rewrite Rabs_R0; cbn [INR]; lra.
    - apply Rle_trans with (Rabs (Rsum_nat h m') + Rabs (h m')); [apply Rabs_triang |].
      pose proof (Hh m'). rewrite S_INR. lra. }
  pose proof (sdiv_srem_z_eq (Z.of_nat N) q) as Hsdiv_eq.
  pose proof (srem_z_abs_half (Z.of_nat N) q ltac:(lia)) as Hhalf.
  rewrite (Z.abs_eq q ltac:(lia)) in Hhalf.
  set (r := srem_z (Z.of_nat N) q) in *.
  set (qv := sdiv_z (Z.of_nat N) q) in *.
  assert (Hmod_Z : (Z.of_nat (N mod qn) = Z.of_nat N mod q)%Z)
    by (rewrite Nat2Z.inj_mod, Hqn_eq; reflexivity).
  assert (Hrem_abs : Rabs (Rsum_nat g N) <= IZR (Z.abs r)).
  { rewrite Hmod_eq.
    destruct (Z.le_gt_cases 0%Z r) as [Hr_nn | Hr_neg].
    - assert (Hr_rng : (0 <= r < q)%Z) by lia.
      assert (Hm_eq : (Z.of_nat (N mod qn) = r)%Z).
      { rewrite Hmod_Z, Hsdiv_eq, Z.add_comm, Z.mod_add, Z.mod_small by lia; reflexivity. }
      eapply Rle_trans; [apply Hlen_bound; exact Hbd |].
      rewrite INR_IZR_INZ, Hm_eq, Z.abs_eq by exact Hr_nn. lra.
    - assert (Hqr_rng : (0 <= q + r < q)%Z) by lia.
      assert (Hm_eq : (Z.of_nat (N mod qn) = q + r)%Z).
      { rewrite Hmod_Z. replace (Z.of_nat N) with ((q + r) + (qv - 1) * q)%Z by (rewrite Hsdiv_eq; ring).
        rewrite Z.mod_add, Z.mod_small by lia; reflexivity. }
      assert (Hm_le : (N mod qn <= qn)%nat) by (pose proof (Nat.mod_upper_bound N qn ltac:(lia)); lia).
      assert (Hcomp : Rsum_nat g (N mod qn)%nat +
                      Rsum_nat (fun k => g ((N mod qn) + k)%nat) (qn - N mod qn)%nat = Rsum_nat g qn).
      { rewrite <- Rsum_nat_add. f_equal. lia. }
      rewrite H0 in Hcomp.
      replace (Rsum_nat g (N mod qn)%nat)
        with (- Rsum_nat (fun k => g ((N mod qn) + k)%nat) (qn - N mod qn)%nat) by lra.
      rewrite Rabs_Ropp.
      eapply Rle_trans; [apply Hlen_bound; intros k; apply Hbd |].
      rewrite INR_IZR_INZ.
      replace (Z.of_nat (qn - N mod qn)) with (Z.abs r) by lia. lra. }
  split; [exact Hrem_abs |].
  assert (Hhalf_R : IZR (Z.abs r) <= IZR q / 2).
  { apply IZR_le in Hhalf. rewrite mult_IZR in Hhalf. lra. }
  lra.
Qed.

Theorem nonprincipal_phase_partial_bounded : forall q phi,
  (1 < q)%Z ->
  is_nonprincipal_phase_char q phi ->
  forall N : nat,
    Rabs (Rsum_nat (fun k => phase_char_re q phi (Z.of_nat (S k))) N) <=
      IZR (Z.abs (srem_z (Z.of_nat N) q)) /\
    Rabs (Rsum_nat (fun k => phase_char_im q phi (Z.of_nat (S k))) N) <=
      IZR (Z.abs (srem_z (Z.of_nat N) q)) /\
    Rabs (Rsum_nat (fun k => phase_char_re q phi (Z.of_nat (S k))) N) <= IZR q / 2 /\
    Rabs (Rsum_nat (fun k => phase_char_im q phi (Z.of_nat (S k))) N) <= IZR q / 2.
Proof.
  intros q phi Hq Hnp N.
  destruct Hnp as [Hc Hex].
  destruct (nonprincipal_phase_period_sum_zero q phi (conj Hc Hex)) as [Hsum_re Hsum_im].
  unfold res_box in Hsum_re, Hsum_im. rewrite !map_map in Hsum_re, Hsum_im.
  set (qn := Z.to_nat q).
  assert (Hqn_eq : Z.of_nat qn = q) by (unfold qn; lia).
  rewrite Rsum_l_seq0_eq_Rsum_nat in Hsum_re, Hsum_im.
  set (rf := fun k => phase_char_re q phi (Z.of_nat (S k))).
  set (ri := fun k => phase_char_im q phi (Z.of_nat (S k))).
  assert (Hper_f : forall k, rf (k + qn)%nat = rf k).
  { intros k. unfold rf. replace (Z.of_nat (S (k + qn))) with (Z.of_nat (S k) + q)%Z by lia.
    exact (proj1 (phase_char_per q phi Hc (Z.of_nat (S k)))). }
  assert (Hper_i : forall k, ri (k + qn)%nat = ri k).
  { intros k. unfold ri. replace (Z.of_nat (S (k + qn))) with (Z.of_nat (S k) + q)%Z by lia.
    exact (proj2 (phase_char_per q phi Hc (Z.of_nat (S k)))). }
  assert (Hblock0_f : Rsum_nat rf qn = 0).
  { assert (Hp0 : forall k, phase_char_re q phi (Z.of_nat (k + qn)%nat) = phase_char_re q phi (Z.of_nat k)).
    { intros k. rewrite Nat2Z.inj_add, Hqn_eq. exact (proj1 (phase_char_per q phi Hc (Z.of_nat k))). }
    pose proof (Rsum_nat_shift_periodic_zero _ qn Hp0 Hsum_re 1%nat) as Hsh.
    rewrite <- Hsh. clear. induction qn as [| j IH]; [reflexivity | cbn [Rsum_nat]; rewrite IH; unfold rf; reflexivity]. }
  assert (Hblock0_i : Rsum_nat ri qn = 0).
  { assert (Hp0 : forall k, phase_char_im q phi (Z.of_nat (k + qn)%nat) = phase_char_im q phi (Z.of_nat k)).
    { intros k. rewrite Nat2Z.inj_add, Hqn_eq. exact (proj2 (phase_char_per q phi Hc (Z.of_nat k))). }
    pose proof (Rsum_nat_shift_periodic_zero _ qn Hp0 Hsum_im 1%nat) as Hsh.
    rewrite <- Hsh. clear. induction qn as [| j IH]; [reflexivity | cbn [Rsum_nat]; rewrite IH; unfold ri; reflexivity]. }
  destruct (Rsum_nat_kuttaka_half_bound rf q qn Hq eq_refl Hper_f Hblock0_f
              (fun k => proj1 (phase_char_abs_le_1 q phi (Z.of_nat (S k)))) N) as [Hr1 Hr2].
  destruct (Rsum_nat_kuttaka_half_bound ri q qn Hq eq_refl Hper_i Hblock0_i
              (fun k => proj2 (phase_char_abs_le_1 q phi (Z.of_nat (S k)))) N) as [Hi1 Hi2].
  repeat split; assumption.
Qed.

(** ========================================================================= *)
(** 4. DIRECT N25 ABEL-RAY INSTANTIATION & ZERO-AXIOM HOOK CONTRACT           *)
(** ========================================================================= *)

Theorem primitive_phase_abel_ray_re_pos : forall q phi sg,
  (1 < q)%Z ->
  is_primitive_phase_char q phi ->
  0 < sg ->
  exists Lr Li S_p : R,
    Un_cv (Rsum_nat (fun k => phase_char_re q phi (Z.of_nat (S k)) * radial_decay sg k)) Lr /\
    Un_cv (Rsum_nat (fun k => phase_char_im q phi (Z.of_nat (S k)) * radial_decay sg k)) Li /\
    Un_cv (Rsum_nat (radial_decay (1 + sg))) S_p /\
    Rabs Lr <= (IZR q / 2) * sg * S_p /\
    Rabs Li <= (IZR q / 2) * sg * S_p.
Proof.
  intros q phi sg Hq Hprim Hsg.
  pose proof (primitive_gt1_is_nonprincipal q phi Hq Hprim) as Hnp.
  assert (Hq_nn : 0 <= IZR q / 2) by (pose proof (IZR_le 0 q ltac:(lia)); simpl in *; lra).
  assert (Hbd_re : forall N, (1 <= N)%nat ->
    Rabs (Rsum_nat (fun k => phase_char_re q phi (Z.of_nat (S k))) N) <= (IZR q / 2) * exp (0 * ln (INR N))).
  { intros N _. rewrite Rmult_0_l, exp_0, Rmult_1_r.
    exact (proj1 (proj2 (proj2 (nonprincipal_phase_partial_bounded q phi Hq Hnp N)))). }
  assert (Hbd_im : forall N, (1 <= N)%nat ->
    Rabs (Rsum_nat (fun k => phase_char_im q phi (Z.of_nat (S k))) N) <= (IZR q / 2) * exp (0 * ln (INR N))).
  { intros N _. rewrite Rmult_0_l, exp_0, Rmult_1_r.
    exact (proj2 (proj2 (proj2 (nonprincipal_phase_partial_bounded q phi Hq Hnp N)))). }
  destruct (abel_ray_converges_of_partial_decay _ (IZR q / 2) 0 sg Hq_nn Hsg Hsg Hbd_re)
    as [Lr [Sp1 [HLr [HSp1 Hler]]]].
  destruct (abel_ray_converges_of_partial_decay _ (IZR q / 2) 0 sg Hq_nn Hsg Hsg Hbd_im)
    as [Li [Sp2 [HLi [HSp2 Hlei]]]].
  replace (1 + sg - 0) with (1 + sg) in HSp1, HSp2 by ring.
  assert (Heq_sp : Sp1 = Sp2) by (eapply UL_sequence; [exact HSp1 | exact HSp2]).
  subst Sp2. exists Lr, Li, Sp1. repeat split; assumption.
Qed.

Record N26_ComplexPrimitiveHookContract (q : Z) (phi : Z -> R) : Prop :=
  mk_N26_hook {
    hook_phase_char_mul_per :
      (forall n, phase_char_re q phi (res_red q n) = phase_char_re q phi n /\
                 phase_char_im q phi (res_red q n) = phase_char_im q phi n) /\
      (forall a r, res_unit q a ->
        phase_char_re q phi (a * r)%Z =
          phase_char_re q phi a * phase_char_re q phi r -
          phase_char_im q phi a * phase_char_im q phi r);
    hook_period_sum_kuttaka_bounded :
      (Rsum_l (map (phase_char_re q phi) (res_box q)) = 0 /\
       Rsum_l (map (phase_char_im q phi) (res_box q)) = 0) /\
      (forall N : nat,
        Rabs (Rsum_nat (fun k => phase_char_re q phi (Z.of_nat (S k))) N) <= IZR q / 2 /\
        Rabs (Rsum_nat (fun k => phase_char_im q phi (Z.of_nat (S k))) N) <= IZR q / 2);
    hook_abel_ray_re_pos :
      forall sg, 0 < sg ->
        exists Lr Li S_p : R,
          Un_cv (Rsum_nat (fun k => phase_char_re q phi (Z.of_nat (S k)) * radial_decay sg k)) Lr /\
          Un_cv (Rsum_nat (fun k => phase_char_im q phi (Z.of_nat (S k)) * radial_decay sg k)) Li /\
          Un_cv (Rsum_nat (radial_decay (1 + sg))) S_p /\
          Rabs Lr <= (IZR q / 2) * sg * S_p /\
          Rabs Li <= (IZR q / 2) * sg * S_p;
    hook_ray_ode_zero_barrier :
      forall Lr Li Lr' Li' Vr Vi a b M,
        a <= b ->
        0 < ray_norm2 Lr Li b ->
        (forall u, a <= u <= b -> derivable_pt_lim Lr u (Lr' u) /\ derivable_pt_lim Li u (Li' u)) ->
        (forall u, a <= u <= b -> Lr' u = - (Vr u * Lr u - Vi u * Li u) /\
                                  Li' u = - (Vr u * Li u + Vi u * Lr u)) ->
        (forall u, a <= u <= b -> - M <= Vr u) ->
        forall u, a <= u <= b ->
          0 < ray_norm2 Lr Li b * exp (- 2 * M * (b - u)) /\
          ray_norm2 Lr Li b * exp (- 2 * M * (b - u)) <= ray_norm2 Lr Li u /\
          (Lr u <> 0 \/ Li u <> 0)
  }.

Theorem N26_hook_contract_inhabited : forall q phi,
  (1 < q)%Z ->
  is_primitive_phase_char q phi ->
  N26_ComplexPrimitiveHookContract q phi.
Proof.
  intros q phi Hq Hprim.
  pose proof (proj1 Hprim) as Hchar.
  pose proof (primitive_gt1_is_nonprincipal q phi Hq Hprim) as Hnp.
  refine (mk_N26_hook q phi _ _ _ _).
  - split; [apply phase_char_res_red; exact Hchar | intros a r Ha; exact (proj1 (phase_char_mul_eq q phi Hchar a r Ha))].
  - split; [apply nonprincipal_phase_period_sum_zero; exact Hnp |].
    intros N. destruct (nonprincipal_phase_partial_bounded q phi Hq Hnp N) as [_ [_ [Hr Hi]]]. split; assumption.
  - intros sg Hsg. apply (primitive_phase_abel_ray_re_pos q phi sg Hq Hprim Hsg).
  - intros Lr Li Lr' Li' Vr Vi a b M Hab Hb Hder Hode HV u Hu.
    eapply ray_linear_ode_no_zero_from_endpoint; eassumption.
Qed.

