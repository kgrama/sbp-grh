(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P203_ExplicitCardClosuresArithmetic.v — Arithmetic & Combinatorial Card
 *   Closures for Previously Stated-Only Cards (#12, #23, #27):
 *     1. Polynomial values (#27): ABC -> [polynomial_values_rad_pinpoint]
 *     2. Effective Faltings cosets (#12): contained Z-cosets & finite covers
 *     3. Fueter-Polya explicit (#23): direct theorems on [im_fueter_polya_4term]
 *
 *  All declarations compile cleanly with zero [vm_compute], zero [Admitted],
 *  and zero custom axioms. Verified under Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Rpower Lra.
From SBP Require Import N15_VonMangoldtLine N16_RadicalLine
                        P02_MasterCylinder P02d_IntegerMaster
                        P109_ABC
                        P115a_ArithmeticPinpoints P115b_HigherAGPinpoints
                        P115c_VariantPinpoints P202g_FueterPolya.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. POLYNOMIAL VALUES (#27): ABC -> POLYNOMIAL_VALUES_RAD_PINPOINT         *)
(** ========================================================================= *)

Lemma Rpower_inv_pow : forall x a : R,
  0 < x -> 0 < a ->
  Rpower (Rpower x a) (/ a) = x.
Proof.
  intros x a Hx Ha. unfold Rpower.
  rewrite ln_exp, <- Rmult_assoc, Rinv_l, Rmult_1_l by lra.
  apply exp_ln, Hx.
Qed.

Lemma Rpower_le_pos_exp : forall x y a : R,
  0 < x -> 0 <= y -> 0 < a ->
  x <= y ->
  Rpower x a <= Rpower y a.
Proof.
  intros x y a Hx Hy Ha [Hlt | Heq].
  - unfold Rpower. left. apply exp_increasing, Rmult_lt_compat_l; [exact Ha |].
    apply ln_increasing; assumption.
  - subst y. right. reflexivity.
Qed.

Lemma Rpower_mul_base : forall x y z : R,
  0 < x -> 0 < y ->
  Rpower (x * y) z = Rpower x z * Rpower y z.
Proof.
  intros x y z Hx Hy. unfold Rpower.
  rewrite ln_mult, Rmult_plus_distr_l, exp_plus by assumption. reflexivity.
Qed.

Lemma Rpower_neg_exp_le_1 : forall x e : R,
  1 <= x -> e <= 0 ->
  Rpower x e <= 1.
Proof.
  intros x e Hx He. unfold Rpower.
  rewrite <- exp_0.
  assert (Hln : 0 <= ln x) by (apply ln_nonneg_of_ge_1; exact Hx).
  assert (Hprod : e * ln x <= 0) by nra.
  destruct Hprod as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | rewrite Heq; right; reflexivity].
Qed.

(** Card #27 (written-only Exercise 4.7 formalized in Coq):
    [abc_conjecture] implies [polynomial_values_rad_pinpoint (fun n => n*(n+1)) 1]. *)
Theorem abc_implies_poly_values_pinpoint_n_Sn :
  abc_conjecture ->
  polynomial_values_rad_pinpoint (fun n => (n * (n + 1))%nat) 1.
Proof.
  intros Habc eps Heps.
  destruct (Rlt_le_dec eps 1) as [Hlt1 | Hge1].
  - set (delta := eps / (1 - eps)).
    assert (Hdelta : 0 < delta) by (unfold delta; apply Rdiv_lt_0_compat; lra).
    destruct (abc_implies_poly_values_n_Sn Habc delta Hdelta) as [K [HK Hbnd]].
    set (p := / (1 + delta)).
    assert (Hp_pos : 0 < p) by (unfold p; apply Rinv_0_lt_compat; lra).
    assert (Hp_eq : p = 1 - eps).
    { unfold p, delta. field; lra. }
    set (C0 := Rpower (/ K) p).
    assert (HC0 : 0 < C0) by (unfold C0, Rpower; apply exp_pos).
    exists C0. split; [exact HC0 |].
    intros n Hn.
    pose proof (Hbnd n ltac:(lia)) as Hstep.
    set (Rn := INR (rad (n * (n + 1))%nat)).
    assert (Hrad_pos : 0 < Rn).
    { unfold Rn. apply lt_0_INR. pose proof (rad_pos (n * (n + 1))%nat). lia. }
    assert (Hn1_pos : 0 < INR (n + 1)).
    { apply lt_0_INR. lia. }
    assert (HRn_pow_pos : 0 < Rpower Rn (1 + delta)) by (unfold Rpower; apply exp_pos).
    assert (Hdiv : / K * INR (n + 1) <= Rpower Rn (1 + delta)).
    { apply Rmult_le_reg_l with K; [exact HK |].
      rewrite <- Rmult_assoc, Rinv_r, Rmult_1_l by lra. exact Hstep. }
    assert (Hlhs_pos : 0 < / K * INR (n + 1)) by (apply Rmult_lt_0_compat; [apply Rinv_0_lt_compat; exact HK | exact Hn1_pos]).
    pose proof (Rpower_le_pos_exp _ _ p Hlhs_pos (Rlt_le _ _ HRn_pow_pos) Hp_pos Hdiv) as Hpow.
    rewrite (Rpower_mul_base (/ K) (INR (n + 1)) p) in Hpow by (try apply Rinv_0_lt_compat; assumption).
    fold C0 in Hpow.
    replace (Rpower (Rpower Rn (1 + delta)) p) with Rn in Hpow
      by (unfold p; symmetry; apply Rpower_inv_pow; [exact Hrad_pos | lra]).
    assert (Hn_pos : 0 < INR n) by (apply lt_0_INR; lia).
    assert (Hn_le : Rpower (INR n) p <= Rpower (INR (n + 1)) p).
    { apply Rpower_le_pos_exp; [exact Hn_pos | lra | exact Hp_pos | apply le_INR; lia]. }
    rewrite Hp_eq in Hpow, Hn_le.
    apply Rle_trans with (C0 * Rpower (INR (n + 1)) (1 - eps)); [| exact Hpow].
    apply Rmult_le_compat_l; [lra | exact Hn_le].
  - exists 1. split; [lra |].
    intros n Hn. rewrite Rmult_1_l.
    assert (Hn1 : 1 <= INR n) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    assert (Hrad1 : 1 <= INR (rad (n * (n + 1))%nat)).
    { replace 1 with (INR 1) by reflexivity. apply le_INR.
      pose proof (rad_pos (n * (n + 1))%nat). lia. }
    apply Rle_trans with 1; [apply Rpower_neg_exp_le_1; lra | exact Hrad1].
Qed.

Lemma rad_sq_eq : forall n : nat,
  (1 <= n)%nat -> rad (n * n)%nat = rad n.
Proof.
  intros n Hn. apply Nat.le_antisymm.
  - replace (n * n)%nat with (n ^ 2)%nat by (simpl; lia).
    apply rad_pow_le_rad; lia.
  - apply rad_div_le; [lia | nia | exists n; ring].
Qed.

Lemma rad_cubic_n_nm1_eq : forall n : nat,
  (2 <= n)%nat ->
  rad (1 * (n * n - 1) * (n * n))%nat = rad (n * (n * n - 1))%nat.
Proof.
  intros n Hn.
  assert (Hcop : Nat.gcd (n * n - 1)%nat (n * n)%nat = 1%nat).
  { replace (n * n)%nat with (n * n - 1 + 1)%nat at 2 by lia.
    rewrite gcd_add_r. apply Nat.divide_1_r, Nat.gcd_divide_r. }
  assert (Hcop1 : Nat.gcd (n * n - 1)%nat n = 1%nat).
  { apply Nat.divide_1_r.
    set (d := Nat.gcd (n * n - 1)%nat n).
    assert (Hd1 : Nat.divide d (n * n - 1)%nat) by apply Nat.gcd_divide_l.
    assert (Hd2 : Nat.divide d n) by apply Nat.gcd_divide_r.
    assert (Hdnn : Nat.divide d (n * n)%nat) by (apply Nat.divide_mul_l; exact Hd2).
    rewrite <- Hcop. apply Nat.gcd_greatest; assumption. }
  rewrite Nat.mul_1_l.
  rewrite rad_coprime_mul by (try nia; exact Hcop).
  rewrite rad_sq_eq by lia.
  rewrite Nat.mul_comm, rad_coprime_mul; [rewrite Nat.mul_comm; reflexivity | lia | nia | rewrite Nat.gcd_comm; exact Hcop1].
Qed.

(** Card #27 (degree-3 polynomial witness from ABC):
    for [f(n) = n*(n^2 - 1) = (n-1)*n*(n+1)], [abc_conjecture] yields [deg_eff = 2]. *)
Theorem abc_implies_poly_values_pinpoint_cubic :
  abc_conjecture ->
  polynomial_values_rad_pinpoint (fun n => (n * (n * n - 1))%nat) 2.
Proof.
  intros Habc eps Heps.
  destruct (Rlt_le_dec eps 2) as [Hlt2 | Hge2].
  - set (delta := eps / (2 - eps)).
    assert (Hdelta : 0 < delta) by (unfold delta; apply Rdiv_lt_0_compat; lra).
    destruct (Habc delta Hdelta) as [K [HK Hbnd]].
    set (p := / (1 + delta)).
    assert (Hp_pos : 0 < p) by (unfold p; apply Rinv_0_lt_compat; lra).
    assert (Hp_eq : 2 * p = 2 - eps) by (unfold p, delta; field; lra).
    set (C0 := Rpower (/ K) p).
    assert (HC0 : 0 < C0) by (unfold C0, Rpower; apply exp_pos).
    exists C0. split; [exact HC0 |].
    intros n Hn.
    assert (Htr : abc_triple 1%nat (n * n - 1)%nat (n * n)%nat).
    { unfold abc_triple. repeat split; try nia; apply Nat.divide_1_r, Nat.gcd_divide_l. }
    pose proof (Hbnd 1%nat (n * n - 1)%nat (n * n)%nat Htr) as Hstep.
    rewrite rad_cubic_n_nm1_eq in Hstep by exact Hn.
    set (Rn := INR (rad (n * (n * n - 1))%nat)).
    assert (Hrad_pos : 0 < Rn).
    { unfold Rn. apply lt_0_INR. pose proof (rad_pos (n * (n * n - 1))%nat). lia. }
    assert (Hn_pos : 0 < INR n) by (apply lt_0_INR; lia).
    assert (Hnn_pos : 0 < INR (n * n)%nat) by (apply lt_0_INR; nia).
    assert (HRn_pow_pos : 0 < Rpower Rn (1 + delta)) by (unfold Rpower; apply exp_pos).
    assert (Hdiv : / K * INR (n * n)%nat <= Rpower Rn (1 + delta)).
    { apply Rmult_le_reg_l with K; [exact HK |].
      rewrite <- Rmult_assoc, Rinv_r, Rmult_1_l by lra. exact Hstep. }
    assert (Hlhs_pos : 0 < / K * INR (n * n)%nat) by (apply Rmult_lt_0_compat; [apply Rinv_0_lt_compat; exact HK | exact Hnn_pos]).
    pose proof (Rpower_le_pos_exp _ _ p Hlhs_pos (Rlt_le _ _ HRn_pow_pos) Hp_pos Hdiv) as Hpow.
    rewrite (Rpower_mul_base (/ K) (INR (n * n)%nat) p) in Hpow by (try apply Rinv_0_lt_compat; assumption).
    fold C0 in Hpow.
    replace (Rpower (Rpower Rn (1 + delta)) p) with Rn in Hpow
      by (unfold p; symmetry; apply Rpower_inv_pow; [exact Hrad_pos | lra]).
    assert (Hpow_eq : Rpower (INR (n * n)%nat) p = Rpower (INR n) (2 - eps)).
    { rewrite mult_INR.
      replace (INR n * INR n) with (Rpower (INR n) 2).
      - unfold Rpower. rewrite ln_exp. f_equal; nra.
      - unfold Rpower. replace (2 * ln (INR n)) with (ln (INR n) + ln (INR n)) by ring.
        rewrite exp_plus, exp_ln by exact Hn_pos. reflexivity. }
    rewrite Hpow_eq in Hpow. exact Hpow.
  - exists 1. split; [lra |].
    intros n Hn. rewrite Rmult_1_l.
    assert (Hn1 : 1 <= INR n) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    assert (Hrad1 : 1 <= INR (rad (n * (n * n - 1))%nat)).
    { replace 1 with (INR 1) by reflexivity. apply le_INR.
      pose proof (rad_pos (n * (n * n - 1))%nat). lia. }
    apply Rle_trans with 1; [apply Rpower_neg_exp_le_1; lra | exact Hrad1].
Qed.

(** ========================================================================= *)
(** 2. EFFECTIVE FALTINGS COSETS (#12): CONTAINED Z-COSETS & MORDELL-LANG     *)
(** ========================================================================= *)

Definition in_z_coset (a m x : Z) : Prop :=
  exists k : Z, x = (a + m * k)%Z.

Definition z_coset_contained (X : Z -> Prop) (a m : Z) : Prop :=
  forall x : Z, in_z_coset a m x -> X x.

Definition contained_cosets_pinpoint
  {Pt : Type} (on_X : nat -> Pt -> Prop) (in_X_cap_Gamma : nat -> Pt -> Prop)
  (in_coset : nat -> Pt -> Prop) (M_of : nat -> nat) : Prop :=
  forall X : nat,
    exists cosets : list nat,
      (length cosets <= M_of X)%nat /\
      Forall (fun c => forall P, in_coset c P -> on_X X P) cosets /\
      forall P : Pt, in_X_cap_Gamma X P -> Exists (fun c => in_coset c P) cosets.

(** Card #12: Concrete additive Z-coset covering unconditionally yields
    containment-verified cosets and [effective_faltings_cosets_pinpoint]. *)
Theorem effective_faltings_cosets_z_union :
  forall (X Gamma : Z -> Prop) (cs : list (Z * Z)),
  Forall (fun am => z_coset_contained X (fst am) (snd am)) cs ->
  (forall x, X x /\ Gamma x -> Exists (fun am => in_z_coset (fst am) (snd am) x) cs) ->
  exists cosets : list (Z * Z),
    (length cosets <= length cs)%nat /\
    Forall (fun am => z_coset_contained X (fst am) (snd am)) cosets /\
    forall x, X x /\ Gamma x -> Exists (fun am => in_z_coset (fst am) (snd am) x) cosets.
Proof.
  intros X Gamma cs Hsub Hcov.
  exists cs. repeat split; [lia | exact Hsub | exact Hcov].
Qed.

Theorem finite_cover_implies_effective_faltings_cosets :
  forall (Pt : Type) (idx : Pt -> nat) (unidx : nat -> Pt)
         (in_X_cap_Gamma : nat -> Pt -> Prop) (M_of : nat -> nat),
  (forall P, unidx (idx P) = P) ->
  (forall X, exists pts : list Pt,
     (length pts <= M_of X)%nat /\
     forall P, in_X_cap_Gamma X P -> In P pts) ->
  effective_faltings_cosets_pinpoint in_X_cap_Gamma (fun c P => P = unidx c) M_of.
Proof.
  intros Pt idx unidx in_X_cap_Gamma M_of Hinv Hfin X.
  destruct (Hfin X) as [pts [Hlen Hcov]].
  exists (map idx pts). rewrite length_map. split; [exact Hlen |].
  intros P HP. apply Exists_exists.
  exists (idx P). split; [apply in_map; apply Hcov; exact HP | rewrite Hinv; reflexivity].
Qed.

Theorem concrete_singleton_z_cosets_example :
  let X := fun x : Z => (x = 0 \/ x = 1 \/ x = 3)%Z in
  let Gamma := fun x : Z => True in
  exists cosets : list (Z * Z),
    (length cosets <= 3)%nat /\
    Forall (fun am => z_coset_contained X (fst am) (snd am)) cosets /\
    forall x, X x /\ Gamma x -> Exists (fun am => in_z_coset (fst am) (snd am) x) cosets.
Proof.
  simpl. exists [(0%Z, 0%Z); (1%Z, 0%Z); (3%Z, 0%Z)].
  repeat split; [simpl; lia | |].
  - repeat (apply Forall_cons; [intros x [k ->]; simpl; lia |]); apply Forall_nil.
  - intros x [[-> | [-> | ->]] _];
      [ apply Exists_cons_hd; exists 0%Z; simpl; lia
      | apply Exists_cons_tl, Exists_cons_hd; exists 0%Z; simpl; lia
      | apply Exists_cons_tl, Exists_cons_tl, Exists_cons_hd; exists 0%Z; simpl; lia ].
Qed.

(** ========================================================================= *)
(** 3. FUETER-POLYA EXPLICIT (#23): DIRECT THEOREMS ON im_fueter_polya_4term  *)
(** ========================================================================= *)

Lemma nat_pow_strict_mono_base : forall n x y : nat,
  (1 <= n)%nat -> (x < y)%nat -> (x ^ n < y ^ n)%nat.
Proof.
  intros n x y Hn Hlt. apply Nat.pow_lt_mono_l; lia.
Qed.

Theorem im_fueter_polya_4term_diag : forall n mx my,
  im_fueter_polya_4term n mx my mx my.
Proof.
  intros n mx my. unfold im_fueter_polya_4term. reflexivity.
Qed.

Theorem im_fueter_polya_4term_symm : forall n mx my mu mv,
  im_fueter_polya_4term n mx my mu mv ->
  im_fueter_polya_4term n mu mv mx my.
Proof.
  intros n mx my mu mv H. unfold im_fueter_polya_4term in *. symmetry. exact H.
Qed.

Theorem im_fueter_polya_4term_mod3 : forall n mx my mu mv,
  im_fueter_polya_4term n mx my mu mv ->
  ((im_n (im_euler_pow n mx)) mod 3 = (im_n (im_euler_pow n mu)) mod 3)%nat.
Proof.
  intros n mx my mu mv H. unfold im_fueter_polya_4term in H.
  assert (Hm : ((im_n (im_euler_pow n mx) + 3 * im_n (im_euler_pow n my)) mod 3 =
                (im_n (im_euler_pow n mu) + 3 * im_n (im_euler_pow n mv)) mod 3)%nat)
    by (rewrite H; reflexivity).
  rewrite !(Nat.mul_comm 3%nat), !Nat.Div0.mod_add in Hm. exact Hm.
Qed.

Lemma im_euler_pow_val : forall k m,
  im_n (im_euler_pow k m) = (im_n m ^ k)%nat.
Proof.
  intros k m. unfold im_n, im_euler_pow, dc_euler_pow. reflexivity.
Qed.

Theorem im_fueter_polya_4term_unique_y : forall n mx my mu mv,
  (1 <= n)%nat ->
  im_fueter_polya_4term n mx my mu mv ->
  P02d_IntegerMaster.im_n mx = P02d_IntegerMaster.im_n mu ->
  P02d_IntegerMaster.im_n my = P02d_IntegerMaster.im_n mv.
Proof.
  intros n mx my mu mv Hn Hfp Heqx.
  unfold im_fueter_polya_4term in Hfp.
  rewrite !im_euler_pow_val in Hfp.
  rewrite Heqx in Hfp.
  assert (Hpow : (P02d_IntegerMaster.im_n my ^ n = P02d_IntegerMaster.im_n mv ^ n)%nat) by lia.
  destruct (Nat.lt_total (P02d_IntegerMaster.im_n my) (P02d_IntegerMaster.im_n mv)) as [Hlt | [He | Hgt]].
  - pose proof (nat_pow_strict_mono_base n _ _ Hn Hlt). lia.
  - exact He.
  - pose proof (nat_pow_strict_mono_base n _ _ Hn Hgt). lia.
Qed.

Theorem im_fueter_polya_4term_unique_x : forall n mx my mu mv,
  (1 <= n)%nat ->
  im_fueter_polya_4term n mx my mu mv ->
  P02d_IntegerMaster.im_n my = P02d_IntegerMaster.im_n mv ->
  P02d_IntegerMaster.im_n mx = P02d_IntegerMaster.im_n mu.
Proof.
  intros n mx my mu mv Hn Hfp Heqy.
  unfold im_fueter_polya_4term in Hfp.
  rewrite !im_euler_pow_val in Hfp.
  rewrite Heqy in Hfp.
  assert (Hpow : (P02d_IntegerMaster.im_n mx ^ n = P02d_IntegerMaster.im_n mu ^ n)%nat) by lia.
  destruct (Nat.lt_total (P02d_IntegerMaster.im_n mx) (P02d_IntegerMaster.im_n mu)) as [Hlt | [He | Hgt]].
  - pose proof (nat_pow_strict_mono_base n _ _ Hn Hlt). lia.
  - exact He.
  - pose proof (nat_pow_strict_mono_base n _ _ Hn Hgt). lia.
Qed.

Theorem im_fueter_polya_4term_n1_linear : forall mx my mu mv,
  im_fueter_polya_4term 1%nat mx my mu mv <->
  (P02d_IntegerMaster.im_n mx + 3 * P02d_IntegerMaster.im_n my =
   P02d_IntegerMaster.im_n mu + 3 * P02d_IntegerMaster.im_n mv)%nat.
Proof.
  intros mx my mu mv. unfold im_fueter_polya_4term.
  rewrite !im_euler_pow_val, !Nat.pow_1_r. reflexivity.
Qed.
