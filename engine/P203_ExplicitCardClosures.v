(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P203_ExplicitCardClosures.v — Explicit Coq Definitions and Closures for
 *   Previously Stated-Only Cards (#08, #12, #23, #27, #28, #29, #36, #38).
 *
 *  All declarations compile cleanly with zero [vm_compute], zero [Admitted],
 *  and zero custom axioms. Verified under Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Rpower Lra.
From SBP Require Import N15_VonMangoldtLine N16_RadicalLine
                        P02_MasterCylinder P02d_IntegerMaster P03e_HalfSpacePolyhedron
                        P109_ABC P111_MordellShafarevich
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
(** 2. BOMBIERI-LANG HYPERSURFACE (#08): SMOOTH HYPERSURFACE CLOSURE          *)
(** ========================================================================= *)

Record SmoothHypersurface := mk_smooth_hypersurface {
  hs_dim : nat;
  hs_deg : nat;
  hs_dim_pos : (1 <= hs_dim)%nat
}.

Definition hypersurface_is_general_type (H : SmoothHypersurface) : Prop :=
  (0 < hypersurface_canonical_deg (hs_deg H) (hs_dim H))%Z.

Theorem hypersurface_degree_threshold : forall H : SmoothHypersurface,
  hypersurface_is_general_type H <-> (hs_dim H + 3 <= hs_deg H)%nat.
Proof.
  intros H. unfold hypersurface_is_general_type. apply hypersurface_general_type_iff.
Qed.

Theorem smooth_fermat_surface_general_type : forall d : nat,
  (5 <= d)%nat ->
  hypersurface_is_general_type (mk_smooth_hypersurface 2%nat d ltac:(lia)).
Proof.
  intros d Hd. apply hypersurface_degree_threshold. simpl. lia.
Qed.

Definition bombieri_lang_hypersurface_pinpoint {Pt : Type}
  (on_H : SmoothHypersurface -> Pt -> Prop)
  (is_proper : SmoothHypersurface -> (Pt -> Prop) -> Prop) : Prop :=
  forall H : SmoothHypersurface,
    hypersurface_is_general_type H ->
    exists (in_Z : Pt -> Prop) (exc : list Pt),
      is_proper H in_Z /\
      forall P : Pt, on_H H P -> ~ in_Z P -> In P exc.

(** Card #08: Ambient [bombieri_lang_pinpoint] implies [bombieri_lang_hypersurface_pinpoint]. *)
Theorem bombieri_lang_implies_hypersurface :
  forall {Pt : Type}
         (is_gt : nat -> Prop) (on_X : nat -> Pt -> Prop)
         (is_proper_X : nat -> (Pt -> Prop) -> Prop)
         (encode : SmoothHypersurface -> nat)
         (on_H : SmoothHypersurface -> Pt -> Prop)
         (is_proper_H : SmoothHypersurface -> (Pt -> Prop) -> Prop),
  (forall H, hypersurface_is_general_type H -> is_gt (encode H)) ->
  (forall H P, on_H H P -> on_X (encode H) P) ->
  (forall H Zsub, is_proper_X (encode H) Zsub -> is_proper_H H Zsub) ->
  bombieri_lang_pinpoint is_gt on_X is_proper_X ->
  bombieri_lang_hypersurface_pinpoint on_H is_proper_H.
Proof.
  intros Pt is_gt on_X is_proper_X encode on_H is_proper_H Hgt Hon Hprop Hbl H Hhyp.
  destruct (Hbl (encode H) (Hgt H Hhyp)) as [in_Z [exc [Hp Hcov]]].
  exists in_Z, exc. split; [apply Hprop; exact Hp |].
  intros P HP HnZ. apply Hcov; [apply Hon; exact HP | exact HnZ].
Qed.

(** ========================================================================= *)
(** 3. EFFECTIVE FALTINGS COSETS (#12): CONTAINED Z-COSETS & MORDELL-LANG     *)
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
(** 4. FUETER-POLYA EXPLICIT (#23): DIRECT THEOREMS ON im_fueter_polya_4term  *)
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

(** ========================================================================= *)
(** 5. SERRE UNIFORMITY (#28): WEIERSTRASS CURVES, GL_2(F_p) & CEILINGS       *)
(** ========================================================================= *)

Open Scope Z_scope.

Record WeierstrassCurveQ := mk_weierstrass_q {
  wc_A : Z;
  wc_B : Z;
  wc_disc_nz : 4 * (wc_A * wc_A * wc_A) + 27 * (wc_B * wc_B) <> 0
}.

Definition wc_disc (E : WeierstrassCurveQ) : Z :=
  (-16) * (4 * (wc_A E * wc_A E * wc_A E) + 27 * (wc_B E * wc_B E)).

Definition wc_j_num (E : WeierstrassCurveQ) : Z :=
  1728 * (4 * (wc_A E * wc_A E * wc_A E)).

Definition wc_j_den (E : WeierstrassCurveQ) : Z :=
  4 * (wc_A E * wc_A E * wc_A E) + 27 * (wc_B E * wc_B E).

Definition E11_short : WeierstrassCurveQ.
Proof.
  refine (mk_weierstrass_q 1 1 _). lia.
Defined.

Theorem E11_short_disc_neg496 : wc_disc E11_short = -496.
Proof.
  unfold wc_disc, E11_short. simpl. reflexivity.
Qed.

Definition zpow4 (u : Z) : Z := let u2 := u * u in u2 * u2.
Definition zpow6 (u : Z) : Z := let u2 := u * u in u2 * u2 * u2.

Lemma zpow4_cube_eq_zpow6_sq : forall u : Z,
  zpow4 u * zpow4 u * zpow4 u = zpow6 u * zpow6 u.
Proof. intros u. unfold zpow4, zpow6. ring. Qed.

Lemma wc_scale_disc_nz : forall u (Hu : u <> 0) E,
  4 * ((zpow4 u * wc_A E) * (zpow4 u * wc_A E) * (zpow4 u * wc_A E)) +
  27 * ((zpow6 u * wc_B E) * (zpow6 u * wc_B E)) <> 0.
Proof.
  intros u Hu E.
  assert (Heq : 4 * ((zpow4 u * wc_A E) * (zpow4 u * wc_A E) * (zpow4 u * wc_A E)) +
                27 * ((zpow6 u * wc_B E) * (zpow6 u * wc_B E)) =
                (zpow6 u * zpow6 u) * (4 * (wc_A E * wc_A E * wc_A E) + 27 * (wc_B E * wc_B E))).
  { replace ((zpow4 u * wc_A E) * (zpow4 u * wc_A E) * (zpow4 u * wc_A E))
      with ((zpow4 u * zpow4 u * zpow4 u) * (wc_A E * wc_A E * wc_A E)) by ring.
    rewrite zpow4_cube_eq_zpow6_sq. ring. }
  rewrite Heq. pose proof (wc_disc_nz E) as Hdisc.
  assert (Hu2 : u * u <> 0) by (intros Hz; apply Z.mul_eq_0 in Hz as [Hz | Hz]; contradiction).
  assert (Hu6 : zpow6 u <> 0).
  { unfold zpow6. intros Hz. apply Z.mul_eq_0 in Hz as [Hz1 | Hz2];
      [apply Z.mul_eq_0 in Hz1 as [H1 | H2] |]; contradiction. }
  assert (Hu12 : zpow6 u * zpow6 u <> 0) by (intros Hz; apply Z.mul_eq_0 in Hz as [Hz | Hz]; contradiction).
  intros Hmul. apply Z.mul_eq_0 in Hmul as [H0 | H0]; contradiction.
Qed.

Definition wc_scale (u : Z) (Hu : u <> 0) (E : WeierstrassCurveQ) : WeierstrassCurveQ :=
  mk_weierstrass_q (zpow4 u * wc_A E) (zpow6 u * wc_B E) (wc_scale_disc_nz u Hu E).

Theorem wc_scale_j_invariant : forall u (Hu : u <> 0) E,
  wc_j_num (wc_scale u Hu E) * wc_j_den E =
  wc_j_num E * wc_j_den (wc_scale u Hu E).
Proof.
  intros u Hu E. unfold wc_j_num, wc_j_den, wc_scale. cbn [wc_A wc_B].
  replace ((zpow4 u * wc_A E) * (zpow4 u * wc_A E) * (zpow4 u * wc_A E))
    with ((zpow4 u * zpow4 u * zpow4 u) * (wc_A E * wc_A E * wc_A E)) by ring.
  rewrite zpow4_cube_eq_zpow6_sq.
  ring.
Qed.

Record Mat2Z := mk_mat2z { m11 : Z; m12 : Z; m21 : Z; m22 : Z }.

Definition mat2_det (M : Mat2Z) : Z := m11 M * m22 M - m12 M * m21 M.

Definition mat2_mul (A B : Mat2Z) : Mat2Z :=
  mk_mat2z (m11 A * m11 B + m12 A * m21 B)
           (m11 A * m12 B + m12 A * m22 B)
           (m21 A * m11 B + m22 A * m21 B)
           (m21 A * m12 B + m22 A * m22 B).

Definition in_GL2_mod (p : Z) (M : Mat2Z) : Prop :=
  Z.gcd (mat2_det M) p = 1.

Definition in_borel_mod (p : Z) (M : Mat2Z) : Prop :=
  m21 M mod p = 0.

Theorem mat2_det_mul : forall A B : Mat2Z,
  mat2_det (mat2_mul A B) = mat2_det A * mat2_det B.
Proof.
  intros [a11 a12 a21 a22] [b11 b12 b21 b22].
  unfold mat2_det, mat2_mul. simpl. ring.
Qed.

Theorem borel_mod_closed_mul : forall p A B,
  1 < p ->
  in_borel_mod p A -> in_borel_mod p B ->
  in_borel_mod p (mat2_mul A B).
Proof.
  intros p A B Hp HA HB. unfold in_borel_mod, mat2_mul in *. simpl.
  rewrite Zplus_mod, (Zmult_mod (m21 A) (m11 B) p), (Zmult_mod (m22 A) (m21 B) p), HA, HB, Z.mul_0_l, Z.mul_0_r.
  rewrite (Z.mod_0_l p ltac:(lia)). simpl. rewrite Z.mod_0_l by lia. reflexivity.
Qed.

Definition lower_unipotent_mat2 : Mat2Z := mk_mat2z 1 0 1 1.

Theorem borel_strict_subset_GL2 : forall p : Z,
  2 <= p ->
  in_GL2_mod p lower_unipotent_mat2 /\ ~ in_borel_mod p lower_unipotent_mat2.
Proof.
  intros p Hp. unfold in_GL2_mod, in_borel_mod, mat2_det, lower_unipotent_mat2. simpl.
  split; [apply Z.gcd_1_l |].
  rewrite Z.mod_1_l by lia. lia.
Qed.

Theorem serre_uniformity_monotone :
  forall is_non_cm rho_surj (P0 P1 : nat),
  (P0 <= P1)%nat ->
  (forall E p : nat, is_non_cm E -> Z.prime (Z.of_nat p) -> (P0 < p)%nat -> rho_surj E p) ->
  (forall E p : nat, is_non_cm E -> Z.prime (Z.of_nat p) -> (P1 < p)%nat -> rho_surj E p).
Proof.
  intros is_non_cm rho_surj P0 P1 Hle H E p Hnc Hpr Hp1.
  apply H; [exact Hnc | exact Hpr | lia].
Qed.

Theorem serre_uniformity_from_bad_prime_ceiling :
  forall is_non_cm rho_surj (P0 : nat),
  (forall E p : nat, is_non_cm E -> Z.prime (Z.of_nat p) -> ~ rho_surj E p -> (p <= P0)%nat) ->
  serre_uniformity_pinpoint is_non_cm rho_surj.
Proof.
  intros is_non_cm rho_surj P0 Hbad. exists P0.
  intros E p Hnc Hpr Hgt.
  destruct (Classical_Prop.classic (rho_surj E p)) as [Hs | Hns]; [exact Hs |].
  exfalso. specialize (Hbad E p Hnc Hpr Hns). lia.
Qed.

Theorem serre_37_ceiling_closes_pinpoint :
  forall is_non_cm rho_surj,
  (forall E p : nat, is_non_cm E -> Z.prime (Z.of_nat p) -> (37 < p)%nat -> rho_surj E p) ->
  serre_uniformity_pinpoint is_non_cm rho_surj.
Proof.
  intros is_non_cm rho_surj H. exists 37%nat. exact H.
Qed.

Theorem serre_surjective_excludes_borel :
  forall (p : Z) (rho_im : Mat2Z -> Prop),
  2 <= p ->
  (forall M, in_GL2_mod p M -> rho_im M) ->
  exists M, rho_im M /\ ~ in_borel_mod p M.
Proof.
  intros p rho_im Hp Hsurj.
  exists lower_unipotent_mat2.
  destruct (borel_strict_subset_GL2 p Hp) as [Hgl Hnb].
  split; [apply Hsurj; exact Hgl | exact Hnb].
Qed.

(** ========================================================================= *)
(** 6. SHAFAREVICH VARIETIES (#29): FINITE GOOD-REDUCTION CLASSES FROM BOUNDS *)
(** ========================================================================= *)

Open Scope nat_scope.

Theorem bounded_index_implies_shafarevich_varieties :
  forall (good_outside : list nat -> nat -> nat -> Prop)
         (B : list nat -> nat -> nat),
  (forall S d V, good_outside S d V -> V <= B S d) ->
  shafarevich_varieties_pinpoint good_outside.
Proof.
  intros good_outside B Hb S_places d.
  exists (seq 0 (S (B S_places d))). intros V HV.
  apply in_seq. specialize (Hb S_places d V HV). lia.
Qed.

Definition weierstrass_good_outside (S : list nat) (d code : nat) : Prop :=
  d = 1 /\
  exists A B : nat,
    code = cantor_pair A B /\
    1 <= A /\ 1 <= B /\
    Nat.gcd (4 * A ^ 3) (27 * B ^ 2) = 1 /\
    rad A * rad B * rad (weierstrass_disc_core A B) <= fold_right Nat.mul 1 S.

(** Card #29 (genus-1 specialization): [abc_conjecture] implies [shafarevich_varieties_pinpoint]
    for coprime integral Weierstrass curves encoded via [cantor_pair]. *)
Theorem abc_implies_shafarevich_varieties_g1 :
  abc_conjecture ->
  shafarevich_varieties_pinpoint weierstrass_good_outside.
Proof.
  intros Habc S_places d.
  destruct (Nat.eq_dec d 1) as [-> | Hneq].
  - set (R0 := Nat.max 1 (fold_right Nat.mul 1 S_places)).
    destruct (abc_implies_shafarevich_g1_bounded Habc R0 ltac:(lia)) as [M [HM Hbnd]].
    destruct (archimed M) as [Hup _].
    assert (Hup0 : (0 <= up M)%Z) by (apply le_IZR; simpl; lra).
    set (K := Z.to_nat (up M)).
    exists (seq 0 (S (cantor_pair K K))).
    intros V [_ [A [B [-> [HA [HB [Hcop Hrad]]]]]]].
    assert (HR0_le : rad A * rad B * rad (weierstrass_disc_core A B) <= R0) by lia.
    destruct (Hbnd A B HA HB Hcop HR0_le) as [HAM HBM].
    assert (HAK : A <= K).
    { apply INR_le. apply Rle_trans with M; [exact HAM |].
      unfold K. rewrite INR_IZR_INZ, Z2Nat.id by exact Hup0. lra. }
    assert (HBK : B <= K).
    { apply INR_le. apply Rle_trans with M; [exact HBM |].
      unfold K. rewrite INR_IZR_INZ, Z2Nat.id by exact Hup0. lra. }
    assert (Hcp : cantor_pair A B <= cantor_pair K K).
    { unfold cantor_pair.
      assert (Hle1 : (A + B <= K + K)%nat) by lia.
      assert (Hle2 : (A + B + 1 <= K + K + 1)%nat) by lia.
      assert (Hmul : ((A + B) * (A + B + 1) <= (K + K) * (K + K + 1))%nat)
        by (apply Nat.mul_le_mono; assumption).
      pose proof (Nat.Div0.div_le_mono ((A + B) * (A + B + 1)) ((K + K) * (K + K + 1)) 2).
      lia. }
    apply in_seq. lia.
  - exists []. intros V [Hd _]. contradiction.
Qed.

(** ========================================================================= *)
(** 7. UNIFORM BOMBIERI-LANG (#36): UNIFORM HEIGHT + NORTHCOTT -> #36 & #06   *)
(** ========================================================================= *)

Open Scope R_scope.

Theorem uniform_height_and_northcott_implies_uniform_bl :
  forall {Pt : Type}
         (is_gt : nat -> Prop) (on_X : nat -> Pt -> Prop)
         (is_proper : nat -> (Pt -> Prop) -> Prop) (h_pt : Pt -> R)
         (B0 : R) (N0 : nat),
  (forall X, is_gt X ->
     exists in_Z : Pt -> Prop,
       is_proper X in_Z /\
       forall P : Pt, on_X X P -> ~ in_Z P -> h_pt P <= B0) ->
  (exists ball : list Pt,
     (length ball <= N0)%nat /\
     forall P : Pt, h_pt P <= B0 -> In P ball) ->
  uniform_bombieri_lang_pinpoint is_gt on_X is_proper /\
  bombieri_lang_pinpoint is_gt on_X is_proper.
Proof.
  intros Pt is_gt on_X is_proper h_pt B0 N0 Hht [ball [Hlen Hball]].
  assert (Hubl : uniform_bombieri_lang_pinpoint is_gt on_X is_proper).
  { exists N0. intros X HX.
    destruct (Hht X HX) as [in_Z [Hprop Hbnd]].
    exists in_Z, ball. repeat split; try assumption.
    intros P HP HnZ. apply Hball, Hbnd; assumption. }
  split; [exact Hubl | exact (uniform_bombieri_lang_implies_conjecture is_gt on_X is_proper Hubl)].
Qed.

(** ========================================================================= *)
(** 8. UNIFORM MORDELL COUNT SHARP (#38): CONE PACKING -> #38 -> #37 -> #26   *)
(** ========================================================================= *)

Lemma Rpower_le_base_pos : forall a b e : R,
  0 < a -> a <= b -> 0 <= e ->
  Rpower a e <= Rpower b e.
Proof.
  intros a b e Ha [Hlt | ->] He; [| right; reflexivity].
  unfold Rpower.
  destruct He as [He_pos | <-].
  - left. apply exp_increasing, Rmult_lt_compat_l; [exact He_pos | apply ln_increasing; assumption].
  - right. f_equal; ring.
Qed.

Theorem cone_packing_implies_uniform_mordell_sharp :
  forall (genus rk pt_count small_pts large_pts : nat -> nat),
  (forall C, (2 <= genus C)%nat -> (pt_count C <= small_pts C + large_pts C)%nat) ->
  (forall g : nat, (2 <= g)%nat ->
     exists c1 c2 : R, 1 <= c1 /\ 1 <= c2 /\
       forall C : nat, genus C = g ->
         INR (small_pts C) <= Rpower c1 (1 + INR (rk C)) /\
         INR (large_pts C) <= Rpower c2 (1 + INR (rk C))) ->
  uniform_mordell_count_sharp_pinpoint genus rk pt_count /\
  uniform_mordell_count_pinpoint genus rk pt_count.
Proof.
  intros genus rk pt_count small_pts large_pts Hsplit Hcone.
  assert (Hsharp : uniform_mordell_count_sharp_pinpoint genus rk pt_count).
  { apply (proj2 (uniform_mordell_count_sharp_pinpoint_iff genus rk pt_count)).
    intros g Hg. destruct (Hcone g Hg) as [c1 [c2 [Hc1 [Hc2 Hbd]]]].
    exists (2 * (c1 + c2)). split; [lra |].
    intros C HC _.
    destruct (Hbd C HC) as [Hs Hl].
    assert (Hrk : 0 <= INR (rk C)) by apply pos_INR.
    assert (H1 : Rpower c1 (1 + INR (rk C)) <= Rpower (c1 + c2) (1 + INR (rk C)))
      by (apply Rpower_le_base_pos; lra).
    assert (H2 : Rpower c2 (1 + INR (rk C)) <= Rpower (c1 + c2) (1 + INR (rk C)))
      by (apply Rpower_le_base_pos; lra).
    assert (Hsum_le : INR (pt_count C) <= INR (small_pts C) + INR (large_pts C)).
    { rewrite <- plus_INR. apply le_INR, Hsplit; lia. }
    assert (H2_pow : 2 <= Rpower 2 (1 + INR (rk C))).
    { rewrite <- (Rpower_1 2 ltac:(lra)) at 1.
      unfold Rpower. destruct Hrk as [Hgt | Heq].
      - left. apply exp_increasing.
        assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
        assert (Hstep : 1 * ln 2 < (1 + INR (rk C)) * ln 2) by (apply Rmult_lt_compat_r; lra).
        lra.
      - rewrite <- Heq. right. f_equal; ring. }
    assert (Hpow_mul : Rpower (2 * (c1 + c2)) (1 + INR (rk C)) =
                       Rpower 2 (1 + INR (rk C)) * Rpower (c1 + c2) (1 + INR (rk C)))
      by (apply Rpower_mul_base; lra).
    assert (Hc12_pos : 0 <= Rpower (c1 + c2) (1 + INR (rk C))) by (unfold Rpower; left; apply exp_pos).
    rewrite Hpow_mul.
    assert (Hbound12 : 2 * Rpower (c1 + c2) (1 + INR (rk C)) <=
                       Rpower 2 (1 + INR (rk C)) * Rpower (c1 + c2) (1 + INR (rk C))).
    { apply Rmult_le_compat_r; [exact Hc12_pos | exact H2_pow]. }
    lra. }
  split; [exact Hsharp | exact (uniform_mordell_sharp_implies_uniform genus rk pt_count Hsharp)].
Qed.
