(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N20a_BlochKatoCohomLine.v — Pure 1D Bloch-Kato Mod-p^k Cocycle Reduction,
 *   Cup Products, Cyclic Norm-Kernels, and Finite Trace Corestriction
 *   (N20a pure 1D axis layer; CNN-placed extension of N20_AffineCocycleLine).
 *
 *  Built strictly on `Stdlib` + `N13_SignedCFLine` + `N17_SiegelPigeonholeLine` +
 *  `N19_ResidueModLine` + `N20_AffineCocycleLine`
 *  (zero `P*` imports, zero `vm_compute`, zero `Admitted`, zero custom `Axiom`):
 *    1. Bloch-Kato mod-divisor & `p^n -> p^k` cocycle reduction (`k <= n`):
 *         - `is_1_cocycle_mod_div`, `cohom_eq_mod_div`
 *         - `bloch_kato_pow_mod_reduce`, `bloch_kato_ker_scaled_cocycle`.
 *    2. 2-cocycles, cup product `H^1 x H^1 -> H^2`, and trivial-action `Hom`:
 *         - `is_2_cocycle`, `cup_1_1`, `cup_1_1_is_2_cocycle`
 *         - `coboundary_trivial_char_zero`, `cocycle_trivial_char_hom`.
 *    3. Pullback/restriction, cyclic Tate norm-kernel, and finite list corestriction:
 *         - `cocycle_pullback`, `cohom_eq_pullback`
 *         - `cyclic_iter_cocycle_formula`, `cyclic_order_norm_kernel`
 *         - `cocycle_list_sum`, `coboundary_list_sum`.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Lia List.
From SBP Require Import N13_SignedCFLine N17_SiegelPigeonholeLine
                        N19_ResidueModLine N20_AffineCocycleLine.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. BLOCH-KATO MOD-DIVISOR & p^n -> p^k COCYCLE REDUCTION                  *)
(** ========================================================================= *)

Lemma res_eq_of_div : forall d m a b,
  0 < d -> 0 < m -> (d | m) ->
  res_eq m a b ->
  res_eq d a b.
Proof.
  intros d m a b Hd Hm Hdiv Hab.
  apply res_eq_iff_divide in Hab; [| exact Hm].
  apply res_eq_iff_divide; [exact Hd |].
  eapply Z.divide_trans; [exact Hdiv | exact Hab].
Qed.

Theorem is_1_cocycle_mod_div : forall {G : Type} d m (mulG : G -> G -> G) (chi c : G -> Z),
  0 < d -> 0 < m -> (d | m) ->
  is_1_cocycle m mulG chi c ->
  is_1_cocycle d mulG chi c.
Proof.
  intros G d m mulG chi c Hd Hm Hdiv Hcoc g h.
  eapply res_eq_of_div; [exact Hd | exact Hm | exact Hdiv | apply Hcoc].
Qed.

Theorem cohom_eq_mod_div : forall {G : Type} d m (chi c1 c2 : G -> Z),
  0 < d -> 0 < m -> (d | m) ->
  cohom_eq m chi c1 c2 ->
  cohom_eq d chi c1 c2.
Proof.
  intros G d m chi c1 c2 Hd Hm Hdiv [u Hu].
  exists u. intros g.
  eapply res_eq_of_div; [exact Hd | exact Hm | exact Hdiv | apply Hu].
Qed.

Lemma Zpow_div_le : forall p (k n : nat),
  0 < p -> (k <= n)%nat ->
  (p ^ Z.of_nat k | p ^ Z.of_nat n).
Proof.
  intros p k n Hp Hkn.
  replace n with (k + (n - k))%nat by lia.
  rewrite Nat2Z.inj_add, Z.pow_add_r by lia.
  exists (p ^ Z.of_nat (n - k)). ring.
Qed.

Theorem bloch_kato_pow_mod_reduce :
  forall {G : Type} p (k n : nat) (mulG : G -> G -> G) (chi c1 c2 : G -> Z),
  0 < p -> (k <= n)%nat ->
  is_1_cocycle (p ^ Z.of_nat n) mulG chi c1 ->
  cohom_eq (p ^ Z.of_nat n) chi c1 c2 ->
  is_1_cocycle (p ^ Z.of_nat k) mulG chi c1 /\
  cohom_eq (p ^ Z.of_nat k) chi c1 c2.
Proof.
  intros G p k n mulG chi c1 c2 Hp Hkn Hcoc Hcoh.
  assert (Hpk : 0 < p ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpn : 0 < p ^ Z.of_nat n) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Zpow_div_le p k n Hp Hkn) as Hdiv.
  split.
  - eapply is_1_cocycle_mod_div; eassumption.
  - eapply cohom_eq_mod_div; eassumption.
Qed.

(** Scaling reduction (Bloch-Kato `p^k * q` kernel mod `p^n` descends to
    a 1-cocycle `q` mod `p^(n - k)`). *)
Theorem bloch_kato_ker_scaled_cocycle :
  forall {G : Type} p (k n : nat) (mulG : G -> G -> G) (chi q : G -> Z),
  0 < p -> (k <= n)%nat ->
  is_1_cocycle (p ^ Z.of_nat n) mulG chi (fun g => p ^ Z.of_nat k * q g) ->
  is_1_cocycle (p ^ Z.of_nat (n - k)) mulG chi q.
Proof.
  intros G p k n mulG chi q Hp Hkn Hcoc g h.
  assert (Hpk : 0 < p ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpn : 0 < p ^ Z.of_nat n) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpnk : 0 < p ^ Z.of_nat (n - k)) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Hcoc g h) as Hgh.
  apply res_eq_iff_divide in Hgh; [| exact Hpn].
  apply res_eq_iff_divide; [exact Hpnk |].
  destruct Hgh as [t Ht].
  replace n with (k + (n - k))%nat in Ht by lia.
  rewrite Nat2Z.inj_add, Z.pow_add_r in Ht by lia.
  assert (Heq : p ^ Z.of_nat k * (q (mulG g h) - (q g + chi g * q h)) =
                p ^ Z.of_nat k * (t * p ^ Z.of_nat (n - k))).
  { transitivity (p ^ Z.of_nat k * q (mulG g h) -
                  (p ^ Z.of_nat k * q g + chi g * (p ^ Z.of_nat k * q h))).
    - ring.
    - rewrite Ht. ring. }
  apply Z.mul_cancel_l in Heq; [| lia].
  exists t. exact Heq.
Qed.

(** ========================================================================= *)
(** 2. FINITE 2-COCYCLES, CUP PRODUCT H^1 x H^1 -> H^2 & TRIVIAL ACTION HOM   *)
(** ========================================================================= *)

Definition is_2_cocycle {G : Type} (m : Z) (mulG : G -> G -> G)
    (chi : G -> Z) (omega : G -> G -> Z) : Prop :=
  forall g h k,
    res_eq m (chi g * omega h k + omega g (mulG h k))
             (omega (mulG g h) k + omega g h).

Definition cup_1_1 {G : Type} (chi2 c1 c2 : G -> Z) (g h : G) : Z :=
  c1 g * (chi2 g * c2 h).

Theorem cup_1_1_is_2_cocycle :
  forall {G : Type} m (mulG : G -> G -> G) (idG : G) (chi1 chi2 c1 c2 : G -> Z),
  0 < m ->
  (forall g h k, mulG (mulG g h) k = mulG g (mulG h k)) ->
  is_res_char m mulG idG chi1 ->
  is_res_char m mulG idG chi2 ->
  is_1_cocycle m mulG chi1 c1 ->
  is_1_cocycle m mulG chi2 c2 ->
  is_2_cocycle m mulG (fun g => chi1 g * chi2 g) (cup_1_1 chi2 c1 c2).
Proof.
  intros G m mulG idG chi1 chi2 c1 c2 Hm Hassoc [_ _] [_ Hchi2] Hc1 Hc2 g h k.
  unfold cup_1_1.
  assert (Hlhs :
    res_eq m (chi1 g * chi2 g * (c1 h * (chi2 h * c2 k)) + c1 g * (chi2 g * c2 (mulG h k)))
             (chi1 g * chi2 g * (c1 h * (chi2 h * c2 k)) + c1 g * (chi2 g * (c2 h + chi2 h * c2 k)))).
  { apply res_add_compat; [exact Hm | apply res_eq_refl |].
    apply res_mul_compat; [exact Hm | apply res_eq_refl |].
    apply res_mul_compat; [exact Hm | apply res_eq_refl | apply (Hc2 h k)]. }
  assert (Hrhs :
    res_eq m (c1 (mulG g h) * (chi2 (mulG g h) * c2 k) + c1 g * (chi2 g * c2 h))
             ((c1 g + chi1 g * c1 h) * (chi2 g * chi2 h * c2 k) + c1 g * (chi2 g * c2 h))).
  { apply res_add_compat; [exact Hm | | apply res_eq_refl].
    apply res_mul_compat; [exact Hm | apply (Hc1 g h) |].
    apply res_mul_compat; [exact Hm | apply (Hchi2 g h) | apply res_eq_refl]. }
  eapply res_eq_trans; [exact Hlhs |].
  eapply res_eq_trans; [| apply res_eq_sym; exact Hrhs].
  replace (chi1 g * chi2 g * (c1 h * (chi2 h * c2 k)) +
           c1 g * (chi2 g * (c2 h + chi2 h * c2 k)))
     with ((c1 g + chi1 g * c1 h) * (chi2 g * chi2 h * c2 k) +
           c1 g * (chi2 g * c2 h)) by ring.
  apply res_eq_refl.
Qed.

Lemma coboundary_trivial_char_zero :
  forall {G : Type} m (chi : G -> Z) (u : Z) (g : G),
  0 < m ->
  res_eq m (chi g) 1 ->
  res_eq m (coboundary chi u g) 0.
Proof.
  intros G m chi u g Hm Hchi.
  unfold coboundary.
  eapply res_eq_trans.
  - apply res_mul_compat; [exact Hm | | apply res_eq_refl].
    apply res_sub_compat; [exact Hm | exact Hchi | apply res_eq_refl].
  - replace ((1 - 1) * u) with 0 by ring. apply res_eq_refl.
Qed.

Theorem cocycle_trivial_char_hom :
  forall {G : Type} m (mulG : G -> G -> G) (chi c : G -> Z),
  0 < m ->
  (forall g, res_eq m (chi g) 1) ->
  (is_1_cocycle m mulG chi c <->
   forall g h, res_eq m (c (mulG g h)) (c g + c h)).
Proof.
  intros G m mulG chi c Hm Hchi. split; intros H g h.
  - eapply res_eq_trans; [apply H |].
    apply res_add_compat; [exact Hm | apply res_eq_refl |].
    eapply res_eq_trans.
    + apply res_mul_compat; [exact Hm | apply Hchi | apply res_eq_refl].
    + replace (1 * c h) with (c h) by ring. apply res_eq_refl.
  - eapply res_eq_trans; [apply H |].
    apply res_add_compat; [exact Hm | apply res_eq_refl |].
    eapply res_eq_trans; [| apply res_eq_sym;
      apply res_mul_compat; [exact Hm | apply Hchi | apply res_eq_refl]].
    replace (1 * c h) with (c h) by ring. apply res_eq_refl.
Qed.

(** ========================================================================= *)
(** 3. PULLBACK, CYCLIC TATE NORM-KERNEL & FINITE CORESTRICTION SUMS          *)
(** ========================================================================= *)

Theorem cocycle_pullback :
  forall {H G : Type} m (mulH : H -> H -> H) (mulG : G -> G -> G)
    (phi : H -> G) (chi c : G -> Z),
  (forall x y, phi (mulH x y) = mulG (phi x) (phi y)) ->
  is_1_cocycle m mulG chi c ->
  is_1_cocycle m mulH (fun x => chi (phi x)) (fun x => c (phi x)).
Proof.
  intros H G m mulH mulG phi chi c Hhom Hcoc x y.
  rewrite Hhom. apply Hcoc.
Qed.

Theorem cohom_eq_pullback :
  forall {H G : Type} (m : Z) (phi : H -> G) (chi c1 c2 : G -> Z),
  cohom_eq m chi c1 c2 ->
  cohom_eq m (fun x => chi (phi x)) (fun x => c1 (phi x)) (fun x => c2 (phi x)).
Proof.
  intros H G m phi chi c1 c2 [u Hu].
  exists u. intros x. unfold coboundary in *. apply Hu.
Qed.

Fixpoint powG {G : Type} (mulG : G -> G -> G) (idG g : G) (n : nat) : G :=
  match n with
  | O => idG
  | S n' => mulG g (powG mulG idG g n')
  end.

Fixpoint norm_sum {G : Type} (chi : G -> Z) (g : G) (n : nat) : Z :=
  match n with
  | O => 0
  | S n' => 1 + chi g * norm_sum chi g n'
  end.

Theorem cyclic_iter_cocycle_formula :
  forall {G : Type} m (mulG : G -> G -> G) (idG : G) (chi c : G -> Z) (g : G) (n : nat),
  0 < m ->
  mulG idG idG = idG ->
  is_res_char m mulG idG chi ->
  is_1_cocycle m mulG chi c ->
  res_eq m (c (powG mulG idG g n)) (norm_sum chi g n * c g).
Proof.
  intros G m mulG idG chi c g n Hm Hid Hchi Hcoc.
  induction n as [| n' IH]; cbn [powG norm_sum].
  - replace (0 * c g) with 0 by ring.
    eapply cocycle_id_zero; eassumption.
  - eapply res_eq_trans; [apply Hcoc |].
    eapply res_eq_trans.
    + apply res_add_compat; [exact Hm | apply res_eq_refl |].
      apply res_mul_compat; [exact Hm | apply res_eq_refl | exact IH].
    + replace (c g + chi g * (norm_sum chi g n' * c g))
         with ((1 + chi g * norm_sum chi g n') * c g) by ring.
      apply res_eq_refl.
Qed.

Theorem norm_sum_trivial_char : forall {G : Type} m (chi : G -> Z) (g : G) (n : nat),
  0 < m ->
  res_eq m (chi g) 1 ->
  res_eq m (norm_sum chi g n) (Z.of_nat n).
Proof.
  intros G m chi g n Hm Hchi.
  induction n as [| n' IH]; cbn [norm_sum].
  - apply res_eq_refl.
  - rewrite Nat2Z.inj_succ.
    eapply res_eq_trans.
    + apply res_add_compat; [exact Hm | apply res_eq_refl |].
      apply res_mul_compat; [exact Hm | exact Hchi | exact IH].
    + replace (1 + 1 * Z.of_nat n') with (Z.succ (Z.of_nat n')) by ring.
      apply res_eq_refl.
Qed.

Theorem cyclic_order_norm_kernel :
  forall {G : Type} m (mulG : G -> G -> G) (idG : G) (chi c : G -> Z) (g : G) (d : nat),
  0 < m ->
  mulG idG idG = idG ->
  is_res_char m mulG idG chi ->
  is_1_cocycle m mulG chi c ->
  powG mulG idG g d = idG ->
  res_eq m (norm_sum chi g d * c g) 0.
Proof.
  intros G m mulG idG chi c g d Hm Hid Hchi Hcoc Hord.
  eapply res_eq_trans.
  - apply res_eq_sym.
    eapply cyclic_iter_cocycle_formula; eassumption.
  - rewrite Hord.
    eapply cocycle_id_zero; eassumption.
Qed.

Fixpoint cocycle_list_sum {G : Type} (cs : list (G -> Z)) (g : G) : Z :=
  match cs with
  | [] => 0
  | c :: tl => c g + cocycle_list_sum tl g
  end.

Theorem cocycle_list_sum_is_cocycle :
  forall {G : Type} m (mulG : G -> G -> G) (chi : G -> Z) (cs : list (G -> Z)),
  0 < m ->
  Forall (is_1_cocycle m mulG chi) cs ->
  is_1_cocycle m mulG chi (cocycle_list_sum cs).
Proof.
  intros G m mulG chi cs Hm Hcs.
  induction Hcs as [| c tl Hc Htl IH]; cbn [cocycle_list_sum].
  - apply cocycle_zero. exact Hm.
  - apply cocycle_add; assumption.
Qed.

Fixpoint list_sum_Z (us : list Z) : Z :=
  match us with
  | [] => 0
  | u :: tl => u + list_sum_Z tl
  end.

Theorem coboundary_list_sum :
  forall {G : Type} (chi : G -> Z) (us : list Z) (g : G),
  cocycle_list_sum (map (coboundary chi) us) g =
  coboundary chi (list_sum_Z us) g.
Proof.
  intros G chi us g. induction us as [| u tl IH]; simpl; unfold coboundary in *.
  - ring.
  - rewrite IH. ring.
Qed.
