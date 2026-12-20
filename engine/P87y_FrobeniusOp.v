(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87y_FrobeniusOp.v — Universal Frobenius Endomorphism Operator Composed on
 *   [P02d_IntegerMaster], [N12_QuadraticLine], and [P87s_KuttakaModularInversion].
 *
 *  Zero [Reals] dependency (100% pure [Z]/[nat] extractable),
 *  zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Lia.
From SBP Require Import N12_QuadraticLine N13_SignedCFLine
                        N19_ResidueModLine N20_AffineCocycleLine
                        P02_MasterCylinder P02d_IntegerMaster
                        P87s_KuttakaModularInversion.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. FROBENIUS ENDOMORPHISM [frob_mod p a = a^p mod p] ON [N12]             *)
(** ========================================================================= *)

Definition frob_mod (p a : Z) : Z :=
  Zpow_mod a (Z.to_nat p) p.

(** Fermat's Little Theorem in Frobenius form: for EVERY prime [p] and EVERY [a],
    [frob_mod p a = a mod p]. *)
Theorem frob_mod_id : forall p a,
  Z.prime p ->
  frob_mod p a = a mod p.
Proof.
  intros p a Hp.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  unfold frob_mod.
  rewrite Zpow_mod_eq_pow, Z2Nat.id by lia.
  apply fermat_pow_p; exact Hp.
Qed.

(** Additive Frobenius homomorphism (Freshman's Dream):
    [frob_mod p (a + b) = (frob_mod p a + frob_mod p b) mod p]. *)
Theorem frob_mod_add : forall p a b,
  Z.prime p ->
  frob_mod p (a + b) = (frob_mod p a + frob_mod p b) mod p.
Proof.
  intros p a b Hp.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  rewrite !frob_mod_id by exact Hp.
  rewrite Z.add_mod by lia. reflexivity.
Qed.

(** Multiplicative Frobenius homomorphism:
    [frob_mod p (a * b) = (frob_mod p a * frob_mod p b) mod p]. *)
Theorem frob_mod_mul : forall p a b,
  Z.prime p ->
  frob_mod p (a * b) = (frob_mod p a * frob_mod p b) mod p.
Proof.
  intros p a b Hp.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  unfold frob_mod. apply Zpow_mod_mul; lia.
Qed.

(** Frobenius commutes with *kuttaka* modular inversion ([P87s]):
    [(frob_mod p a * frob_mod p (kuttaka_inv p a)) mod p = 1]. *)
Theorem frob_mod_kuttaka_inv : forall p a,
  Z.prime p -> a mod p <> 0 ->
  frob_mod p (kuttaka_inv p a) = kuttaka_inv p a mod p /\
  (frob_mod p a * frob_mod p (kuttaka_inv p a)) mod p = 1.
Proof.
  intros p a Hp Ha.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  split; [apply frob_mod_id; exact Hp |].
  rewrite <- frob_mod_mul by exact Hp.
  rewrite frob_mod_id by exact Hp.
  apply kuttaka_inv_spec; assumption.
Qed.

(** Half-Frobenius / Euler dichotomy split on odd primes [p > 2]:
    squaring the half-Frobenius [r = a^((p-1)/2) mod p] yields [1],
    and multiplying by [a] recovers [frob_mod p a]. *)
Theorem frob_euler_half_split : forall p a,
  Z.prime p -> 2 < p -> a mod p <> 0 ->
  let r := Zpow_mod a (Z.to_nat ((p - 1) / 2)) p in
  (r * r) mod p = 1 /\ (a * (r * r)) mod p = frob_mod p a.
Proof.
  intros p a Hp Hp2 Ha r.
  assert (Hr2 : (r * r) mod p = 1).
  { destruct (euler_dichotomy p a Hp Hp2 Ha) as [H1 | Hm1].
    - fold r in H1. rewrite H1. apply Z.mod_small; lia.
    - fold r in Hm1. rewrite Hm1.
      replace ((p - 1) * (p - 1)) with (1 + (p - 2) * p) by ring.
      rewrite Z.mod_add, Z.mod_small by lia; reflexivity. }
  split; [exact Hr2 |].
  rewrite Z.mul_mod, Hr2, Z.mul_1_r, Z.mod_mod by lia.
  symmetry; apply frob_mod_id; exact Hp.
Qed.

(** ========================================================================= *)
(** 2. FROBENIUS ACTION ON [P02d_IntegerMaster.int_master]                    *)
(** ========================================================================= *)

(** Apply local Frobenius [w |-> w^p mod p] on the integer master word [im_w]
    in ring mode [dc_mode_ring (im_p m)]. *)
Definition im_frob (m : int_master) : int_master :=
  let c := im_cyl m in
  let p := dc_p c in
  mk_int_master
    (mk_discrete_cyl (dc_W c) (frob_mod p (dc_w c)) (dc_n c) p)
    (dc_mode_ring p).

Fixpoint im_frob_iter (k : nat) (m : int_master) : int_master :=
  match k with
  | O => m
  | S k' => im_frob_iter k' (im_frob m)
  end.

Theorem im_frob_word : forall m,
  Z.prime (im_p m) ->
  im_w (im_frob m) = im_w m mod im_p m.
Proof.
  intros m Hp. unfold im_frob, im_w, im_p in *. cbn [im_cyl dc_w].
  apply frob_mod_id; exact Hp.
Qed.

Theorem im_frob_idempotent : forall m,
  Z.prime (im_p m) ->
  im_w (im_frob (im_frob m)) = im_w (im_frob m).
Proof.
  intros m Hp.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  assert (Hp' : Z.prime (im_p (im_frob m))) by exact Hp.
  rewrite im_frob_word by exact Hp'.
  rewrite im_frob_word by exact Hp.
  unfold im_p, im_frob in *. cbn [im_cyl dc_p] in *.
  apply Z.mod_mod; lia.
Qed.

(** Frobenius commutes with [im_step] in [dc_mode_ring p]. *)
Theorem im_frob_step_ring_hom : forall c inp,
  Z.prime (dc_p c) ->
  let m := mk_int_master c (dc_mode_ring (dc_p c)) in
  im_w (im_frob (im_step m inp)) =
  (im_w (im_frob m) + frob_mod (dc_p c) inp) mod dc_p c.
Proof.
  intros c inp Hp m.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  assert (Hpm : Z.prime (im_p m)) by exact Hp.
  assert (Hps : Z.prime (im_p (im_step m inp))) by exact Hp.
  rewrite im_frob_word by exact Hps.
  rewrite im_frob_word by exact Hpm.
  rewrite frob_mod_id by exact Hp.
  unfold m. rewrite im_step_ring_exact.
  unfold im_p, im_w, im_step, dc_mode_step, dc_mode_ring.
  cbn [im_cyl dcs_cyl dc_p dc_w].
  rewrite Z.mod_mod, Z.add_mod by lia. reflexivity.
Qed.

(** Frobenius-Euler compatibility on [int_master]: raising the natural index
    [im_n m] to the [p]-th power via [im_euler_pow] agrees mod [p] with the
    local Frobenius residue [im_n m mod p]. *)
Theorem im_frob_euler_compat : forall m,
  Z.prime (im_p m) ->
  Z.of_nat (im_n (im_euler_pow (Z.to_nat (im_p m)) m)) mod im_p m =
  Z.of_nat (im_n m) mod im_p m.
Proof.
  intros m Hp.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  unfold im_n, im_euler_pow, dc_euler_pow. cbn [im_cyl dc_n].
  rewrite Nat2Z.inj_pow, Z2Nat.id by lia.
  apply fermat_pow_p; exact Hp.
Qed.

(** ========================================================================= *)
(** 3. 2x2 FROBENIUS EULER CONGRUENCE & UPPER-TRIANGULAR EXTENSIONS           *)
(** ========================================================================= *)

Definition mat2_res_eq (m : Z) (A B : mat2) : Prop :=
  res_eq m (m11 A) (m11 B) /\
  res_eq m (m12 A) (m12 B) /\
  res_eq m (m21 A) (m21 B) /\
  res_eq m (m22 A) (m22 B).

Definition frob_euler_cong (m : Z) (A B : mat2) : Prop :=
  res_eq m (mat2_trace A) (mat2_trace B) /\
  res_eq m (mat2_det A) (mat2_det B).

Theorem frob_euler_cong_poly : forall m A B z,
  0 < m ->
  frob_euler_cong m A B ->
  res_eq m (mat2_euler_poly A z) (mat2_euler_poly B z).
Proof.
  intros m A B z Hm [Htr Hdet].
  rewrite !mat2_euler_poly_char.
  apply res_add_compat; [exact Hm | |].
  - apply res_sub_compat; [exact Hm | apply res_eq_refl |].
    apply res_mul_compat; [exact Hm | exact Htr | apply res_eq_refl].
  - apply res_mul_compat; [exact Hm | | apply res_eq_refl].
    apply res_mul_compat; [exact Hm | exact Hdet | apply res_eq_refl].
Qed.

Definition frob_ext_mat {G : Type} (chi c : G -> Z) (g : G) : mat2 :=
  affine_mat (chi g) (c g).

Theorem frob_ext_hom_iff_cocycle : forall {G : Type} m (mulG : G -> G -> G) (idG : G)
    (chi c : G -> Z),
  0 < m ->
  is_res_char m mulG idG chi ->
  ((forall g h, mat2_res_eq m (frob_ext_mat chi c (mulG g h))
                              (mat2_mul (frob_ext_mat chi c g) (frob_ext_mat chi c h))) <->
   is_1_cocycle m mulG chi c).
Proof.
  intros G m mulG idG chi c Hm [_ Hchi].
  split.
  - intros Hhom g h.
    destruct (Hhom g h) as [_ [H12 _]].
    unfold frob_ext_mat in H12.
    rewrite affine_mat_mul in H12.
    exact H12.
  - intros Hcoc g h.
    unfold frob_ext_mat. rewrite affine_mat_mul.
    unfold mat2_res_eq, affine_mat; cbn [m11 m12 m21 m22].
    split; [apply Hchi | split; [apply Hcoc | split; apply res_eq_refl]].
Qed.

(** Every upper-triangular extension is Euler-congruent to the split diagonal. *)
Theorem frob_ext_euler_cong_split : forall {G : Type} m (chi c : G -> Z) (g : G),
  frob_euler_cong m (frob_ext_mat chi c g) (frob_ext_mat chi (fun _ => 0) g).
Proof.
  intros G m chi c g.
  unfold frob_euler_cong, frob_ext_mat.
  rewrite !affine_mat_trace, !affine_mat_det.
  split; apply res_eq_refl.
Qed.

