(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108s1_FiniteConductorCore.v — Finite Conductor Minimal Descent,
 *   Source Mask / Deletion, Twist Factorization & Unit-Invariant Eisenstein Characters.
 *
 *  Decomposed core of [P108s_FiniteConductorIdealChar], built on pure-Kuttaka
 *  [N13f_KuttakaCoprimeLiftLine]:
 *    1. Minimal conductor extraction ([exists_primitive_conductor_with_mask]) and
 *       twisted product factorization ([exists_primitive_product_associate]).
 *    2. Unit-invariant multiplicative characters on [N21a_EisensteinNormParityLine.eis_int]
 *       (associate invariance, source mask, finite deletion, product bound).
 *
 *  Zero Admitted, zero custom Axiom (only Stdlib Classical), zero Parameter, zero vm_compute.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith List Lia Reals Lra Wf_nat Classical.
From SBP Require Import N05_ContinuousLine N13a_KuttakaSolverLine N13f_KuttakaCoprimeLiftLine
                        N21a_EisensteinNormParityLine P00R_CylinderEquivalence
                        P87d_EtaZeroMirror P87k_DirichletCylinderL.
Import ListNotations.

Open Scope R_scope.

(* ============================================================================
 * Section 1: Coprime Support, Conductor Factoring & Minimal Primitive Descent
 * ============================================================================ *)

Definition coprime_supported (M : nat) (chi : nat -> cyl_val) : Prop :=
  is_dirichlet_cyl M chi /\
  forall n : nat, Nat.gcd n M <> 1%nat -> chi n = cyl_zero.

Definition principal_cyl (M : nat) (n : nat) : cyl_val :=
  if Nat.eqb (Nat.gcd n M) 1%nat then cyl_finite 0 0 else cyl_zero.

Theorem principal_cyl_coprime_supported : forall M : nat,
  (1 <= M)%nat -> coprime_supported M (principal_cyl M).
Proof.
  intros M HM. split.
  - constructor; [exact HM | | | |].
    + intro n. unfold principal_cyl, cyl_is_unit_or_zero.
      destruct (Nat.eqb (Nat.gcd n M) 1%nat); [reflexivity | exact I].
    + unfold principal_cyl. rewrite nat_gcd_1_l. cbn [Nat.eqb]. apply cyl_equiv_refl.
    + intros m n. unfold principal_cyl.
      destruct (Nat.eqb_spec (Nat.gcd (m * n)%nat M) 1%nat) as [Hmn | Hmn].
      * apply (proj1 (nat_gcd_1_mul_iff m n M)) in Hmn as [Hm Hn].
        rewrite (proj2 (Nat.eqb_eq (Nat.gcd m M) 1%nat) Hm),
                (proj2 (Nat.eqb_eq (Nat.gcd n M) 1%nat) Hn).
        apply (proj2 (cyl_equiv_iff_decode_eq _ _)).
        rewrite cyl_mul_decode.
        unfold cyl_decode, c_mul; cbn [fst snd].
        destruct (ccx_0_1_eval 0 0) as [Hr Hi]; rewrite Hr, Hi, exp_0, cos_0, sin_0.
        f_equal; ring.
      * destruct (Nat.eqb_spec (Nat.gcd m M) 1%nat) as [Hm | Hm];
          destruct (Nat.eqb_spec (Nat.gcd n M) 1%nat) as [Hn | Hn];
          try (exfalso; apply Hmn; apply (proj2 (nat_gcd_1_mul_iff m n M)); split; assumption);
          apply (proj2 (cyl_equiv_iff_decode_eq _ _)); rewrite cyl_mul_decode;
          unfold cyl_decode, c_mul; cbn [fst snd]; f_equal; ring.
    + intro n. unfold principal_cyl.
      rewrite nat_gcd_add_r. apply cyl_equiv_refl.
  - intros n Hne. unfold principal_cyl.
    rewrite (proj2 (Nat.eqb_neq (Nat.gcd n M) 1%nat) Hne). reflexivity.
Qed.

Definition factors_through_mod (M d : nat) (chi : nat -> cyl_val) : Prop :=
  (1 <= d)%nat /\ Nat.divide d M /\
  forall u : nat, Nat.gcd u M = 1%nat -> (u mod d = 1 mod d)%nat -> cyl_equiv (chi u) (cyl_finite 0 0).

Lemma dirichlet_cyl_add_mul_per : forall (M : nat) (chi : nat -> cyl_val) (n k : nat),
  is_dirichlet_cyl M chi ->
  cyl_equiv (chi (n + k * M)%nat) (chi n).
Proof.
  intros M chi n k Hchi. induction k as [| k' IH].
  - replace (n + 0 * M)%nat with n by lia. apply cyl_equiv_refl.
  - replace (n + S k' * M)%nat with ((n + k' * M) + M)%nat by lia.
    eapply cyl_equiv_trans; [apply (dchi_per _ _ Hchi) | exact IH].
Qed.

Lemma dirichlet_cyl_mod_equiv : forall (M : nat) (chi : nat -> cyl_val) (n : nat),
  is_dirichlet_cyl M chi ->
  cyl_equiv (chi n) (chi (n mod M)%nat).
Proof.
  intros M chi n Hchi.
  pose proof (dchi_mod_pos _ _ Hchi) as HM.
  pose proof (Nat.div_mod n M ltac:(lia)) as Hdm.
  rewrite Hdm at 1.
  rewrite Nat.add_comm, Nat.mul_comm.
  apply dirichlet_cyl_add_mul_per; exact Hchi.
Qed.

Theorem factors_through_mod_self : forall M chi,
  is_dirichlet_cyl M chi -> factors_through_mod M M chi.
Proof.
  intros M chi Hchi.
  split; [apply (dchi_mod_pos _ _ Hchi) |].
  split; [apply Nat.divide_refl |].
  intros u _ Hu.
  eapply cyl_equiv_trans; [apply (dirichlet_cyl_mod_equiv M chi u Hchi) |].
  rewrite Hu.
  eapply cyl_equiv_trans; [apply cyl_equiv_sym, (dirichlet_cyl_mod_equiv M chi 1%nat Hchi) |].
  apply (dchi_one _ _ Hchi).
Qed.

Theorem factors_through_mod_mono : forall M d1 d2 chi,
  (1 <= M)%nat -> (1 <= d1)%nat -> Nat.divide d1 d2 -> Nat.divide d2 M ->
  factors_through_mod M d1 chi -> factors_through_mod M d2 chi.
Proof.
  intros M d1 d2 chi HM Hd1 Hd1d2 Hd2M [_ [_ Hfac]].
  assert (Hd2 : (1 <= d2)%nat).
  { destruct d2; [destruct Hd2M as [q Hq]; rewrite Nat.mul_0_r in Hq; lia | lia]. }
  split; [exact Hd2 | split; [exact Hd2M |]].
  intros u Hu Hmod. apply Hfac; [exact Hu |].
  rewrite <- (nat_mod_divide u d1 d2 Hd1 Hd2 Hd1d2), Hmod.
  apply nat_mod_divide; assumption.
Qed.

Lemma cyl_equiv_mul_1_l : forall v : cyl_val,
  cyl_equiv (cyl_mul (cyl_finite 0 0) v) v.
Proof.
  intro v. apply (proj2 (cyl_equiv_iff_decode_eq _ _)).
  rewrite cyl_mul_decode.
  assert (Hdec : cyl_decode (cyl_finite 0 0) = (1, 0)).
  { unfold cyl_decode; destruct (ccx_0_1_eval 0 0) as [Hr Hi]; rewrite Hr, Hi, exp_0, cos_0, sin_0; f_equal; ring. }
  rewrite Hdec. destruct (cyl_decode v); unfold c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Theorem factors_through_mod_iff_congr : forall M d chi,
  is_dirichlet_cyl M chi ->
  (1 <= d)%nat ->
  Nat.divide d M ->
  factors_through_mod M d chi <->
  (forall u v : nat,
     Nat.gcd u M = 1%nat ->
     Nat.gcd v M = 1%nat ->
     (u mod d = v mod d)%nat ->
     cyl_equiv (chi u) (chi v)).
Proof.
  intros M d chi Hchi Hd HdM.
  pose proof (dchi_mod_pos _ _ Hchi) as HM.
  split.
  - intros [_ [_ Hfac]] u v Hu Hv Hmod.
    destruct (nat_mod_inv_spec M v HM Hv) as [Hvinv Hginv].
    set (w := nat_mod_inv M v) in *.
    assert (Huw_gcd : Nat.gcd (u * w)%nat M = 1%nat)
      by (apply (proj2 (nat_gcd_1_mul_iff u w M)); split; assumption).
    assert (Huw_mod : ((u * w) mod d = 1 mod d)%nat).
    { rewrite <- Nat.Div0.mul_mod_idemp_l, Hmod, Nat.Div0.mul_mod_idemp_l.
      rewrite <- (nat_mod_divide (v * w)%nat d M Hd HM HdM), Hvinv.
      apply nat_mod_divide; assumption. }
    pose proof (Hfac (u * w)%nat Huw_gcd Huw_mod) as H1.
    assert (Hmul1 : cyl_equiv (cyl_mul (chi u) (chi w)) (cyl_finite 0 0)).
    { eapply cyl_equiv_trans; [apply cyl_equiv_sym, (dchi_mul _ _ Hchi u w) | exact H1]. }
    assert (Hvw_cyl : cyl_equiv (chi (v * w)%nat) (cyl_finite 0 0)).
    { eapply cyl_equiv_trans; [apply (dirichlet_cyl_mod_equiv M chi (v * w)%nat Hchi) |].
      rewrite Hvinv.
      eapply cyl_equiv_trans; [apply cyl_equiv_sym, (dirichlet_cyl_mod_equiv M chi 1%nat Hchi) |].
      apply (dchi_one _ _ Hchi). }
    assert (Hmul2 : cyl_equiv (cyl_mul (chi v) (chi w)) (cyl_finite 0 0)).
    { eapply cyl_equiv_trans; [apply cyl_equiv_sym, (dchi_mul _ _ Hchi v w) | exact Hvw_cyl]. }
    apply (proj1 (cyl_equiv_iff_decode_eq _ _)) in Hmul1.
    apply (proj1 (cyl_equiv_iff_decode_eq _ _)) in Hmul2.
    rewrite cyl_mul_decode in Hmul1, Hmul2.
    assert (Hdec0 : cyl_decode (cyl_finite 0 0) = (1, 0)).
    { unfold cyl_decode; destruct (ccx_0_1_eval 0 0) as [Hr Hi]; rewrite Hr, Hi, exp_0, cos_0, sin_0; f_equal; ring. }
    rewrite Hdec0 in Hmul1, Hmul2.
    assert (Hw_nz : cyl_decode (chi w) <> c_zero).
    { intro Hz. rewrite Hz in Hmul2. unfold c_mul, c_zero in Hmul2; cbn [fst snd] in Hmul2.
      apply (f_equal fst) in Hmul2; cbn [fst] in Hmul2; lra. }
    assert (Hdiff0 : c_mul (c_sub (cyl_decode (chi u)) (cyl_decode (chi v))) (cyl_decode (chi w)) = c_zero).
    { destruct (cyl_decode (chi u)), (cyl_decode (chi v)), (cyl_decode (chi w)).
      unfold c_sub, c_mul, c_zero in *; cbn [fst snd] in *.
      pose proof (f_equal fst Hmul1) as H1r; pose proof (f_equal snd Hmul1) as H1i;
      pose proof (f_equal fst Hmul2) as H2r; pose proof (f_equal snd Hmul2) as H2i;
      cbn [fst snd] in H1r, H1i, H2r, H2i.
      f_equal; lra. }
    apply (proj1 (P87d_EtaZeroMirror.c_mul_zero_iff _ _)) in Hdiff0 as [Hsub | Hw0];
      [| contradiction].
    apply (proj2 (cyl_equiv_iff_decode_eq _ _)).
    destruct (cyl_decode (chi u)), (cyl_decode (chi v)).
    unfold c_sub, c_zero in Hsub; cbn [fst snd] in Hsub.
    pose proof (f_equal fst Hsub) as Hr; pose proof (f_equal snd Hsub) as Hi;
      cbn [fst snd] in Hr, Hi.
    f_equal; lra.
  - intro Hcongr. split; [exact Hd | split; [exact HdM |]].
    intros u Hu Hmod.
    eapply cyl_equiv_trans; [apply (Hcongr u 1%nat Hu (nat_gcd_1_l M) Hmod) |].
    apply (dchi_one _ _ Hchi).
Qed.

Definition is_primitive_mod (M : nat) (chi : nat -> cyl_val) : Prop :=
  coprime_supported M chi /\
  forall d : nat, factors_through_mod M d chi -> d = M.

Definition induced_primitive_cyl (M f : nat) (chi : nat -> cyl_val) (n : nat) : cyl_val :=
  if Nat.eqb (Nat.gcd n f) 1%nat then chi (kuttaka_coprime_lift n f M) else cyl_zero.

Lemma exists_least_nat : forall P : nat -> Prop,
  (exists n : nat, P n) ->
  exists m : nat, P m /\ forall k : nat, (k < m)%nat -> ~ P k.
Proof.
  intros P [n Hn]. revert Hn.
  induction n as [n IH] using lt_wf_ind.
  intro Hn.
  destruct (classic (exists k : nat, (k < n)%nat /\ P k)) as [[k [Hk Hpk]] | Hmin].
  - exact (IH k Hk Hpk).
  - exists n. split; [exact Hn |].
    intros k Hk Hpk. apply Hmin. exists k. exact (conj Hk Hpk).
Qed.

Lemma induced_primitive_cyl_is_primitive : forall M f chi,
  (1 <= M)%nat ->
  coprime_supported M chi ->
  factors_through_mod M f chi ->
  (forall d : nat, factors_through_mod M d chi -> (f <= d)%nat) ->
  is_primitive_mod f (induced_primitive_cyl M f chi).
Proof.
  intros M f chi HM [Hchi Hsup] [Hf1 [HfM Hfac]] Hmin.
  pose proof (proj1 (factors_through_mod_iff_congr M f chi Hchi Hf1 HfM)
                    (conj Hf1 (conj HfM Hfac))) as Hcongr.
  assert (Hcop : coprime_supported f (induced_primitive_cyl M f chi)).
  { split.
    - constructor; [exact Hf1 | | | |].
      + intro n. unfold induced_primitive_cyl, cyl_is_unit_or_zero.
        destruct (Nat.eqb (Nat.gcd n f) 1%nat); [apply (dchi_unit _ _ Hchi) | exact I].
      + unfold induced_primitive_cyl. rewrite nat_gcd_1_l. cbn [Nat.eqb].
        apply Hfac.
        * apply kuttaka_coprime_lift_gcd; try assumption; apply nat_gcd_1_l.
        * apply kuttaka_coprime_lift_mod; exact Hf1.
      + intros m n. unfold induced_primitive_cyl.
        destruct (Nat.eqb_spec (Nat.gcd (m * n)%nat f) 1%nat) as [Hmn | Hmn].
        * apply (proj1 (nat_gcd_1_mul_iff m n f)) in Hmn as [Hm Hn].
          rewrite (proj2 (Nat.eqb_eq (Nat.gcd m f) 1%nat) Hm),
                  (proj2 (Nat.eqb_eq (Nat.gcd n f) 1%nat) Hn).
          set (u := kuttaka_coprime_lift m f M).
          set (v := kuttaka_coprime_lift n f M).
          set (w := kuttaka_coprime_lift (m * n)%nat f M).
          assert (Hu_g : Nat.gcd u M = 1%nat) by (apply kuttaka_coprime_lift_gcd; assumption).
          assert (Hv_g : Nat.gcd v M = 1%nat) by (apply kuttaka_coprime_lift_gcd; assumption).
          assert (Hw_g : Nat.gcd w M = 1%nat)
            by (apply kuttaka_coprime_lift_gcd; try assumption; apply (proj2 (nat_gcd_1_mul_iff m n f)); split; assumption).
          assert (Huv_g : Nat.gcd (u * v)%nat M = 1%nat)
            by (apply (proj2 (nat_gcd_1_mul_iff u v M)); split; assumption).
          assert (Hw_mod : (w mod f = (u * v) mod f)%nat).
          { unfold w, u, v.
            rewrite kuttaka_coprime_lift_mod by exact Hf1.
            rewrite (Nat.Div0.mul_mod (kuttaka_coprime_lift m f M) (kuttaka_coprime_lift n f M) f).
            rewrite !kuttaka_coprime_lift_mod by exact Hf1.
            apply Nat.Div0.mul_mod. }
          eapply cyl_equiv_trans; [apply (Hcongr w (u * v)%nat Hw_g Huv_g Hw_mod) |].
          apply (dchi_mul _ _ Hchi).
        * destruct (Nat.eqb_spec (Nat.gcd m f) 1%nat) as [Hm | Hm];
            destruct (Nat.eqb_spec (Nat.gcd n f) 1%nat) as [Hn | Hn];
            try (exfalso; apply Hmn; apply (proj2 (nat_gcd_1_mul_iff m n f)); split; assumption);
            apply (proj2 (cyl_equiv_iff_decode_eq _ _)); rewrite cyl_mul_decode;
            unfold cyl_decode, c_mul; cbn [fst snd]; f_equal; ring.
      + intro n. unfold induced_primitive_cyl.
        assert (Hgn : Nat.gcd (n + f)%nat f = Nat.gcd n f)
          by exact (nat_gcd_add_r n f).
        rewrite Hgn.
        destruct (Nat.eqb_spec (Nat.gcd n f) 1%nat) as [Hgn1 | Hgn1];
          [| apply cyl_equiv_refl].
        apply Hcongr.
        * apply kuttaka_coprime_lift_gcd; try assumption. rewrite Hgn. exact Hgn1.
        * apply kuttaka_coprime_lift_gcd; assumption.
        * rewrite !kuttaka_coprime_lift_mod by exact Hf1.
          replace (n + f)%nat with (n + 1 * f)%nat by lia.
          apply Nat.Div0.mod_add.
    - intros n Hne. unfold induced_primitive_cyl.
      rewrite (proj2 (Nat.eqb_neq (Nat.gcd n f) 1%nat) Hne). reflexivity. }
  split; [exact Hcop |].
  intros d [Hd1 [Hdf Hdfac]].
  assert (Hdm : factors_through_mod M d chi).
  { split; [exact Hd1 | split; [eapply Nat.divide_trans; eassumption |]].
    intros u HuM Hud.
    assert (Huf : Nat.gcd u f = 1%nat) by (exact (nat_gcd_1_divide_r u f M HuM HfM)).
    pose proof (Hdfac u Huf Hud) as Hphi_u.
    unfold induced_primitive_cyl in Hphi_u.
    rewrite (proj2 (Nat.eqb_eq (Nat.gcd u f) 1%nat) Huf) in Hphi_u.
    eapply cyl_equiv_trans; [| exact Hphi_u].
    apply Hcongr.
    - exact HuM.
    - apply kuttaka_coprime_lift_gcd; assumption.
    - symmetry. apply kuttaka_coprime_lift_mod; exact Hf1. }
  pose proof (Hmin d Hdm) as Hle.
  destruct Hdf as [q Hq].
  destruct q as [| q']; cbn [Nat.mul] in Hq; lia.
Qed.

Theorem exists_primitive_conductor_with_mask : forall M chi,
  (1 <= M)%nat ->
  coprime_supported M chi ->
  exists (f : nat) (phi : nat -> cyl_val),
    (1 <= f)%nat /\
    Nat.divide f M /\
    is_primitive_mod f phi /\
    (forall d : nat, factors_through_mod M d chi -> (f <= d)%nat) /\
    (forall n : nat,
       cyl_equiv (chi n) (if Nat.eqb (Nat.gcd n M) 1%nat then phi n else cyl_zero)) /\
    (forall n : nat,
       cyl_equiv (chi n) (cyl_mul (principal_cyl M n) (phi n))).
Proof.
  intros M chi HM [Hchi Hsup].
  destruct (exists_least_nat (fun d => factors_through_mod M d chi)
              (ex_intro _ M (factors_through_mod_self M chi Hchi)))
    as [f [Hf Hmin_lt]].
  assert (Hmin : forall d : nat, factors_through_mod M d chi -> (f <= d)%nat).
  { intros d Hd. destruct (le_lt_dec f d) as [Hle | Hlt]; [exact Hle |].
    exfalso. exact (Hmin_lt d Hlt Hd). }
  pose proof Hf as [Hf1 [HfM Hfac]].
  pose proof (proj1 (factors_through_mod_iff_congr M f chi Hchi Hf1 HfM) Hf) as Hcongr.
  exists f, (induced_primitive_cyl M f chi).
  split; [exact Hf1 |].
  split; [exact HfM |].
  split; [exact (induced_primitive_cyl_is_primitive M f chi HM (conj Hchi Hsup) Hf Hmin) |].
  split; [exact Hmin |].
  split.
  - intro n.
    destruct (Nat.eqb_spec (Nat.gcd n M) 1%nat) as [HnM | HnM].
    + unfold induced_primitive_cyl.
      assert (Hnf : Nat.gcd n f = 1%nat) by (exact (nat_gcd_1_divide_r n f M HnM HfM)).
      rewrite (proj2 (Nat.eqb_eq (Nat.gcd n f) 1%nat) Hnf).
      apply Hcongr; [exact HnM | apply kuttaka_coprime_lift_gcd; assumption | symmetry; apply kuttaka_coprime_lift_mod; exact Hf1].
    + rewrite (Hsup n HnM). apply cyl_equiv_refl.
  - intro n. unfold principal_cyl.
    destruct (Nat.eqb_spec (Nat.gcd n M) 1%nat) as [HnM | HnM].
    + unfold induced_primitive_cyl.
      assert (Hnf : Nat.gcd n f = 1%nat) by (exact (nat_gcd_1_divide_r n f M HnM HfM)).
      rewrite (proj2 (Nat.eqb_eq (Nat.gcd n f) 1%nat) Hnf).
      eapply cyl_equiv_trans; [| apply cyl_equiv_sym, cyl_equiv_mul_1_l].
      apply Hcongr; [exact HnM | apply kuttaka_coprime_lift_gcd; assumption | symmetry; apply kuttaka_coprime_lift_mod; exact Hf1].
    + rewrite (Hsup n HnM).
      apply (proj2 (cyl_equiv_iff_decode_eq _ _)).
      rewrite cyl_mul_decode. unfold cyl_decode, c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Theorem twist_cyl_coprime_supported : forall M N chi psi,
  coprime_supported M chi ->
  coprime_supported N psi ->
  coprime_supported (M * N)%nat (twist_cyl chi psi).
Proof.
  intros M N chi psi [Hchi Hsup1] [Hpsi Hsup2].
  split; [exact (twist_is_dirichlet_cyl M N chi psi Hchi Hpsi) |].
  intros n Hne. unfold twist_cyl.
  destruct (Nat.eq_dec (Nat.gcd n M) 1%nat) as [HgM | HgM];
    [destruct (Nat.eq_dec (Nat.gcd n N) 1%nat) as [HgN | HgN] |].
  - exfalso. apply Hne.
    rewrite Nat.gcd_comm. apply (proj2 (nat_gcd_1_mul_iff M N n)).
    split; rewrite Nat.gcd_comm; assumption.
  - rewrite (Hsup2 n HgN). destruct (chi n); reflexivity.
  - rewrite (Hsup1 n HgM). reflexivity.
Qed.

Theorem exists_primitive_product_associate : forall M N chi psi,
  (1 <= M)%nat ->
  (1 <= N)%nat ->
  coprime_supported M chi ->
  coprime_supported N psi ->
  exists (f : nat) (phi : nat -> cyl_val),
    (1 <= f)%nat /\
    Nat.divide f (M * N)%nat /\
    (f <= M * N)%nat /\
    is_primitive_mod f phi /\
    (forall n : nat,
       cyl_equiv (twist_cyl chi psi n)
                 (if Nat.eqb (Nat.gcd n (M * N)%nat) 1%nat then phi n else cyl_zero)) /\
    (forall n : nat,
       cyl_equiv (twist_cyl chi psi n)
                 (cyl_mul (principal_cyl (M * N)%nat n) (phi n))).
Proof.
  intros M N chi psi HM HN Hchi Hpsi.
  assert (HMN : (1 <= M * N)%nat) by (destruct M; [lia | destruct N; [lia | cbn [Nat.mul]; lia]]).
  destruct (exists_primitive_conductor_with_mask (M * N)%nat (twist_cyl chi psi) HMN
              (twist_cyl_coprime_supported M N chi psi Hchi Hpsi))
    as [f [phi [Hf1 [HfMN [Hprim [Hmin [Hmask Hdel]]]]]]].
  assert (Hf_le : (f <= M * N)%nat)
    by (destruct HfMN as [k Hk]; destruct k as [| k']; cbn [Nat.mul] in Hk; lia).
  exists f, phi.
  exact (conj Hf1 (conj HfMN (conj Hf_le (conj Hprim (conj Hmask Hdel))))).
Qed.

(* ============================================================================
 * Section 2: Unit-Invariant Eisenstein Characters
 *            (DirichletL/IdealCharacter.lean + N21a_EisensteinNormParityLine)
 * ============================================================================ *)

Definition eis_associated (x y : eis_int) : Prop :=
  exists u : eis_int, eis_norm u = 1%Z /\ y = eis_mul u x.

Definition eis_mul_char (chi : eis_int -> C) : Prop :=
  chi eis_zero = c_zero /\
  chi eis_one = c_one /\
  (forall x y : eis_int, chi (eis_mul x y) = c_mul (chi x) (chi y)) /\
  (forall x : eis_int, c_abs (chi x) <= 1).

Definition eis_unit_invariant (chi : eis_int -> C) : Prop :=
  forall u : eis_int, eis_norm u = 1%Z -> chi u = c_one.

Lemma eis_associated_refl : forall x : eis_int, eis_associated x x.
Proof.
  intro x. exists eis_one. split; [reflexivity | symmetry; apply eis_mul_1_l].
Qed.

Lemma eis_associated_sym : forall x y : eis_int,
  eis_associated x y -> eis_associated y x.
Proof.
  intros x y [u [Hu ->]].
  exists (eis_conj u).
  assert (Hinv : eis_mul (eis_conj u) u = eis_one).
  { rewrite eis_mul_comm, eis_mul_conj_eq_norm, Hu. reflexivity. }
  assert (Hnu : eis_norm (eis_conj u) = 1%Z).
  { pose proof (eis_norm_mul (eis_conj u) u) as Hnm.
    rewrite Hinv, Hu in Hnm. change (eis_norm eis_one) with 1%Z in Hnm. lia. }
  split; [exact Hnu |].
  rewrite <- eis_mul_assoc, Hinv, eis_mul_1_l. reflexivity.
Qed.

Lemma eis_associated_trans : forall x y z : eis_int,
  eis_associated x y -> eis_associated y z -> eis_associated x z.
Proof.
  intros x y z [u1 [Hu1 ->]] [u2 [Hu2 ->]].
  exists (eis_mul u2 u1).
  split; [rewrite eis_norm_mul, Hu2, Hu1; reflexivity | rewrite eis_mul_assoc; reflexivity].
Qed.

Theorem eis_char_eq_of_associated : forall (chi : eis_int -> C) (x y : eis_int),
  eis_mul_char chi ->
  eis_unit_invariant chi ->
  eis_associated x y ->
  chi x = chi y.
Proof.
  intros chi x y [_ [_ [Hmul _]]] Hinv [u [Hu ->]].
  rewrite Hmul, (Hinv u Hu).
  unfold c_mul, c_one; destruct (chi x); cbn [fst snd]; f_equal; ring.
Qed.

Theorem eis_char_source_mask_and_deletion :
  forall (chi phi : eis_int -> C) (cop : eis_int -> bool),
    (forall x : eis_int, chi x = if cop x then phi x else c_zero) ->
    forall x : eis_int,
      chi x = c_mul (if cop x then c_one else c_zero) (phi x).
Proof.
  intros chi phi cop Hmask x.
  rewrite Hmask. destruct (cop x); unfold c_mul, c_one, c_zero; destruct (phi x); cbn [fst snd]; f_equal; ring.
Qed.

Theorem eis_char_product_unit_invariant : forall (chi psi : eis_int -> C),
  eis_mul_char chi ->
  eis_mul_char psi ->
  eis_unit_invariant chi ->
  eis_unit_invariant psi ->
  let prod := fun x => c_mul (chi x) (psi x) in
  eis_mul_char prod /\ eis_unit_invariant prod.
Proof.
  intros chi psi [Hc0 [Hc1 [Hcm Hcb]]] [Hp0 [Hp1 [Hpm Hpb]]] Hic Hip prod.
  split.
  - repeat split.
    + unfold prod. rewrite Hc0, Hp0. unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring.
    + unfold prod. rewrite Hc1, Hp1. unfold c_mul, c_one; cbn [fst snd]; f_equal; ring.
    + intros x y. unfold prod. rewrite Hcm, Hpm.
      destruct (chi x), (chi y), (psi x), (psi y); unfold c_mul; cbn [fst snd]; f_equal; ring.
    + intro x. unfold prod. rewrite c_abs_mul.
      pose proof (c_abs_nonneg (chi x)) as Ha1.
      pose proof (c_abs_nonneg (psi x)) as Ha2.
      pose proof (Hcb x) as Hb1.
      pose proof (Hpb x) as Hb2.
      nra.
  - intros u Hu. unfold prod. rewrite (Hic u Hu), (Hip u Hu).
    unfold c_mul, c_one; cbn [fst snd]; f_equal; ring.
Qed.
