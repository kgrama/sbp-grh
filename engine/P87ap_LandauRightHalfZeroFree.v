(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap_LandauRightHalfZeroFree.v — Unconditional theorem discharging
    Axiom 2 ([grh_axiom_2_landau_right_half_zero_free]) via [P87ap1..P87ap5b]
    + [P87ab2_RealPoleCFBridge].

    Zero [Axiom], zero [Parameter], zero [Admitted], zero [vm_compute],
    zero P108* imports. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N15_VonMangoldtLine
                        N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet P85f1_ComplexSeriesCore
                        P85f2_ComplexEulerSieve P85n1_PrimeAbelCancel
                        P87d_EtaZeroMirror P87k_DirichletCylinderL P87w_EulerLogDeriv
                        P87an1_ComplexPrimitiveCylCore
                        P87ab2_RealPoleCFBridge P87ao1a_FiniteComplexSums
                        P87ap1_FiniteCharDualGroup
                        P87ap2a_HolomorphicBoxCore P87ap2_HolomorphicBoxIdentity
                        P87ap3a1_DirichletLogDerivCore P87ap3a_DirichletLogDerivHol
                        P87ap3_ZetaRegAndDirichletHol
                        P87ap4_PrimeRemainderAbelCont
                        P87ap5a_HolAntiderivExtend P87ap5b_DirichletSeriesHol
                        P87ao2a_TwistedThetaCore.
Import ListNotations.

Open Scope R_scope.

Definition phi_totient (q_n : nat) : nat :=
  length (filter (fun a => Nat.eqb (Nat.gcd a q_n) 1) (seq 1 q_n)).

Definition eta_zero_cyl (s : C) : Prop :=
  exists E : C, c_lim (eta_partial s) E /\ c_is_zero E.

Definition P_q_list (q : Z) (nonprinc : list (Z -> R)) : list ((C -> C) * (C -> C)) :=
  (Z_star, Z_star') ::
  (E_q (Z.to_nat q), E_q' (Z.to_nat q)) ::
  map (fun psi => (L_val q psi, L_deriv_val q psi)) nonprinc.

Definition P_q (q : Z) (nonprinc : list (Z -> R)) (s : C) : C :=
  c_hol_prod (P_q_list q nonprinc) s.

Definition P_q' (q : Z) (nonprinc : list (Z -> R)) (s : C) : C :=
  c_hol_prod_deriv (P_q_list q nonprinc) s.

Lemma P_q_hol_halfplane : forall q nonprinc,
  is_hol_halfplane (1 / 2) (P_q q nonprinc) (P_q' q nonprinc).
Proof.
  intros q nonprinc. unfold P_q, P_q'.
  apply (hol_halfplane_list_prod (1 / 2) (P_q_list q nonprinc)).
  intros p [<- | [<- | Hin]]; cbn [fst snd].
  - exact (hol_halfplane_weaken_p5 0 (1 / 2) _ _ ltac:(lra) Z_star_hol_re_pos).
  - exact (hol_halfplane_weaken_p5 0 (1 / 2) _ _ ltac:(lra) (E_q_hol_re_pos (Z.to_nat q))).
  - apply in_map_iff in Hin; destruct Hin as [psi [<- _]]; cbn [fst snd].
    exact (hol_halfplane_weaken_p5 0 (1 / 2) _ _ ltac:(lra) (dirichlet_L_nonprinc_hol_re_pos q psi)).
Qed.

(** ========================================================================= *)
(** 1. CHARACTER-SUM HELPERS FOR THE LOG-DERIVATIVE                           *)
(** ========================================================================= *)

Lemma principal_phase_char : forall q,
  (0 < q)%Z -> is_phase_dirichlet_char q (fun _ : Z => 0).
Proof.
  intros q Hq. destruct (ccx_0_1_eval 0 0) as [Hr Hi].
  split; [exact Hq | split; [| split; [| split]]].
  - intros n _; split; reflexivity.
  - intros a b _ _; cbn beta; rewrite Rplus_0_l; split; reflexivity.
  - rewrite Hr, exp_0, cos_0; ring.
  - rewrite Hi, exp_0, sin_0; ring.
Qed.

Lemma c_sum_l_zero_map : forall {A : Type} (l : list A),
  c_sum_l (map (fun _ : A => c_zero) l) = c_zero.
Proof.
  intros A; induction l as [| a l IH]; cbn [map c_sum_l]; [reflexivity | rewrite IH; c_eq_p5].
Qed.

Lemma c_sum_l_neg_map : forall vs : list C,
  c_sum_l (map (fun v => c_sub c_zero v) vs) = c_sub c_zero (c_sum_l vs).
Proof.
  induction vs as [| v vs IH]; cbn [map c_sum_l]; [c_eq_p5 | rewrite IH; c_eq_p5].
Qed.

Lemma c_sum_l_scale_mul_r : forall {A : Type} (f : A -> C) (r : R) (w : C) (l : list A),
  c_sum_l (map (fun a => c_mul (c_scale r (f a)) w) l) =
  c_mul (c_scale r (c_sum_l (map f l))) w.
Proof.
  intros A f r w; induction l as [| a l IH]; cbn [map c_sum_l]; [c_eq_p5 | rewrite IH; c_eq_p5].
Qed.

Lemma c_lim_forall2_sum : forall {A : Type} (f : A -> nat -> C) (l : list A) (vs : list C),
  Forall2 (fun a v => c_lim (f a) v) l vs ->
  c_lim (fun N => c_sum_l (map (fun a => f a N) l)) (c_sum_l vs).
Proof.
  intros A f l vs H; induction H as [| a v l vs Hv _ IH]; cbn [map c_sum_l].
  - apply c_lim_const.
  - exact (c_lim_add _ _ _ _ Hv IH).
Qed.

Lemma vm_char_sum_partial : forall q (chars : list (Z -> R)) (phiq : R) s N,
  (forall n, c_sum_l (map (fun psi => cyl_decode (phase_char_cyl q psi n)) chars) =
             if Nat.eqb (n mod Z.to_nat q) 1%nat then (phiq, 0) else c_zero) ->
  c_sum_l (map (fun psi => dirichlet_vm_partial (phase_char_cyl q psi) s N) chars) =
  c_scale phiq (prime_prog_dirichlet 1%Z (Z.to_nat q) s N).
Proof.
  intros q chars phiq s N Horth. induction N as [| N IH].
  - unfold dirichlet_vm_partial, prime_prog_dirichlet, dirichlet_partial, c_sum_from1;
      cbn [c_sum]. rewrite c_sum_l_zero_map. c_eq_p5.
  - transitivity
      (c_add (c_sum_l (map (fun psi => dirichlet_vm_partial (phase_char_cyl q psi) s N) chars))
             (c_sum_l (map (fun psi =>
                c_mul (c_scale (von_mangoldt (S N)) (cyl_decode (phase_char_cyl q psi (S N))))
                      (nat_cpow_neg (S N) s)) chars))).
    { rewrite <- c_sum_l_add_ext. reflexivity. }
    rewrite IH.
    rewrite (c_sum_l_scale_mul_r (fun psi => cyl_decode (phase_char_cyl q psi (S N)))
               (von_mangoldt (S N)) (nat_cpow_neg (S N) s) chars).
    match goal with
    | |- context [c_sum_l ?l] =>
        replace (c_sum_l l)
          with (if Nat.eqb (S N mod Z.to_nat q) 1%nat then (phiq, 0) else c_zero)
          by first [exact (Horth (S N)) | symmetry; exact (Horth (S N))]
    end.
    change (prime_prog_dirichlet 1%Z (Z.to_nat q) s (S N))
      with (c_add (prime_prog_dirichlet 1%Z (Z.to_nat q) s N)
                  (c_mul (prime_prog_coeff 1%Z (Z.to_nat q) (S N), 0) (nat_cpow_neg (S N) s))).
    rewrite prime_prog_coeff_d1.
    destruct (Nat.eqb (S N mod Z.to_nat q) 1%nat); c_eq_p5.
Qed.

Lemma nonprinc_log_deriv_forall2 : forall q s,
  (1 < q)%Z -> 1 < fst s ->
  forall (l : list (Z -> R)) (vs : list C),
    Forall2 (fun psi v => c_lim (dirichlet_vm_partial (phase_char_cyl q psi) s) v) l vs ->
    (forall psi, In psi l -> is_nonprincipal_phase_char q psi) ->
    Forall2 (fun (p : (C -> C) * (C -> C)) v => snd p s = c_mul v (fst p s))
            (map (fun psi => (L_val q psi, L_deriv_val q psi)) l)
            (map (fun v => c_sub c_zero v) vs).
Proof.
  intros q s Hq Hs l vs H; induction H as [| psi v l vs Hv _ IH]; intro Hnp; cbn [map].
  - constructor.
  - constructor; [| exact (IH (fun x Hx => Hnp x (or_intror Hx)))].
    cbn [fst snd].
    pose proof (Hnp psi (or_introl eq_refl)) as Hpsi.
    pose proof (dirichlet_L_mul_vm_eq_neg_deriv _ (phase_char_cyl q psi) s
                  (L_val q psi s) v (L_deriv_val q psi s)
                  (phase_char_cyl_is_dirichlet q psi (proj1 Hpsi)) Hs
                  (L_val_spec q psi s Hq Hpsi ltac:(lra)) Hv
                  (L_deriv_val_spec q psi s Hq Hpsi Hs)) as E.
    replace (L_deriv_val q psi s)
      with (c_sub c_zero (c_sub c_zero (L_deriv_val q psi s))) by c_eq_p5.
    rewrite <- E. c_eq_p5.
Qed.

Lemma c_add_zero_eq_neg : forall a b : C, c_add a b = c_zero -> a = c_sub c_zero b.
Proof.
  intros a b H.
  apply injective_projections;
    [apply (f_equal fst) in H | apply (f_equal snd) in H];
    unfold c_add, c_sub, c_zero in *; cbn [fst snd] in *; lra.
Qed.

(** ========================================================================= *)
(** 2. THE ODE [P_q' + V P_q = 0] ON [Re > 2]                                 *)
(** ========================================================================= *)

Lemma P_q_ode_re_gt_2 : forall q phi c_q nonprinc Hdec,
  (1 < q)%Z ->
  is_primitive_phase_char q phi ->
  (forall psi, In psi nonprinc -> is_nonprincipal_phase_char q psi) ->
  (forall n,
     c_sum_l (map (fun psi => cyl_decode (phase_char_cyl q psi n))
                  ((fun _ : Z => 0) :: nonprinc)) =
     if Nat.eqb (n mod Z.to_nat q) 1%nat
     then (INR (S (length nonprinc)), 0) else c_zero) ->
  forall s, 2 < fst s ->
    c_add (P_q' q nonprinc s)
          (c_mul (V_val (Z.to_nat q) (INR (S (length nonprinc))) c_q Hdec s)
                 (P_q q nonprinc s)) = c_zero.
Proof.
  intros q phi c_q nonprinc Hdec Hq Hprim Hnp Horth s Hs.
  assert (Hs1 : 1 < fst s) by lra.
  assert (Hpc0 : is_phase_dirichlet_char q (fun _ : Z => 0))
    by (apply principal_phase_char; lia).
  pose proof (phase_char_cyl_is_dirichlet q _ Hpc0) as Hchi0.
  destruct (zeta_converges_re_gt_1 s Hs1) as [Zv HZ].
  destruct (von_mangoldt_converges_re_gt_1 s Hs1) as [VZ HVZ].
  destruct (neg_zeta_deriv_converges_re_gt_1 s Hs1) as [Dv HDv].
  destruct (dirichlet_vm_converges_re_gt_1 _ _ s Hchi0 Hs1) as [V0 HV0].
  destruct (Forall2_exists_p5
              (fun psi v => c_lim (dirichlet_vm_partial (phase_char_cyl q psi) s) v) nonprinc)
    as [vs Hvs].
  { intros psi Hin. apply (dirichlet_vm_converges_re_gt_1 (Z.to_nat q));
      [apply phase_char_cyl_is_dirichlet; exact (proj1 (Hnp psi Hin)) | exact Hs1]. }
  set (w := c_sub s c_one).
  assert (Hw : w <> c_zero).
  { intro E; apply (f_equal fst) in E; unfold w, c_sub, c_one, c_zero in E; cbn [fst] in E; lra. }
  set (A := c_sub (c_inv w) VZ). set (B := c_sub VZ V0).
  set (Vsum := c_add V0 (c_sum_l vs)).
  set (phiq := INR (S (length nonprinc))) in *.
  assert (Hphiq : 0 < phiq) by (unfold phiq; apply lt_0_INR; lia).
  (* Per-factor log-derivatives. *)
  assert (Hfac : Forall2 (fun (p : (C -> C) * (C -> C)) v => snd p s = c_mul v (fst p s))
                   (P_q_list q nonprinc) (A :: B :: map (fun v => c_sub c_zero v) vs)).
  { unfold P_q_list. constructor; [| constructor]; cbn [fst snd].
    - rewrite (Z_star_eq_re_gt_1 s Zv Hs1 HZ), (Z_star_deriv_eq_re_gt_1 s Zv Dv Hs1 HZ HDv).
      rewrite <- (zeta_mul_von_mangoldt_eq_neg_deriv s Zv VZ Dv Hs1 HZ HVZ HDv).
      fold w.
      replace (c_mul A (c_mul w Zv))
        with (c_sub (c_mul (c_mul w (c_inv w)) Zv) (c_mul w (c_mul Zv VZ)))
        by (unfold A; c_eq_p5).
      rewrite (c_mul_inv_cancel_l w Hw). c_eq_p5.
    - exact (E_q_log_deriv_re_gt_1 q s Zv VZ V0 Hq Hpc0 Hs1 HZ HVZ HV0).
    - exact (nonprinc_log_deriv_forall2 q s Hq Hs1 nonprinc vs Hvs Hnp). }
  pose proof (c_hol_prod_deriv_log_vals (P_q_list q nonprinc) _ s Hfac) as Hlog.
  cbn [c_sum_l] in Hlog. rewrite c_sum_l_neg_map in Hlog.
  (* Orthogonality: the character sum of the von Mangoldt series. *)
  assert (Hsum : c_lim (fun N => c_scale phiq (prime_prog_dirichlet 1%Z (Z.to_nat q) s N)) Vsum).
  { eapply c_lim_ext;
      [| exact (c_lim_add _ _ _ _ HV0
                  (c_lim_forall2_sum
                     (fun psi => dirichlet_vm_partial (phase_char_cyl q psi) s) nonprinc vs Hvs))].
    intro N; cbn beta.
    rewrite <- (vm_char_sum_partial q ((fun _ : Z => 0) :: nonprinc) phiq s N Horth).
    reflexivity. }
  set (H := c_scale (/ phiq) Vsum).
  assert (HH : c_lim (prime_prog_dirichlet 1%Z (Z.to_nat q) s) H).
  { eapply c_lim_ext; [| exact (c_lim_scale _ (/ phiq) _ Hsum)].
    intro N; cbn beta.
    apply injective_projections; unfold c_scale; cbn [fst snd]; field; lra. }
  assert (HphiH : c_scale phiq H = Vsum).
  { unfold H. apply injective_projections; unfold c_scale; cbn [fst snd]; field; lra. }
  pose proof (V_val_eq_re_gt_2 (Z.to_nat q) phiq c_q Hdec s H Hs HH) as HVeq.
  fold w in HVeq. rewrite HphiH in HVeq.
  set (V := V_val (Z.to_nat q) phiq c_q Hdec s) in *.
  set (Sg := c_add A (c_add B (c_sub c_zero (c_sum_l vs)))) in *.
  assert (HwSV : c_mul w (c_add Sg V) = c_zero).
  { replace (c_mul w (c_add Sg V))
      with (c_add (c_sub (c_mul w (c_inv w)) (c_mul w Vsum)) (c_mul w V))
      by (unfold Sg, A, B, Vsum; c_eq_p5).
    rewrite HVeq, (c_mul_inv_cancel_l w Hw). c_eq_p5. }
  apply c_mul_zero_iff in HwSV. destruct HwSV as [Hw0 | HSV]; [exfalso; exact (Hw Hw0) |].
  unfold P_q', P_q. rewrite Hlog.
  replace (c_add (c_mul Sg (c_hol_prod (P_q_list q nonprinc) s))
                 (c_mul V (c_hol_prod (P_q_list q nonprinc) s)))
    with (c_mul (c_add Sg V) (c_hol_prod (P_q_list q nonprinc) s)) by c_eq_p5.
  rewrite HSV. c_eq_p5.
Qed.

(** ========================================================================= *)
(** 3. NONVANISHING OF [P_q] ON [Re > 1/2]                                    *)
(** ========================================================================= *)

Lemma P_q_nonzero_re_ge_3 : forall q nonprinc z,
  (1 < q)%Z ->
  (forall psi, In psi nonprinc -> is_nonprincipal_phase_char q psi) ->
  3 <= fst z -> P_q q nonprinc z <> c_zero.
Proof.
  intros q nonprinc z Hq Hnp Hz. unfold P_q. apply c_hol_prod_nonzero.
  intros p [<- | [<- | Hin]]; cbn [fst].
  - exact (Z_star_nonzero_re_ge_3 z Hz).
  - exact (E_q_nonzero_re_ge_3 (Z.to_nat q) z Hz).
  - apply in_map_iff in Hin; destruct Hin as [psi [<- Hin]]; cbn [fst].
    exact (L_val_nonzero_re_ge_3 q psi z Hq (Hnp psi Hin) Hz).
Qed.

Lemma P_q_nonzero_strong : forall q phi c_q,
  (1 < q)%Z ->
  is_primitive_phase_char q phi ->
  (forall eps, 0 < eps ->
     exists C0, 0 <= C0 /\
       forall X, (1 <= X)%nat ->
         Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
         C0 * exp ((eps - 1 / 2) * ln (INR X))) ->
  exists nonprinc psi0,
    In psi0 nonprinc /\
    (forall n, cyl_decode (phase_char_cyl q psi0 n) = cyl_decode (phase_char_cyl q phi n)) /\
    (forall psi, In psi nonprinc -> is_nonprincipal_phase_char q psi) /\
    (forall sg t, 1 / 2 < sg -> P_q q nonprinc (sg, t) <> c_zero).
Proof.
  intros q phi c_q Hq Hprim Hdecay.
  destruct (finite_char_dual_group_exists q phi Hq Hprim) as [nonprinc Hgrp].
  cbv zeta in Hgrp.
  destruct Hgrp as [Hlen [Hpc0 [Hnp [[psi0 [Hin0 Hpsi0]] Horth]]]].
  exists nonprinc, psi0.
  split; [exact Hin0 | split; [exact Hpsi0 | split; [exact Hnp |]]].
  assert (Hphi : INR (phi_totient (Z.to_nat q)) = INR (S (length nonprinc))).
  { unfold phi_totient. rewrite <- Hlen. reflexivity. }
  assert (Hdec : Hdec_prop (Z.to_nat q) (INR (S (length nonprinc))) c_q).
  { split; [apply lt_0_INR; lia |]. rewrite <- Hphi. exact Hdecay. }
  set (P := P_q q nonprinc). set (P' := P_q' q nonprinc).
  set (V := V_val (Z.to_nat q) (INR (S (length nonprinc))) c_q Hdec).
  set (V' := V_val' (Z.to_nat q) (INR (S (length nonprinc))) c_q Hdec).
  pose proof (P_q_hol_halfplane q nonprinc) as HP. fold P P' in HP.
  pose proof (V_val_hol_halfplane (Z.to_nat q) (INR (S (length nonprinc))) c_q Hdec) as HV.
  fold V V' in HV.
  pose proof (hol_halfplane_mul (1 / 2) V V' P P' HV HP) as HW.
  assert (Hode : forall z, 1 / 2 < fst z -> c_add (P' z) (c_mul (V z) (P z)) = c_zero).
  { apply (hol_antideriv_extend (1 / 2) 2 P P' (fun z => c_mul (V z) (P z))
             (fun z => c_add (c_mul (V' z) (P z)) (c_mul (V z) (P' z)))
             ltac:(lra) HP HW).
    intros z Hz.
    exact (P_q_ode_re_gt_2 q phi c_q nonprinc Hdec Hq Hprim Hnp Horth z Hz). }
  intros sg t Hsg.
  destruct (Rle_lt_dec 3 sg) as [H3 | H3].
  - apply P_q_nonzero_re_ge_3; [exact Hq | exact Hnp | cbn [fst]; exact H3].
  - destruct (hol_halfplane_horiz_deriv (1 / 2) P P' sg 3 t Hsg ltac:(lra) HP) as [HdP _].
    destruct (hol_halfplane_horiz_deriv (1 / 2) V V' sg 3 t Hsg ltac:(lra) HV) as [_ [M HM]].
    assert (HodeR : forall u, sg <= u <= 3 ->
      P' (u, t) = c_sub c_zero (c_mul (V (u, t)) (P (u, t)))).
    { intros u Hu. apply c_add_zero_eq_neg. apply Hode; cbn [fst]; lra. }
    assert (Hb : P (3, t) <> c_zero)
      by (apply P_q_nonzero_re_ge_3; [exact Hq | exact Hnp | cbn [fst]; lra]).
    exact (proj2 (proj2 (dirichlet_ode_ray_zero_free_from_endpoint
                           (fun u => P (u, t)) (fun u => P' (u, t)) (fun u => V (u, t))
                           sg 3 M ltac:(lra) HdP HodeR HM Hb sg ltac:(lra)))).
Qed.

Lemma P_q_nonzero_everywhere_gt_half : forall q phi c_q,
  (1 < q)%Z ->
  is_primitive_phase_char q phi ->
  (forall eps, 0 < eps ->
     exists C0, 0 <= C0 /\
       forall X, (1 <= X)%nat ->
         Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
         C0 * exp ((eps - 1 / 2) * ln (INR X))) ->
  exists nonprinc psi0,
    In psi0 nonprinc /\
    (forall n, cyl_decode (phase_char_cyl q psi0 n) = cyl_decode (phase_char_cyl q phi n)) /\
    (forall sg t, 1 / 2 < sg -> P_q q nonprinc (sg, t) <> c_zero).
Proof.
  intros q phi c_q Hq Hprim Hdecay.
  destruct (P_q_nonzero_strong q phi c_q Hq Hprim Hdecay)
    as [nonprinc [psi0 [Hin0 [Hpsi0 [_ Hnz]]]]].
  exists nonprinc, psi0. split; [exact Hin0 | split; [exact Hpsi0 | exact Hnz]].
Qed.

(** ========================================================================= *)
(** 4. MAIN THEOREM                                                           *)
(** ========================================================================= *)

Theorem landau_right_half_zero_free_unconditional :
  forall (q : Z) (phi : Z -> R) (c_q : R),
    (1 < q)%Z -> is_primitive_phase_char q phi ->
    (forall eps, 0 < eps ->
       exists C0, 0 <= C0 /\
         forall X, (1 <= X)%nat ->
           Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
           C0 * exp ((eps - 1 / 2) * ln (INR X))) ->
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall sg t, 1 / 2 < sg < 1 -> ~ eta_zero_cyl (sg, t)).
Proof.
  intros q phi c_q Hq Hprim Hdecay.
  destruct (P_q_nonzero_strong q phi c_q Hq Hprim Hdecay)
    as [nonprinc [psi0 [Hin0 [Hpsi0 [Hnp Hnz]]]]].
  split.
  - intros [sg t] L Hs HL Hz; cbn [fst] in Hs. unfold c_is_zero in Hz.
    assert (HL' : c_lim (dirichlet_L_partial (phase_char_cyl q psi0) (sg, t)) L).
    { eapply c_lim_ext; [| exact HL].
      intro N. unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1.
      induction N as [| n IH]; cbn [c_sum]; [reflexivity |].
      rewrite IH, Hpsi0; reflexivity. }
    pose proof (L_val_spec q psi0 (sg, t) Hq (Hnp psi0 Hin0) ltac:(cbn [fst]; lra)) as Hspec.
    pose proof (c_lim_unique _ _ _ HL' Hspec) as E.
    apply (c_hol_prod_factor_nonzero (P_q_list q nonprinc) (sg, t) (Hnz sg t Hs)
             (L_val q psi0, L_deriv_val q psi0)).
    + unfold P_q_list. right; right.
      exact (in_map (fun psi => (L_val q psi, L_deriv_val q psi)) nonprinc psi0 Hin0).
    + cbn [fst]. rewrite <- E. exact Hz.
  - intros sg t [Hsg1 Hsg2] [E [HE HEz]]. unfold c_is_zero in HEz.
    pose proof (eta_val_spec (sg, t) ltac:(cbn [fst]; lra)) as Hspec.
    pose proof (Z_star_eta_relation (sg, t) ltac:(cbn [fst]; lra)) as Hrel.
    rewrite <- (c_lim_unique _ _ _ HE Hspec), HEz in Hrel.
    assert (H0 : c_mul (c_sub (sg, t) c_one) c_zero = c_zero) by c_eq_p5.
    rewrite H0 in Hrel.
    apply c_mul_zero_iff in Hrel. destruct Hrel as [Hf | HZs].
    + exact (eta_factor_nonzero_strip (sg, t) ltac:(cbn [fst]; lra) Hf).
    + apply (c_hol_prod_factor_nonzero (P_q_list q nonprinc) (sg, t) (Hnz sg t Hsg1)
               (Z_star, Z_star')); [unfold P_q_list; left; reflexivity | exact HZs].
Qed.
