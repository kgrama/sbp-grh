(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P202d_HigherCylinderVojta.v — Non-Vacuous Browkin-Brzezinski / Vojta
 *   (k+1)-Cylinder Inequality, ABC Specialization & Fermat Hypersurface Bounds
 *
 *  Lifts [P00S_ProjCylinder] onto [int_master] ([P02d_IntegerMaster]) with a
 *  genuine, non-vacuous primitive sum-relation hypothesis:
 *    - [is_primitive_sum_rel lhs rhs]: [length lhs >= 2], all positive,
 *      [list_sum_nat lhs = rhs], and [list_gcd_nat (rhs :: lhs) = 1].
 *    - [n_conjecture_cylinder lnB k]: Browkin-Brzezinski (1994) / Vojta
 *      [(k+1)]-term ABC inequality with slope [2*k - 3]:
 *        [pc_log_rho lnB rhs <= (2*k - 3 + eps) * pc_log_rho lnB (rad (rhs * prod lhs)) + C].
 *      At [k = 2] ([2*2 - 3 = 1]), this specializes identically to
 *      [P109_ABC.abc_cylinder_height_form] ([n_conjecture_k2_implies_abc_log]).
 *    - [is_primitive_fermat_hyp d lhs rhs]: genuine primitive Fermat
 *      hypersurface solution [x_1^d + ... + x_k^d = x_{k+1}^d].
 *    - [n_conjecture_implies_fermat_hyp_height_bound] &
 *      [n_conjecture_implies_fermat_hyp_uniform_count]: for every [k >= 2]
 *      and [d > (2*k - 3) * (k + 1)] (e.g., [k = 2, d >= 4] = Fermat curves;
 *      [k = 3, d >= 13] = 4-term Fermat surfaces), [n_conjecture_cylinder]
 *      yields an explicit uniform height ceiling and finite Northcott count
 *      via [P00S_ProjCylinder.northcott_coord_box_count].
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra.
Import ListNotations.
From SBP Require Import N16_RadicalLine P00S_ProjCylinder
                        P02_MasterCylinder P02b_PrimePositionCylinder
                        P02d_IntegerMaster P109_ABC
                        P202a_ArakelovDivisor P202b_PlaneCurveGenus.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. [int_master] PROJECTIVE (k+1)-CYLINDER LIFTING [P00S_ProjCylinder]     *)
(** ========================================================================= *)

Definition ProjCylinder : Type := list int_master.

Definition pc_dim (P : ProjCylinder) : nat := (length P - 1)%nat.

Definition pc_valid (P : ProjCylinder) : Prop :=
  P <> [] /\ Forall (fun m => (1 <= im_n m)%nat) P.

Definition pc_max_n (P : ProjCylinder) : nat :=
  list_max_nat (map im_n P).

Definition pc_scale (q : nat) (P : ProjCylinder) : ProjCylinder :=
  map (im_euler_step q) P.

Definition pc_height (lnB : R) (P : ProjCylinder) : R :=
  pc_coord_height lnB (map im_n P).

Definition pc_proj_height (lnB : R) (g : nat) (P : ProjCylinder) : R :=
  pc_coord_proj_height lnB g (map im_n P).

Lemma pc_map_scale : forall q P,
  map im_n (pc_scale q P) = map (fun x => (x * q)%nat) (map im_n P).
Proof.
  intros q P. unfold pc_scale. rewrite !map_map.
  apply map_ext. intros m. unfold im_n, im_euler_step, dc_euler_step; simpl.
  reflexivity.
Qed.

Theorem pc_proj_height_scale_invariant : forall lnB q g P,
  pc_valid P -> (1 <= q)%nat -> (1 <= g)%nat ->
  pc_proj_height lnB (q * g)%nat (pc_scale q P) = pc_proj_height lnB g P.
Proof.
  intros lnB q g P [Hne Hpos] Hq Hg. unfold pc_proj_height.
  rewrite pc_map_scale.
  apply pc_coord_proj_height_scale_invariant;
    [destruct P; [contradiction | discriminate] | rewrite Forall_map; exact Hpos | exact Hq | exact Hg].
Qed.

Theorem pc_height_rebase_scale : forall lnB1 lnB2 P,
  lnB1 <> 0 -> lnB2 <> 0 ->
  pc_height lnB2 P = (lnB1 / lnB2) * pc_height lnB1 P.
Proof.
  intros lnB1 lnB2 P H1 H2. unfold pc_height.
  apply pc_coord_height_rebase_scale; assumption.
Qed.

(** ========================================================================= *)
(** 2. GENERAL-TYPE LINKS TO [P202b_PlaneCurveGenus] & FOUR-TERM SURFACES     *)
(** ========================================================================= *)

Corollary general_type_plane_curve_genus : forall d,
  is_general_type_hypersurface d 2 -> (3 <= smooth_plane_genus d)%nat.
Proof.
  intros d Hgt. apply general_type_iff_deg_ge in Hgt.
  apply genus_deg_ge4_ge3. lia.
Qed.

Corollary general_type_four_term_surface : forall d,
  is_general_type_hypersurface d 3 <-> (5 <= d)%nat.
Proof.
  intros d. rewrite general_type_iff_deg_ge. lia.
Qed.

(** ========================================================================= *)
(** 3. PRIMITIVE SUM RELATIONS & BROWKIN-BRZEZINSKI / VOJTA n-CONJECTURE      *)
(** ========================================================================= *)

Definition list_sum_nat (l : list nat) : nat :=
  fold_right Nat.add 0%nat l.

Definition list_gcd_nat (l : list nat) : nat :=
  fold_right Nat.gcd 0%nat l.

(** A genuine, non-degenerate primitive positive sum relation:
    [lhs = [x_1; ...; x_k]] with [k >= 2], all [x_i >= 1], [sum lhs = rhs],
    and [gcd(rhs, x_1, ..., x_k) = 1]. *)
Definition is_primitive_sum_rel (lhs : list nat) (rhs : nat) : Prop :=
  (2 <= length lhs)%nat /\
  Forall (fun x => (1 <= x)%nat) lhs /\
  list_sum_nat lhs = rhs /\
  list_gcd_nat (rhs :: lhs) = 1%nat.

(** Browkin-Brzezinski (1994) / Vojta [(k+1)]-term ABC conjecture on SBP
    log-cylinders with slope [2*k - 3]. At [k = 2], [2*2 - 3 = 1] is exact ABC. *)
Definition n_conjecture_cylinder (lnB : R) (k : nat) : Prop :=
  forall eps : R, 0 < eps ->
    exists C : R,
      forall (lhs : list nat) (rhs : nat),
        length lhs = k ->
        is_primitive_sum_rel lhs rhs ->
        pc_log_rho lnB rhs <=
          (INR (2 * k - 3) + eps) * pc_log_rho lnB (rad (rhs * list_prod_nat lhs)%nat) + C.

(** Exact specialization at [k = 2]: [n_conjecture_cylinder lnB 2] implies
    [P109_ABC.abc_cylinder_height_form lnB]. *)
Theorem n_conjecture_k2_implies_abc_log : forall lnB,
  n_conjecture_cylinder lnB 2 ->
  abc_cylinder_height_form lnB.
Proof.
  intros lnB Hn2 eps Heps.
  destruct (Hn2 eps Heps) as [C HC].
  exists C. intros a b c [Ha [Hb [Hsum Hcop]]].
  assert (Hrel : is_primitive_sum_rel [a; b] c).
  { repeat split; simpl; try lia.
    - constructor; [exact Ha | constructor; [exact Hb | constructor]].
    - rewrite Nat.gcd_0_r, Hcop, Nat.gcd_comm. reflexivity. }
  pose proof (HC [a; b] c eq_refl Hrel) as Hineq.
  rewrite <- !ad_place_pp_rho_compat.
  replace (2 * 2 - 3)%nat with 1%nat in Hineq by lia.
  simpl INR in Hineq.
  replace (c * list_prod_nat [a; b])%nat with (a * b * c)%nat in Hineq
    by (simpl; ring).
  exact Hineq.
Qed.

(** ========================================================================= *)
(** 4. PRIMITIVE FERMAT HYPERSURFACES: HEIGHT BOUND & UNIFORM NORTHCOTT COUNT *)
(** ========================================================================= *)

(** Genuine primitive Fermat hypersurface solution
    [x_1^d + ... + x_k^d = x_{k+1}^d] on [(k+1)] [int_master] states. *)
Definition is_primitive_fermat_hyp (d : nat) (lhs : list int_master) (rhs : int_master) : Prop :=
  (1 <= im_n rhs)%nat /\
  Forall (fun m => (1 <= im_n m)%nat) lhs /\
  is_primitive_sum_rel (map (fun m => (im_n m ^ d)%nat) lhs) (im_n rhs ^ d)%nat.

Lemma list_Forall_le_sum : forall l,
  Forall (fun x => (x <= list_sum_nat l)%nat) l.
Proof.
  unfold list_sum_nat.
  induction l as [| x tl IH]; simpl; [constructor |].
  constructor; [lia |].
  apply Forall_impl with (P := fun y => (y <= fold_right Nat.add 0%nat tl)%nat); [| exact IH].
  intros y Hy; lia.
Qed.

Lemma pow_le_implies_le : forall d a b,
  (1 <= d)%nat -> (a ^ d <= b ^ d)%nat -> (a <= b)%nat.
Proof.
  intros d a b Hd Hle.
  destruct (Nat.le_gt_cases a b) as [H | Hgt]; [exact H |].
  exfalso.
  assert (Hlt : (b ^ d < a ^ d)%nat) by (apply Nat.pow_lt_mono_l; lia).
  lia.
Qed.

Lemma list_max_nat_le_bound : forall l M,
  Forall (fun x => (x <= M)%nat) l -> (list_max_nat l <= M)%nat.
Proof.
  intros l M H. induction H as [| x tl Hx Htl IH]; simpl; lia.
Qed.

Lemma fermat_hyp_max_eq_rhs : forall d lhs rhs,
  (1 <= d)%nat ->
  is_primitive_fermat_hyp d lhs rhs ->
  list_max_nat (map im_n (rhs :: lhs)) = im_n rhs.
Proof.
  intros d lhs rhs Hd [Hrhs [Hpos [_ [_ [Hsum _]]]]].
  simpl.
  assert (Hle : (list_max_nat (map im_n lhs) <= im_n rhs)%nat).
  { apply list_max_nat_le_bound. rewrite Forall_map.
    pose proof (list_Forall_le_sum (map (fun m => (im_n m ^ d)%nat) lhs)) as Hfs.
    rewrite Hsum, Forall_map in Hfs.
    eapply Forall_impl; [| exact Hfs].
    intros m Hm. apply (pow_le_implies_le d); assumption. }
  lia.
Qed.

(** Under [n_conjecture_cylinder lnB k], every primitive Fermat hypersurface
    [x_1^d + ... + x_k^d = x_{k+1}^d] of degree [d > (2*k - 3) * (k + 1)]
    satisfies an explicit uniform height ceiling. *)
Theorem n_conjecture_implies_fermat_hyp_height_bound : forall lnB d k,
  0 < lnB ->
  (2 <= k)%nat ->
  ((2 * k - 3) * (k + 1) + 1 <= d)%nat ->
  n_conjecture_cylinder lnB k ->
  exists C : R,
    forall (lhs : list int_master) (rhs : int_master),
      length lhs = k ->
      is_primitive_fermat_hyp d lhs rhs ->
      ((INR d - INR ((2 * k - 3) * (k + 1))) / 2) * pc_height lnB (rhs :: lhs) <= C.
Proof.
  intros lnB d k HlnB Hk Hd Hnc.
  set (s := (2 * k - 3)%nat).
  assert (Hk1_pos : 0 < INR (k + 1)) by (apply lt_0_INR; lia).
  assert (Hd_gt : INR (s * (k + 1)) < INR d) by (apply lt_INR; lia).
  set (eps := (INR d - INR (s * (k + 1))) / (2 * INR (k + 1))).
  assert (Heps : 0 < eps) by (unfold eps; apply Rdiv_lt_0_compat; lra).
  destruct (Hnc eps Heps) as [C HC].
  exists C. intros lhs rhs Hlen Hsol.
  destruct Hsol as [Hrhs [Hpos Hrel]].
  assert (Hlen_map : length (map (fun m => (im_n m ^ d)%nat) lhs) = k)
    by (rewrite length_map; exact Hlen).
  pose proof (HC (map (fun m => (im_n m ^ d)%nat) lhs) (im_n rhs ^ d)%nat Hlen_map Hrel) as Hineq.
  assert (Hmax_eq : list_max_nat (map im_n (rhs :: lhs)) = im_n rhs).
  { apply (fermat_hyp_max_eq_rhs d); [nia | split; [exact Hrhs | split; assumption]]. }
  set (M := im_n rhs).
  assert (HM : (1 <= M)%nat) by exact Hrhs.
  assert (Hht_eq : pc_height lnB (rhs :: lhs) = pc_log_rho lnB M).
  { unfold pc_height, pc_coord_height. rewrite Hmax_eq. reflexivity. }
  assert (Hrho_rhs : pc_log_rho lnB (M ^ d)%nat = INR d * pc_height lnB (rhs :: lhs)).
  { rewrite Hht_eq. apply pc_log_rho_pow; [lra | exact HM]. }
  assert (Hrad_le : (rad (M ^ d * list_prod_nat (map (fun m => (im_n m ^ d)%nat) lhs)) <= M ^ (k + 1))%nat).
  { assert (Hpos_all : Forall (fun x => (1 <= x)%nat) (map im_n (rhs :: lhs))).
    { simpl. constructor; [exact Hrhs | rewrite Forall_map; exact Hpos]. }
    replace (M ^ d * list_prod_nat (map (fun m => (im_n m ^ d)%nat) lhs))%nat
      with (list_prod_nat (map (fun x => (x ^ d)%nat) (map im_n (rhs :: lhs))))
      by (simpl; rewrite map_map; reflexivity).
    eapply Nat.le_trans.
    - apply rad_list_pow_le; [nia | exact Hpos_all].
    - replace (k + 1)%nat with (length (map im_n (rhs :: lhs)))
        by (simpl; rewrite length_map; lia).
      apply list_prod_le_max_pow.
      unfold M. rewrite <- Hmax_eq. apply list_max_nat_Forall_le. }
  assert (Hrho_rad : pc_log_rho lnB (rad (M ^ d * list_prod_nat (map (fun m => (im_n m ^ d)%nat) lhs))%nat) <=
                     INR (k + 1) * pc_height lnB (rhs :: lhs)).
  { assert (Hrpos : (1 <= rad (M ^ d * list_prod_nat (map (fun m => (im_n m ^ d)%nat) lhs)))%nat) by apply rad_pos.
    assert (Hstep : pc_log_rho lnB (rad (M ^ d * list_prod_nat (map (fun m => (im_n m ^ d)%nat) lhs))%nat) <=
                    pc_log_rho lnB (M ^ (k + 1))%nat).
    { destruct (Nat.eq_dec (rad (M ^ d * list_prod_nat (map (fun m => (im_n m ^ d)%nat) lhs))) (M ^ (k + 1))%nat) as [Heq | Hneq].
      - rewrite Heq. lra.
      - left. apply pc_log_rho_strict_inc; [exact HlnB | exact Hrpos | lia]. }
    rewrite pc_log_rho_pow in Hstep by (lra || exact HM).
    rewrite Hht_eq. exact Hstep. }
  fold M s in Hineq.
  rewrite Hrho_rhs in Hineq.
  assert (Hs_pos : 0 <= INR s) by apply pos_INR.
  assert (Hmul : (INR s + eps) * pc_log_rho lnB (rad (M ^ d * list_prod_nat (map (fun m => (im_n m ^ d)%nat) lhs))%nat) <=
                 (INR s + eps) * (INR (k + 1) * pc_height lnB (rhs :: lhs))).
  { apply Rmult_le_compat_l; [lra | exact Hrho_rad]. }
  assert (Hcoeff : (INR s + eps) * INR (k + 1) = (INR d + INR (s * (k + 1))) / 2).
  { unfold eps. rewrite mult_INR. field. lra. }
  nra.
Qed.

(** Uniform finite point count for primitive Fermat hypersurfaces of degree
    [d > (2*k - 3) * (k + 1)] under [n_conjecture_cylinder lnB k], combining
    [n_conjecture_implies_fermat_hyp_height_bound] with
    [P00S_ProjCylinder.northcott_coord_box_count] ([N17] lattice box). *)
Corollary n_conjecture_implies_fermat_hyp_uniform_count : forall lnB d k,
  0 < lnB ->
  (2 <= k)%nat ->
  ((2 * k - 3) * (k + 1) + 1 <= d)%nat ->
  n_conjecture_cylinder lnB k ->
  exists Nmax : nat,
    forall pts : list (list int_master * int_master),
      NoDup (map (fun p => map im_n (snd p :: fst p)) pts) ->
      (forall lhs rhs, In (lhs, rhs) pts ->
        length lhs = k /\ is_primitive_fermat_hyp d lhs rhs) ->
      (length pts <= Nmax)%nat.
Proof.
  intros lnB d k HlnB Hk Hd Hnc.
  destruct (n_conjecture_implies_fermat_hyp_height_bound lnB d k HlnB Hk Hd Hnc) as [C HC].
  assert (Hslope : 0 < (INR d - INR ((2 * k - 3) * (k + 1))) / 2).
  { pose proof (lt_INR ((2 * k - 3) * (k + 1)) d ltac:(lia)). lra. }
  set (B := (C / ((INR d - INR ((2 * k - 3) * (k + 1))) / 2)) * lnB).
  destruct (archimed (exp B)) as [Harch _].
  set (H := Z.to_nat (Z.max 0 (up (exp B)))).
  exists ((S H) ^ (k + 1))%nat.
  intros pts Hnd Hpts.
  replace (length pts) with (length (map (fun p => map im_n (snd p :: fst p)) pts))
    by apply length_map.
  apply northcott_coord_box_count; [exact Hnd |].
  intros l Hl. apply in_map_iff in Hl as [[lhs rhs] [<- Hin]].
  destruct (Hpts lhs rhs Hin) as [Hlen Hsol].
  simpl.
  split; [rewrite length_map; lia |].
  pose proof (HC lhs rhs Hlen Hsol) as Hht.
  assert (Hrho_le : pc_height lnB (rhs :: lhs) <= C / ((INR d - INR ((2 * k - 3) * (k + 1))) / 2)).
  { apply Rmult_le_reg_l with ((INR d - INR ((2 * k - 3) * (k + 1))) / 2); [exact Hslope |].
    replace (((INR d - INR ((2 * k - 3) * (k + 1))) / 2) *
             (C / ((INR d - INR ((2 * k - 3) * (k + 1))) / 2))) with C by (field; lra).
    exact Hht. }
  assert (Hln_le : ln (INR (list_max_nat (im_n rhs :: map im_n lhs))) <= B).
  { unfold pc_height, pc_coord_height, pc_log_rho in Hrho_le. simpl in Hrho_le.
    unfold B. apply Rmult_le_reg_r with (/ lnB); [apply Rinv_0_lt_compat; exact HlnB |].
    replace (C / ((INR d - INR ((2 * k - 3) * (k + 1))) / 2) * lnB * / lnB)
      with (C / ((INR d - INR ((2 * k - 3) * (k + 1))) / 2)) by (field; lra).
    exact Hrho_le. }
  assert (Hmax_pos : (1 <= list_max_nat (im_n rhs :: map im_n lhs))%nat).
  { destruct Hsol as [Hrhs _]. simpl. lia. }
  assert (Hexp_le : INR (list_max_nat (im_n rhs :: map im_n lhs)) <= exp B).
  { rewrite <- (exp_ln (INR (list_max_nat (im_n rhs :: map im_n lhs)))) by (apply lt_0_INR; lia).
    destruct (Rle_lt_or_eq_dec _ _ Hln_le) as [Hlt | ->];
      [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  assert (Hup_le : exp B <= INR H).
  { unfold H. rewrite INR_IZR_INZ, Z2Nat.id by lia.
    pose proof (IZR_le (up (exp B)) (Z.max 0 (up (exp B))) ltac:(lia)). lra. }
  apply INR_le. simpl in Hexp_le. lra.
Qed.
