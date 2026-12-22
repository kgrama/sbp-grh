(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P124_SbpCarrierBoundClosuresCurvesAndEuler.v — Zero-Admit SBP Carrier
 *   Bound Closures for Local Euler L-Metric Connections, Weierstrass Heights,
 *   Mod-m Plane Curves, Mod-p GL_2 / Borel Serre Uniformity, and Bounded-Exp
 *   Shafarevich Varieties.
 *
 *  Discharges SBP concrete-carrier pinpoint closures directly from verified
 *  bounds in [N16], [N30], [N33], [P111], [P120c], [P120d], [P121], [P202b],
 *  [P202g], and [P203]:
 *    5. Card #72 / [P121]: [euler_local_factor_connection_bounded].
 *    6. Cards #24 & #25: [cyl_weierstrass_closes_lang_silverman].
 *    7. Cards #38, #37, #26: [cyl_mod_plane_curve_closes_uniform_mordell_chain].
 *    8. Card #28: [cyl_mod_gl2_closes_serre_uniformity] &
 *       [cyl_serre_37_concrete_gl2_pinpoint].
 *    9. Card #29: [cyl_bounded_exp_weierstrass_closes_shafarevich].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith List Reals Rpower Lra Lia.
Import ListNotations.
From SBP Require Import N16_RadicalLine N30_EllipticLine N33_TensorGeometryLine
                        P00R_CylinderEquivalence P03e_HalfSpacePolyhedron
                        P111_MordellShafarevich
                        P115a_ArithmeticPinpoints P115b_HigherAGPinpoints
                        P115c_VariantPinpoints
                        P202b_PlaneCurveGenus P202g_FueterPolya
                        P120_UniversalSolverWitness
                        P120c_UniversalWitness_BombieriLangToMordell
                        P120d_UniversalWitness_AlpogeRemaining
                        P120f_ConcreteCylinderCarriers
                        P121_TensorGeometryGrh
                        P203_ExplicitCardClosures
                        P124_SbpCarrierBoundClosuresArithmeticAndShtuka.

Open Scope R_scope.

(** ========================================================================= *)
(** 5. LOCAL EULER FACTOR CONFORMAL L-METRIC CONNECTION BOUND ([P121])        *)
(** ========================================================================= *)

(** For any prime/integer [p >= 2] and unimodular phase [theta(t) = alpha - t * ln p],
    the local Euler factor [F_p(sigma, t) = 1 - p^(-sigma) e^(i theta(t))] has
    norm squared [|F_p|^2 = 1 - 2 p^(-sigma) cos(theta) + p^(-2 sigma)] and
    logarithmic derivative [- F_p' / F_p] with real part:
      [Vr_p(sigma, t) = - (ln p) * p^(-sigma) * (cos(theta) - p^(-sigma)) / |F_p|^2].
    Along every horizontal ray [a <= sigma] with [0 < a], its [N33]/[P121]
    radial Christoffel symbol [Gamma^0_{00} = - Vr_p] is unconditionally bounded
    above by [(ln p) / (p^a - 1)]. *)
Definition euler_factor_norm2 (p : nat) (alpha sigma t : R) : R :=
  let r := Rpower (INR p) (- sigma) in
  let c := cos (alpha - t * ln (INR p)) in
  1 - 2 * r * c + r * r.

Definition euler_factor_Vr (p : nat) (alpha sigma t : R) : R :=
  let r := Rpower (INR p) (- sigma) in
  let c := cos (alpha - t * ln (INR p)) in
  - (ln (INR p) * r * (c - r)) / euler_factor_norm2 p alpha sigma t.

Theorem euler_local_factor_connection_bounded :
  forall (p : nat) (alpha a sigma t : R)
         (phi Vi Vr_s Vi_s : R -> R -> R),
    (2 <= p)%nat ->
    0 < a ->
    a <= sigma ->
    let pa := Rpower (INR p) a in
    0 < 1 - Rpower (INR p) (- a) /\
    (1 - Rpower (INR p) (- a)) * (1 - Rpower (INR p) (- a)) <= euler_factor_norm2 p alpha sigma t /\
    christoffel2
      (cf_metric_field (l_conf_field phi (euler_factor_Vr p alpha) Vi Vr_s Vi_s))
      sigma t i0 i0 i0 <= ln (INR p) / (pa - 1).
Proof.
  intros p alpha a sigma t phi Vi Vr_s Vi_s Hp Ha Hasig pa.
  assert (Hp2 : 2 <= INR p) by (replace 2 with (INR 2%nat) by (cbn [INR]; ring); apply le_INR; exact Hp).
  assert (Hp_pos : 0 < INR p) by lra.
  assert (Hlnp : 0 < ln (INR p)) by (rewrite <- ln_1; apply ln_increasing; lra).
  set (r := Rpower (INR p) (- sigma)).
  set (ra := Rpower (INR p) (- a)).
  set (c := cos (alpha - t * ln (INR p))).
  assert (Hr_pos : 0 < r) by (unfold r, Rpower; apply exp_pos).
  assert (Hra_pos : 0 < ra) by (unfold ra, Rpower; apply exp_pos).
  assert (Hpa_gt1 : 1 < pa).
  { unfold pa, Rpower; rewrite <- exp_0.
    apply exp_increasing; nra. }
  assert (Hra_inv : ra * pa = 1).
  { unfold ra, pa, Rpower; rewrite <- exp_plus.
    replace (- a * ln (INR p) + a * ln (INR p)) with 0 by ring.
    exact exp_0. }
  assert (Hra_lt1 : ra < 1).
  { apply (Rmult_lt_reg_r pa); [lra | rewrite Hra_inv, Rmult_1_l; exact Hpa_gt1]. }
  assert (Hr_le_ra : r <= ra).
  { unfold r, ra, Rpower.
    destruct (Req_dec sigma a) as [-> | Hne]; [right; reflexivity |].
    left; apply exp_increasing; nra. }
  assert (Hr_lt1 : r < 1) by lra.
  destruct (COS_bound (alpha - t * ln (INR p))) as [Hc_lo Hc_hi]; fold c in Hc_lo, Hc_hi.
  assert (Hnorm_low : (1 - r) * (1 - r) <= euler_factor_norm2 p alpha sigma t).
  { unfold euler_factor_norm2; fold r c; nra. }
  assert (Hnorm_ra : (1 - ra) * (1 - ra) <= (1 - r) * (1 - r)) by nra.
  assert (Hnorm_pos : 0 < euler_factor_norm2 p alpha sigma t) by nra.
  split; [lra | split; [lra |]].
  rewrite l_metric_radial_christoffel.
  unfold euler_factor_Vr; fold r c.
  replace (- (- (ln (INR p) * r * (c - r)) / euler_factor_norm2 p alpha sigma t))
    with ((ln (INR p) * r * (c - r)) / euler_factor_norm2 p alpha sigma t) by (field; lra).
  assert (Hfrac1 : (c - r) / euler_factor_norm2 p alpha sigma t <= 1 / (1 - r)).
  { apply (Rmult_le_reg_r (euler_factor_norm2 p alpha sigma t)); [exact Hnorm_pos |].
    unfold Rdiv at 1; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
    apply (Rmult_le_reg_r (1 - r)); [lra |].
    replace (1 / (1 - r) * euler_factor_norm2 p alpha sigma t * (1 - r))
      with (euler_factor_norm2 p alpha sigma t) by (field; lra).
    unfold euler_factor_norm2; fold r c.
    (* Exact identity: (1 - 2*r*c + r^2) - (c - r)*(1 - r) = (1 + r)*(1 - c) >= 0 *)
    nra. }
  assert (Hstep1 : (ln (INR p) * r * (c - r)) / euler_factor_norm2 p alpha sigma t <=
                   (ln (INR p) * r) * (1 / (1 - r))).
  { replace ((ln (INR p) * r * (c - r)) / euler_factor_norm2 p alpha sigma t)
      with ((ln (INR p) * r) * ((c - r) / euler_factor_norm2 p alpha sigma t)) by (field; lra).
    apply Rmult_le_compat_l; [nra | exact Hfrac1]. }
  assert (Hr_mono : r / (1 - r) <= ra / (1 - ra)).
  { apply (Rmult_le_reg_r ((1 - r) * (1 - ra))); [nra |].
    replace (r / (1 - r) * ((1 - r) * (1 - ra))) with (r * (1 - ra)) by (field; lra).
    replace (ra / (1 - ra) * ((1 - r) * (1 - ra))) with (ra * (1 - r)) by (field; lra).
    nra. }
  assert (Hra_eq : ra / (1 - ra) = 1 / (pa - 1)).
  { apply (Rmult_eq_reg_r ((1 - ra) * (pa - 1))); [| nra].
    replace (ra / (1 - ra) * ((1 - ra) * (pa - 1))) with (ra * pa - ra) by (field; lra).
    replace (1 / (pa - 1) * ((1 - ra) * (pa - 1))) with (1 - ra) by (field; lra).
    rewrite Hra_inv; ring. }
  eapply Rle_trans; [exact Hstep1 |].
  replace ((ln (INR p) * r) * (1 / (1 - r))) with (ln (INR p) * (r / (1 - r))) by (field; lra).
  replace (ln (INR p) / (pa - 1)) with (ln (INR p) * (1 / (pa - 1))) by (field; lra).
  rewrite <- Hra_eq.
  apply Rmult_le_compat_l; [lra | exact Hr_mono].
Qed.

(** ========================================================================= *)
(** 6. CARDS #24 & #25: WEIERSTRASS FAMILY CLOSES [lang_silverman_pinpoint]   *)
(** ========================================================================= *)

Definition ec_weierstrass_family (k : nat) : EllipticCurveR :=
  ec_of_nat_weierstrass (S k) (S k * S k)%nat ltac:(lia) ltac:(nia).

Definition ec_has_nonneg_x (P : ECPoint) : Prop :=
  match P with
  | ECInf => False
  | ECAff x _ => 0 <= x
  end.

Theorem cyl_weierstrass_closes_lang_silverman :
  forall (P_of : nat -> nat -> ECPoint),
    let E_of := ec_weierstrass_family in
    let adm_nt := fun (E P : nat) =>
      ec_has_nonneg_x (P_of E P) /\ ec_on_curve (E_of E) (P_of E P) in
    (forall k : nat,
       ec_has_nonneg_x (ECAff 0 (INR (S k))) /\
       ec_on_curve (E_of k) (ECAff 0 (INR (S k)))) /\
    DomainAffineWitness
      (lang_silverman_usb
         (fun E P => ec_point_height (P_of E P))
         (fun E => Rabs (ec_disc (E_of E)))
         (1 / 2) (- ln 496 / 2))
      (fun '(E, P) => adm_nt E P) /\
    lang_silverman_pinpoint
      adm_nt
      (fun E P => ec_point_height (P_of E P))
      (fun E => Rabs (ec_disc (E_of E))).
Proof.
  intros P_of E_of adm_nt.
  assert (Hpt0 : forall k : nat,
    ec_has_nonneg_x (ECAff 0 (INR (S k))) /\
    ec_on_curve (E_of k) (ECAff 0 (INR (S k)))).
  { intro k; split; [cbn; lra |].
    unfold E_of, ec_weierstrass_family, ec_on_curve, ec_of_nat_weierstrass;
      cbn [ec_A ec_B].
    rewrite mult_INR; ring. }
  assert (W : DomainAffineWitness
    (lang_silverman_usb
       (fun E P => ec_point_height (P_of E P))
       (fun E => Rabs (ec_disc (E_of E)))
       (1 / 2) (- ln 496 / 2))
    (fun '(E, P) => adm_nt E P)).
  { apply daw_of_le; intros [k p] [Hx Hon].
    destruct (P_of k p) as [| x y] eqn:HP; [contradiction |].
    cbn [ec_has_nonneg_x] in Hx.
    unfold ec_on_curve, E_of, ec_weierstrass_family, ec_of_nat_weierstrass in Hon;
      cbn [ec_A ec_B] in Hon.
    rewrite mult_INR in Hon.
    set (s := INR (S k)) in *.
    assert (Hs1 : 1 <= s) by (unfold s; replace 1 with (INR 1%nat) by reflexivity; apply le_INR; lia).
    assert (Hy_ge : s * s <= y * y) by nra.
    assert (H1xy : 1 + s * s <= 1 + x * x + y * y) by nra.
    assert (H1xy_pos : 0 < 1 + x * x + y * y) by nra.
    assert (Hdisc_eq : Rabs (ec_disc (E_of k)) = 16 * (4 * (s * s * s) + 27 * ((s * s) * (s * s)))).
    { unfold E_of, ec_weierstrass_family, ec_disc, ec_of_nat_weierstrass; cbn [ec_A ec_B].
      rewrite mult_INR; fold s.
      rewrite Rabs_left1 by nra; ring. }
    assert (Hdisc_pos : 0 < Rabs (ec_disc (E_of k))) by (rewrite Hdisc_eq; assert (0 < s * s * s) by (apply Rmult_lt_0_compat; [nra | lra]); nra).
    assert (Hs3_pos : 0 <= s * s * s) by (apply Rmult_le_pos; [nra | lra]).
    assert (Hs34 : s * s * s <= (s * s) * (s * s))
      by (replace ((s * s) * (s * s)) with ((s * s * s) * s) by ring; nra).
    assert (Hs4_le : (s * s) * (s * s) <= (1 + x * x + y * y) * (1 + x * x + y * y))
      by (apply Rmult_le_compat; nra).
    assert (Hdisc_le : Rabs (ec_disc (E_of k)) <= 496 * ((1 + x * x + y * y) * (1 + x * x + y * y))).
    { rewrite Hdisc_eq; lra. }
    assert (Hln_disc : ln (Rabs (ec_disc (E_of k))) <=
                       ln 496 + 2 * ln (1 + x * x + y * y)).
    { assert (Hln1 : ln (Rabs (ec_disc (E_of k))) <=
                     ln (496 * ((1 + x * x + y * y) * (1 + x * x + y * y)))).
      { destruct Hdisc_le as [Hlt | ->];
          [left; apply ln_increasing; [exact Hdisc_pos | exact Hlt] | right; reflexivity]. }
      rewrite ln_mult in Hln1 by nra.
      rewrite ln_mult in Hln1 by lra.
      lra. }
    assert (Hht_eq : ec_point_height (P_of k p) = ln (1 + x * x + y * y))
      by (rewrite HP; reflexivity).
    assert (Hlin : (1 / 2) * ln (Rabs (ec_disc (E_of k))) + (- ln 496 / 2) <=
                   ec_point_height (P_of k p)) by lra.
    cbn [usb_P usb_Q_den lang_silverman_usb mk_std_usb].
    rewrite pos_guard_eq by apply exp_pos.
    assert (Hexp : exp (1 / 2 * ln (Rabs (ec_disc (E_of k))) + - ln 496 / 2) <=
                   exp (ec_point_height (P_of k p))).
    { destruct Hlin as [Hlt | Heq];
        [left; apply exp_increasing; exact Hlt | rewrite Heq; right; reflexivity]. }
    repeat split; [left; apply exp_pos | apply exp_pos | exact Hexp]. }
  split; [exact Hpt0 | split; [exact W |]].
  apply usb_witness_closes_lang_silverman.
  exists (1 / 2), (- ln 496 / 2); split; [lra | exact W].
Qed.

(** ========================================================================= *)
(** 7. CARDS #38, #37, #26: FINITE-SCHEME PLANE CURVES & CONE PACKING         *)
(** ========================================================================= *)

Definition mod_plane_grid (m : nat) : list (nat * nat) :=
  flat_map (fun x => map (fun y => (x, y)) (seq 0 m)) (seq 0 m).

Lemma length_flat_map_const_p124 :
  forall {A B : Type} (f : A -> list B) (k : nat) (xs : list A),
    (forall x, In x xs -> length (f x) = k) ->
    length (flat_map f xs) = (length xs * k)%nat.
Proof.
  intros A B f k xs.
  induction xs as [| x xr IH]; intro Hlen; simpl; [reflexivity |].
  rewrite length_app, (Hlen x (or_introl eq_refl)), IH.
  - lia.
  - intros y Hy; apply Hlen; right; exact Hy.
Qed.

Lemma mod_plane_grid_length : forall m : nat,
  length (mod_plane_grid m) = (m * m)%nat.
Proof.
  intro m; unfold mod_plane_grid.
  rewrite (length_flat_map_const_p124 _ m (seq 0 m)).
  - rewrite length_seq; reflexivity.
  - intros x _; rewrite length_map, length_seq; reflexivity.
Qed.

Lemma filter_split_bool_le_p124 :
  forall {A : Type} (b p : A -> bool) (xs : list A),
    (length (filter p xs) <=
     length (filter (fun x => b x && p x) xs) +
     length (filter (fun x => negb (b x) && p x) xs))%nat.
Proof.
  intros A b p xs; induction xs as [| x xr IH]; simpl; [lia |].
  destruct (b x), (p x); simpl; lia.
Qed.

Theorem cyl_mod_plane_curve_closes_uniform_mordell_chain :
  forall (m : nat) (C_of : nat -> PlaneCurve) (rk : nat -> nat)
         (on_curve_mod : nat -> (nat * nat) -> bool),
    let deg := fun C => pc_deg (C_of C) in
    let genus := fun C => smooth_plane_genus (deg C) in
    let pt_count := fun C => length (filter (on_curve_mod C) (mod_plane_grid m)) in
    let small_pts := fun C =>
      length (filter (fun xy => Nat.ltb (fst xy + snd xy) m && on_curve_mod C xy)
                     (mod_plane_grid m)) in
    let large_pts := fun C =>
      length (filter (fun xy => negb (Nat.ltb (fst xy + snd xy) m) && on_curve_mod C xy)
                     (mod_plane_grid m)) in
    (forall C : nat, (pt_count C <= small_pts C + large_pts C)%nat) /\
    uniform_mordell_count_sharp_pinpoint genus rk pt_count /\
    uniform_mordell_count_pinpoint genus rk pt_count /\
    mordell_plane_curves_pinpoint deg rk pt_count.
Proof.
  intros m C_of rk on_curve_mod deg genus pt_count small_pts large_pts.
  assert (Hsplit : forall C : nat, (pt_count C <= small_pts C + large_pts C)%nat).
  { intro C; unfold pt_count, small_pts, large_pts.
    apply filter_split_bool_le_p124. }
  assert (Hbox : forall C : nat,
    (small_pts C <= m * m)%nat /\ (large_pts C <= m * m)%nat).
  { intro C; unfold small_pts, large_pts; split;
      (eapply Nat.le_trans; [apply filter_length_le_p124 | rewrite mod_plane_grid_length; lia]). }
  assert (Hcone : forall g : nat, (2 <= g)%nat ->
    exists c1 c2 : R, 1 <= c1 /\ 1 <= c2 /\
      forall C : nat, genus C = g ->
        INR (small_pts C) <= Rpower c1 (1 + INR (rk C)) /\
        INR (large_pts C) <= Rpower c2 (1 + INR (rk C))).
  { intros g _.
    set (c := Rmax 1 (INR (m * m))).
    assert (Hc1 : 1 <= c) by (unfold c; apply Rmax_l).
    assert (Hc_pos : 0 < c) by lra.
    exists c, c; split; [exact Hc1 | split; [exact Hc1 |]].
    intros C _.
    destruct (Hbox C) as [Hs Hl].
    assert (Hrk_ge1 : 1 <= 1 + INR (rk C)) by (pose proof (pos_INR (rk C)); lra).
    assert (Hc_pow : c <= Rpower c (1 + INR (rk C))).
    { rewrite <- (Rpower_1 c Hc_pos) at 1.
      apply rpower_le_mono_exp; [exact Hc1 | exact Hrk_ge1]. }
    assert (Hmm_le : INR (m * m) <= c) by (unfold c; apply Rmax_r).
    pose proof (le_INR _ _ Hs) as HsR.
    pose proof (le_INR _ _ Hl) as HlR.
    split; lra. }
  destruct (cone_packing_implies_uniform_mordell_sharp
              genus rk pt_count small_pts large_pts
              (fun C _ => Hsplit C) Hcone) as [Hsharp Hunif].
  assert (Hplane : mordell_plane_curves_pinpoint deg rk pt_count).
  { apply (uniform_mordell_implies_plane_curves deg genus rk pt_count).
    - intros C _; reflexivity.
    - exact Hunif. }
  repeat split; assumption.
Qed.

(** ========================================================================= *)
(** 8. CARD #28: MOD-p GL_2 / BOREL CARRIER CLOSES [serre_uniformity_pinpoint]*)
(** ========================================================================= *)

Definition mod_galois_im (bad_primes : nat -> list nat) (E p : nat) (M : Mat2Z) : Prop :=
  if existsb (Nat.eqb p) (bad_primes E) then
    in_GL2_mod (Z.of_nat p) M /\ in_borel_mod (Z.of_nat p) M
  else
    in_GL2_mod (Z.of_nat p) M.

Definition rho_is_GL2_surj (im : nat -> nat -> Mat2Z -> Prop) (E p : nat) : Prop :=
  forall M : Mat2Z, in_GL2_mod (Z.of_nat p) M -> im E p M.

Theorem cyl_mod_gl2_closes_serre_uniformity :
  forall (P0 : nat) (is_non_cm : nat -> Prop) (bad_primes : nat -> list nat),
    (forall E q : nat, is_non_cm E -> In q (bad_primes E) -> (q <= P0)%nat) ->
    let im := mod_galois_im bad_primes in
    let rho_surj := rho_is_GL2_surj im in
    (* (a) At every bad prime p >= 2 in bad_primes E, Borel reduction strictly fails GL_2 surjectivity *)
    (forall E p : nat, (2 <= p)%nat -> In p (bad_primes E) -> ~ rho_surj E p) /\
    (* (b) Above P0, every prime has full GL_2(F_p) image and non-Borel lower-unipotent witness *)
    (forall E p : nat, is_non_cm E -> (2 <= p)%nat -> (P0 < p)%nat ->
       rho_surj E p /\ (exists M : Mat2Z, im E p M /\ ~ in_borel_mod (Z.of_nat p) M)) /\
    (* (c) Unconditional closure of serre_uniformity_pinpoint with uniform threshold P0 *)
    serre_uniformity_pinpoint is_non_cm rho_surj.
Proof.
  intros P0 is_non_cm bad_primes Hbad im rho_surj.
  assert (Hfail : forall E p : nat, (2 <= p)%nat -> In p (bad_primes E) -> ~ rho_surj E p).
  { intros E p Hp2 Hin Hsurj.
    assert (Hex : existsb (Nat.eqb p) (bad_primes E) = true).
    { apply existsb_exists; exists p; split; [exact Hin | apply Nat.eqb_refl]. }
    destruct (borel_strict_subset_GL2 (Z.of_nat p) ltac:(lia)) as [Hgl Hnb].
    pose proof (Hsurj lower_unipotent_mat2 Hgl) as Him.
    unfold im, mod_galois_im in Him; rewrite Hex in Him.
    exact (Hnb (proj2 Him)). }
  assert (Hgood : forall E p : nat, is_non_cm E -> (P0 < p)%nat -> rho_surj E p).
  { intros E p Hnc Hgt M Hgl.
    unfold im, mod_galois_im.
    destruct (existsb (Nat.eqb p) (bad_primes E)) eqn:Hex; [| exact Hgl].
    exfalso.
    apply existsb_exists in Hex as [q [Hq Heq]].
    apply Nat.eqb_eq in Heq; subst q.
    pose proof (Hbad E p Hnc Hq); lia. }
  split; [exact Hfail | split].
  - intros E p Hnc Hp2 Hgt.
    pose proof (Hgood E p Hnc Hgt) as Hs.
    split; [exact Hs |].
    apply (serre_surjective_excludes_borel (Z.of_nat p) (im E p)); [lia | exact Hs].
  - exists P0; intros E p Hnc _ Hgt; exact (Hgood E p Hnc Hgt).
Qed.

Corollary cyl_serre_37_concrete_gl2_pinpoint :
  let bad_37 := fun E : nat => filter (fun q => Nat.eqb ((S E) mod q) 0) (seq 2 36) in
  serre_uniformity_pinpoint (fun _ => True) (rho_is_GL2_surj (mod_galois_im bad_37)).
Proof.
  intro bad_37.
  refine (proj2 (proj2 (cyl_mod_gl2_closes_serre_uniformity 37%nat (fun _ => True) bad_37 _))).
  intros E q _ Hin.
  unfold bad_37 in Hin.
  apply filter_In in Hin as [Hseq _].
  apply in_seq in Hseq; lia.
Qed.

(** ========================================================================= *)
(** 9. CARD #29: BOUNDED-VALUATION WEIERSTRASS CLOSES [shafarevich_varieties] *)
(** ========================================================================= *)

Definition weierstrass_bounded_exp_good_outside
  (e_max : nat) (S : list nat) (d code : nat) : Prop :=
  weierstrass_good_outside S d code /\
  exists A B : nat,
    code = cantor_pair A B /\
    (A <= (rad A) ^ e_max)%nat /\
    (B <= (rad B) ^ e_max)%nat.

Lemma nat_pow_le_mono_l_p124 : forall a b e : nat,
  (a <= b)%nat -> (a ^ e <= b ^ e)%nat.
Proof.
  intros a b e Hle; induction e as [| e IH]; simpl; [lia | nia].
Qed.

Lemma cantor_pair_mono_p124 : forall a1 b1 a2 b2 : nat,
  (a1 <= a2)%nat -> (b1 <= b2)%nat ->
  (cantor_pair a1 b1 <= cantor_pair a2 b2)%nat.
Proof.
  intros a1 b1 a2 b2 Ha Hb.
  unfold cantor_pair.
  assert (Hsum : (a1 + b1 <= a2 + b2)%nat) by lia.
  assert (Hsum1 : (a1 + b1 + 1 <= a2 + b2 + 1)%nat) by lia.
  assert (Hmul : ((a1 + b1) * (a1 + b1 + 1) <= (a2 + b2) * (a2 + b2 + 1))%nat)
    by (apply Nat.mul_le_mono; assumption).
  pose proof (Nat.Div0.div_le_mono ((a1 + b1) * (a1 + b1 + 1))
                                   ((a2 + b2) * (a2 + b2 + 1)) 2 Hmul).
  lia.
Qed.

Theorem cyl_bounded_exp_weierstrass_closes_shafarevich :
  forall e_max : nat,
    shafarevich_varieties_pinpoint (weierstrass_bounded_exp_good_outside e_max).
Proof.
  intro e_max.
  apply (bounded_index_implies_shafarevich_varieties
           (weierstrass_bounded_exp_good_outside e_max)
           (fun S _ =>
              let M := ((fold_right Nat.mul 1%nat S) ^ e_max)%nat in
              cantor_pair M M)).
  intros S d V [[_ [A1 [B1 [Hcode1 [HA1 [HB1 [_ Hrad]]]]]]]
                [A2 [B2 [Hcode2 [HAexp HBexp]]]]].
  assert (Heq_pair : A2 = A1 /\ B2 = B1).
  { apply cantor_pair_injective; congruence. }
  destruct Heq_pair as [-> ->]; subst V.
  set (R_S := fold_right Nat.mul 1%nat S) in *.
  pose proof (rad_pos A1) as HrA_pos.
  pose proof (rad_pos B1) as HrB_pos.
  pose proof (rad_pos (weierstrass_disc_core A1 B1)) as HrD_pos.
  assert (HrA_le : (rad A1 <= R_S)%nat).
  { apply Nat.le_trans with (rad A1 * (rad B1 * rad (weierstrass_disc_core A1 B1)))%nat.
    - assert (H1 : (1 <= rad B1 * rad (weierstrass_disc_core A1 B1))%nat) by nia.
      nia.
    - replace (rad A1 * (rad B1 * rad (weierstrass_disc_core A1 B1)))%nat
        with (rad A1 * rad B1 * rad (weierstrass_disc_core A1 B1))%nat by ring.
      exact Hrad. }
  assert (HrB_le : (rad B1 <= R_S)%nat).
  { apply Nat.le_trans with (rad B1 * (rad A1 * rad (weierstrass_disc_core A1 B1)))%nat.
    - assert (H1 : (1 <= rad A1 * rad (weierstrass_disc_core A1 B1))%nat) by nia.
      nia.
    - replace (rad B1 * (rad A1 * rad (weierstrass_disc_core A1 B1)))%nat
        with (rad A1 * rad B1 * rad (weierstrass_disc_core A1 B1))%nat by ring.
      exact Hrad. }
  assert (HA_le : (A1 <= R_S ^ e_max)%nat)
    by (eapply Nat.le_trans; [exact HAexp | apply nat_pow_le_mono_l_p124; exact HrA_le]).
  assert (HB_le : (B1 <= R_S ^ e_max)%nat)
    by (eapply Nat.le_trans; [exact HBexp | apply nat_pow_le_mono_l_p124; exact HrB_le]).
  apply cantor_pair_mono_p124; assumption.
Qed.
