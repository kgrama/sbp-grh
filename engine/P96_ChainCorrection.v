(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P96_ChainCorrection.v — the add/sub correction of P94 as a chain of
    bases, five linear pieces per base, and the difference by squaring.

    P94_RebaseDominantAddSub.v returns mirror + dom + corr same gap, where
    gap = dom - sub >= 0 is the integer distance between the two positions in
    codes. This file supplies corr for SBP32 words in base e (P00A).

    SUM. n(g) = 2^23 ln(1 + e^-(g/2^23)) codes (P85s corr_sum in codes). The
    gap is rebased by floor into one base of the chain, the correction is
    read from that base's five linear pieces, one per idx slot of that base,
    and rebased back by floor. Each base starts where the previous one ends;
    the chain stops at absorption (P85s psi_abs):

      base      plastic  phi        trib       silver     e          pi
      gap (Np)  0..1.41  1.41..3.37 3.37..6.09 6.09..9.70 9.70..14.0 14.0..16.5

    Six endpoints per base, 36 per curve. Past the last base n = 0.

    DIFFERENCE. d(g) = 2^23 ln(1 - e^-(g/2^23)) has a pole at g = 0; g = 0
    never reaches corr (P94 cancellation, and the gap-0 opposite-sign branch).
    a - b = (a^2 - b^2) / (a + b): squaring doubles both positions, so
    d(g) = d(2g) - n(g) (squaring_step below, P85d diff_as_sums for n steps).
    dif_sq doubles the gap until it reaches 2 Np = 2^24 codes, subtracting
    the sum chain at each step, then reads the difference chain (same six
    bases, absorption at 17.2 Np). From g = 1, 24 doublings.

    Measured against the exact sum and difference of the two word values
    (Python integer mirror of these definitions, 60000 pairs over the whole
    positive SBP32 line, gaps drawn from 1..64, 1..2^23, 1..25*2^23 and the
    full range; 1 ulp = e^(2^-23) - 1 = 1.19e-7):

      op   max rel err  median   median ulp  max ulp  max g<=1 slot  max g>1 slot
      sum  0.384%       1.21e-7  1.02        32200    0.246%         0.384%
      dif  1.54%        0.448%   37600       129000   1.54%          0.557%

    Proved bounds against the exact corrections: P96b_ChainErrorBound.v,
    sum 48723 codes (0.583%), difference 288200 codes (3.50%).

    Proved here, without admissions (squaring_step rests on the Stdlib
    real-number axioms, the rest on none):
      piece_bounds, chain_bounds   a piece lies between its base's smallest
                                   and largest endpoint, rebased; a chain
                                   between the bounds of its bases
      chain_sum_range              0 <= chain_sum g <= 5814539, all g
      chain_dif_range              -144376969 <= chain_dif g <= 0, all g
      dif_sq_range                 each doubling adds at most one sum term
      chain_sum_absorbed,
      dif_sq_absorbed              past the last base the correction is 0
      one_plus_one, two_minus_one  the P94 result words, by vm_compute
      reference_values             values the measurement mirror reproduces
      squaring_step                corr_diff (2 psi) = corr_diff psi + corr_sum psi

    The 128-bit scales are floor(ln e / ln B * 2^128) and its inverse
    (P06 convention), mpmath 120 digits; endpoints are the nearest integer to
    n and d at the slot boundaries of each base, d at 1 code for slot 0.
    They are inputs, not values Coq derives.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List Bool Reals Lra.
From SBP Require Import P06_ScaleNumerators.
From SBP Require Import P85s_HeterodyneSum.
From SBP Require Import P85d_HeterodyneDifference.
From SBP Require Import P94_RebaseDominantAddSub.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** 1. A BASE OF THE CHAIN AND ITS PIECES                                     *)
(** ========================================================================= *)

(** to: native -> stage scale over 2^128; back: stage -> native; k0: first
    idx slot of the stage; end: first native gap past the stage; pts: the
    six endpoints, in stage codes, at slots k0 .. k0 + 5. *)
Record Stage := mkStage {
  st_to : Z; st_back : Z; st_k0 : Z; st_end : Z; st_pts : list Z }.

Definition CH_L : Z := 23.
Definition CH_R : Z := 2 ^ CH_L.
Definition CH_PIECES : Z := 5.

(** Floor rebase by a 2^128 scale (P83 rebase_floor). *)
Definition rb (x s : Z) : Z := Z.shiftr (x * s) SCALE_BITS.

(** The line from a to b at f / d. *)
Definition interp (a b f d : Z) : Z := a + (b - a) * f / d.

Definition pick (l : list Z) (i : Z) : Z := nth (Z.to_nat i) l 0.

(** The gap rebased into the stage, clamped to its five slots; the slot
    picks the piece and the slot's lin is the fraction. *)
Definition piece (st : Stage) (g : Z) : Z :=
  let k0 := st_k0 st in
  let gc := Z.max (k0 * CH_R)
                  (Z.min ((k0 + CH_PIECES) * CH_R - 1) (rb g (st_to st))) in
  let i := Z.shiftr gc CH_L - k0 in
  rb (interp (pick (st_pts st) i) (pick (st_pts st) (i + 1))
             (Z.land gc (CH_R - 1)) CH_R)
     (st_back st).

(** The first stage whose end lies past the gap; past them all, 0. *)
Fixpoint chain (sts : list Stage) (g : Z) : Z :=
  match sts with
  | [] => 0
  | st :: rest => if g <? st_end st then piece st g else chain rest g
  end.

(** ========================================================================= *)
(** 2. THE CONSTANTS, NATIVE BASE e                                           *)
(** ========================================================================= *)

Definition s128_e_to_plastic : Z := 1210109822321847332400087945025527742871.
Definition s128_plastic_to_e : Z := 95687256727777809162392972405458128063.
Definition s128_e_to_silver : Z := 386081874851320289952485425940182247799.
Definition s128_silver_to_e : Z := 299915890332607825831930845963786226259.
Definition s128_e_to_pi : Z := 297259965977428637321089449180589011701.
Definition s128_one : Z := 2 ^ SCALE_BITS.

Definition s_plastic := mkStage s128_e_to_plastic s128_plastic_to_e 0 11794364
  [20677627; 16777216; 13453232; 10673300; 8388608; 6540075].
Definition s_phi := mkStage t128_e2phi t128_phi2e 2 28256881
  [5639459; 3694511; 2374075; 1504989; 945363; 590291].
Definition s_trib := mkStage t128_e2trib t128_trib2e 5 51118320
  [638909; 351041; 191967; 104702; 57024; 31033].
Definition s_silver := mkStage s128_e_to_silver s128_silver_to_e 6 81328472
  [47949; 19891; 8244; 3416; 1415; 586].
Definition s_e := mkStage s128_one s128_one 9 117440512
  [1035; 381; 140; 52; 19; 7].
Definition s_pi := mkStage s128_e_to_pi t128_pi 12 138415082
  [8; 3; 1; 0; 0; 0].

Definition d_plastic := mkStage s128_e_to_plastic s128_plastic_to_e 0 11794364
  [-513432385; -41943040; -25165824; -16777216; -11712592; -8388608].
Definition d_phi := mkStage t128_e2phi t128_phi2e 2 28256881
  [-8388608; -4694097; -2749149; -1647304; -999585; -610982].
Definition d_trib := mkStage t128_e2trib t128_trib2e 5 51118320
  [-670011; -360227; -194681; -105504; -57261; -31103].
Definition d_silver := mkStage s128_e_to_silver s128_silver_to_e 6 81328472
  [-48192; -19932; -8251; -3417; -1415; -586].
Definition d_e := mkStage s128_one s128_one 9 117440512
  [-1035; -381; -140; -52; -19; -7].
Definition d_pi := mkStage s128_e_to_pi t128_pi 12 144229622
  [-8; -3; -1; 0; 0; 0].

Definition sum_stages := [s_plastic; s_phi; s_trib; s_silver; s_e; s_pi].
Definition dif_stages := [d_plastic; d_phi; d_trib; d_silver; d_e; d_pi].

Definition chain_sum (g : Z) : Z := chain sum_stages g.
Definition chain_dif (g : Z) : Z := chain dif_stages g.

(** 2 Np in base-e codes. *)
Definition SQ_T : Z := 2 ^ 24.

(** d(g) = d(2g) - n(g), until the gap reaches SQ_T. *)
Fixpoint dif_sq (fuel : nat) (g : Z) : Z :=
  match fuel with
  | O => chain_dif g
  | S f => if (0 <? g) && (g <? SQ_T) then dif_sq f (2 * g) - chain_sum g
           else chain_dif g
  end.

Definition DIF_FUEL : nat := 25.

Lemma dif_sq_S : forall f g, dif_sq (S f) g =
  if (0 <? g) && (g <? SQ_T) then dif_sq f (2 * g) - chain_sum g
  else chain_dif g.
Proof. reflexivity. Qed.

(** The correction P94 takes: same sign sums, opposite sign subtracts. *)
Definition corr_chain (same : bool) (g : Z) : Z :=
  if same then chain_sum g else dif_sq DIF_FUEL g.

(** ========================================================================= *)
(** 3. RANGE                                                                  *)
(** ========================================================================= *)

Definition lmax (l : list Z) : Z := fold_right Z.max 0 l.
Definition lmin (l : list Z) : Z := fold_right Z.min 0 l.

Lemma pick_bounds : forall l i, lmin l <= pick l i <= lmax l.
Proof.
  intros l i. unfold pick. generalize (Z.to_nat i) as n.
  induction l as [|x l IH]; intros n; destruct n; simpl; try lia.
  specialize (IH n). lia.
Qed.

Lemma interp_between : forall a b f d, 0 < d -> 0 <= f < d ->
  Z.min a b <= interp a b f d <= Z.max a b.
Proof.
  intros a b f d Hd Hf. unfold interp.
  destruct (Z.le_ge_cases a b) as [Hab | Hab].
  - assert (0 <= (b - a) * f / d) by (apply Z.div_pos; nia).
    assert ((b - a) * f / d <= b - a) by (apply Z.div_le_upper_bound; nia).
    lia.
  - assert ((b - a) * f / d <= 0) by (apply Z.div_le_upper_bound; nia).
    assert (b - a <= (b - a) * f / d) by (apply Z.div_le_lower_bound; nia).
    lia.
Qed.

Lemma rb_mono : forall s x y, 0 <= s -> x <= y -> rb x s <= rb y s.
Proof.
  intros s x y Hs Hxy. unfold rb, SCALE_BITS.
  rewrite !Z.shiftr_div_pow2 by lia.
  apply Z.div_le_mono; [apply Z.pow_pos_nonneg; lia | nia].
Qed.

Lemma lin_range : forall x, 0 <= Z.land x (CH_R - 1) < CH_R.
Proof.
  intros x. unfold CH_R, CH_L.
  replace (2 ^ 23 - 1) with (Z.ones 23) by reflexivity.
  rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

Theorem piece_bounds : forall st g, 0 <= st_back st ->
  rb (lmin (st_pts st)) (st_back st) <= piece st g
  <= rb (lmax (st_pts st)) (st_back st).
Proof.
  intros st g Hb. unfold piece. cbv zeta.
  set (gc := Z.max _ _).
  set (i := Z.shiftr gc CH_L - st_k0 st).
  pose proof (pick_bounds (st_pts st) i) as H1.
  pose proof (pick_bounds (st_pts st) (i + 1)) as H2.
  pose proof (interp_between (pick (st_pts st) i) (pick (st_pts st) (i + 1))
                (Z.land gc (CH_R - 1)) CH_R ltac:(reflexivity) (lin_range gc)) as H3.
  split; apply rb_mono; lia.
Qed.

Definition stage_ok (lo hi : Z) (st : Stage) : bool :=
  (0 <=? st_back st) && (lo <=? rb (lmin (st_pts st)) (st_back st))
  && (rb (lmax (st_pts st)) (st_back st) <=? hi).

Theorem chain_bounds : forall lo hi sts g, lo <= 0 <= hi ->
  forallb (stage_ok lo hi) sts = true -> lo <= chain sts g <= hi.
Proof.
  intros lo hi sts g H0. induction sts as [|st rest IH]; simpl; intros Hok.
  - lia.
  - apply andb_prop in Hok as [Hst Hrest].
    unfold stage_ok in Hst.
    apply andb_prop in Hst as [Hst Hhi]. apply andb_prop in Hst as [Hb Hlo].
    apply Z.leb_le in Hb, Hlo, Hhi.
    destruct (g <? st_end st).
    + pose proof (piece_bounds st g Hb). lia.
    + apply IH, Hrest.
Qed.

Theorem chain_sum_range : forall g, 0 <= chain_sum g <= 5814539.
Proof.
  intros g. apply chain_bounds; [lia | vm_compute; reflexivity].
Qed.

Theorem chain_dif_range : forall g, -144376969 <= chain_dif g <= 0.
Proof.
  intros g. apply chain_bounds; [lia | vm_compute; reflexivity].
Qed.

Theorem dif_sq_range : forall fuel g,
  -144376969 - Z.of_nat fuel * 5814539 <= dif_sq fuel g <= 0.
Proof.
  induction fuel as [|f IH]; intros g.
  - pose proof (chain_dif_range g). simpl. lia.
  - rewrite dif_sq_S, Nat2Z.inj_succ. destruct ((0 <? g) && (g <? SQ_T)).
    + pose proof (IH (2 * g)). pose proof (chain_sum_range g). lia.
    + pose proof (chain_dif_range g). lia.
Qed.

Corollary corr_chain_range : forall g,
  0 <= corr_chain true g <= 5814539 /\
  -289740444 <= corr_chain false g <= 0.
Proof.
  intros g. unfold corr_chain. split; [apply chain_sum_range |].
  pose proof (dif_sq_range DIF_FUEL g) as H.
  change (Z.of_nat DIF_FUEL) with 25 in H. lia.
Qed.

(** ========================================================================= *)
(** 4. ABSORPTION                                                             *)
(** ========================================================================= *)

Lemma chain_past_ends : forall sts g,
  forallb (fun st => st_end st <=? g) sts = true -> chain sts g = 0.
Proof.
  induction sts as [|st rest IH]; intros g H; simpl; [reflexivity |].
  simpl in H. apply andb_prop in H as [Hs Hr]. apply Z.leb_le in Hs.
  destruct (g <? st_end st) eqn:E; [apply Z.ltb_lt in E; lia | apply IH, Hr].
Qed.

Lemma ends_below : forall sts e g, e <= g ->
  forallb (fun st => st_end st <=? e) sts = true ->
  forallb (fun st => st_end st <=? g) sts = true.
Proof.
  induction sts as [|st rest IH]; intros e g Heg H; simpl; [reflexivity |].
  simpl in H. apply andb_prop in H as [Hs Hr]. apply Z.leb_le in Hs.
  apply andb_true_intro; split; [apply Z.leb_le; lia | eapply IH; eauto].
Qed.

Theorem chain_sum_absorbed : forall g, 138415082 <= g -> chain_sum g = 0.
Proof.
  intros g Hg. apply chain_past_ends.
  apply (ends_below _ 138415082); [exact Hg | vm_compute; reflexivity].
Qed.

Theorem chain_dif_absorbed : forall g, 144229622 <= g -> chain_dif g = 0.
Proof.
  intros g Hg. apply chain_past_ends.
  apply (ends_below _ 144229622); [exact Hg | vm_compute; reflexivity].
Qed.

Theorem dif_sq_absorbed : forall g, 144229622 <= g -> dif_sq DIF_FUEL g = 0.
Proof.
  intros g Hg. unfold DIF_FUEL. rewrite dif_sq_S.
  replace (g <? SQ_T) with false
    by (symmetry; apply Z.ltb_ge; unfold SQ_T; lia).
  rewrite andb_false_r. apply chain_dif_absorbed, Hg.
Qed.

(** ========================================================================= *)
(** 5. IN P94                                                                 *)
(** ========================================================================= *)

(** two = 1.0 + round(2^23 ln 2) codes. *)
Definition two : Z := mirror + 5814540.

(** 1 + 1: gap 0, n(0) = 5814539, one code under two. *)
Theorem one_plus_one : rebase_dominant corr_chain false one one = two - 1.
Proof. vm_compute. reflexivity. Qed.

(** 2 - 1: gap 5814540 doubles twice to 23258160 >= 2^24; the word is
    35815 codes (0.36%) under one. *)
Theorem two_minus_one : rebase_dominant corr_chain true two one = one - 35815.
Proof. vm_compute. reflexivity. Qed.

(** Values the Python mirror of these definitions returns. *)
Theorem reference_values :
  chain_sum 0 = 5814539 /\ chain_sum 1048576 = 5326988 /\
  chain_sum 8388608 = 2643998 /\ chain_sum 50000000 = 22375 /\
  dif_sq DIF_FUEL 1 = -133844229 /\ dif_sq DIF_FUEL 1000 = -75893381 /\
  dif_sq DIF_FUEL 1048576 = -18040996 /\ dif_sq DIF_FUEL 8388608 = -3884115 /\
  dif_sq DIF_FUEL 16777216 = -1240117 /\ dif_sq DIF_FUEL 50000000 = -22441.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ========================================================================= *)
(** 6. THE SQUARING STEP                                                      *)
(** ========================================================================= *)

Open Scope R_scope.

(** a - b = (a^2 - b^2) / (a + b) at phase psi: the difference correction at
    psi is the one at 2 psi less the sum correction at psi. *)
Theorem squaring_step : forall psi, 0 < psi ->
  corr_diff (2 * psi) = corr_diff psi + corr_sum psi.
Proof.
  intros psi Hp. unfold corr_diff, corr_sum.
  pose proof (exp_pos (- psi)) as Hpos.
  assert (Hlt : exp (- psi) < 1).
  { rewrite <- exp_0. apply exp_increasing. lra. }
  rewrite <- ln_mult by lra. f_equal.
  replace (- (2 * psi)) with (- psi + - psi) by ring.
  rewrite exp_plus. ring.
Qed.
