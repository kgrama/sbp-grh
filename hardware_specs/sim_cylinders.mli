
val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

type comparison =
| Eq
| Lt
| Gt

module Pos :
 sig
  val succ : int -> int

  val add : int -> int -> int

  val add_carry : int -> int -> int

  val pred_double : int -> int

  val pred_N : int -> int

  val mul : int -> int -> int

  val iter : ('a1 -> 'a1) -> 'a1 -> int -> 'a1

  val div2 : int -> int

  val div2_up : int -> int

  val compare_cont : comparison -> int -> int -> comparison

  val compare : int -> int -> comparison

  val coq_Nsucc_double : int -> int

  val coq_Ndouble : int -> int

  val coq_lxor : int -> int -> int
 end

module N :
 sig
  val succ_pos : int -> int

  val coq_lxor : int -> int -> int
 end

module Z :
 sig
  val double : int -> int

  val succ_double : int -> int

  val pred_double : int -> int

  val pos_sub : int -> int -> int

  val add : int -> int -> int

  val opp : int -> int

  val sub : int -> int -> int

  val mul : int -> int -> int

  val pow_pos : int -> int -> int

  val pow : int -> int -> int

  val compare : int -> int -> comparison

  val leb : int -> int -> bool

  val ltb : int -> int -> bool

  val of_N : int -> int

  val pos_div_eucl : int -> int -> int * int

  val div_eucl : int -> int -> int * int

  val modulo : int -> int -> int

  val div2 : int -> int

  val shiftl : int -> int -> int

  val coq_lxor : int -> int -> int

  val pred : int -> int

  val ones : int -> int
 end

val omul_raw : int -> int -> int -> int

module W :
 sig
  val rdx : int -> int

  val half : int -> int

  val quarter : int -> int

  val msb : int -> int -> int

  val word : int -> int -> int -> int

  val idx_one : int -> int

  val one : int -> int -> int
 end

val line_add : int -> int -> int -> int

val line_sub : int -> int -> int -> int

val line_reflect : int -> int -> int

val sadd : int -> int -> int -> int

val ssub : int -> int -> int -> int

val madd : int -> int -> int -> int -> int

val msub : int -> int -> int -> int -> int

val mp_pos : int -> int -> int

val vadd : int -> int -> int -> int -> int -> int

val sbp_not : int -> int -> int

val not_sign : int -> int -> int

val not_msb : int -> int -> int

type pt = int * int

val ft : int -> int

val cyl_not_rad : int -> pt -> pt

val cyl_not_conj : int -> pt -> pt

val cyl_not_neg : int -> pt -> pt

val sbp_lin_add : int -> int -> int -> int -> int

val sbp_lin_sub : int -> int -> int -> int -> int

val sbp_lin_neg : int -> int -> int -> int

val sbp_geo_mul : int -> int -> int -> int -> int

val sbp_geo_div : int -> int -> int -> int -> int

val sbp_geo_rec : int -> int -> int -> int

val sbp_vadd : int -> int -> int -> int -> int -> int

val polar_turn : int -> int -> pt -> pt

val polar_conj : int -> pt -> pt

val polar_neg : int -> pt -> pt

val polar_rad : int -> pt -> pt

type protostarCyl = { pm_rho : int; pm_temp : int; pm_b : pt; pm_v : 
                      pt; pm_beta : int }

val pm_cyl_step :
  int -> int -> int -> int -> int -> int -> int -> protostarCyl ->
  protostarCyl

type fusionCyl = { fl_r : int; fl_z : int; fl_b : pt; fl_iota : pt;
                   fl_beta : int }

val fl_cyl_step :
  int -> int -> int -> int -> int -> int -> fusionCyl -> fusionCyl

type kineticsCyl = { kn_a : int; kn_b : int; kn_c : int; kn_beta : int }

val kn_cyl_step :
  int -> int -> int -> int -> int -> kineticsCyl -> kineticsCyl

type grayScottCyl = { gs_u : int; gs_v : int; gs_beta : int }

val gs_cyl_step : int -> int -> int -> int -> grayScottCyl -> grayScottCyl

val gs_cyl_react_uvv : int -> int -> grayScottCyl -> int

type quantumCyl = { qm_psi : pt; qm_pot : int }

val qm_cyl_phase_step : int -> int -> quantumCyl -> quantumCyl

type mDAtomCyl = { md_x : int; md_y : int; md_z : int; md_vxy : pt;
                   md_vz : int; md_pe : int; md_beta : int }

val md_cyl_step :
  int -> int -> int -> int -> int -> int -> int -> int -> int -> mDAtomCyl ->
  mDAtomCyl

type eqCyl = { eq_ph : int; eq_ka : int; eq_v : int; eq_beta : int }

val eq_cyl_mm_step : int -> int -> int -> int -> int -> eqCyl -> eqCyl

type alphaFoldCyl2 = { af2_dist : int; af2_beta : int; af2_phi : pt;
                       af2_psi : pt; af2_omega : pt }

val af2_cyl_rotate :
  int -> int -> int -> int -> alphaFoldCyl2 -> alphaFoldCyl2

type fluidCyl = { ff_vel : pt; ff_p : int; ff_d : int; ff_beta : int }

val ff_cyl_step :
  int -> int -> int -> int -> int -> int -> fluidCyl -> fluidCyl

type kerrCyl = { kb_r : int; kb_z : int; kb_orb : pt; kb_spin : pt;
                 kb_beta : int }

val kb_cyl_step :
  int -> int -> int -> int -> int -> int -> int -> kerrCyl -> kerrCyl
