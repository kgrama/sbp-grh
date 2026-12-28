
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

  val mul : int -> int -> int

  val compare_cont : comparison -> int -> int -> comparison

  val compare : int -> int -> comparison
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

  val compare : int -> int -> comparison

  val leb : int -> int -> bool

  val ltb : int -> int -> bool

  val pos_div_eucl : int -> int -> int * int

  val div_eucl : int -> int -> int * int

  val modulo : int -> int -> int
 end

val omul_raw : int -> int -> int -> int

val line_add : int -> int -> int -> int

val line_sub : int -> int -> int -> int

val line_add_mod : int -> int -> int -> int -> int

type alphaFoldLineCyl = { afl_dist : int; afl_beta : int; afl_phi : int;
                          afl_psi : int; afl_omega : int }

val af_line_cyl_rotate :
  int -> int -> int -> int -> alphaFoldLineCyl -> alphaFoldLineCyl

val af_line_cyl_rebase : int -> int -> alphaFoldLineCyl -> alphaFoldLineCyl

val ang_turn : int -> int -> int -> int

val nl_rebase_word : int -> int -> int -> int -> int * int

type protostarCyl = { pm_rho : int; pm_temp : int; pm_b_rho : int;
                      pm_b_th : int; pm_v_th : int; pm_beta : int }

val pm_cyl_step :
  int -> int -> int -> int -> int -> int -> protostarCyl -> protostarCyl

type fusionCyl = { fl_r : int; fl_z : int; fl_b_rho : int; fl_b_th : 
                   int; fl_iota : int; fl_beta : int }

val fl_cyl_step : int -> int -> int -> int -> int -> fusionCyl -> fusionCyl

type kineticsCyl = { kn_a : int; kn_b : int; kn_c : int; kn_beta : int }

val kn_cyl_step : int -> int -> int -> int -> kineticsCyl -> kineticsCyl

type grayScottCyl = { gs_u : int; gs_v : int; gs_beta : int }

val gs_cyl_step : int -> int -> int -> grayScottCyl -> grayScottCyl

type quantumCyl = { qm_rho : int; qm_th : int; qm_pot : int }

val qm_cyl_phase_step : int -> int -> quantumCyl -> quantumCyl

type mDAtomCyl = { md_x : int; md_y : int; md_z : int; md_vr : int;
                   md_vth : int; md_vz : int; md_pe : int; md_beta : 
                   int }

val md_cyl_step :
  int -> int -> int -> int -> int -> int -> int -> int -> mDAtomCyl ->
  mDAtomCyl

type eqCyl = { eq_ph : int; eq_ka : int; eq_v : int; eq_beta : int }

val eq_cyl_mm_step : int -> int -> int -> int -> eqCyl -> eqCyl

type fluidCyl = { ff_vr : int; ff_vth : int; ff_p : int; ff_d : int;
                  ff_beta : int }

val ff_cyl_step : int -> int -> int -> int -> int -> fluidCyl -> fluidCyl

type kerrCyl = { kb_r : int; kb_z : int; kb_orb_r : int; kb_orb_th : 
                 int; kb_spin : int; kb_beta : int }

val kb_cyl_step : int -> int -> int -> int -> int -> int -> kerrCyl -> kerrCyl
