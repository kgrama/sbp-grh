
type nat =
| O
| S of nat

val fst : ('a1 * 'a2) -> 'a1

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

  val div : int -> int -> int

  val modulo : int -> int -> int
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val omul_raw : int -> int -> int -> int

val line_add : int -> int -> int -> int

val line_sub : int -> int -> int -> int

val line_reflect : int -> int -> int

val sbp16_msb : int

val sbp16_one : int

val sbp16_q : int

val sbp16_mask : int

val p16_r_mid : int

val p16_r_max : int

val p16_r_half : int

val p16_t_mod : int

val rebase_up_fuel : int -> int -> int -> int -> int -> nat -> int * int

val rebase_dn_fuel : int -> int -> int -> int -> int -> nat -> int * int

val af_rebase_pair : int -> int -> int -> int -> int * int

val af_sbp16_mul : int -> int -> int * int

val af_sbp16_div : int -> int -> int * int

val af_sbp16_recip : int -> int * int

val af_sbp16_sqrt : int -> int

val af_sbp16_neg : int -> int

val af_sbp16_add : int -> int -> int * int

val af_sbp16_sub : int -> int -> int * int

val af_word_hist_shift : int -> int list -> int list

val af_word_hist_sum : int list -> int

val af_p16_pack : int -> int -> int

val af_p16_rho : int -> int

val af_p16_theta : int -> int

val af_p16_mul : int -> int -> int * int

val af_p16_div : int -> int -> int * int

val af_p16_conj : int -> int

val af_p16_rot90 : int -> int

val af_p16_sqrt : int -> int

type alphaFoldWordCyl = { afw_dist_sbp16 : int; afw_beta : int;
                          afw_phi_p16 : int; afw_psi_p16 : int;
                          afw_omega_p16 : int; afw_hist_sbp16 : int list }

val af_word_cyl_intercept :
  int -> int -> int -> int -> int -> int list -> alphaFoldWordCyl

val af_word_cyl_rotate :
  int -> int -> int -> alphaFoldWordCyl -> alphaFoldWordCyl

val af_word_cyl_rebase : int -> int -> alphaFoldWordCyl -> alphaFoldWordCyl
