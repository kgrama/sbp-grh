-- =============================================================================
-- sbp_math_unit.vhd — Generic Synthesizable SBP Mathematical Core (VHDL-2008)
--
-- Instantiate any SBP 1D number line (scalar/log, log-polar, complex L_C,
-- rebase CSD, or bitwise GF(2^W)) by setting generics (W_R, W_T, REBASE_SHIFT*).
-- Directly mirrors verified Rocq/Coq 9.1.1 engine definitions:
--   * P00A_WordStructure.v : W.one_is_three_quarters (4 * ONE = 3 * 2^W)
--   * P00F_TwoReadings.v   : exact geometric mul via single linear add/sub
--   * N02_RadialLogLine.v  : exact reciprocal 1/|z| = not_sign W_R rho
--   * N03_PhaseCircleLine.v: exact conj(theta) = not_sign W_T theta
--   * N07_ComplexLine.v    : L_C (Z_2)^3 XOR group & 1-bit Gray spiral
--   * P07_CsdLadder.v      : multiplier-free CSD rebase shift-add ladder
-- =============================================================================

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sbp_math_unit is
  generic (
    W_R           : positive := 8;  -- Radial / log-magnitude bits (>= 3)
    W_T           : natural  := 8;  -- Wrapped phase bits (0 => 1D log/scalar, >= 2 => complex L_C)
    REBASE_SHIFT1 : natural  := 1;  -- Primary CSD shift tap (2^-REBASE_SHIFT1)
    REBASE_SHIFT2 : natural  := 4   -- Correction CSD shift tap (2^-REBASE_SHIFT2)
  );
  port (
    a         : in  unsigned(W_R + W_T - 1 downto 0);
    b         : in  unsigned(W_R + W_T - 1 downto 0);
    y_mul     : out unsigned(W_R + W_T - 1 downto 0); -- exact log-additive a * b
    y_inv     : out unsigned(W_R + W_T - 1 downto 0); -- exact 0-ULP reciprocal 1/a (NOT)
    y_conj    : out unsigned(W_R + W_T - 1 downto 0); -- exact complex conjugate (XOR MASK_T)
    y_neg     : out unsigned(W_R + W_T - 1 downto 0); -- exact negation -a (1 XOR on phase MSB)
    y_rad_inv : out unsigned(W_R + W_T - 1 downto 0); -- unit-circle inv a/|a|^2 (XOR MASK_R)
    y_gray    : out unsigned(W_R + W_T - 1 downto 0); -- 1-bit Gray spiral encoding (a xor a>>1)
    y_rebase  : out unsigned(W_R + W_T - 1 downto 0)  -- multiplier-free CSD rebase shift-add
  );
end entity sbp_math_unit;

architecture rtl of sbp_math_unit is
  constant W_TOTAL : positive := W_R + W_T;

  -- Multiplicative identity 1.0 on the radial axis sits at (3/4) * 2^W_R (P00A: 4 * one = 3 * full)
  function init_rad_one return unsigned is
    variable v : unsigned(W_R - 1 downto 0) := (others => '0');
  begin
    v(W_R - 1) := '1';
    v(W_R - 2) := '1';
    return v;
  end function;

  constant C_RAD_ONE : unsigned(W_R - 1 downto 0) := init_rad_one;
begin

  -- Pure 1D radial / scalar log-number-line mode (W_T = 0)
  gen_scalar_1d : if W_T = 0 generate
    signal offset_r : signed(W_TOTAL downto 0);
    signal csd_adj  : signed(W_TOTAL downto 0);
  begin
    -- Geometric multiplication = one integer add/sub (P00A W.val_mul, P00F one_op_two_readings)
    y_mul     <= a + b - resize(C_RAD_ONE, W_TOTAL);

    -- Exact reciprocal 1/x across the mirror = carry-free bitwise NOT (0 carries, 0 LUT chain)
    y_inv     <= not a;
    y_rad_inv <= not a;

    -- Real-axis identities on scalar line (negation flips MSB if encoding sign-mirror)
    y_conj    <= a;
    y_neg     <= a xor shift_left(to_unsigned(1, W_TOTAL), W_TOTAL - 1);

    -- Gray-code 1-bit adjacency (P00D_GrayAdder / N04_GrayLine)
    y_gray    <= a xor shift_right(a, 1);

    -- Multiplier-free CSD rebase ladder on displacement from C_RAD_ONE (P07_CsdLadder)
    offset_r  <= signed('0' & a) - signed('0' & resize(C_RAD_ONE, W_TOTAL));
    csd_adj   <= offset_r + shift_right(offset_r, REBASE_SHIFT1)
                          - shift_right(offset_r, REBASE_SHIFT2);
    y_rebase  <= unsigned(resize(csd_adj + signed('0' & resize(C_RAD_ONE, W_TOTAL)), W_TOTAL));
  end generate gen_scalar_1d;

  -- Combined 1D complex / log-polar number line L_C mode (W_T >= 2, w = rho * 2^W_T + theta)
  gen_complex_1d : if W_T > 0 generate
    signal rho_a, rho_b, rho_sum : unsigned(W_R - 1 downto 0);
    signal th_a,  th_b,  th_sum  : unsigned(W_T - 1 downto 0);
    signal offset_r              : signed(W_R downto 0);
    signal csd_adj, rho_reb      : signed(W_R downto 0);

    function make_mask_t return unsigned is
      variable m : unsigned(W_TOTAL - 1 downto 0) := (others => '0');
    begin
      m(W_T - 1 downto 0) := (others => '1');
      return m;
    end function;

    function make_mask_r return unsigned is
      variable m : unsigned(W_TOTAL - 1 downto 0) := (others => '0');
    begin
      m(W_TOTAL - 1 downto W_T) := (others => '1');
      return m;
    end function;

    function make_msb_t return unsigned is
      variable m : unsigned(W_TOTAL - 1 downto 0) := (others => '0');
    begin
      m(W_T - 1) := '1';
      return m;
    end function;

    constant C_MASK_T : unsigned(W_TOTAL - 1 downto 0) := make_mask_t;
    constant C_MASK_R : unsigned(W_TOTAL - 1 downto 0) := make_mask_r;
    constant C_MSB_T  : unsigned(W_TOTAL - 1 downto 0) := make_msb_t;
  begin
    rho_a <= a(W_TOTAL - 1 downto W_T);
    rho_b <= b(W_TOTAL - 1 downto W_T);
    th_a  <= a(W_T - 1 downto 0);
    th_b  <= b(W_T - 1 downto 0);

    -- Decoupled adders prevent angular wraparound from carrying into rho (N07_ComplexLine)
    rho_sum <= rho_a + rho_b - C_RAD_ONE;
    th_sum  <= th_a + th_b;
    y_mul   <= rho_sum & th_sum;

    -- Commuting (Z_2)^3 bitmask group (N07_ComplexLine.cx_not_boolean_group8): ZERO carries!
    y_inv     <= not a;              -- z -> 1/z       (exact 0-ULP complex reciprocal)
    y_conj    <= a xor C_MASK_T;     -- z -> conj(z)   (flip W_T low phase bits)
    y_rad_inv <= a xor C_MASK_R;     -- z -> z/|z|^2   (flip W_R high radial bits)
    y_neg     <= a xor C_MSB_T;      -- z -> -z        (flip 1 phase MSB bit!)

    -- 1-bit Gray spiral traversal across unit circle |z| = 1 (N07.cx_gray_1bit_spiral_step)
    y_gray    <= a xor shift_right(a, 1);

    -- Multiplier-free CSD rebase on radial field, preserving phase theta identically
    offset_r  <= signed('0' & rho_a) - signed('0' & C_RAD_ONE);
    csd_adj   <= offset_r + shift_right(offset_r, REBASE_SHIFT1)
                          - shift_right(offset_r, REBASE_SHIFT2);
    rho_reb   <= csd_adj + signed('0' & C_RAD_ONE);
    y_rebase  <= unsigned(rho_reb(W_R - 1 downto 0)) & th_a;
  end generate gen_complex_1d;

end architecture rtl;

-- -----------------------------------------------------------------------------
-- Example Generic Instantiations (Instantiate any math with one generic map):
--
--   -- 1. 32-bit Scalar / Radial-Log ALU (9-bit magnitude grid, 0 subnormals):
--   u_scalar : entity work.sbp_math_unit(rtl)
--     generic map (W_R => 32, W_T => 0, REBASE_SHIFT1 => 1, REBASE_SHIFT2 => 4)
--     port map (...);
--
--   -- 2. 16-bit Single-Word Complex L_C DSP (8 radial + 8 wrapped phase bits):
--   u_complex : entity work.sbp_math_unit(rtl)
--     generic map (W_R => 8, W_T => 8, REBASE_SHIFT1 => 2, REBASE_SHIFT2 => 5)
--     port map (...);
--
--   -- 3. 12-bit Log-Polar Rebase & Fejer Contraction Accelerator:
--   u_rebase : entity work.sbp_math_unit(rtl)
--     generic map (W_R => 12, W_T => 0, REBASE_SHIFT1 => 1, REBASE_SHIFT2 => 3)
--     port map (...);
-- -----------------------------------------------------------------------------
