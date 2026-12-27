/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.XiAngleRule
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.PoissonMassUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform recovery from a deterministic number of xi angles -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannXi

/-- The angle count used at logarithmic height Y. The upward
rounding of (√Y + 2)²/8 + 1/2 leaves a full margin of four in the
radial exponent. Only real arithmetic is needed to determine it. -/
noncomputable def angleCount (Y : ℝ) : ℕ :=
  ⌈(Real.sqrt Y + 2) ^ 2 / 8 + 1 / 2⌉₊

/-- The chosen integer count is always positive since the
unrounded value is at least one half. -/
theorem angleCount_pos (Y : ℝ) : 0 < angleCount Y := by
  refine Nat.ceil_pos.mpr ?_
  linarith only [sq_nonneg (Real.sqrt Y + 2)]

/-- A count at least angleCount Y leaves a margin of four at
displacement 1/2 for all heights with log(|t| + 2) ≤ Y and Y ≥ 9.
Insert the optimized bound for the shifted Poisson mass. -/
private theorem angleCount_margin (hRH : RiemannHypothesis) {Y t : ℝ} (hY : 9 ≤ Y)
    (ht : Real.log (|t| + 2) ≤ Y) {n : ℕ} (hn : angleCount Y ≤ n) :
    2 * poissonMass (1 / 2) t + 4 ≤ 4 * (n : ℝ) + 2 := by
  have hc := (Nat.ceil_le (α := ℝ)).mp hn
  linarith only [hc, poissonMass_half_le hRH hY ht]

/-- A scale of L/2 for L ≥ 4 gives an exact radial cost of
32/L⁴ when the exponent margin is four. Reduce the exponential
using the positive real logarithm. -/
private theorem angle_exp_four {L : ℝ} (hL : 4 ≤ L) :
    2 * Real.exp (-4 * Real.log (L / 2)) = 32 / L ^ 4 := by
  have hp : 0 < L / 2 := by linarith only [hL]
  rw [neg_mul, Real.exp_neg, show (4 : ℝ) = ((4 : ℕ) : ℝ) from (Nat.cast_ofNat).symm,
    Real.exp_natCast_mul, Real.exp_log hp, div_pow, inv_div]
  ring

/-- For L ≥ 4 and Y ≥ 9 with log(|t| + 2) ≤ Y, the n-node
quadrature at displacement 1/L has error at most 32/L⁴ under RH
whenever n ≥ angleCount Y. This is pointwise with no upper cutoff
on L or exceptional heights. Use radius L/2 in the ratio estimate. -/
theorem xiAngle_error_uniform (hRH : RiemannHypothesis) {L Y t : ℝ} (hL : 4 ≤ L) (hY : 9 ≤ Y)
    (ht : Real.log (|t| + 2) ≤ Y) {n : ℕ} (hn : angleCount Y ≤ n) :
    |poissonMass (1 / L) t - Analysis.cosineRule n (xiAngle (1 / L) t)| ≤ 32 / L ^ 4 := by
  have hp : 0 < L := by linarith only [hL]
  have hk : 2 ≤ L / 2 := by linarith only [hL]
  have hk2 := (show (2 : ℝ) ≤ 2 ^ 2 from by norm_num only).trans (pow_le_pow_left₀ zero_le_two hk 2)
  rw [← angle_exp_four hL]
  refine
    xiAngle_error_le hRH (one_div_pos.mpr hp) (one_le_two.trans hk) hk2
      ((angleCount_pos Y).trans_le hn) ?_
  rw [← mul_div_assoc, one_div, inv_mul_cancel₀ hp.ne']
  exact angleCount_margin hRH hY ht hn

/-- At all heights, the count for max(9, log(|t|+2)) suffices for
the same absolute error. This form is useful on an unbounded contour
where a single global height is not chosen. -/
theorem xiAngle_error_all (hRH : RiemannHypothesis) {L : ℝ} (hL : 4 ≤ L) (t : ℝ) :
    |poissonMass (1 / L) t -
          Analysis.cosineRule (angleCount (max 9 (Real.log (|t| + 2)))) (xiAngle (1 / L) t)| ≤
      32 / L ^ 4 := by
  exact xiAngle_error_uniform hRH hL (le_max_left _ _) (le_max_right _ _) le_rfl

/-- A common count for all heights up to T is enough when
Y ≥ max(9, log(T + 2)). Apply logarithmic monotonicity at |t| + 2. -/
theorem xiAngle_error_range (hRH : RiemannHypothesis) {L Y T : ℝ} (hL : 4 ≤ L) (hY : 9 ≤ Y)
    (hT : Real.log (T + 2) ≤ Y) {n : ℕ} (hn : angleCount Y ≤ n) {t : ℝ} (ht : |t| ≤ T) :
    |poissonMass (1 / L) t - Analysis.cosineRule n (xiAngle (1 / L) t)| ≤ 32 / L ^ 4 := by
  have hp := add_pos_of_nonneg_of_pos (abs_nonneg t) zero_lt_two
  exact xiAngle_error_uniform hRH hL hY ((Real.log_le_log hp (add_le_add_left ht _)).trans hT) hn

end PseudoPrime.AnalyticNumberTheory.RiemannXi
