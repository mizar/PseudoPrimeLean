/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Rational margins for the asymptotic seed parameters -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Entropy of retaining a fraction `r` of the initial primorial factors. -/
noncomputable def seedEntropy (r : ℝ) : ℝ :=
  -(r * Real.log r + (1 - r) * Real.log (1 - r))

/-- The entropy at one third equals the normalized coefficient of the
weighted binomial lower bound. -/
theorem seedEntropy_third : seedEntropy (1 / 3) = Real.log (27 / 4) / 3 := by
  unfold seedEntropy
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num only]
  rw [Real.log_div (by norm_num only : (1 : ℝ) ≠ 0) (by norm_num only),
    Real.log_div (by norm_num only : (2 : ℝ) ≠ 0) (by norm_num only),
    Real.log_div (by norm_num only : (27 : ℝ) ≠ 0) (by norm_num only),
    show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num only, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num only,
    Real.log_pow, Real.log_pow, Real.log_one]
  push_cast
  ring

/-- Certified rational entropy lower bound for the one-third construction. -/
theorem seedEntropy_third_lower : (1273 / 2000 : ℝ) < seedEntropy (1 / 3) := by
  rw [seedEntropy_third, Real.log_div (by norm_num only : (27 : ℝ) ≠ 0) (by norm_num only),
    show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num only, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num only,
    Real.log_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_three_gt_d9, Real.log_two_lt_d9]

/-- Express the three-eighths entropy by the three logarithms in the
weighted binomial expansion. -/
theorem seedEntropy_three_eighths_eq :
    seedEntropy (3 / 8) = 3 * Real.log 2 - (3 / 8) * Real.log 3 - (5 / 8) * Real.log 5 := by
  unfold seedEntropy
  rw [show (1 : ℝ) - 3 / 8 = 5 / 8 by norm_num only,
    Real.log_div (by norm_num only : (3 : ℝ) ≠ 0) (by norm_num only),
    Real.log_div (by norm_num only : (5 : ℝ) ≠ 0) (by norm_num only),
    show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num only, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only

/-- Certified rational entropy lower bound for the three-eighths construction. -/
theorem seedEntropy_three_eighths : (1323 / 2000 : ℝ) < seedEntropy (3 / 8) := by
  rw [seedEntropy_three_eighths_eq]
  linarith only [Real.log_three_lt_d9, Real.log_five_lt_d9, Real.log_two_gt_d9]

/-- Rational comparison for the baseline unconditional coefficient `2.36`. -/
theorem seed_coefficient_236 :
    (1 : ℝ) + (1 - 2 / 5) * ((1 / 3) / (2 / 5) + 1 / 100000) <
      (59 / 25) * (999 / 1000) * seedEntropy (1 / 3) := by
  linarith only [seedEntropy_third_lower]

/-- Rational comparison for coefficient `2.31` with distribution exponent `83/200`. -/
theorem seed_coefficient_231 :
    (1 : ℝ) + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000) <
      (231 / 100) * (9999 / 10000) * seedEntropy (1 / 3) := by
  linarith only [seedEntropy_third_lower]

/-- Rational comparison for coefficient `2.08` at the distribution exponent
used in the GRH branch. This arithmetic comparison has no analytic hypothesis. -/
theorem seed_coefficient_208 :
    (1 : ℝ) + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000) <
      (52 / 25) * (99999 / 100000) * seedEntropy (3 / 8) := by
  linarith only [seedEntropy_three_eighths]

end PseudoPrime.AnalyticNumberTheory.AGP
