/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Compat.Exponential
public import PseudoPrime.LLS.PaperStatements.TriangularKernel
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Explicit alpha-18 triangular kernel numerical margins

Identify the actual mass and cutoff values and certify a uniform large-index gap.
Finite-conductor zero sums and explicit-formula errors require separate estimates.
-/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- The alpha-18 half-point value is less than 300000000. Use the certified
exp(1)<68/25 bound, the eighteenth power, and positivity of exp(-9).
This supplies the pole contribution budget for all large subgroup indices. -/
theorem triangular18_half_value_lt : 4 * (Real.exp 9 - Real.exp (-9)) ^ 2 < (300000000 : ℝ) := by
  have he : Real.exp 1 < (68 / 25 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num only)
  have h18 : Real.exp 1 ^ 18 < (68 / 25 : ℝ) ^ 18 :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
  have hnum : 4 * (68 / 25 : ℝ) ^ 18 < 300000000 := by norm_num only
  have h9 : Real.exp 9 ^ 2 = Real.exp 1 ^ 18 := by
    rw [pow_two, ← Real.exp_add, show (9 : ℝ) + 9 = 18 by norm_num only]
    simpa only [Nat.cast_ofNat, mul_one] using Real.exp_natCast_mul 18 1
  have hpos := Real.exp_pos (-9)
  have hlt : Real.exp (-9) < Real.exp 9 := Real.exp_lt_exp.mpr (by norm_num only)
  have hs : (Real.exp 9 - Real.exp (-9)) ^ 2 < Real.exp 9 ^ 2 := by nlinarith only [hpos, hlt]
  rw [h9] at hs
  nlinarith only [hs, h18, hnum]

end PseudoPrime.LLS.PaperStatements
