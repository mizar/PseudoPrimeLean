/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The logarithmic scale for the Chebyshev estimate -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- If `x > 0` and `0 ≤ δ ≤ 1/2`, bound the square root and three-halves
power at `x(1 + δ)` by linear expressions in `δ`. These estimates control
the low and high zero terms after the averaging scale is substituted. -/
theorem scale_power_bounds {x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) (hu : δ ≤ 1 / 2) :
    Real.sqrt (x + x * δ) ≤ Real.sqrt x * (1 + δ / 2) ∧
      (x + x * δ) ^ (3 / 2 : ℝ) ≤ x ^ (3 / 2 : ℝ) * (1 + 2 * δ) := by
  have hp : 0 < 1 + δ := by linarith only [hδ]
  have hs : Real.sqrt (1 + δ) ≤ 1 + δ / 2 := by
    have hsq := Real.sq_sqrt hp.le
    have hn := Real.sqrt_nonneg (1 + δ)
    nlinarith only [hsq, hn, sq_nonneg δ]
  have hr := Real.rpow_add hp (1 : ℝ) (1 / 2 : ℝ)
  have he : (1 + δ) ^ (3 / 2 : ℝ) = (1 + δ) * Real.sqrt (1 + δ) := by
    convert hr using 1
    · norm_num only
    · rw [Real.rpow_one, Real.sqrt_eq_rpow]
  have hpow : (1 + δ) ^ (3 / 2 : ℝ) ≤ 1 + 2 * δ := by
    rw [he]
    have hm := mul_le_mul_of_nonneg_left hs hp.le
    have hd := mul_nonneg hδ (show 0 ≤ 1 - δ by linarith only [hu])
    nlinarith only [hm, hd]
  have hfact : x + x * δ = x * (1 + δ) := by ring
  rw [hfact, Real.sqrt_mul hx.le, Real.mul_rpow hx.le hp.le]
  exact
    ⟨mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg x),
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx.le _)⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
