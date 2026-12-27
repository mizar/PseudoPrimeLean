/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Vanishing of logarithmic powers relative to square roots and linear growth. -/

public section

namespace PseudoPrime.Analysis

/-- Every natural power of `log x`, divided by `x`, tends to zero at infinity.
Specialize the real-power little-o estimate. This controls the reciprocal-cutoff terms. -/
theorem tendsto_log_pow_div_self (n : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ n / x) Filter.atTop (nhds 0) := by
  simpa only [Real.rpow_natCast, Real.rpow_one] using
    (isLittleO_log_rpow_rpow_atTop (n : ℝ) (by norm_num only : (0 : ℝ) < 1)).tendsto_div_nhds_zero

end PseudoPrime.Analysis
