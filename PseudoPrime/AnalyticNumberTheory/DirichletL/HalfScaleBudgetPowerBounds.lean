/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import PseudoPrime.Analysis.LogarithmicPowerAbsorption

/-! # Power and logarithmic bounds for uniform half-scale remainder absorption -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/-- For any positive real exponent and natural logarithmic degree, the power of
`log x` divided by `x^delta` tends to zero at infinity. Specialize the proved
real-power logarithmic little-o theorem. This supplies scalar remainder decay. -/
theorem tendsto_log_pow_div_rpow {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ n / x ^ δ) Filter.atTop (nhds 0) := by
  simpa only [Real.rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop (n : ℝ) hδ).tendsto_div_nhds_zero

end PseudoPrime.AnalyticNumberTheory.DirichletL
