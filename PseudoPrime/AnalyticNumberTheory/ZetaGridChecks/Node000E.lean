/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGridSumArithmetic
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.GridCachedInputs

/-! # Kernel-checked finite grid endpoint correction -/

public section

namespace PseudoPrime.AnalyticNumberTheory.ZetaGridChecks

/-- The specified rational lower bound for the endpoint correction. -/
theorem node000E :
    (-1 / 4 : ℚ) ≤
      (Analysis.rationalComplexMul (RiemannZeta.gridEndpointCoeff 0)
          (RiemannZeta.gridPowerApprox 0 (RiemannZeta.gridLogApprox 512))).1 := by
  rw [← grid_cached_power_eq 0 (n := 512) (by decide) (by decide)]
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.ZetaGridChecks
