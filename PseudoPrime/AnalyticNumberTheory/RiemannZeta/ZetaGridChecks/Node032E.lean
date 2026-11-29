/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGridSumArithmetic
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGridChecks.GridCachedInputs

/-! # Kernel-checked finite grid endpoint correction -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGridChecks

/-- The specified rational lower bound for the endpoint correction. -/
theorem node032E :
    (-6 / 125 : ℚ) ≤
      (Analysis.rationalComplexMul (gridEndpointCoeff 32)
          (gridPowerApprox 32 (gridLogApprox 512))).1 := by
  rw [← grid_cached_power_eq 32 (n := 512) (by decide) (by decide)]
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGridChecks
