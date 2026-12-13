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
theorem node128E :
    (-1 / 1000 : ℚ) ≤
      (Analysis.rationalComplexMul (RiemannZeta.gridEndpointCoeff 128)
          (RiemannZeta.gridPowerApprox 128 (RiemannZeta.gridLogApprox 512))).1 := by
  rw [← grid_cached_power_eq 128 (n := 512) (by decide) (by decide)]
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.ZetaGridChecks
