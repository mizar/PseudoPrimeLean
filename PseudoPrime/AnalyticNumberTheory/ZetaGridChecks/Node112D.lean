/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGridSumArithmetic
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.GridCachedInputs

/-! # Kernel-checked finite grid-sum block -/

public section

namespace PseudoPrime.AnalyticNumberTheory.ZetaGridChecks

/-- The specified rational lower bound for this finite grid-sum block. -/
theorem node112D :
    (1 / 500 : ℚ) ≤
      ∑ n ∈ Finset.Ico (385 : ℕ) 512,
        (RiemannZeta.gridPowerApprox 112 (RiemannZeta.gridLogApprox n)).1 := by
  rw [← grid_cached_block_eq 112 (a := 385) (b := 512) (by decide) (by decide)]
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.ZetaGridChecks
