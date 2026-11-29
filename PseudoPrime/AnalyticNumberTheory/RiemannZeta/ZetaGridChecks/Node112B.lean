/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGridSumArithmetic
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGridChecks.GridCachedInputs

/-! # Kernel-checked finite grid-sum block -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGridChecks

/-- The specified rational lower bound for this finite grid-sum block. -/
theorem node112B :
    (-1 / 1000 : ℚ) ≤
      ∑ n ∈ Finset.Ico (129 : ℕ) 257, (gridPowerApprox 112 (gridLogApprox n)).1 := by
  rw [← grid_cached_block_eq 112 (a := 129) (b := 257) (by decide) (by decide)]
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGridChecks
