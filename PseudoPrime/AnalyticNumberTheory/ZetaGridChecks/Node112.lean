/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGridSumArithmetic
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node112A
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node112B
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node112C
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node112D
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node112E

/-! # Kernel-checked finite grid point -/

public section

namespace PseudoPrime.AnalyticNumberTheory.ZetaGridChecks

/-- The five independently checked blocks imply the finite-sum check at
this grid point. The component calculations are imported privately. -/
theorem node112 : RiemannZeta.gridFiniteCheck 112 = true := by
  apply decide_eq_true
  rw [RiemannZeta.grid_finite_value_split]
  dsimp only [RiemannZeta.gridFiniteBlock]
  linarith only [node112A, node112B, node112C, node112D, node112E]

end PseudoPrime.AnalyticNumberTheory.ZetaGridChecks
