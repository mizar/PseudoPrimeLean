/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGridSumArithmetic
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node016A
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node016B
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node016C
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node016D
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node016E

/-! # Kernel-checked finite grid point -/

public section

namespace PseudoPrime.AnalyticNumberTheory.ZetaGridChecks

/-- The five independently checked blocks imply the finite-sum check at
this grid point. The component calculations are imported privately. -/
theorem node016 : RiemannZeta.gridFiniteCheck 16 = true := by
  apply decide_eq_true
  rw [RiemannZeta.grid_finite_value_split]
  dsimp only [RiemannZeta.gridFiniteBlock]
  linarith only [node016A, node016B, node016C, node016D, node016E]

end PseudoPrime.AnalyticNumberTheory.ZetaGridChecks
