/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGridSumArithmetic
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node032A
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node032B
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node032C
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node032D
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node032E

/-! # Kernel-checked finite grid point -/

public section

namespace PseudoPrime.AnalyticNumberTheory.ZetaGridChecks

/-- The five independently checked blocks imply the finite-sum check at
this grid point. The component calculations are imported privately. -/
theorem node032 : RiemannZeta.gridFiniteCheck 32 = true := by
  apply decide_eq_true
  rw [RiemannZeta.grid_finite_value_split]
  dsimp only [RiemannZeta.gridFiniteBlock]
  linarith only [node032A, node032B, node032C, node032D, node032E]

end PseudoPrime.AnalyticNumberTheory.ZetaGridChecks
