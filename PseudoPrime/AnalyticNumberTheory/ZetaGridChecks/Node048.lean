/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGridSumArithmetic
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node048A
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node048B
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node048C
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node048D
import PseudoPrime.AnalyticNumberTheory.ZetaGridChecks.Node048E

/-! # Kernel-checked finite grid point -/

public section

namespace PseudoPrime.AnalyticNumberTheory.ZetaGridChecks

/-- The five independently checked blocks imply the finite-sum check at
this grid point. The component calculations are imported privately. -/
theorem node048 : RiemannZeta.gridFiniteCheck 48 = true := by
  apply decide_eq_true
  rw [RiemannZeta.grid_finite_value_split]
  dsimp only [RiemannZeta.gridFiniteBlock]
  linarith only [node048A, node048B, node048C, node048D, node048E]

end PseudoPrime.AnalyticNumberTheory.ZetaGridChecks
