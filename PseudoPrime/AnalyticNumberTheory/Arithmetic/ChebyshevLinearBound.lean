/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import PseudoPrime.AnalyticNumberTheory.PsiLinearBound.ChebyshevLinearCells
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevLinearExtension

/-! # A global linear Chebyshev bound -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- For every nonnegative real argument, `psi x ≤ 111x/100` without RH.
Integer endpoint certificates cover the finite prefix; the five-term estimate
extends the result to all larger arguments by strong induction. -/
theorem psi_le_111 {x : ℝ} (hx : 0 ≤ x) : Chebyshev.psi x ≤ (111 / 100 : ℝ) * x := by
  exact psi_le_111_of_nat_cells PsiLinearBound.psi_111_cells x hx

end PseudoPrime.AnalyticNumberTheory.Arithmetic
