/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighKernel

/-! # Joint square-root estimates with a variable theta threshold -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- The sharp joint bound at a real point `x`. Every pass bounds the psi error by
`179 / 250` times the square root. A positive `v` also requires the theta bound
with coefficient `v / 1000`. Zero selects the psi-only pass for later defect estimates. -/
@[expose]
public def sharpEstimate (v : ℕ) (x : ℝ) : Prop :=
  |Chebyshev.psi x - x| ≤ (179 / 250 : ℝ) * Real.sqrt x ∧
    (v ≠ 0 → |Chebyshev.theta x - x| ≤ ((v : ℝ) / 1000) * Real.sqrt x)

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
