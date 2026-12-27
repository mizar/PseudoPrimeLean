/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.GcdStep

/-! # Independent kernel replay of high batches -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- The two high-range square-root estimates supplied by the shared integer scan. -/
def highEstimate (x : ℝ) : Prop :=
  |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x ∧
    |Chebyshev.theta x - x| ≤ (97 / 50 : ℝ) * Real.sqrt x

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
