/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogWeightedDifferences
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Endpoint interpolation for the smoothed Chebyshev error -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The smoothed Chebyshev error in the logarithmic coordinate. -/
@[expose]
noncomputable def gaussianLogError (s : ℝ) : ℝ :=
  AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (Real.exp s) - Real.exp s +
    Real.log (2 * Real.pi) * s

end PseudoPrime.PrimeTestBounds.MillerRabin
