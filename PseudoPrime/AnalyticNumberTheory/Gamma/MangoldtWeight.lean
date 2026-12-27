/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.SignedResolventWeight
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! # Pointwise nonnegativity of the signed Gamma weight with a Mangoldt factor -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- The Mangoldt factor times the signed Euler weight at a natural input.
Input: any natural number, including zero and one.
Output: the common nonnegative weight used by infinite prefix comparisons.
Role: retain the actual Euler series while zero Mangoldt values remove the small inputs. -/
noncomputable def gammaResolventMangoldtWeight (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * gammaResolventEulerWeight (n : ℝ)

end PseudoPrime.AnalyticNumberTheory.Gamma
