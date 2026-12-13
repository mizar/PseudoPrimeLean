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

/-- Claim: every natural input has nonnegative signed Mangoldt weight.
Proof: zero has zero Mangoldt value; positive inputs use Euler-weight positivity.
Role: allow one-sided comparisons of the weighted character series. -/
theorem gammaResolventMangoldtWeight_nonneg (n : ℕ) : 0 ≤ gammaResolventMangoldtWeight n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp only [gammaResolventMangoldtWeight, h, ArithmeticFunction.map_zero, zero_mul, le_refl]
  · exact
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (gamma_resolvent_euler_weight_nonneg (Nat.one_le_cast.mpr h))

end PseudoPrime.AnalyticNumberTheory.Gamma
