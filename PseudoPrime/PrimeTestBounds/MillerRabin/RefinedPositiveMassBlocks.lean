/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedLocalControlWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedLocalControlWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixRationalCosts
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks

/-! # Positive cell mass certificates with integer numerators -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The integer numerator for the absolute mass allowance of a positive cell. -/
def refinedPosMassNumerator (controls : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  let (a, b, c, d) := controls
  |a| + |b| + |c| + |d|

/-- Restoring the common denominator gives the rational positive-cell cost. -/
theorem refined_pos_mass_numerator_eq (j : ℕ) :
    (refinedPosMassNumerator (refinedSplineControls j) : ℚ) / (24 * 10240 ^ 2 * (10 ^ 15) ^ 2) =
      refinedPosMassRat j := by
  rcases h : refinedSplineControls j with ⟨a, b, c, d⟩
  simp only [refinedPosMassNumerator, refinedPosMassRat, h, Int.cast_add, Int.cast_abs]

/-- With nonnegative coefficients, the four absolute control values have a fixed linear sum. -/
theorem positive_mass_of_nonneg {a b c d : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    refinedPosMassNumerator (a + 4 * b + c, 4 * b + 2 * c, 2 * b + 4 * c, b + 4 * c + d) =
      a + 11 * b + 11 * c + d := by
  have hb₄ := mul_nonneg (show (0 : ℤ) ≤ 4 by decide) hb
  have hc₄ := mul_nonneg (show (0 : ℤ) ≤ 4 by decide) hc
  have hb₂ := mul_nonneg (show (0 : ℤ) ≤ 2 by decide) hb
  have hc₂ := mul_nonneg (show (0 : ℤ) ≤ 2 by decide) hc
  simp only [refinedPosMassNumerator, abs_of_nonneg (add_nonneg (add_nonneg ha hb₄) hc),
    abs_of_nonneg (add_nonneg hb₄ hc₂), abs_of_nonneg (add_nonneg hb₂ hc₄),
    abs_of_nonneg (add_nonneg (add_nonneg hb hc₄) hd)]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
