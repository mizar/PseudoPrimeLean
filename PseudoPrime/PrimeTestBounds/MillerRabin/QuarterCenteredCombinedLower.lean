/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCenteredCombinedError
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleCenteredCombined

/-! # Refined lower bound after combining principal sums -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At positive radius, the derivative estimate at one bounds the two
variation terms after division by the radius. Both centered lower bounds
use the same coefficients, obtained by scaling the first estimate by r/20. -/
theorem quarter_combined_variation_cost {r : ℝ} (hr0 : 0 < r)
    (hd : |refinedWeightDeriv 1| ≤ 81 / 1000 * (27 / 25 : ℝ) ^ 5) :
    ((1 / 20 : ℝ) * r *
            (3 * ((203 / 1000 : ℝ) * (27 / 25 : ℝ) ^ 5) - 2 * (179 / 1000 : ℝ) +
              4 * |refinedWeightDeriv 1|) +
          (21 / 20 : ℝ) *
            (3 * ((251 / 500 : ℝ) * (27 / 25 : ℝ) ^ 5) + 2 * |refinedWeightDeriv 1|)) /
        r ≤
      (27 / 25 : ℝ) ^ 5 * ((7 / 200 : ℝ) + (351 / 200 : ℝ) / r) := by
  have hcV :
    3 * ((203 / 1000 : ℝ) * (27 / 25 : ℝ) ^ 5) - 2 * (179 / 1000 : ℝ) + 4 * |refinedWeightDeriv 1| ≤
      (7 / 10 : ℝ) * (27 / 25 : ℝ) ^ 5 := by
    norm_num only at ⊢
    linarith only [hd]
  have hcN :
    (21 / 20 : ℝ) * (3 * ((251 / 500 : ℝ) * (27 / 25 : ℝ) ^ 5) + 2 * |refinedWeightDeriv 1|) ≤
      (351 / 200 : ℝ) * (27 / 25 : ℝ) ^ 5 := by
    norm_num only at ⊢
    linarith only [hd]
  have hV := mul_le_mul_of_nonneg_left hcV (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 1 / 20) hr0.le)
  apply (div_le_iff₀ hr0).mpr
  rw [mul_assoc _ (_ + _) r, add_mul, div_mul_cancel₀ _ hr0.ne']
  linarith only [hV, hcN]

/-- Under RH, the combined finite and full principal sums have a lower bound
with the improved centered variation budget. The exact double-Abel identity
retains the Chebyshev boundary term and the half-point correction. -/
theorem quarter_combined_centered_lower (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt x * (4 * refinedPrincipalMain 1 - (refinedSixPoleKernel.function (1 / 2)).re) +
        (4 * refinedWeight 1 * (Chebyshev.psi x - x + Real.log (2 * Real.pi)) -
            3 * Real.log (2 * Real.pi) * refinedWeight (1 / x) -
            ((1 / 20 : ℝ) * Real.sqrt x *
                (3 * ((203 / 1000 : ℝ) * (27 / 25 : ℝ) ^ 5) - 2 * (179 / 1000 : ℝ) +
                  4 * |refinedWeightDeriv 1|) +
              (21 / 20 : ℝ) *
                (3 * ((251 / 500 : ℝ) * (27 / 25 : ℝ) ^ 5) + 2 * |refinedWeightDeriv 1|))) /
          Real.sqrt x ≤
      4 *
          (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) x n).re) -
        (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) x n).re := by
  have h := quarter_centered_combined_error hRH hx
  have hdiv := div_le_div_of_nonneg_right h (Real.sqrt_nonneg x)
  rw [refined_combined_centered_identity hx]
  simp only [add_div, sub_div, neg_div] at hdiv ⊢
  linarith only [hdiv]

end PseudoPrime.PrimeTestBounds.MillerRabin
