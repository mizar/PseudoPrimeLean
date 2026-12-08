/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformPrefixBounds

/-! # Scalar comparison for finite uniform Korselt cutoffs -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Upper bounds for the conductor coefficient and lower bounds for the two
corrections transfer a scalar comparison to the existing finite witness budget.
The finite sum and full series bounds can be certified independently. -/
public theorem uniform_finite_budget_le {X U P F H S T G D : ℝ} {t : Finset ℕ} (hU : 0 ≤ U)
    (hT :
      (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) * X ^ (-(27 / 25 : ℝ)) *
          ((21 / 8 : ℝ) + Real.log X) ^ 5) ≤
        T)
    (hG : G ≤ quarterGammaFirstCorrection (Real.log X + 21 / 8))
    (hD : D ≤ ∑ k ∈ t, refinedDualWeight X k)
    (hgap :
      2 * U * T + (39 / 1000 : ℝ) * (27 / 25 : ℝ) ^ 2 + H + (3 / 8 : ℝ) * U +
                (65 / 100 : ℝ) * (27 / 25 : ℝ) ^ 5 -
              4 * P +
            F -
          3 * G -
          4 * D ≤
        4 * S) :
    quarterUniformBudget X U P F H - 3 * quarterGammaFirstCorrection (Real.log X + 21 / 8) -
        4 * ∑ k ∈ t, refinedDualWeight X k ≤
      4 * S := by
  have h := mul_le_mul_of_nonneg_left hT (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2) hU)
  dsimp only [quarterUniformBudget]
  linarith only [h, hG, hD, hgap]

end PseudoPrime.PrimeTestBounds.MillerRabin
