/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNormCertificate
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison

/-! # Tail comparison with the certified refined spline norm -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For coefficients above the critical threshold, the proved norm lower
bound of two gives a sufficient entry for the actual refined spline.
The mass-to-norm lower bound and the two estimates at the midpoint cutoff
are supplied separately. The resulting prime strictly beats the target coefficient. -/
theorem refined_spline_tail_of_mass_bounds {n : ℕ} {C c J P : ℝ}
    (hC : 0 < C) (hc : 4 / (9 * C ^ 2) < c)
    (hJ : (∫ u : ℝ, refinedSplineLinear u ^ 2) * C ≤ J)
    (hL : refinedSplineTailEntry C 2 c ≤ Real.log n)
    (hBounds :
      let d := (c + 4 / (9 * C ^ 2)) / 2
      let X := d * Real.log n ^ 2
      let S := Real.log X
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 ∧
          J * Real.sqrt X -
            (0.38 + 156 * Real.exp (-S / 2) + 1.371 * S * (S - Real.log S) / (8 * Real.pi)) ≤ P) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) :=
  refined_spline_witness_of_norm_lower hC (Nat.cast_pos.mpr (by decide : 0 < 2))
    refined_spline_norm_ge_two hc hJ hL hBounds

end PseudoPrime.PrimeTestBounds.MillerRabin
