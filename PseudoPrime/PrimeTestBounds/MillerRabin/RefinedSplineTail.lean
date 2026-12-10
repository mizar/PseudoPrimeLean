/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNormCertificate
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineTranslatedRatio
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison

/-! # Tail comparison with the certified refined spline norm -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For coefficients above the critical threshold, the proved norm lower
bound of two gives a sufficient entry for the actual refined spline.
The mass-to-norm lower bound and the two estimates at the midpoint cutoff
are supplied separately. The resulting prime strictly beats the target coefficient. -/
theorem refined_spline_tail_of_mass_bounds {n : ℕ} {C c J P : ℝ} (hC : 0 < C)
    (hc : 4 / (9 * C ^ 2) < c) (hJ : (∫ u : ℝ, refinedSplineLinear u ^ 2) * C ≤ J)
    (hL : refinedSplineTailEntry C 2 c ≤ Real.log n)
    (hBounds :
      let d := (c + 4 / (9 * C ^ 2)) / 2
      let X := d * Real.log n ^ 2
      let S := Real.log X
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 ∧
          J * Real.sqrt X -
              (0.38 + 156 * Real.exp (-S / 2) + 1.371 * S * (S - Real.log S) / (8 * Real.pi)) ≤
            P) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) :=
  refined_spline_witness_of_norm_lower hC (Nat.cast_pos.mpr (by decide : 0 < 2))
    refined_spline_norm_ge_two hc hJ hL hBounds

/-- Apply the Appendix A endpoint comparison to the actual translated refined
spline. The remaining analytic input is the pair of estimates for the same
prime sum at the endpoint cutoff. -/
theorem refined_spline_endpoint_of_mass_bounds {n : ℕ} {P : ℝ} (hL : 10 ^ 25 ≤ Real.log n)
    (hMass :
      1.2828550359318288975508 * (∫ u : ℝ, refinedSplineLinear u ^ 2) ≤
        splineTranslatedMass (fun u ↦ ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))
          (-13 / 2) 50 (155 / 10 ^ 8))
    (hBounds :
      let J :=
        splineTranslatedMass (fun u ↦ ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))
          (-13 / 2) 50 (155 / 10 ^ 8)
      let X := 0.2700612758898217516112 * Real.log n ^ 2
      let S := Real.log X
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 ∧
          J * Real.sqrt X -
              (0.38 + 156 * Real.exp (-S / 2) + 1.371 * S * (S - Real.log S) / (8 * Real.pi)) ≤
            P) :
    HasRejectingPrime n (0.2700612758898217516112 * Real.log n ^ 2) :=
  refined_endpoint_witness refined_spline_norm_ge_two (by rwa [mul_comm]) hL hBounds

/-- At the Appendix A endpoint, RH absorbs the jump of the actual
translated refined spline. The boundary controls certify the jump size,
leaving the mass lower bound and the two signed prime-sum estimates. -/
theorem refined_spline_endpoint_of_signed_bounds {n : ℕ} {P : ℝ} (hRH : RiemannHypothesis)
    (hL : 10 ^ 25 ≤ Real.log n)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hMass :
      1.2828550359318288975508 * (∫ u : ℝ, refinedSplineLinear u ^ 2) ≤
        splineTranslatedMass (fun u ↦ ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))
          (-13 / 2) 50 (155 / 10 ^ 8))
    (hBounds :
      let F (u : ℝ) := ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t)
      let J := splineTranslatedMass F (-13 / 2) 50 (155 / 10 ^ 8)
      let j := 4 / 3 * F (-(155 / 10 ^ 8))
      let X := 0.2700612758898217516112 * Real.log n ^ 2
      let S := Real.log X
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 ∧
          J * Real.sqrt X + j * ((Chebyshev.psi X - X) / Real.sqrt X) -
              (0.38 + 156 * Real.exp (-S / 2)) ≤
            P) :
    HasRejectingPrime n (0.2700612758898217516112 * Real.log n ^ 2) := by
  obtain ⟨hj₀, hj⟩ := refined_translated_jump_bounds hcontrols
  exact
    refined_endpoint_witness_of_jump hRH refined_spline_norm_ge_two (by rwa [mul_comm]) hj₀.le hj.le
      hL hBounds

end PseudoPrime.PrimeTestBounds.MillerRabin
