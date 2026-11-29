/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleUnitPrincipal
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleCenteredFull
import PseudoPrime.PrimeTestBounds.MillerRabin.SquareRecoveryWeight
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevSqrt1423toMillion
import PseudoPrime.Analysis.NumericalLogBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrincipalWindow

/-! # Square principal deficit with the million-range Chebyshev estimate -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The finite four-fifths psi envelope controls the lower endpoint while
retaining a positive log(2 pi) boundary of more than 0.00236 on this interval. -/
theorem square_principal_boundary {r : ℝ} (hr : 465 / 2 ≤ r) (hu : r ≤ 278) :
    -(4 * (89611 / 1000000) * (4 / 5)) + 236 / 100000 <
      4 * refinedWeight 1 * (Chebyshev.psi (r ^ 2) - r ^ 2 + Real.log (2 * Real.pi)) / r := by
  have h0 : 0 < r := (by norm_num only : (0 : ℝ) < 465 / 2).trans_le hr
  have hp :=
    AnalyticNumberTheory.Arithmetic.psi_four_fifths_1423_million (x := r ^ 2)
      (by nlinarith only [hr, sq_nonneg (r - 465 / 2)])
      (by nlinarith only [pow_le_pow_left₀ h0.le hu 2])
  rw [Real.sqrt_sq h0.le] at hp
  have hpos : 0 ≤ refinedWeight 1 := by linarith only [square_unit_weight_lower]
  have hpsi := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 hpos
  have hlog :=
    mul_le_mul square_unit_weight_lower.le Analysis.log_two_mul_pi_gt.le (by norm_num only) hpos
  apply (lt_div_iff₀ h0).mpr
  nlinarith only [hpsi, hlog, mul_lt_mul_of_pos_right refinedWeight_one_upper h0, hu]

/-- On the first extension interval the actual principal deficit has an explicit
linear lower bound retaining the signed centered error and the half-point term.
Combine the exact Abel identity with the certified delta and psi boundary. -/
theorem square_principal_lower {r : ℝ} (hr : 465 / 2 ≤ r) (hu : r ≤ 278) :
    let X := r ^ 2
    71819 / 100000 * r - 4 * (89611 / 1000000) * (4 / 5) + 236 / 100000 +
          squareCenteredError X / r -
        3 * Real.log (2 * Real.pi) * refinedWeight (1 / X) / r <
      4 *
          (∑ k ∈ Finset.Ioc 0 ⌊X⌋₊,
            (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X k).re) -
        (∑' k : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X k).re := by
  intro X
  have h0 : 0 < r := (by norm_num only : (0 : ℝ) < 465 / 2).trans_le hr
  have hx : 1 ≤ X := by
    exact
      le_trans (by norm_num only : (1 : ℝ) ≤ (465 / 2) ^ 2)
        (pow_le_pow_left₀ (by norm_num only) hr 2)
  rw [refined_combined_centered_identity hx, show Real.sqrt X = r from Real.sqrt_sq h0.le]
  dsimp only [squareCenteredError, X]
  simp only [sub_div, add_div]
  linarith only [square_principal_boundary hr hu, mul_lt_mul_of_pos_right square_principal_delta h0]

end PseudoPrime.PrimeTestBounds.MillerRabin
