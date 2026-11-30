/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.NumericalLogBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCenteredCombinedError
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleCenteredConstants
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleCenteredFull
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleUnitPrincipal
import PseudoPrime.PrimeTestBounds.MillerRabin.SquareRecoveryWeight

/-! # Principal term and boundary savings through log 556 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem cutoff_exp_upper : Real.exp (567 / 200 : ℝ) ≤ 17030401 / 1000000 := by
  have h :=
    Analysis.exp_le_taylor_add_two_next (x := (567 / 200 : ℝ)) (n := 22) (by norm_num only)
      (by norm_num only)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one] at h
  linarith only [h]

/-- The actual six-pole principal coefficient exceeds 0.71819. Evaluate the
integral and the half point and use upper Taylor bounds for their exponentials. -/
theorem square_principal_delta :
    71819 / 100000 < 4 * refinedPrincipalMain 1 - (refinedSixPoleKernel.function (1 / 2)).re := by
  have h :=
    Analysis.exp_le_taylor_add_two_next (x := (21 / 16 : ℝ)) (n := 18) (by norm_num only)
      (by norm_num only)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one] at h
  rw [refined_unit_main_eq, refined_six_pole_cutoff, refined_six_pole_half, Real.exp_neg, ← one_div]
  have hi := one_div_le_one_div_of_le (Real.exp_pos _) cutoff_exp_upper
  linarith only [hi, h]

theorem square_unit_weight_lower : 896 / 10000 < refinedWeight 1 := by
  rw [refinedWeight, refinedCoord, Real.log_one, mul_zero, sub_zero, Real.sqrt_one, mul_one,
    Real.exp_neg, ← one_div]
  linarith only [one_div_le_one_div_of_le (Real.exp_pos _) cutoff_exp_upper]

/-- The centered-error contribution before division by the radius. The two
integrals and the unit derivative are kept together for zero cancellation. -/
@[expose]
noncomputable def squareCenteredError (x : ℝ) : ℝ :=
  4 * (∫ u : ℝ in (0 : ℝ)..1, LLS.clippedShiftError x u * refinedSecondDensity u) -
    (∫ u : ℝ in (0 : ℝ)..Real.exp (21 / 8), LLS.clippedShiftError x u * refinedSecondDensity u) -
    4 * refinedWeightDeriv 1 * LLS.clippedShiftError x 1

/-- The existing combined variation estimate bounds the centered error below
by -0.062 times the radius throughout the first extension interval. -/
theorem square_centered_variation {r : ℝ} (hr : 465 / 2 ≤ r) (hRH : RiemannHypothesis) :
    -(62 / 1000) * r ≤ squareCenteredError (r ^ 2) := by
  have h0 : 0 < r := (by norm_num only : (0 : ℝ) < 465 / 2).trans_le hr
  have h :=
    quarter_centered_combined_error hRH (x := r ^ 2)
      (by nlinarith only [hr, sq_nonneg (r - 465 / 2)])
  rw [Real.sqrt_sq h0.le] at h
  unfold squareCenteredError
  linarith only [h, refined_unit_deriv_centered, hr,
    mul_le_mul_of_nonneg_right refined_unit_deriv_centered h0.le]

/-- A one-sided psi bound under RH yields a principal lower bound with positive boundary
credit `β` whenever `β * r` fits within the certified unit-weight and logarithm term. -/
theorem square_principal_of_psi_credit {r β : ℝ} (hr : 465 / 2 ≤ r)
    (hβ : β * r < 4 * (896 / 10000) * (1837 / 1000)) (hRH : RiemannHypothesis) {c : ℝ} (hc : 0 ≤ c)
    (hp : r ^ 2 - c * r ≤ Chebyshev.psi (r ^ 2)) :
    let X := r ^ 2
    71819 / 100000 * r - 4 * (89611 / 1000000) * c + β - 62 / 1000 -
        3 * Real.log (2 * Real.pi) * refinedWeight (1 / X) / r <
      4 *
          (∑ k ∈ Finset.Ioc 0 ⌊X⌋₊,
            (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X k).re) -
        (∑' k : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X k).re := by
  intro X
  have h0 : 0 < r := (by norm_num only : (0 : ℝ) < 465 / 2).trans_le hr
  have hx : 1 ≤ X :=
    le_trans (by norm_num only : (1 : ℝ) ≤ (465 / 2) ^ 2) (pow_le_pow_left₀ (by norm_num only) hr 2)
  have hw : 0 ≤ refinedWeight 1 := by linarith only [square_unit_weight_lower]
  have hpsi := mul_le_mul_of_nonneg_left hp hw
  have hlog :=
    mul_le_mul square_unit_weight_lower.le Analysis.log_two_mul_pi_gt.le (by norm_num only) hw
  have hv := square_centered_variation hr hRH
  have hm := mul_lt_mul_of_pos_right square_principal_delta h0
  rw [refined_combined_centered_identity hx, show Real.sqrt X = r from Real.sqrt_sq h0.le]
  change _ < r * _ + (squareCenteredError X + _ - _) / r
  have he : -(62 / 1000) ≤ squareCenteredError X / r := (le_div_iff₀ h0).mpr hv
  have hb :
    -(4 * (89611 / 1000000) * c) + β <
      4 * refinedWeight 1 * (Chebyshev.psi X - X + Real.log (2 * Real.pi)) / r := by
    apply (lt_div_iff₀ h0).mpr
    dsimp only [X]
    have hwc := mul_le_mul_of_nonneg_right refinedWeight_one_upper.le hc
    nlinarith only [hpsi, hlog, mul_le_mul_of_nonneg_right hwc h0.le, hβ]
  rw [sub_div, add_div]
  linarith only [he, hb, hm]

/-- A one-sided psi bound at the chosen radius gives a principal lower bound under RH.
The coefficient of the boundary error is kept explicit for finite subintervals. -/
theorem square_principal_of_psi_lower {r : ℝ} (hr : 465 / 2 ≤ r) (hu : r ≤ 278)
    (hRH : RiemannHypothesis) {c : ℝ} (hc : 0 ≤ c) (hp : r ^ 2 - c * r ≤ Chebyshev.psi (r ^ 2)) :
    let X := r ^ 2
    71819 / 100000 * r - 4 * (89611 / 1000000) * c + 236 / 100000 - 62 / 1000 -
        3 * Real.log (2 * Real.pi) * refinedWeight (1 / X) / r <
      4 *
          (∑ k ∈ Finset.Ioc 0 ⌊X⌋₊,
            (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X k).re) -
        (∑' k : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X k).re := by
  exact square_principal_of_psi_credit hr (by linarith only [hu]) hRH hc hp

end PseudoPrime.PrimeTestBounds.MillerRabin
