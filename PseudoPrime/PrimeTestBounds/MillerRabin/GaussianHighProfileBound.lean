/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighGammaContour
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighMassExact
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighWitness

/-! # Uniform bound for the damped high Gaussian profile -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At each nonnegative height, the damped physical profile has absolute value at
most three sixteenths, by inverse Mellin integration against the exact kernel mass. -/
theorem high_gaussian_profile_abs_le (K : KernelId) {z : ℝ} (hz : 0 ≤ z) :
    |Real.exp (-(K.pole : ℝ) * z) * K.realProfile.eval z| ≤ 3 / 16 := by
  have hp (t : ℝ) : Complex.I * (t : ℂ) + (K.pole : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_zero, zero_add] using
      high_contour_away_from_pole K (a := 0) (by norm_num only) t
  have hm := high_gaussian_mass_exact K
  simp_rw [high_gaussian_kernel_sum K (hp _)] at hm
  have h := Analysis.norm_inverseMellin_zero_le (highGaussianSquare K) (Real.exp_pos (5 - z))
  rw [high_gaussian_inverse_log K (by norm_num only) (by norm_num only) (by norm_num only),
    ite_eq_left hz, Complex.norm_real, Real.norm_eq_abs] at h
  unfold highGaussianSquare at h
  rw [hm] at h
  convert h using 1
  rw [← div_div, ← mul_div_assoc, mul_comm (3 : ℝ), ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
