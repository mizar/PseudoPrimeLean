/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddlePairMassBound
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianDirectMiddleRange

/-! # Conductor normalization at the direct middle cutoff -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At the squared direct cutoff the positive radius is recovered by
exponentiating half its logarithm. -/
public theorem direct_middle_exp_half {L : ℝ} (hL : 0 < L) :
    Real.exp (Real.log ((gaussianDirectScale * L) ^ 2) / 2) = gaussianDirectScale * L := by
  have hρ : 0 < gaussianDirectScale := by norm_num only [gaussianDirectScale]
  rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num only : (2 : ℝ) ≠ 0),
    Real.exp_log (mul_pos hρ hL)]

/-- At direct cutoff, the reflected conductor term has rate `a - 1/2`.
This identity moves its entire dependence on the logarithm of the input
into the exponential rate before any coefficient calculation. -/
public theorem direct_middle_reflected {L x a b κ v : ℝ}
    (hx : Real.exp (x / 2) = gaussianDirectScale * L) :
    (2 * L) * (κ * Real.exp (-a * (x + b))) * v =
      Real.exp (-(a - 1 / 2) * x) * ((2 * κ * Real.exp (-a * b) / gaussianDirectScale) * v) := by
  have hρ : gaussianDirectScale ≠ 0 := by norm_num only [gaussianDirectScale]
  have hL : L = Real.exp (x / 2) / gaussianDirectScale := by
    rw [hx, mul_comm gaussianDirectScale L, mul_div_cancel_right₀ _ hρ]
  rw [hL, show -a * (x + b) = -(a - 1 / 2) * x + (-a * b) - x / 2 by ring, Real.exp_sub,
    Real.exp_add]
  rw [← mul_div_assoc κ, ← mul_div_assoc (2 : ℝ), div_mul_div_comm,
    mul_right_comm (2 : ℝ) (Real.exp _), mul_div_mul_right _ _ (Real.exp_pos _).ne']
  ring

/-- Rewrite the linear conductor cost in the exponential coordinate of the
direct cutoff. The same factor is shared by both middle kernels. -/
public theorem direct_middle_conductor {L x : ℝ} (hx : Real.exp (x / 2) = gaussianDirectScale * L) :
    3 / 8 * L = (3 / 8 / gaussianDirectScale) * Real.exp (x / 2) := by
  have hρ : gaussianDirectScale ≠ 0 := by norm_num only [gaussianDirectScale]
  rw [hx]
  rw [← mul_assoc, div_mul_cancel₀ _ hρ]

end PseudoPrime.PrimeTestBounds.MillerRabin
