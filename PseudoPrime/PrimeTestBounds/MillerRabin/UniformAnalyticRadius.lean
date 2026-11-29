/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Real.Sqrt

/-! # Transfer from logarithmic intervals to uniform analytic radius cells -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For a nonnegative logarithmic interval, squared endpoint comparisons
enclose the radius `√c * L` without using rounded square roots. -/
public theorem radius_mem_Icc {c a b lo hi L : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hlo : 0 ≤ lo)
    (hhi : 0 ≤ hi) (hL : L ∈ Set.Icc a b) (hl : lo ^ 2 ≤ c * a ^ 2) (hu : c * b ^ 2 ≤ hi ^ 2) :
    Real.sqrt c * L ∈ Set.Icc lo hi := by
  have hr (t : ℝ) : (Real.sqrt c * t) ^ 2 = c * t ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]
  have hs (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Real.sqrt c * t := mul_nonneg (Real.sqrt_nonneg c) ht
  have hl' := (sq_le_sq₀ hlo (hs a ha)).mp ((hr a).symm ▸ hl)
  have hu' := (sq_le_sq₀ (hs b (ha.trans (hL.1.trans hL.2))) hhi).mp ((hr b).symm ▸ hu)
  exact
    ⟨hl'.trans (mul_le_mul_of_nonneg_left hL.1 (Real.sqrt_nonneg c)),
      (mul_le_mul_of_nonneg_left hL.2 (Real.sqrt_nonneg c)).trans hu'⟩

/-- A nonnegative reciprocal radius bound follows from the squared inequality
`1 ≤ c * τ²`. Multiplication by a nonnegative logarithm gives `L ≤ τ * r`. -/
public theorem log_le_mul_radius {c τ L : ℝ} (hc : 0 ≤ c) (hτ : 0 ≤ τ) (hL : 0 ≤ L)
    (h : 1 ≤ c * τ ^ 2) : L ≤ τ * (Real.sqrt c * L) := by
  have hs : (τ * Real.sqrt c) ^ 2 = c * τ ^ 2 := by rw [mul_pow, Real.sq_sqrt hc, mul_comm]
  have hsq : (1 : ℝ) ^ 2 ≤ (τ * Real.sqrt c) ^ 2 := by rwa [hs, one_pow]
  have hmul := (sq_le_sq₀ zero_le_one (mul_nonneg hτ (Real.sqrt_nonneg c))).mp hsq
  simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hmul hL

/-- The first analytic cell at coefficient 0.23 contains the full radius image
of logarithms from 53 through 120, with the conductor slope used in the plan. -/
public theorem radius_230_first {L : ℝ} (hL : L ∈ Set.Icc (53 : ℝ) 120) :
    Real.sqrt (23 / 100) * L ∈ Set.Icc 25.41790707355741 69.77934866420007 ∧
      L ≤ 2.08514414057075 * (Real.sqrt (23 / 100) * L) := by
  exact
    ⟨radius_mem_Icc (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) hL
        (by norm_num only) (by norm_num only),
      log_le_mul_radius (by norm_num only) (by norm_num only)
        ((show (0 : ℝ) ≤ 53 by norm_num only).trans hL.1) (by norm_num only)⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
