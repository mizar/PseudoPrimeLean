/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.Chebyshev

/-! # Abel lower bound for the square recovery weight -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- On a nonnegative interval, a two-sided square-root psi error
bounds a weighted Mangoldt sum from below for a decreasing differentiable
weight vanishing at the upper endpoint. Abel summation retains the lower
endpoint atom in psi and excludes it from the sum. -/
theorem square_recovery_abel_core {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (err : ∀ t ∈ Set.Icc a b, |Chebyshev.psi t - t| ≤ 81 / 100 * Real.sqrt t) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (hd : ContinuousOn (deriv f) (Set.Icc a b))
    (hneg : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0) (hfa : 0 ≤ f a) (hfb : f b = 0) :
    -(f a * (a + 81 / 100 * Real.sqrt a)) -
        (∫ t in a..b, deriv f t * (t - 81 / 100 * Real.sqrt t)) ≤
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * ArithmeticFunction.vonMangoldt k := by
  have abel :=
    sum_mul_eq_sub_sub_integral_mul ArithmeticFunction.vonMangoldt ha hab hf hd.integrableOn_Icc
  simp only [← Chebyshev.psi_eq_sum_Icc, hfb, zero_mul, zero_sub] at abel
  rw [← intervalIntegral.integral_of_le hab] at abel
  have hdu : ContinuousOn (deriv f) (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  have hi :=
    (Chebyshev.psi_mono.intervalIntegrable (μ := MeasureTheory.volume)).continuousOn_mul hdu
  have hc : Continuous (fun t : ℝ ↦ t - 81 / 100 * Real.sqrt t) :=
    continuous_id.sub (continuous_const.mul Real.continuous_sqrt)
  have hcomp :=
    intervalIntegral.integral_mono_on hab hi (hdu.mul hc.continuousOn).intervalIntegrable
      (fun t ht ↦
        mul_le_mul_of_nonpos_left
          (by linarith only [(abs_le.mp (err t ht)).1] :
            t - 81 / 100 * Real.sqrt t ≤ Chebyshev.psi t)
          (hneg t ht))
  have he :=
    mul_le_mul_of_nonneg_left
      (by linarith only [(abs_le.mp (err a ⟨le_rfl, hab⟩)).2] :
        Chebyshev.psi a ≤ a + 81 / 100 * Real.sqrt a)
      hfa
  rw [abel]
  exact sub_le_sub (neg_le_neg he) hcomp

end PseudoPrime.PrimeTestBounds.MillerRabin
