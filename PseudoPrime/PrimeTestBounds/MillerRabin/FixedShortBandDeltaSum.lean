/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandDelta
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianLaplaceMoment
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGamma

/-! # Absolute convergence for signed gamma terms -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A linear modulus relative to the origin on the positive axis.
This suffices to integrate the signed gamma expansion termwise. -/
def BandModulus (f : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 < x → |f 0 - f x| ≤ M * x

private theorem delta_integrable {f : ℝ → ℝ} {R r : ℝ} (h : BandSource f R) (hr : 0 < r) :
    MeasureTheory.IntegrableOn (fun x ↦ Real.exp (-r * x) * (f 0 - f x)) (Set.Ioi 0) := by
  simp only [mul_sub]
  exact
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).mul_const (f 0)).sub
      (h.laplace_integrable r).integrableOn

private theorem delta_majorant {f : ℝ → ℝ} {R M r : ℝ} (h : BandSource f R) (hr : 0 < r)
    (hm : ∀ x : ℝ, 0 < x → |f 0 - f x| ≤ M * x) :
    (∫ x in Set.Ioi (0 : ℝ), ‖Real.exp (-r * x) * (f 0 - f x)‖) ≤ M * (1 / r ^ 2) := by
  have ht := (exp_monomial_integrable 1 hr).const_mul M
  have he := exp_monomial_integral 1 hr
  rw [show (1 : ℝ) / r ^ 2 = ∫ x in Set.Ioi (0 : ℝ), x ^ 1 * Real.exp (-r * x) by
      rw [he, Nat.factorial_one, Nat.cast_one],
    ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.setIntegral_mono_on (delta_integrable h hr).norm ht measurableSet_Ioi
  intro x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one, ← mul_assoc M,
    mul_comm (M * x)]
  exact mul_le_mul_of_nonneg_left (hm x hx) (Real.exp_nonneg _)

private theorem rates_summable : Summable (fun j ↦ 1 / gridGammaRate j ^ 2) := by
  rw [← summable_nat_add_iff 1]
  apply
    Summable.of_nonneg_of_le _ _
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)))
  · intro j
    exact div_nonneg zero_le_one (sq_nonneg _)
  intro j
  apply one_div_le_one_div_of_le (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos j)))
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  unfold gridGammaRate
  linarith only [Nat.cast_nonneg (α := ℝ) (j + 1)]

/-- The signed spatial gamma integral equals the sum of the centered
Laplace terms. The absolute integral of each exponential is bounded
by a constant times the inverse square of its rate. -/
theorem BandSource.delta_sum {f : ℝ → ℝ} {R : ℝ} (h : BandSource f R) (hm : BandModulus f) :
    HasSum (fun j ↦ bandDelta f (gridGammaRate j))
      (2 * ∫ x in Set.Ioi (0 : ℝ), refinedZetaGammaKernel x * (f 0 - f x)) := by
  obtain ⟨M, _, hb⟩ := hm
  let F := fun (j : ℕ) (x : ℝ) ↦ Real.exp (-gridGammaRate j * x) * (f 0 - f x)
  have hs : Summable (fun j ↦ ∫ x in Set.Ioi (0 : ℝ), ‖F j x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.integral_nonneg (fun _ ↦ norm_nonneg _))
      (fun j ↦ delta_majorant h (grid_gamma_rate_pos j) hb) (rates_summable.mul_left M)
  have hi : ∀ j, MeasureTheory.IntegrableOn (F j) (Set.Ioi 0) := fun j ↦
    delta_integrable h (grid_gamma_rate_pos j)
  have ht := (MeasureTheory.hasSum_integral_of_summable_integral_norm hi hs).mul_left 2
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun x hx ↦ grid_gamma_integrand_series (f 0 - f x) (Set.mem_Ioi.mp hx))] at ht
  exact ht.congr_fun fun j ↦ h.delta_eq (grid_gamma_rate_pos j)

end PseudoPrime.PrimeTestBounds.MillerRabin
