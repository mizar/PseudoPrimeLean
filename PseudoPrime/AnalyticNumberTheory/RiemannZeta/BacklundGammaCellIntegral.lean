/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.BacklundGammaComplexIntegral

/-! # Unit-interval expansion of the Gamma remainder integral -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

private theorem weight_ae (n : ℤ) :
    ∀ᵐ t ∂(MeasureTheory.volume),
      t ∈ Set.uIoc (n : ℝ) (n + 1) → backlundGammaWeight t = (t - n) * (1 - (t - n)) := by
  rw [Set.uIoc_of_le (le_add_of_nonneg_right (by norm_num only : (0 : ℝ) ≤ 1))]
  filter_upwards [(MeasureTheory.Ioo_ae_eq_Ioc (μ := MeasureTheory.volume) (a := (n : ℝ)) (b :=
        n + 1)).mem_iff] with
    t ht₁ ht₂
  have ht₄ := ht₁.mpr ht₂
  have ht₃ : t ∈ Set.Ico (n : ℝ) (n + 1) := ⟨ht₄.1.le, ht₄.2⟩
  unfold backlundGammaWeight
  rw [← Int.self_sub_floor, Int.floor_eq_on_Ico n t ht₃]

/-- On any integer interval, replace the periodic quadratic weight in the
complex kernel by its polynomial representative. The two integrands agree
almost everywhere, including when the right endpoint is an integer. -/
theorem gamma_complex_integral_cell (a y : ℝ) (n : ℤ) :
    (∫ t in (n : ℝ)..(n + 1 : ℝ), backlundGammaComplexKernel a y t) =
      ∫ t in (n : ℝ)..(n + 1 : ℝ),
        ((((t - n) * (1 - (t - n)) : ℝ) : ℂ) / 2) *
          ((((a + t : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹ ^ 2) := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [weight_ae n] with t ht htmem
  unfold backlundGammaComplexKernel
  rw [ht htmem]

/-- For positive `a`, the integral of the complex Gamma kernel from zero to
an integer `N` is the sum of its unit-interval integrals. Integrability on
the half-line justifies concatenating the intervals. -/
theorem gamma_complex_integral_sum {a y : ℝ} (ha : 0 < a) (N : ℕ) :
    (∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k : ℝ) + 1), backlundGammaComplexKernel a y t) =
      ∫ t in (0 : ℝ)..(N : ℝ), backlundGammaComplexKernel a y t := by
  have h (k : ℕ) :
    IntervalIntegrable (backlundGammaComplexKernel a y) MeasureTheory.volume (k : ℝ)
      ((k : ℝ) + 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only : (k : ℝ) ≤ k + 1)).2
    apply (backlundGammaComplexKernel_integrable (y := y) ha).mono_set
    intro x hx
    exact lt_of_le_of_lt (Nat.cast_nonneg k) hx.1
  have hs :=
    intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ)) (f :=
      backlundGammaComplexKernel a y) (n := N)
      (fun k _ ↦ by simpa only [Nat.cast_add, Nat.cast_one] using h k)
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using hs

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
