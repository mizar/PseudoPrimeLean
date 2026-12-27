/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LogZeroAntiderivative

/-! # Midpoint approximation for integrated critical-line terms -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For positive ordered endpoints and `ρ + 1 ≠ 0`, the real part of the
integrated critical-line term equals the real part of its antiderivative.
This identifies a low-zero contribution with an ordinary real integral. -/
theorem integral_re_cpow_div {ρ : ℂ} (hρ1 : ρ + 1 ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (((t : ℂ) ^ ρ) / ρ).re) =
      (((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1))).re := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ ρ / ρ) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    exact
      ((Complex.continuousAt_ofReal_cpow_const t ρ
              (Or.inr (ne_of_gt (lt_of_lt_of_le ha ht.1)))).div_const
          ρ).continuousWithinAt
  have he := Complex.reCLM.intervalIntegral_comp_comm hi
  simp only [Complex.reCLM_apply] at he
  rw [he, intervalIntegral.integral_div, integral_cpow_pos ha hab hρ1]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
