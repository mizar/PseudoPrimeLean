/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.LogSquarePowerIntegral

/-! Exact logarithmic moments of a negative power. -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For positive r and x, differentiate the logarithmic power primitive. -/
theorem log_power_primitive_derivative {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ -t ^ (-r) * (Real.log t / r + 1 / r ^ 2)) (Real.log x * x ^ (-r - 1))
      x := by
  have hp := (Real.hasDerivAt_rpow_const (p := -r) (Or.inl hx.ne')).neg
  have hl := Real.hasDerivAt_log hx.ne'
  have h := hp.mul ((hl.div_const r).add_const (1 / r ^ 2))
  convert h using 1
  dsimp only [Pi.neg_apply]
  rw [Real.rpow_sub_one hx.ne' (-r)]
  rw [one_div, ← inv_pow]
  linear_combination -(Real.log x + r⁻¹) * (x ^ (-r) / x) * mul_inv_cancel₀ hr.ne'

/-- For positive r, the logarithmic power primitive tends to zero at infinity. -/
theorem log_power_primitive_tendsto {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun t : ℝ ↦ -t ^ (-r) * (Real.log t / r + 1 / r ^ 2)) Filter.atTop
      (nhds 0) := by
  have h1 := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have h0 := tendsto_rpow_neg_atTop hr
  have h := (h1.div_const r).add (h0.const_mul (1 / r ^ 2))
  simp only [zero_div, mul_zero, zero_add] at h
  have he :
    (fun t : ℝ ↦ -(Real.log t / t ^ r / r + 1 / r ^ 2 * t ^ (-r))) =ᶠ[Filter.atTop]
      (fun t : ℝ ↦ -t ^ (-r) * (Real.log t / r + 1 / r ^ 2)) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht]
    ring
  simpa only [neg_zero] using (h.neg).congr' he

/-- For positive r and a at least one, the logarithmic power is integrable above a. -/
theorem log_power_moment_integrable {r a : ℝ} (hr : 0 < r) (ha : 1 ≤ a) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.log t * t ^ (-r - 1)) (Set.Ioi a) := by
  exact
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
      (fun x hx ↦ log_power_primitive_derivative hr (zero_lt_one.trans_le (ha.trans hx)))
      (fun x hx ↦
        mul_nonneg (Real.log_nonneg (ha.trans hx.le))
          (Real.rpow_nonneg (zero_le_one.trans (ha.trans hx.le)) _))
      (log_power_primitive_tendsto hr)

/-- Evaluate the logarithmic power integral above any cutoff at least one. -/
theorem log_power_moment_integral {r a : ℝ} (hr : 0 < r) (ha : 1 ≤ a) :
    (∫ t in Set.Ioi a, Real.log t * t ^ (-r - 1)) = a ^ (-r) * (Real.log a / r + 1 / r ^ 2) := by
  have h :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x hx ↦ log_power_primitive_derivative hr (zero_lt_one.trans_le (ha.trans hx)))
      (log_power_moment_integrable hr ha) (log_power_primitive_tendsto hr)
  simp only [zero_sub, neg_mul, neg_neg] at h
  exact h

end PseudoPrime.Analysis
