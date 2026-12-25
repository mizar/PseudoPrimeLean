/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelSplit

/-! # Convergence of the logarithmic kernel integrals -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Logarithmic density in frequency coordinates. The shift B is
log(T/(2π)). Subtract one before the split and zero afterwards. -/
@[expose]
noncomputable def kernelLogWeight (B c u : ℝ) : ℝ :=
  (B + Real.log u) / Real.pi * ((differenceKernel u - c) / u)

/-- The two convergent integrals forming the Mellin correction to
the squared logarithm in the reciprocal sum. -/
@[expose]
noncomputable def kernelCorrection (B : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..1, kernelLogWeight B 1 u) + ∫ u in Set.Ioi (1 : ℝ), kernelLogWeight B 0 u

/-- The derivative formula gives a measurable kernel. Division at
zero uses the totalized real inverse, which preserves measurability. -/
private theorem kernel_log_measurable (B c : ℝ) : Measurable (kernelLogWeight B c) := by
  exact
    ((measurable_const.add Real.measurable_log).div_const Real.pi).mul
      ((difference_kernel_differentiable.continuous.measurable.sub measurable_const).div
        measurable_id)

/-- The logarithmic multiplier is bounded in absolute value by
the sum of the absolute shift and log, since π exceeds one. -/
private theorem log_multiplier_le (B u : ℝ) :
    |(B + Real.log u) / Real.pi| ≤ |B| + |Real.log u| := by
  rw [abs_div, abs_of_pos Real.pi_pos]
  exact
    (div_le_self (abs_nonneg _) (by linarith only [Real.pi_gt_three] : 1 ≤ Real.pi)).trans
      (abs_add_le _ _)

/-- On the first interval the quadratic gap cancels the pole.
The remaining logarithmic singularity is integrable at zero. -/
theorem kernel_log_head_integrable (B : ℝ) :
    IntervalIntegrable (kernelLogWeight B 1) MeasureTheory.volume 0 1 := by
  have hi : IntervalIntegrable (fun u ↦ |B| + |Real.log u|) MeasureTheory.volume 0 1 :=
    (continuous_const.intervalIntegrable 0 1).add intervalIntegral.intervalIntegrable_log'.abs
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi ⊢
  apply MeasureTheory.Integrable.mono' hi (kernel_log_measurable B 1).aestronglyMeasurable
  refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_
  have h : |(differenceKernel u - 1) / u| ≤ 1 := by
    rw [abs_div, abs_of_pos hu.1, div_le_iff₀ hu.1]
    linarith only [kernel_gap_small (Set.Ioc_subset_Icc_self hu), hu.1,
      mul_le_mul_of_nonneg_left hu.2 hu.1.le]
  rw [Real.norm_eq_abs, kernelLogWeight, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (log_multiplier_le B u)

/-- Above one the kernel contributes two inverse powers before
division by u. Compare with the integrable count-error majorant. -/
theorem kernel_log_tail_integrable (B : ℝ) :
    MeasureTheory.IntegrableOn (kernelLogWeight B 0) (Set.Ioi 1) := by
  have hi := (kernel_tail_integrable (abs_nonneg B)).const_mul (4 : ℝ)
  apply MeasureTheory.Integrable.mono' hi (kernel_log_measurable B 0).aestronglyMeasurable
  refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
  have h := (Set.mem_Ioi.mp hu).le
  have hp := zero_lt_one.trans_le h
  have hl := log_multiplier_le B u
  rw [abs_of_nonneg (Real.log_nonneg h)] at hl
  have hd := (div_le_self (difference_kernel_nonneg u) h).trans (difference_kernel_tail hp)
  have he : 49 / u ^ 2 ≤ 4 * (14 / u ^ 2 + 49 / u ^ 4) := by
    have hf := div_nonneg (by norm_num only : (0 : ℝ) ≤ 49) (pow_nonneg hp.le 4)
    have hg := div_nonneg (by norm_num only : (0 : ℝ) ≤ 7) (sq_nonneg u)
    simp only [div_eq_mul_inv] at hf hg ⊢
    linarith only [hf, hg]
  rw [Real.norm_eq_abs, kernelLogWeight, sub_zero, abs_mul,
    abs_of_nonneg (div_nonneg (difference_kernel_nonneg u) hp.le), kernelTailWeight,
    mul_left_comm (4 : ℝ)]
  exact
    mul_le_mul (by linarith only [hl, Real.log_nonneg h]) (hd.trans he)
      (div_nonneg (difference_kernel_nonneg u) hp.le)
      (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num only) (Real.log_nonneg h)))

/-- Change variables u = H t on any positive compact interval.
The relation H T = 1 shifts the logarithm by log T. -/
theorem kernel_smooth_frequency {H T a b : ℝ} (hh : 0 < H) (ht : 0 < T) (hs : H * T = 1)
    (ha : 0 < a) (hab : a ≤ b) (c : ℝ) :
    kernelSmoothIntegral H c a b =
      ∫ u in H * a..H * b, kernelLogWeight (Real.log T - Real.log (2 * Real.pi)) c u := by
  let f := kernelLogWeight (Real.log T - Real.log (2 * Real.pi)) c
  have h : (∫ u in H * a..H * b, f u) = ∫ t in a..b, H * f (H * t) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left f hh.ne',
      smul_eq_mul, mul_inv_cancel_left₀ hh.ne']
  rw [h, kernelSmoothIntegral]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hab]
  intro t hmem
  have hl : Real.log H + Real.log T = 0 := by rw [← Real.log_mul hh.ne' ht.ne', hs, Real.log_one]
  have he :
    Real.log T - Real.log (2 * Real.pi) + Real.log (H * t) =
      Real.log t - Real.log (2 * Real.pi) := by
    rw [Real.log_mul hh.ne' (ha.trans_le hmem.1).ne']
    linarith only [hl]
  simp only [f, kernelLogWeight, he, kernelWeight]
  ring

/-- Move the lower endpoint H/b to zero from the right. Continuity
of the indefinite integral only needs the established integrability. -/
theorem kernel_head_limit (B : ℝ) {H : ℝ} (hh : H ∈ Set.Ioc (0 : ℝ) 1) :
    Filter.Tendsto (fun b : ℝ ↦ ∫ u in H * b⁻¹..1, kernelLogWeight B 1 u) Filter.atTop
      (nhds (∫ u in (0 : ℝ)..1, kernelLogWeight B 1 u)) := by
  have h :=
    intervalIntegral.continuousOn_primitive_interval' (kernel_log_head_integrable B) (a := 1)
      Set.right_mem_uIcc
  have ht : Filter.Tendsto (fun b : ℝ ↦ H * b⁻¹) Filter.atTop (nhdsWithin 0 (Set.uIcc 0 1)) := by
    rw [tendsto_nhdsWithin_iff, Set.uIcc_of_le zero_le_one]
    refine ⟨?_, (Filter.eventually_ge_atTop (1 : ℝ)).mono fun b hb ↦ ?_⟩
    · simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul H
    · have hi := inv_nonneg.mpr (zero_le_one.trans hb)
      exact
        ⟨mul_nonneg hh.1.le hi,
          (mul_le_of_le_one_right hh.1.le (inv_le_one_of_one_le₀ hb)).trans hh.2⟩
  have he := ((h 0 Set.left_mem_uIcc).tendsto.comp ht).neg
  simpa only [Function.comp_def, ← intervalIntegral.integral_symm] using he

/-- Move the upper endpoint H b to infinity using absolute
integrability of the logarithmic tail for every real shift B. -/
theorem kernel_tail_limit (B : ℝ) {H : ℝ} (hh : 0 < H) :
    Filter.Tendsto (fun b : ℝ ↦ ∫ u in (1 : ℝ)..H * b, kernelLogWeight B 0 u) Filter.atTop
      (nhds (∫ u in Set.Ioi (1 : ℝ), kernelLogWeight B 0 u)) := by
  exact
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 (kernel_log_tail_integrable B)
      (Filter.Tendsto.const_mul_atTop hh Filter.tendsto_id)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
