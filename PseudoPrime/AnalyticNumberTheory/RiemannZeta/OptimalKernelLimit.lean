/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelLog

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Uniform bounds on finite histogram zero sums -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The smooth count vanishes continuously at zero. The only
singular logarithm is multiplied by its argument. -/
private theorem count_smooth_cont : Continuous countSmooth := by
  have h :=
    Real.continuous_mul_log.sub
      (continuous_id'.mul (continuous_const (y := Real.log (2 * Real.pi) + 1)))
  convert (continuous_const (y := 1 / Real.pi)).mul h using 1
  funext t
  simp only [Pi.mul_apply, Pi.sub_apply, countSmooth]
  ring

/-- The lower endpoint may approach zero through 1/b. Its weight
is bounded by one using the quadratic gap on the first interval. -/
theorem kernel_lower_endpoint {H : ℝ} (hh : H ∈ Set.Ioc (0 : ℝ) 1) :
    Filter.Tendsto (fun b : ℝ ↦ countSmooth b⁻¹ * kernelWeight H 1 b⁻¹) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun b : ℝ ↦ |countSmooth b⁻¹|) Filter.atTop (nhds 0) := by
    have hz : countSmooth 0 = 0 := by rw [countSmooth, mul_zero, zero_mul]
    simpa only [Function.comp_def, hz, abs_zero] using
      ((count_smooth_cont.tendsto 0).comp tendsto_inv_atTop_zero).abs
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun b hb ↦ ?_) h
  have hp := inv_pos.mpr (zero_lt_one.trans_le hb)
  have hm := mul_pos hh.1 hp
  have hu := (mul_le_of_le_one_right hh.1.le (inv_le_one_of_one_le₀ hb)).trans hh.2
  rw [Function.comp_apply, abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [kernelWeight, abs_mul, abs_of_pos hh.1, abs_div, abs_of_pos hm]
  apply (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hm.le) hh.2).trans
  rw [div_le_iff₀ hm]
  linarith only [kernel_gap_small ⟨hm.le, hu⟩, mul_le_mul_of_nonneg_left hu hm.le, hm]

/-- The upper discrepancy divided by height tends to zero under RH.
The bounded kernel preserves this limit with the closed count convention. -/
theorem kernel_upper_endpoint (hRH : RiemannHypothesis) {H : ℝ} (hh : 0 < H) :
    Filter.Tendsto (fun b : ℝ ↦ countRemainder b * kernelWeight H 0 b) Filter.atTop (nhds 0) := by
  have hc : Filter.Tendsto (fun b : ℝ ↦ (7 / 4 : ℝ) / b) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have he := ((zeroCountError_div_tendsto hRH).add hc).abs
  rw [add_zero, abs_zero] at he
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun b hb ↦ ?_) he
  rw [Function.comp_apply, kernel_weight_eq hh, sub_zero, count_remainder_eq hb, ← mul_div_assoc,
    mul_div_right_comm, add_div, abs_mul, abs_of_nonneg (difference_kernel_nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (difference_kernel_le _)

/-- Nonnegative kernel values allow any fixed ledger to be enlarged
before taking the upper endpoint to infinity. -/
theorem kernel_zero_mono {H b R : ℝ} (hh : 0 < H) (hb : 0 ≤ b) (hr : b ≤ R) :
    kernelZeroSum H b ≤ kernelZeroSum H R := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (zerosUpTo_mono hb hr)
  intro ρ _ _
  rw [kernel_weight_eq hh, sub_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (difference_kernel_nonneg _) (abs_nonneg _))

/-- Uniform bound for every finite ledger. Send the lower endpoint
1/b to zero and the upper endpoint b to infinity simultaneously.
The reciprocal anchor and both count errors are now fully accounted for. -/
theorem kernel_zero_le (hRH : RiemannHypothesis) {H T R : ℝ} (hh : H ∈ Set.Ioc (0 : ℝ) 1)
    (ht : 100 ≤ T) (hs : H * T = 1) (hr : 0 ≤ R) :
    let B := Real.log T - Real.log (2 * Real.pi)
    kernelZeroSum H R ≤
      B ^ 2 / (2 * Real.pi) - 0.0317 + kernelCorrection B + kernelCountCost H := by
  intro B
  have hz :
    Filter.Tendsto (fun _ : ℝ ↦ B ^ 2 / (2 * Real.pi) - 0.0317) Filter.atTop
      (nhds (B ^ 2 / (2 * Real.pi) - 0.0317)) :=
    tendsto_const_nhds
  have he :=
    (((hz.add (kernel_lower_endpoint hh)).add (kernel_upper_endpoint hRH hh.1)).add
          ((kernel_head_limit B hh).add (kernel_tail_limit B hh.1))).add_const
      (kernelCountCost H)
  rw [add_zero, add_zero] at he
  apply ge_of_tendsto he
  refine (Filter.eventually_ge_atTop (max R T)).mono fun b hb ↦ ?_
  obtain ⟨hR, hT⟩ := max_le_iff.mp hb
  have h₁ : 1 ≤ b := by linarith only [ht, hT]
  have ha : b⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans_le h₁), inv_le_one_of_one_le₀ h₁⟩
  have hp : 0 < T := by linarith only [ht]
  have h := kernel_zero_finite_le hRH hh ha ht hs hT
  rw [kernel_smooth_frequency hh.1 hp hs ha.1 (by linarith only [ht, ha.2]),
    kernel_smooth_frequency hh.1 hp hs hp hT, hs,
    add_assoc (_ + countRemainder b * kernelWeight H 0 b) _ _] at h
  exact (kernel_zero_mono hh.1 hr hR).trans h

/-- At both window scales the shifted logarithm in the anchor
equals the expression used for the spectral main term. -/
theorem kernel_shift_eq {x K : ℝ} (hx : 0 < x) (hl : 43 ≤ Real.log x)
    (hk : K ∈ Set.Icc (0.38 : ℝ) 0.4) :
    let H := Real.log x / (2 * Real.pi * K) / Real.sqrt x
    Real.log (1 / H) - Real.log (2 * Real.pi) =
      Real.log x / 2 - Real.log (Real.log x) + Real.log K := by
  have hp : 0 < K := by linarith only [hk.1]
  have hL : 0 < Real.log x := by linarith only [hl]
  have hd := mul_pos (mul_pos two_pos Real.pi_pos) hp
  dsimp only
  rw [one_div, Real.log_inv, Real.log_div (div_pos hL hd).ne' (Real.sqrt_pos_of_pos hx).ne',
    Real.log_sqrt hx.le, Real.log_div hL.ne' hd.ne',
    Real.log_mul (mul_pos two_pos Real.pi_pos).ne' hp.ne']
  ring

/-- Specialize the uniform finite sum bound to the optimal windows.
The explicit count budget leaves a saving of 0.0307 before applying
the Mellin identities or using any selected zero phases. -/
theorem kernel_zero_window (hRH : RiemannHypothesis) {x K R : ℝ} (hx : 0 < x) (hl : 43 ≤ Real.log x)
    (hk : K ∈ Set.Icc (0.38 : ℝ) 0.4) (hr : 0 ≤ R) :
    let H := Real.log x / (2 * Real.pi * K) / Real.sqrt x
    let B := Real.log x / 2 - Real.log (Real.log x) + Real.log K
    kernelZeroSum H R ≤ B ^ 2 / (2 * Real.pi) + kernelCorrection B - 0.0307 := by
  intro H B
  obtain ⟨hh, hm, _⟩ := kernel_scale_range hx hl hk
  have ht : 100 ≤ 1 / H := by
    apply (le_div_iff₀ hh.1).mpr
    linarith only [hm, mul_le_mul_of_nonneg_left hl hh.1.le]
  have he := kernel_zero_le hRH hh ht (mul_div_cancel₀ _ hh.1.ne') hr
  dsimp only at he
  rw [kernel_shift_eq hx hl hk] at he
  unfold H B
  linarith only [he, kernel_count_budget hRH hx hl hk]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
