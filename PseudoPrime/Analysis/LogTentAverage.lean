/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.LogTent
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Real averages against two translated tents -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The tent is nonnegative when h ≥ 0. Where it does not vanish,
its value is either y or 2h-y, as seen by splitting at h. -/
theorem logTent_nonneg {h : ℝ} (hh : 0 ≤ h) (y : ℝ) : 0 ≤ logTent h y := by
  by_cases he : logTent h y = 0
  · exact he.ge
  obtain ⟨hl, hu⟩ := logTent_mem hh he
  rw [logTent, max_eq_left (sub_nonneg.mpr hu.le), max_eq_right (neg_nonpos.mpr hl.le)]
  rcases le_total y h with hy | hy
  · rw [max_eq_left (sub_nonneg.mpr hy)]
    linarith only [hl]
  · rw [max_eq_right (sub_nonpos.mpr hy)]
    linarith only [hu]

/-- Translating a nonnegative-width tent preserves integrability.
Use the compactly supported product with the constant function one. -/
theorem integrable_shifted_logTent {h : ℝ} (hh : 0 ≤ h) (u : ℝ) :
    MeasureTheory.Integrable (fun y => logTent h (y - u)) := by
  have he := (integrable_logTent_mul hh (continuous_const (y := (1 : ℝ)))).comp_sub_right u
  simpa only [mul_one] using he

/-- The integral of a translated tent with constant factor c is
exactly c h² by translation invariance and the area identity. -/
private theorem shifted_logTent_mass {h : ℝ} (hh : 0 ≤ h) (u c : ℝ) :
    (∫ y : ℝ, c * logTent h (y - u)) = c * h ^ 2 := by
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_right_eq_self (logTent h),
    integral_logTent hh]

/-- A bound on the deviation from A inside the open support of
the shifted tent extends to a pointwise majorant for the weighted
deviation on the entire line. -/
private theorem shifted_logTent_bound {h u A B : ℝ} {f : ℝ → ℝ} (hh : 0 ≤ h)
    (he : ∀ y, 0 < y - u → y - u < 2 * h → |f y - A| ≤ B) (y : ℝ) :
    ‖f y * logTent h (y - u) - A * logTent h (y - u)‖ ≤ B * logTent h (y - u) := by
  rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (logTent_nonneg hh _)]
  by_cases hz : logTent h (y - u) = 0
  · rw [hz, mul_zero, mul_zero]
  obtain ⟨hl, hu⟩ := logTent_mem hh hz
  exact mul_le_mul_of_nonneg_right (he y hl hu) (logTent_nonneg hh _)

/-- If the signal stays within B of A on the open support of the
shifted tent, its integral differs from A h² by at most B h².
The integrable majorant also proves absolute convergence. -/
theorem shifted_logTent_error {h u A B : ℝ} {f : ℝ → ℝ} (hh : 0 ≤ h)
    (hf : MeasureTheory.AEStronglyMeasurable f)
    (he : ∀ y, 0 < y - u → y - u < 2 * h → |f y - A| ≤ B) :
    MeasureTheory.Integrable (fun y => f y * logTent h (y - u)) ∧
      |(∫ y, f y * logTent h (y - u)) - A * h ^ 2| ≤ B * h ^ 2 := by
  have ht := integrable_shifted_logTent hh u
  have ha := ht.const_mul A
  have hb := ht.const_mul B
  have hm := (hf.mul ht.aestronglyMeasurable).sub ha.aestronglyMeasurable
  have hs := shifted_logTent_bound hh he
  have hi : MeasureTheory.Integrable (fun y => f y * logTent h (y - u)) := by
    have hz := (hb.mono' hm (.of_forall hs)).add ha
    rw [sub_add_cancel] at hz
    exact hz
  refine ⟨hi, ?_⟩
  rw [← Real.norm_eq_abs, ← shifted_logTent_mass hh u A, ← shifted_logTent_mass hh u B, ←
    MeasureTheory.integral_sub hi ha]
  exact MeasureTheory.norm_integral_le_of_norm_le hb (.of_forall hs)

/-- For a measurable real signal bounded by D on (0,2h) and
within B of A on (u,u+2h), the normalized difference of the two
tent integrals is within B+D of A. This works for all real shifts
and positive h without a condition at an endpoint. -/
theorem logTent_pair_error {h u A B D : ℝ} {f : ℝ → ℝ} (hh : 0 < h)
    (hf : MeasureTheory.AEStronglyMeasurable f)
    (he : ∀ y, 0 < y - u → y - u < 2 * h → |f y - A| ≤ B)
    (hd : ∀ y, 0 < y → y < 2 * h → |f y| ≤ D) :
    |(∫ y, f y * (logTent h (y - u) - logTent h y)) / h ^ 2 - A| ≤ B + D := by
  have hz (y : ℝ) (hl : 0 < y - 0) (hu : y - 0 < 2 * h) : |f y - 0| ≤ D := by
    rw [sub_zero] at hl hu ⊢
    exact hd y hl hu
  obtain ⟨hi, hb⟩ := shifted_logTent_error hh.le hf he
  obtain ⟨hj, hc⟩ := shifted_logTent_error hh.le hf hz
  simp only [sub_zero, zero_mul] at hj hc
  simp only [mul_sub]
  rw [MeasureTheory.integral_sub hi hj, div_sub' (pow_ne_zero 2 hh.ne'), mul_comm (h ^ 2) A,
    abs_div, abs_of_nonneg (sq_nonneg h), div_le_iff₀ (sq_pos_of_pos hh), add_mul, sub_right_comm]
  exact (abs_sub _ _).trans (add_le_add hb hc)

end PseudoPrime.Analysis
