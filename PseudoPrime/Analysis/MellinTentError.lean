/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.MellinTentBounds
public import PseudoPrime.Analysis.ThreeRangeIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrated envelope for perturbed real tent data -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The outer region trades one of the two decay factors of
the tent against linear growth in the error. The remaining two
powers of |t| give an absolutely integrable tail. -/
private theorem tent_error_outer {b h t U D d : ℝ} (hb : 0 < b) (hh : 0 ≤ h) (hU : 0 ≤ U)
    (hw : 2 ≤ h * U) (ht : 0 < |t|) (hd : |D| * (U * |t|⁻¹) ≤ d) (u : ℝ) :
    |D * (mellinTentKernel b h u t).re| ≤ d * (tentAmplitude b h u * h ^ 2) * U * (|t| ^ 2)⁻¹ := by
  have hp := mul_nonneg (tentAmplitude_nonneg b h u) (sq_nonneg h)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (tent_re_outer hb hh hw ht u) (abs_nonneg D)).trans ?_
  have hm :=
    mul_le_mul_of_nonneg_right hd (mul_nonneg (mul_nonneg hp hU) (inv_nonneg.mpr (sq_nonneg |t|)))
  rw [← inv_pow] at hm ⊢
  linarith only [hm]

/-- Integrate a real perturbation of the kernel on a line b ≥ 1/2
when the short lengths are nonnegative and hU ≥ 2. An error δ up
to U and d |t|/U above U gives total error at most twice the
amplitude times h² times (δ (2 + log U) + d). The three regions
also certify absolute convergence. -/
theorem integral_tent_error {b h U δ d : ℝ} (hb : 1 / 2 ≤ b) (hh : 0 ≤ h) (hU : 1 ≤ U)
    (hw : 2 ≤ h * U) (hδ : 0 ≤ δ) (hd : 0 ≤ d) {f : ℝ → ℝ}
    (hf : MeasureTheory.AEStronglyMeasurable f) (h0 : ∀ t, |t| ≤ U → |f t| ≤ δ)
    (h1 : ∀ t, U < |t| → |f t| * (U * |t|⁻¹) ≤ d) (u : ℝ) :
    MeasureTheory.Integrable (fun t => f t * (mellinTentKernel b h u t).re) ∧
      |∫ t, f t * (mellinTentKernel b h u t).re| ≤
        2 * (tentAmplitude b h u * h ^ 2) * (δ * (2 + Real.log U) + d) := by
  have hb' : 0 < b := by linarith only [hb]
  have hp := mul_nonneg (tentAmplitude_nonneg b h u) (sq_nonneg h)
  have hc := (continuous_mellinTentKernel hb' h u).re
  have hs :=
    integral_three_ranges hU (mul_nonneg hδ (mul_nonneg hp zero_le_two)) (mul_nonneg hδ hp)
      (mul_nonneg hd hp) (hf.mul hc.aestronglyMeasurable)
  have hl (t : ℝ) (ht : |t| ≤ 1) :
    |(f * fun z => (mellinTentKernel b h u z).re) t| ≤ δ * (tentAmplitude b h u * h ^ 2 * 2) := by
    rw [Pi.mul_apply, abs_mul]
    exact
      mul_le_mul_of_nonneg (h0 t (ht.trans hU)) (tent_re_central hb hh u t) (abs_nonneg _)
        (mul_nonneg hp zero_le_two)
  have hm (t : ℝ) (ht : 1 < |t|) (ht' : |t| ≤ U) :
    |(f * fun z => (mellinTentKernel b h u z).re) t| ≤
      δ * (tentAmplitude b h u * h ^ 2) * |t|⁻¹ := by
    have ht0 := zero_lt_one.trans ht
    rw [Pi.mul_apply, abs_mul, mul_assoc δ]
    exact
      mul_le_mul_of_nonneg (h0 t ht') (tent_re_middle hb' hh ht0 u) (abs_nonneg _)
        (mul_nonneg hp (inv_nonneg.mpr ht0.le))
  obtain ⟨hi, he⟩ :=
    hs hl hm fun t ht =>
      tent_error_outer hb' hh (zero_le_one.trans hU) hw ((zero_lt_one.trans_le hU).trans ht)
        (h1 t ht) u
  exact ⟨hi, he.trans_eq (by ring)⟩

end PseudoPrime.Analysis
