/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PseudoPrime.Analysis.SecondDerivativeInterpolation

/-! # Endpoint interpolation for reciprocal smoothing -/

public section

namespace PseudoPrime.Analysis

/-- In the reciprocal coordinate the smoothed function is affine plus
a nonnegative multiple of the logarithm. Its second derivative is nonpositive,
and its opposite has second derivative at most `α / a²` on `[a,b]`. Applying
the two endpoint estimates gives a lower bound and a one-eighth upper correction. -/
theorem affine_log_endpoint_bounds {C A α a b z : ℝ} (ha : 0 < a) (hab : a < b) (hα : 0 ≤ α)
    (hz : z ∈ Set.Icc a b) :
    let F := fun w : ℝ ↦ C - A * w + α * Real.log w
    min (F a) (F b) ≤ F z ∧ F z ≤ max (F a) (F b) + (α / a ^ 2) * (b - a) ^ 2 / 8 := by
  let F := fun w : ℝ ↦ C - A * w + α * Real.log w
  let F' := fun w : ℝ ↦ -A + α * w⁻¹
  let F'' := fun w : ℝ ↦ α * (-(w ^ 2)⁻¹)
  have hf (w : ℝ) (hw : w ∈ Set.Icc a b) : HasDerivAt F (F' w) w := by
    have hlin := ((hasDerivAt_id w).const_mul A).const_sub C
    have h := hlin.add ((Real.hasDerivAt_log (ha.trans_le hw.1).ne').const_mul α)
    convert h using 1
    · ext t
      rfl
    · simp only [F', mul_one]
  have hff (w : ℝ) (hw : w ∈ Set.Icc a b) : HasDerivAt F' (F'' w) w := by
    exact ((hasDerivAt_inv (ha.trans_le hw.1).ne').const_mul α).const_add (-A)
  have hlo (w : ℝ) : F'' w ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hα (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg w)))
  have hhi (w : ℝ) (hw : w ∈ Set.Icc a b) : -F'' w ≤ α / a ^ 2 := by
    have hp := pow_le_pow_left₀ ha.le hw.1 2
    have hi := (inv_le_inv₀ (sq_pos_of_pos (ha.trans_le hw.1)) (sq_pos_of_pos ha)).2 hp
    simpa only [F'', mul_neg, neg_neg, div_eq_mul_inv] using mul_le_mul_of_nonneg_left hi hα
  have hleft :=
    lower_bound_on_interval_of_second_deriv_le hab (le_refl (0 : ℝ)) hf hff (fun w _ ↦ hlo w)
      (min_le_left (F a) (F b)) (min_le_right (F a) (F b)) hz
  have hright :=
    lower_bound_on_interval_of_second_deriv_le hab (div_nonneg hα (sq_nonneg a))
      (fun w hw ↦ (hf w hw).neg) (fun w hw ↦ (hff w hw).neg) hhi
      (neg_le_neg (le_max_left (F a) (F b))) (neg_le_neg (le_max_right (F a) (F b))) hz
  change -max (F a) (F b) - (α / a ^ 2) * (b - a) ^ 2 / 8 ≤ -F z at hright
  change min (F a) (F b) ≤ F z ∧ F z ≤ max (F a) (F b) + (α / a ^ 2) * (b - a) ^ 2 / 8
  exact ⟨by simpa only [zero_mul, zero_div, sub_zero] using hleft, by linarith only [hright]⟩

/-- On `[m,m+1]` with `m > 0`, a reciprocal affine term minus `α log y`
for `α ≥ 0` lies above the minimum of its endpoint values and below
the maximum plus `α/(8m²)`. Inverting the coordinates gives the
logarithmic interpolation estimate with an exact interval width. -/
theorem reciprocal_log_endpoint_bounds {C A α m y : ℝ} (hm : 0 < m) (hα : 0 ≤ α)
    (hy : y ∈ Set.Icc m (m + 1)) :
    let R := fun x : ℝ ↦ C - A * x⁻¹ - α * Real.log x
    min (R m) (R (m + 1)) ≤ R y ∧ R y ≤ max (R m) (R (m + 1)) + α / (8 * m ^ 2) := by
  have hm₁ : 0 < m + 1 := hm.trans (lt_add_one m)
  have hy₀ := hm.trans_le hy.1
  have horder : (m + 1)⁻¹ < m⁻¹ := (inv_lt_inv₀ hm₁ hm).2 (lt_add_one m)
  have hyi : y⁻¹ ∈ Set.Icc ((m + 1)⁻¹) m⁻¹ :=
    ⟨(inv_le_inv₀ hm₁ hy₀).2 hy.2, (inv_le_inv₀ hy₀ hm).2 hy.1⟩
  have h := affine_log_endpoint_bounds (C := C) (A := A) (inv_pos.mpr hm₁) horder hα hyi
  have hwidth : (α / ((m + 1)⁻¹) ^ 2) * (m⁻¹ - (m + 1)⁻¹) ^ 2 / 8 = α / (8 * m ^ 2) := by
    rw [inv_sub_inv hm.ne' hm₁.ne', add_sub_cancel_left, one_div, mul_inv, mul_pow, ← mul_assoc,
      mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero 2 (inv_ne_zero hm₁.ne')), inv_pow, ←
      div_eq_mul_inv, div_div, mul_comm (m ^ 2)]
  dsimp only at h ⊢
  simpa only [Real.log_inv, mul_neg, ← sub_eq_add_neg, hwidth, min_comm, max_comm] using h

end PseudoPrime.Analysis
