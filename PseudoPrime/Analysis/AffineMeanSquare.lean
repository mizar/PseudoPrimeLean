/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.IntervalMass
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An affine weight in complex Cauchy-Schwarz -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Over [a,b] with a ≤ b, use the inverse of a strictly positive
continuous weight w for the first factor of Cauchy-Schwarz. The second
factor integrates w times the squared complex norm of the continuous
function f. This avoids choosing a separate bound on every subinterval. -/
theorem norm_integral_weight_sq_le {w : ℝ → ℝ} {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (hp : ∀ t ∈ Set.Icc a b, 0 < w t)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ‖∫ t in a..b, f t‖ ^ 2 ≤ (∫ t in a..b, (w t)⁻¹) * ∫ t in a..b, w t * ‖f t‖ ^ 2 := by
  let g : ℝ → ℂ := fun t => (Real.sqrt (w t) : ℂ)
  have hg : ContinuousOn g (Set.Icc a b) := Complex.continuous_ofReal.comp_continuousOn hw.sqrt
  have hn : ∀ t ∈ Set.Icc a b, g t ≠ 0 := fun t ht =>
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp t ht)).ne'
  have hs : ∀ t ∈ Set.Icc a b, ‖g t‖ ^ 2 = w t := by
    intro t ht
    unfold g
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp t ht).le]
  have h := ExponentialMeanSquare.norm_intervalIntegral_mul_sq_le hab (hg.inv₀ hn) (hg.mul hf)
  have h₁ : (∫ t in a..b, (g t)⁻¹ * (g t * f t)) = ∫ t in a..b, f t := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    exact fun t ht => inv_mul_cancel_left₀ (hn t ht) (f t)
  have h₂ : (∫ t in a..b, ‖(g t)⁻¹‖ ^ 2) = ∫ t in a..b, (w t)⁻¹ := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    intro t ht
    simp only [norm_inv, inv_pow, hs t ht]
  have h₃ : (∫ t in a..b, ‖g t * f t‖ ^ 2) = ∫ t in a..b, w t * ‖f t‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    intro t ht
    simp only [norm_mul, mul_pow, hs t ht]
  simpa only [Pi.mul_apply, Pi.inv_apply, h₁, h₂, h₃] using h

/-- Let a ≤ b and 0 < c+a. The reciprocal of c+t integrates to the
logarithm of the endpoint ratio. Apply weighted Cauchy-Schwarz to a
continuous complex function f on [a,b] and keep the second factor
as an integral on the closed set used by the lower bound. -/
theorem norm_integral_affine_sq_le {f : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (ha : 0 < c + a)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ‖∫ t in a..b, f t‖ ^ 2 ≤
      Real.log ((c + b) / (c + a)) * ∫ t in Set.Icc a b, (c + t) * ‖f t‖ ^ 2 := by
  have hp : ∀ t ∈ Set.Icc a b, 0 < c + t := fun t ht => ha.trans_le (add_le_add_right ht.1 c)
  have hw : ContinuousOn (fun t => c + t) (Set.Icc a b) := continuousOn_const.add continuousOn_id
  have h := norm_integral_weight_sq_le hab hw hp hf
  have he := intervalIntegral.integral_comp_add_left (a := a) (b := b) (fun x : ℝ => x⁻¹) c
  rw [he, integral_inv_of_pos ha (hp b ⟨hab, le_rfl⟩)] at h
  simpa only [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc] using
    h

end PseudoPrime.Analysis
