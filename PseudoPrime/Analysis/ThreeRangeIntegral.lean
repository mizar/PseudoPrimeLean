/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrated bounds for a constant, reciprocal and inverse-square tail -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- On the nonnegative axis take the constant c up to one, d/t
up to U and eU/t² beyond U. The value on the negative axis is zero
when U ≥ 1. This majorant admits an elementary integral. -/
private noncomputable def kernelMajorant (U c d e t : ℝ) : ℝ :=
  (Set.Icc 0 1).indicator (fun _ => c) t + (Set.Ioc 1 U).indicator (fun y => d * y⁻¹) t +
    (Set.Ioi U).indicator (fun y => e * U * (y ^ 2)⁻¹) t

/-- The majorant is nonnegative everywhere when its coefficients
are nonnegative. Only positive arguments occur in the middle term. -/
private theorem kernelMajorant_nonneg {U c d e : ℝ} (hU : 1 ≤ U) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (t : ℝ) : 0 ≤ kernelMajorant U c d e t := by
  refine add_nonneg (add_nonneg (Set.indicator_nonneg (fun _ _ => hc) _) ?_) ?_
  · exact
      Set.indicator_nonneg
        (fun y hy => mul_nonneg hd (inv_nonneg.mpr (zero_le_one.trans (Set.mem_Ioc.mp hy).1.le))) _
  · exact
      Set.indicator_nonneg
        (fun y _ =>
          mul_nonneg (mul_nonneg he (zero_le_one.trans hU)) (inv_nonneg.mpr (sq_nonneg y)))
        _

/-- The integral of the inverse square on (U,∞) is 1/U for
U > 0. Convert the real power with exponent -2 to an integer
square and evaluate the elementary improper integral. -/
private theorem inverse_square_mass {U : ℝ} (hU : 0 < U) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioi U) ∧
      (∫ t : ℝ in Set.Ioi U, (t ^ 2)⁻¹) = U⁻¹ := by
  have hd : (-2 : ℝ) < -1 := by norm_num only
  have he : Set.EqOn (fun t : ℝ => t ^ (-2 : ℝ)) (fun t => (t ^ 2)⁻¹) (Set.Ioi U) := fun t ht => by
    dsimp only
    rw [Real.rpow_neg (hU.trans (Set.mem_Ioi.mp ht)).le, Real.rpow_two]
  refine ⟨(integrableOn_Ioi_rpow_of_lt hd hU).congr_fun he measurableSet_Ioi, ?_⟩
  rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_rpow_of_lt hd hU,
    show (-2 : ℝ) + 1 = -1 by norm_num only, Real.rpow_neg_one]
  ring

/-- The reciprocal is integrable between one and U ≥ 1 and
its integral is log U. Work away from zero on the closed interval. -/
private theorem reciprocal_mass {U : ℝ} (hU : 1 ≤ U) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 1 U) ∧
      (∫ t : ℝ in Set.Ioc 1 U, t⁻¹) = Real.log U := by
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 1 U) :=
    continuousOn_id.inv₀ fun _ ht => (zero_lt_one.trans_le ht.1).ne'
  have hn : 0 ∉ Set.uIcc 1 U := by
    rw [Set.uIcc_of_le hU]
    exact fun h => zero_lt_one.not_ge h.1
  refine ⟨(hc.integrableOn_Icc (μ := MeasureTheory.volume)).mono_set Set.Ioc_subset_Icc_self, ?_⟩
  rw [← intervalIntegral.integral_of_le hU, integral_inv hn, div_one]

/-- The one-sided elementary majorant has total integral
c + d log U + e. Integrate the three indicator functions separately. -/
private theorem kernelMajorant_mass {U : ℝ} (hU : 1 ≤ U) (c d e : ℝ) :
    MeasureTheory.Integrable (kernelMajorant U c d e) ∧
      (∫ t : ℝ, kernelMajorant U c d e t) = c + d * Real.log U + e := by
  have hp := zero_lt_one.trans_le hU
  obtain ⟨hr, hr'⟩ := reciprocal_mass hU
  obtain ⟨hs, hs'⟩ := inverse_square_mass hp
  have hi : MeasureTheory.Integrable ((Set.Icc (0 : ℝ) 1).indicator (fun _ => c)) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
      ((continuous_const (y := c)).integrableOn_Icc)
  have hj := (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr (hr.const_mul d)
  have hk := (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr (hs.const_mul (e * U))
  have hij :
    MeasureTheory.Integrable
      (fun t =>
        (Set.Icc 0 1).indicator (fun _ => c) t + (Set.Ioc 1 U).indicator (fun y => d * y⁻¹) t) :=
    hi.add hj
  refine ⟨hij.add hk, ?_⟩
  unfold kernelMajorant
  rw [MeasureTheory.integral_add hij hk, MeasureTheory.integral_add hi hj,
    MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_indicator measurableSet_Ioc,
    MeasureTheory.integral_indicator measurableSet_Ioi, MeasureTheory.setIntegral_const,
    Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, one_smul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hr', hs', mul_assoc e,
    mul_inv_cancel₀ hp.ne', mul_one]

/-- The majorant on the positive side controls any function
satisfying the three explicit size bounds in terms of |t|.
In each interval exactly one indicator contributes. -/
private theorem kernelMajorant_abs {U c d e : ℝ} (hU : 1 ≤ U) {f : ℝ → ℝ}
    (h0 : ∀ t, |t| ≤ 1 → |f t| ≤ c) (h1 : ∀ t, 1 < |t| → |t| ≤ U → |f t| ≤ d * |t|⁻¹)
    (h2 : ∀ t, U < |t| → |f t| ≤ e * U * (|t| ^ 2)⁻¹) (t : ℝ) :
    |f t| ≤ kernelMajorant U c d e |t| := by
  unfold kernelMajorant
  rcases le_or_gt |t| 1 with hl | hl
  · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨abs_nonneg t, hl⟩),
      Set.indicator_of_notMem (fun h => hl.not_gt (Set.mem_Ioc.mp h).1),
      Set.indicator_of_notMem (not_lt.mpr (hl.trans hU)), add_zero, add_zero]
    exact h0 t hl
  rw [Set.indicator_of_notMem (fun h => hl.not_ge (Set.mem_Icc.mp h).2), zero_add]
  rcases le_or_gt |t| U with hu | hu
  · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hl, hu⟩), Set.indicator_of_notMem (not_lt.mpr hu),
      add_zero]
    exact h1 t hl hu
  · rw [Set.indicator_of_notMem (fun h => hu.not_ge (Set.mem_Ioc.mp h).2),
      Set.indicator_of_mem (Set.mem_Ioi.mpr hu), zero_add]
    exact h2 t hu

/-- A measurable real function with bounds c on |t| ≤ 1, d/|t|
on 1 < |t| ≤ U and eU/t² beyond U ≥ 1 is integrable. Its integral
has absolute value at most 2(c + d log U + e). Reflect the one-sided
majorant to handle both signs without requiring f to be even. -/
theorem integral_three_ranges {U c d e : ℝ} (hU : 1 ≤ U) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    {f : ℝ → ℝ} (hf : MeasureTheory.AEStronglyMeasurable f) (h0 : ∀ t, |t| ≤ 1 → |f t| ≤ c)
    (h1 : ∀ t, 1 < |t| → |t| ≤ U → |f t| ≤ d * |t|⁻¹)
    (h2 : ∀ t, U < |t| → |f t| ≤ e * U * (|t| ^ 2)⁻¹) :
    MeasureTheory.Integrable f ∧ |∫ t : ℝ, f t| ≤ 2 * (c + d * Real.log U + e) := by
  obtain ⟨hi, hm⟩ := kernelMajorant_mass hU c d e
  have hp := kernelMajorant_nonneg hU hc hd he
  have hs (t : ℝ) : ‖f t‖ ≤ kernelMajorant U c d e t + kernelMajorant U c d e (-t) := by
    rw [Real.norm_eq_abs]
    refine (kernelMajorant_abs hU h0 h1 h2 t).trans ?_
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      exact le_add_of_nonneg_right (hp _)
    · rw [abs_of_nonpos ht]
      exact le_add_of_nonneg_left (hp _)
  have ht :
    MeasureTheory.Integrable (fun t => kernelMajorant U c d e t + kernelMajorant U c d e (-t)) :=
    hi.add hi.comp_neg
  refine ⟨ht.mono' hf (.of_forall hs), ?_⟩
  rw [← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_of_norm_le ht (.of_forall hs)).trans_eq ?_
  rw [MeasureTheory.integral_add hi hi.comp_neg, MeasureTheory.integral_neg_eq_self, hm, two_mul]

end PseudoPrime.Analysis
