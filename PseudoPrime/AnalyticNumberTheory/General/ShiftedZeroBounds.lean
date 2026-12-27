/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Mass bounds for shifted zero contributions

Critical-line zeros yield an inverse-square mass majorant. Summability controls the shifted
series and its integral over shifts greater than one, without a global residue formula.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.General

/-- For a complex point ρ with Re ρ = 1/2 and a real shift σ ≥ 1,
translation to ρ-σ does not decrease the squared norm. Expand real and imaginary
parts; the difference is σ(σ-1) ≥ 0. This compares shifted denominators with
the unshifted inverse-square mass without assuming ρ is a zero of a function. -/
theorem norm_sq_le_norm_sq_sub_real_of_half {ρ : ℂ} {σ : ℝ} (hρ : ρ.re = 1 / 2) (hσ : 1 ≤ σ) :
    ‖ρ‖ ^ 2 ≤ ‖ρ - (σ : ℂ)‖ ^ 2 := by
  rw [pow_two, Complex.norm_mul_self_eq_normSq, pow_two, Complex.norm_mul_self_eq_normSq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero, hρ]
  have hm : 0 ≤ σ * (σ - 1) := mul_nonneg (zero_le_one.trans hσ) (sub_nonneg.mpr hσ)
  nlinarith only [hm]

/-- Any complex point with real part 1/2 is nonzero. Taking real parts of a hypothetical
zero gives a contradiction. This verifies that the critical-line mass denominators
are nonzero; no analytic function or zero-set hypothesis is required. -/
theorem zero_ne_of_re_half {ρ : ℂ} (hρ : ρ.re = 1 / 2) : ρ ≠ 0 := by
  intro hz
  rw [hz, Complex.zero_re] at hρ
  norm_num only at hρ

end PseudoPrime.AnalyticNumberTheory.General
