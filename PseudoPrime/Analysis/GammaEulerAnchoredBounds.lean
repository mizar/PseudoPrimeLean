/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-! # Anchored reciprocal estimates for signed powers -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Input: 0<a<=u and sigma>=1. Claim: each signed power is bounded by its positive
coefficient times the anchored shifted power and 1/u. Proof: factor the reciprocal and
use negative-power monotonicity. Role: construct sharper envelopes at positive cutoffs. -/
theorem gamma_signed_power_le_anchored_reciprocal {u a σ c : ℝ} (ha : 0 < a) (hau : a ≤ u)
    (hσ : 1 ≤ σ) : c * u ^ (-σ) ≤ max c 0 * a ^ (1 - σ) * u⁻¹ := by
  have hu : 0 < u := ha.trans_le hau
  have he : u ^ (-σ) = u ^ (1 - σ) * u⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hu]
    congr 1
    ring
  by_cases hc : 0 ≤ c
  · rw [max_eq_left hc, he]
    have hp := Real.rpow_le_rpow_of_nonpos ha hau (sub_nonpos.mpr hσ)
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc) (inv_nonneg.mpr hu.le)
  · rw [max_eq_right (le_of_not_ge hc), zero_mul, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (Real.rpow_nonneg hu.le _)

end PseudoPrime.Analysis
