/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ExponentialFixedPointUpperBounds

/-! # Outward rounding through exponential density factors -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- If upper bounds scale exp(x), natural division scale²/upper bounds scale exp(-x)
from below, for positive scale. Multiply by the inverse exponential before rounding.
This supplies the negative-input branch of the fixed-point certificate. -/
theorem fixedPoint_reciprocal_exp_lower {scale upper : ℕ} {x : ℝ} (hs : 0 < scale)
    (hu : (scale : ℝ) * Real.exp x ≤ (upper : ℝ)) :
    ((scale * scale / upper : ℕ) : ℝ) ≤ (scale : ℝ) * Real.exp (-x) := by
  have hp : (0 : ℝ) < upper := (mul_pos (Nat.cast_pos.mpr hs) (Real.exp_pos x)).trans_le hu
  have hm :=
    mul_le_mul_of_nonneg_right hu (mul_nonneg (Nat.cast_nonneg scale) (Real.exp_pos (-x)).le)
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hr : (scale : ℝ) * scale / upper ≤ (scale : ℝ) * Real.exp (-x) := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [hm, he]
  have hn :=
    (Nat.cast_div_le (m := scale * scale) (n := upper) :
      ((scale * scale / upper : ℕ) : ℝ) ≤ (scale * scale : ℕ) / upper)
  simp only [Nat.cast_mul] at hn
  exact hn.trans hr

end PseudoPrime.Analysis
