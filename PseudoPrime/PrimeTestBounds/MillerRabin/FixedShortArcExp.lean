/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcChecks

/-! # Exponential endpoints from the reciprocal mesh -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Enclose exp(k/200) by rational ticks l and h using the same
reciprocal digits as the integral calculation. This avoids losing
precision from repeated logarithm bounds on large cutoffs. -/
theorem arc_grid_exp (k : ℕ) (l h : ℚ) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (ha : l * (tailRatio k).2 ≤ (gammaScale : ℚ)) (hb : (gammaScale : ℚ) ≤ h * (tailRatio k).1) :
    (l : ℝ) ≤ Real.exp ((k / 100 : ℝ) / 2) ∧ Real.exp ((k / 100 : ℝ) / 2) ≤ h := by
  have he := (tail_ratio_valid k).2
  rw [neg_div, Real.exp_neg] at he
  have hp : (0 : ℝ) < gammaScale := by norm_num only [gammaScale]
  have hc := Real.exp_pos ((k : ℝ) / 200)
  have hlo := (Rat.cast_le (K := ℝ)).mpr ha
  have hhi := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hlo hhi
  have hx := (mul_le_mul_of_nonneg_left he.2 (Rat.cast_nonneg.mpr hl)).trans hlo
  have hy := hhi.trans (mul_le_mul_of_nonneg_left he.1 (Rat.cast_nonneg.mpr hh))
  rw [← mul_assoc, ← div_eq_mul_inv] at hx hy
  rw [show (k : ℝ) / 100 / 2 = k / 200 by ring]
  exact
    ⟨(div_le_one hc).mp ((mul_le_iff_le_one_left hp).mp hx),
      (one_le_div hc).mp ((le_mul_iff_one_le_left hp).mp hy)⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
