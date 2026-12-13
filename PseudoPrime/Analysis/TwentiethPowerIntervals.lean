/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Rational enclosures for real powers with denominator twenty -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Exact twentieth-power inequalities give a real interval for p^(-m/20).
For a positive base, raising the real power to twenty gives p^(-m).
Monotonicity of the natural power transfers both rational endpoint checks.
This validates the small-prime ratio data without floating-point arithmetic. -/
theorem gamma_rpow_neg_twentieth_interval {p l u : ℝ} (hp : 0 < p) (hl : 0 ≤ l) (hu : 0 ≤ u) (m : ℕ)
    (hlo : l ^ 20 * p ^ m ≤ 1) (hhi : 1 ≤ u ^ 20 * p ^ m) :
    l ≤ p ^ (-(m : ℝ) / 20) ∧ p ^ (-(m : ℝ) / 20) ≤ u := by
  have hpow : 0 < p ^ m := pow_pos hp _
  have he : (p ^ (-(m : ℝ) / 20)) ^ 20 = (p ^ m)⁻¹ := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num only [Nat.cast_ofNat]
    rw [show -(m : ℝ) / 20 * 20 = -(m : ℝ) by ring, Real.rpow_neg hp.le, Real.rpow_natCast]
  have hr := Real.rpow_nonneg hp.le (-(m : ℝ) / 20)
  constructor
  · apply (pow_le_pow_iff_left₀ hl hr (by decide : (20 : ℕ) ≠ 0)).mp
    rw [he, ← one_div]
    exact (le_div_iff₀ hpow).mpr hlo
  · apply (pow_le_pow_iff_left₀ hr hu (by decide : (20 : ℕ) ≠ 0)).mp
    rw [he, ← one_div]
    exact (div_le_iff₀ hpow).mpr hhi

/-- Integer exponent for p^(-(1/2+a)); the finite checks verify its value. -/
def gammaSmallPrimeRatioExponent (a : ℚ) : ℕ :=
  (20 * a + 10).num.toNat

end PseudoPrime.Analysis
