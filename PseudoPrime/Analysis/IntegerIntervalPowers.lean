/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.IntegerIntervalComputed
import Mathlib.Algebra.Order.Ring.Pow

/-! # Outward-rounded powers of a real interval -/

@[expose] public section
namespace PseudoPrime.Analysis

/-- Raise the nonnegative endpoints of an interval at scale `G` to the
specified power and round once at the same scale. Exact integer powers
avoid recursive interval lookups and repeated rounding. -/
def integerIntervalPow (G : ℤ) (I : IntegerInterval) (n : ℕ) : IntegerInterval :=
  ⟨(roundedConstant G (I.lower ^ n) (G ^ n)).lower,
    (roundedConstant G (I.upper ^ n) (G ^ n)).upper⟩

/-- For a nonnegative lower endpoint and positive scale, powering is
monotone on the interval. Rounding the powered endpoints outwards
therefore encloses the real power, including at exponent zero. -/
theorem integer_interval_pow_contains {G : ℤ} {I : IntegerInterval} {x : ℝ}
    (hG : 0 < G) (hI : 0 ≤ I.lower) (hx : I.Contains G x) (n : ℕ) :
    (integerIntervalPow G I n).Contains G (x ^ n) := by
  have hL : (0 : ℝ) ≤ (I.lower : ℝ) / G :=
    div_nonneg (Int.cast_nonneg hI) (Int.cast_nonneg hG.le)
  have hl := (roundedConstant_contains (p := I.lower ^ n) hG (pow_pos hG n)).1
  have hu := (roundedConstant_contains (p := I.upper ^ n) hG (pow_pos hG n)).2
  simp only [Int.cast_pow, ← div_pow] at hl hu
  exact ⟨hl.trans (pow_le_pow_left₀ hL hx.1 n),
    (pow_le_pow_left₀ (hL.trans hx.1) hx.2 n).trans hu⟩

end PseudoPrime.Analysis
