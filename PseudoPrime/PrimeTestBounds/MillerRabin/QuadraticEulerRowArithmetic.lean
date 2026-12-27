/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowCheck
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.WeightedMangoldt

/-! # Reuse checked Euler rows for arithmetic boundary quantities -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A checked row encloses the actual logarithm of its prime base. Extract
the Taylor-log condition from the same Boolean certificate. This reuses
Euler row data for the Chebyshev boundary terms of the finite center. -/
theorem checked_row_log_bounds {r : EulerCenterRow} (h : eulerCenterRowCheck r = true) :
    (r.lo : ℝ) ≤ Real.log r.p ∧ Real.log r.p ≤ (r.hi : ℝ) := by
  obtain ⟨h, _⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_, hl⟩ := Bool.and_eq_true_iff.mp h
  have hb := Analysis.rationalLogIntervalCheck_sound hl
  simpa only [Rat.cast_natCast] using hb

/-- At a checked prime-power row, the actual Mangoldt value equals the
logarithm of its prime base. Use certified primality and the positive
exponent. This connects the row payload to Chebyshev and weighted sums. -/
theorem checked_row_mangoldt_eq_log {r : EulerCenterRow} (h : eulerCenterRowCheck r = true) :
    ArithmeticFunction.vonMangoldt (r.p ^ (r.k + 1)) = Real.log r.p := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero r.k),
    ArithmeticFunction.vonMangoldt_apply_prime (eulerCenterRowCheck_sound h).1]

end PseudoPrime.PrimeTestBounds.MillerRabin
