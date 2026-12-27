/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals

/-! # Chebyshev prefixes from independently certified increments -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- For natural `a ≤ b`, the psi prefix through `b` is the psi prefix through `a`
plus the Mangoldt sum on `(a, b]`. This permits independently certified increments
to extend an already checked prefix. -/
theorem psi_prefix_add_interval {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.psi a + ∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n = Chebyshev.psi b := by
  simp only [Chebyshev.psi, Nat.floor_natCast]
  exact Finset.sum_Ioc_consecutive ArithmeticFunction.vonMangoldt (Nat.zero_le a) hab

/-- For natural `a ≤ b`, the theta prefix through `b` is the theta prefix through `a`
plus the logarithmic prime sum on `(a, b]`. This is the theta counterpart of the
incremental psi prefix identity. -/
theorem theta_prefix_add_interval {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta a + ∑ n ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log n =
      Chebyshev.theta b := by
  classical
  simp only [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
  exact Finset.sum_Ioc_consecutive (fun n ↦ if n.Prime then Real.log n else 0) (Nat.zero_le a) hab

end PseudoPrime.AnalyticNumberTheory.Arithmetic
