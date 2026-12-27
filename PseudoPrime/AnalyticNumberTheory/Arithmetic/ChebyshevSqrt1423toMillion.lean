/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpFinite

/-! # Finite four-fifths square-root psi error through one million -/

public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- For every real `x` with `1423 ≤ x ≤ 1000000`, the Chebyshev psi error is
at most four fifths of `sqrt x`. The joint certificate combines the low intervals, high batches and
the closed million endpoint. -/
theorem psi_four_fifths_1423_million {x : ℝ} (ha : 1423 ≤ x) (hb : x ≤ 1000000) :
    |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x := by
  exact
    (JointChebyshev.psi_716_million ha hb).trans
      (mul_le_mul_of_nonneg_right (by norm_num only) (Real.sqrt_nonneg x))

end PseudoPrime.AnalyticNumberTheory.Arithmetic
