/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpFinite
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.MiddlePrefix

/-! # Reduction of the coefficient-81/100 psi bound below one million -/

public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

private theorem psi81_initial {x : ℝ} (hx : 17 ≤ x) (hr : x < 101) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ (81 / 100 : ℝ) := by
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by linarith only [hx]))).2
  exact JointChebyshev.low_prefix.2.2 x hx hr

/-- Every real `x` in `[1423, 1000000]` satisfies the `81 / 100` normalized psi error bound.
The existing unconditional `179 / 250` estimate is stronger on this interval. -/
theorem psi81_of_1423_le {x : ℝ} (hx : 1423 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ (81 / 100 : ℝ) := by
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by linarith only [hx]))).2
  exact
    (JointChebyshev.psi_716_million hx hx').trans
      (mul_le_mul_of_nonneg_right (by norm_num only) (Real.sqrt_nonneg x))

/-- The joint finite certificate gives the normalized psi estimate from 17 to one million.
Divide its absolute-error estimate by the positive square root of the input. -/
theorem psi81_million {x : ℝ} (hx : 17 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ (81 / 100 : ℝ) := by
  rcases lt_or_ge x 101 with h | h
  · exact psi81_initial hx h
  rcases lt_or_ge x 1423 with h' | h'
  · exact
      (div_le_iff₀ (Real.sqrt_pos.2 (by linarith only [hx]))).2
        (JointChebyshev.middle_prefix.2 x h h')
  exact psi81_of_1423_le h' hx'

end PseudoPrime.AnalyticNumberTheory.Arithmetic
