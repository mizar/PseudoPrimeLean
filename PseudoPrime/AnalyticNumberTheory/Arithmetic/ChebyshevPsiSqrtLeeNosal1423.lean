/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.PsiEnvelopeLow
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpFinite

/-! # Finite square-root certificate connected to the Lee–Nosal envelope -/

public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- On [1423,1000000] the sharp joint error bound is below the coefficient
at 252. Transfer that comparison to every real input in the interval. -/
theorem psi_margin_1423_million {x : ℝ} (ha : 1423 ≤ x) (hb : x ≤ 1000000) :
    JointChebyshev.psiMargin x := by
  apply JointChebyshev.psi_margin_of_81 (by linarith only [ha])
  exact
    (JointChebyshev.psi_716_million ha hb).trans
      (mul_le_mul_of_nonneg_right (by norm_num only) (Real.sqrt_nonneg x))

/-- The square-root certificate on `[1423, 1000000]` implies the Lee–Nosal psi
bound on that interval. Both the finite certificate and the comparison are
unconditional. -/
theorem psi_lee_nosal_1423_million {x : ℝ} (ha : 1423 ≤ x) (hb : x ≤ 1000000) :
    |Chebyshev.psi x - x| ≤
      Real.sqrt x * (Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi)) := by
  exact (psi_margin_1423_million ha hb).envelope

end PseudoPrime.AnalyticNumberTheory.Arithmetic
