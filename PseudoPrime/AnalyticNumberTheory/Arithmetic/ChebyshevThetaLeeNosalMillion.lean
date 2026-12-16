/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpTheta

/-! # Unconditional finite Lee–Nosal theta bound through one million -/

public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- On the closed real interval from 2657 through one million, the normalized theta error
is bounded by the Lee–Nosal logarithmic coefficient. The joint finite certificate supplies
a margin of 35/1000 across five bands, including the final endpoint. -/
theorem theta_lee_nosal_2657_million {x : ℝ} (hl : 2657 ≤ x) (hr : x ≤ 1000000) :
    |Chebyshev.theta x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) := by
  exact (JointChebyshev.theta_margin_million hl hr).trans
    (sub_le_self _ (by norm_num only))

end PseudoPrime.AnalyticNumberTheory.Arithmetic
