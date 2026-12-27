/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogWeightedDifferences

/-! # Asymmetric smoothed errors and a sharper Euler-prefix checkpoint -/

@[expose] public section

namespace PseudoPrime.LLS

/-- Input: ordered positive cutoffs and one-sided smoothed-sum errors U and V.
Claim: the lower finite difference bounds psi(y) times log(y/x).
Proof: combine the two errors with positivity of the Mangoldt difference.
Role: retain asymmetric errors without replacing them by absolute-value bounds. -/
theorem psi_mul_log_lower_of_one_sided_errors {x y U V : ℝ} (hx : 0 < x) (hxy : x < y)
    (hU : AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum x ≤ x + U)
    (hV : y - V ≤ AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum y) :
    y - x - U - V ≤ Chebyshev.psi y * Real.log (y / x) := by
  have h := (AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum_difference_bounds hx hxy.le).2
  linarith only [hU, hV, h]

end PseudoPrime.LLS
