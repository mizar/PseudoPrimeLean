/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix274
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell136
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell141
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell184

/-! # Uniform Korselt prefixes for coefficients 0.18 and 0.20 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The uniform triple prefix at coefficient 0.18 joins cutoff 136 and cutoff 141. -/
public theorem uniform_bound_eight_to_306 :
    BoundOn UniformKorseltTriple (9 / 50) 8 (153 / 5) := by
  have h := uniform_bound_eight_to_274.weaken (show (17 / 100 : ℚ) ≤ 9 / 50 by norm_num only)
  exact (h.join uniform_bound_274_to_2779 le_rfl).join uniform_bound_2779_to_306 le_rfl

/-- The uniform triple prefix at coefficient 0.20 joins the preceding prefix and cutoff 184. -/
public theorem uniform_bound_eight_to_346 :
    BoundOn UniformKorseltTriple (1 / 5) 8 (173 / 5) := by
  have h := uniform_bound_eight_to_306.weaken (show (9 / 50 : ℚ) ≤ 1 / 5 by norm_num only)
  exact h.join uniform_bound_306_to_346 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
