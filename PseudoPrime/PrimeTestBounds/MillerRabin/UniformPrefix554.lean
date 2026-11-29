/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix514
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell598

/-! # Uniform Korselt coverage at coefficient 0.23 through logarithm 55.4 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH the finite uniform Korselt cells, ending at cutoffs 499 and 598,
give coefficient 0.23 throughout the logarithmic interval [8, 55.4]. -/
public theorem uniform_bound_eight_to_554 :
    BoundOn UniformKorseltTriple (23 / 100) 8 (277 / 5) := by
  exact
    (uniform_bound_eight_to_514.join uniform_bound_514_to_554 le_rfl).restrict le_rfl
      (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
