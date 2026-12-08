/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix245
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell97
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell109

/-! # Uniform Korselt coverage at coefficient 0.17 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH the uniform Korselt class has a prime rejecting witness at
coefficient 0.17 over [8, 27.4], by adjoining cutoffs 97 and 109. -/
public theorem uniform_bound_eight_to_274 :
    BoundOn UniformKorseltTriple (17 / 100) 8 (137 / 5) := by
  exact
    ((uniform_bound_eight_to_245.weaken (by norm_num only)).join uniform_bound_245_to_255
          le_rfl).join
      uniform_bound_255_to_274 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
