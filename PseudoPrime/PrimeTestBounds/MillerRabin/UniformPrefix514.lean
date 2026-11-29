/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix466
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell499

/-! # Uniform Korselt coverage through log 51.4 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH the finite cutoff-499 cell extends coefficient 0.23
to log 51.4 for uniform Korselt triples. -/
public theorem uniform_bound_eight_to_514 :
    BoundOn UniformKorseltTriple (23 / 100) 8 (514 / 10) := by
  exact
    (uniform_bound_eight_to_466.weaken (by norm_num only)).join uniform_bound_466_to_514
      (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
