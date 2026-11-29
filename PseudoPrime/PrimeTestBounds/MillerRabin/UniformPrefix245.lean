/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix20
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell66
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell72
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell82
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell96

/-! # Uniform Korselt coefficient 0.16 through logarithm 24.5 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The finite classification and the nine selected finite cutoffs prove the
coefficient 0.16 for uniform Korselt triples throughout [8, 24.5] under GRH. -/
public theorem uniform_bound_eight_to_245 : BoundOn UniformKorseltTriple (4 / 25) 8 (49 / 2) := by
  have h72 :=
    (uniform_bound_eight_to_twenty.join uniform_bound_twenty_to_21104 le_rfl).join
      uniform_bound_21104_to_2225 le_rfl
  exact (h72.join uniform_bound_2225_to_2365 le_rfl).join uniform_bound_2365_to_245 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
