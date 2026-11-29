/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix346
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell243
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell292
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell328
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell350
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell378
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell411

/-! # Uniform Korselt coverage through logarithm 46.6 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH the uniform Korselt prefix and six finite cells give
coefficient 0.21 on the closed logarithmic interval [8, 46.6]. -/
public theorem uniform_bound_eight_to_466 :
    BoundOn UniformKorseltTriple (21 / 100) 8 (233 / 5) := by
  have h243 :=
    (uniform_bound_eight_to_346.weaken (by norm_num only)).join uniform_bound_346_to_375 le_rfl
  have h328 := (h243.join uniform_bound_375_to_40 le_rfl).join uniform_bound_40_to_416 le_rfl
  have h378 := (h328.join uniform_bound_416_to_433 le_rfl).join uniform_bound_433_to_449 le_rfl
  exact h378.join uniform_bound_449_to_466 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
