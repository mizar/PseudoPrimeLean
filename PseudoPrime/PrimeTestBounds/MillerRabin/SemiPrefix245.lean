/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix2359
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiCell245

/-! # Semiprime coverage at coefficient 0.16 through logarithm 24.5 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Join the scale-ten prefix and the independent scale-twenty semiprime cell. -/
public theorem semi_bound_eight_to_245 : BoundOn SemiFactors (4 / 25) 8 (49 / 2) := by
  exact semi_bound_eight_to_2359.join semi_bound_2359_to_245 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
