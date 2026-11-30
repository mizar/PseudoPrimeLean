/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogPrefixes
public import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSquarePrefix513
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix513

/-! # Shared coefficient base through log 513 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Keep the five factor-class certificates through this cutoff for
interval composition at this coefficient. -/
public theorem factor_bounds_to_513 : FactorBounds (249 / 1000) 8 513 := by
  exact
    FactorBounds.mk semi_bound_eight_to_513 square_bound_eight_to_513 half_log_prefix_513.1
      half_log_prefix_513.2 uniform_bound_eight_to_513

end PseudoPrime.PrimeTestBounds.MillerRabin
