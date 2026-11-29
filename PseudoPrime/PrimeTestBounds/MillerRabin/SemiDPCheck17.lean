/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData17
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData16

/-! # Scale-ten recurrence checks, block 17 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 443 is included. -/
public theorem semi_dp_check443 :
    weightedPrimeRowCheck 61 253 semiDPRow439 semiDPRow443 = true := by
  decide +kernel

/-- Check the recurrence update when prime 449 is included. -/
public theorem semi_dp_check449 :
    weightedPrimeRowCheck 62 253 semiDPRow443 semiDPRow449 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
