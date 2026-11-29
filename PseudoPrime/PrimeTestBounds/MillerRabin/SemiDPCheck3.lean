/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData3
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData2

/-! # Scale-ten recurrence checks, block 3 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 53 is included. -/
public theorem semi_dp_check53 :
    weightedPrimeRowCheck 40 253 semiDPRow47 semiDPRow53 = true := by
  decide +kernel

/-- Check the recurrence update when prime 59 is included. -/
public theorem semi_dp_check59 :
    weightedPrimeRowCheck 41 253 semiDPRow53 semiDPRow59 = true := by
  decide +kernel

/-- Check the recurrence update when prime 61 is included. -/
public theorem semi_dp_check61 :
    weightedPrimeRowCheck 42 253 semiDPRow59 semiDPRow61 = true := by
  decide +kernel

/-- Check the recurrence update when prime 67 is included. -/
public theorem semi_dp_check67 :
    weightedPrimeRowCheck 43 253 semiDPRow61 semiDPRow67 = true := by
  decide +kernel

/-- Check the recurrence update when prime 71 is included. -/
public theorem semi_dp_check71 :
    weightedPrimeRowCheck 43 253 semiDPRow67 semiDPRow71 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
