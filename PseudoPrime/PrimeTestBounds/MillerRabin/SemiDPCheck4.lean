/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData4
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData3

/-! # Scale-ten recurrence checks, block 4 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 73 is included. -/
public theorem semi_dp_check73 :
    weightedPrimeRowCheck 43 253 semiDPRow71 semiDPRow73 = true := by
  decide +kernel

/-- Check the recurrence update when prime 79 is included. -/
public theorem semi_dp_check79 :
    weightedPrimeRowCheck 44 253 semiDPRow73 semiDPRow79 = true := by
  decide +kernel

/-- Check the recurrence update when prime 83 is included. -/
public theorem semi_dp_check83 :
    weightedPrimeRowCheck 45 253 semiDPRow79 semiDPRow83 = true := by
  decide +kernel

/-- Check the recurrence update when prime 89 is included. -/
public theorem semi_dp_check89 :
    weightedPrimeRowCheck 45 253 semiDPRow83 semiDPRow89 = true := by
  decide +kernel

/-- Check the recurrence update when prime 97 is included. -/
public theorem semi_dp_check97 :
    weightedPrimeRowCheck 46 253 semiDPRow89 semiDPRow97 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
