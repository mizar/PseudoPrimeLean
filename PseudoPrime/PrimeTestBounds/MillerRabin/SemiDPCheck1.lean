/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData1
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData0

/-! # Scale-ten recurrence checks, block 1 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 13 is included. -/
public theorem semi_dp_check13 :
    weightedPrimeRowCheck 26 253 semiDPRow11 semiDPRow13 = true := by
  decide +kernel

/-- Check the recurrence update when prime 17 is included. -/
public theorem semi_dp_check17 :
    weightedPrimeRowCheck 29 253 semiDPRow13 semiDPRow17 = true := by
  decide +kernel

/-- Check the recurrence update when prime 19 is included. -/
public theorem semi_dp_check19 :
    weightedPrimeRowCheck 30 253 semiDPRow17 semiDPRow19 = true := by
  decide +kernel

/-- Check the recurrence update when prime 23 is included. -/
public theorem semi_dp_check23 :
    weightedPrimeRowCheck 32 253 semiDPRow19 semiDPRow23 = true := by
  decide +kernel

/-- Check the recurrence update when prime 29 is included. -/
public theorem semi_dp_check29 :
    weightedPrimeRowCheck 34 253 semiDPRow23 semiDPRow29 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
