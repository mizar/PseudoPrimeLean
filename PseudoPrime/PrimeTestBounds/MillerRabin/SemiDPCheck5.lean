/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData5
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData4

/-! # Scale-ten recurrence checks, block 5 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 101 is included. -/
public theorem semi_dp_check101 :
    weightedPrimeRowCheck 47 253 semiDPRow97 semiDPRow101 = true := by
  decide +kernel

/-- Check the recurrence update when prime 103 is included. -/
public theorem semi_dp_check103 :
    weightedPrimeRowCheck 47 253 semiDPRow101 semiDPRow103 = true := by
  decide +kernel

/-- Check the recurrence update when prime 107 is included. -/
public theorem semi_dp_check107 :
    weightedPrimeRowCheck 47 253 semiDPRow103 semiDPRow107 = true := by
  decide +kernel

/-- Check the recurrence update when prime 109 is included. -/
public theorem semi_dp_check109 :
    weightedPrimeRowCheck 47 253 semiDPRow107 semiDPRow109 = true := by
  decide +kernel

/-- Check the recurrence update when prime 113 is included. -/
public theorem semi_dp_check113 :
    weightedPrimeRowCheck 48 253 semiDPRow109 semiDPRow113 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
