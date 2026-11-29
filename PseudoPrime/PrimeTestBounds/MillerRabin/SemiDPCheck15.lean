/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData15
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData14

/-! # Scale-ten recurrence checks, block 15 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 383 is included. -/
public theorem semi_dp_check383 :
    weightedPrimeRowCheck 60 253 semiDPRow379 semiDPRow383 = true := by
  decide +kernel

/-- Check the recurrence update when prime 389 is included. -/
public theorem semi_dp_check389 :
    weightedPrimeRowCheck 60 253 semiDPRow383 semiDPRow389 = true := by
  decide +kernel

/-- Check the recurrence update when prime 397 is included. -/
public theorem semi_dp_check397 :
    weightedPrimeRowCheck 60 253 semiDPRow389 semiDPRow397 = true := by
  decide +kernel

/-- Check the recurrence update when prime 401 is included. -/
public theorem semi_dp_check401 :
    weightedPrimeRowCheck 60 253 semiDPRow397 semiDPRow401 = true := by
  decide +kernel

/-- Check the recurrence update when prime 409 is included. -/
public theorem semi_dp_check409 :
    weightedPrimeRowCheck 61 253 semiDPRow401 semiDPRow409 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
