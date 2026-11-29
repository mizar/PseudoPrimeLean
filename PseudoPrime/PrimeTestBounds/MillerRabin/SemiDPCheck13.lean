/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData13
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData12

/-! # Scale-ten recurrence checks, block 13 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 317 is included. -/
public theorem semi_dp_check317 :
    weightedPrimeRowCheck 58 253 semiDPRow313 semiDPRow317 = true := by
  decide +kernel

/-- Check the recurrence update when prime 331 is included. -/
public theorem semi_dp_check331 :
    weightedPrimeRowCheck 59 253 semiDPRow317 semiDPRow331 = true := by
  decide +kernel

/-- Check the recurrence update when prime 337 is included. -/
public theorem semi_dp_check337 :
    weightedPrimeRowCheck 59 253 semiDPRow331 semiDPRow337 = true := by
  decide +kernel

/-- Check the recurrence update when prime 347 is included. -/
public theorem semi_dp_check347 :
    weightedPrimeRowCheck 59 253 semiDPRow337 semiDPRow347 = true := by
  decide +kernel

/-- Check the recurrence update when prime 349 is included. -/
public theorem semi_dp_check349 :
    weightedPrimeRowCheck 59 253 semiDPRow347 semiDPRow349 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
