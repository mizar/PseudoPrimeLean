/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData14
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData13

/-! # Scale-ten recurrence checks, block 14 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 353 is included. -/
public theorem semi_dp_check353 :
    weightedPrimeRowCheck 59 253 semiDPRow349 semiDPRow353 = true := by
  decide +kernel

/-- Check the recurrence update when prime 359 is included. -/
public theorem semi_dp_check359 :
    weightedPrimeRowCheck 59 253 semiDPRow353 semiDPRow359 = true := by
  decide +kernel

/-- Check the recurrence update when prime 367 is included. -/
public theorem semi_dp_check367 :
    weightedPrimeRowCheck 60 253 semiDPRow359 semiDPRow367 = true := by
  decide +kernel

/-- Check the recurrence update when prime 373 is included. -/
public theorem semi_dp_check373 :
    weightedPrimeRowCheck 60 253 semiDPRow367 semiDPRow373 = true := by
  decide +kernel

/-- Check the recurrence update when prime 379 is included. -/
public theorem semi_dp_check379 :
    weightedPrimeRowCheck 60 253 semiDPRow373 semiDPRow379 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
