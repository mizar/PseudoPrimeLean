/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData16
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData15

/-! # Scale-ten recurrence checks, block 16 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 419 is included. -/
public theorem semi_dp_check419 :
    weightedPrimeRowCheck 61 253 semiDPRow409 semiDPRow419 = true := by
  decide +kernel

/-- Check the recurrence update when prime 421 is included. -/
public theorem semi_dp_check421 :
    weightedPrimeRowCheck 61 253 semiDPRow419 semiDPRow421 = true := by
  decide +kernel

/-- Check the recurrence update when prime 431 is included. -/
public theorem semi_dp_check431 :
    weightedPrimeRowCheck 61 253 semiDPRow421 semiDPRow431 = true := by
  decide +kernel

/-- Check the recurrence update when prime 433 is included. -/
public theorem semi_dp_check433 :
    weightedPrimeRowCheck 61 253 semiDPRow431 semiDPRow433 = true := by
  decide +kernel

/-- Check the recurrence update when prime 439 is included. -/
public theorem semi_dp_check439 :
    weightedPrimeRowCheck 61 253 semiDPRow433 semiDPRow439 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
