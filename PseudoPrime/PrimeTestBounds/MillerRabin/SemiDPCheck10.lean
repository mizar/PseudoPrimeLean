/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData10
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData9

/-! # Scale-ten recurrence checks, block 10 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 233 is included. -/
public theorem semi_dp_check233 :
    weightedPrimeRowCheck 55 253 semiDPRow229 semiDPRow233 = true := by
  decide +kernel

/-- Check the recurrence update when prime 239 is included. -/
public theorem semi_dp_check239 :
    weightedPrimeRowCheck 55 253 semiDPRow233 semiDPRow239 = true := by
  decide +kernel

/-- Check the recurrence update when prime 241 is included. -/
public theorem semi_dp_check241 :
    weightedPrimeRowCheck 55 253 semiDPRow239 semiDPRow241 = true := by
  decide +kernel

/-- Check the recurrence update when prime 251 is included. -/
public theorem semi_dp_check251 :
    weightedPrimeRowCheck 56 253 semiDPRow241 semiDPRow251 = true := by
  decide +kernel

/-- Check the recurrence update when prime 257 is included. -/
public theorem semi_dp_check257 :
    weightedPrimeRowCheck 56 253 semiDPRow251 semiDPRow257 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
