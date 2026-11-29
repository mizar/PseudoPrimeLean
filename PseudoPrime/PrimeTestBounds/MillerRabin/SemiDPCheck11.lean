/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData11
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData10

/-! # Scale-ten recurrence checks, block 11 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 263 is included. -/
public theorem semi_dp_check263 :
    weightedPrimeRowCheck 56 253 semiDPRow257 semiDPRow263 = true := by
  decide +kernel

/-- Check the recurrence update when prime 269 is included. -/
public theorem semi_dp_check269 :
    weightedPrimeRowCheck 56 253 semiDPRow263 semiDPRow269 = true := by
  decide +kernel

/-- Check the recurrence update when prime 271 is included. -/
public theorem semi_dp_check271 :
    weightedPrimeRowCheck 57 253 semiDPRow269 semiDPRow271 = true := by
  decide +kernel

/-- Check the recurrence update when prime 277 is included. -/
public theorem semi_dp_check277 :
    weightedPrimeRowCheck 57 253 semiDPRow271 semiDPRow277 = true := by
  decide +kernel

/-- Check the recurrence update when prime 281 is included. -/
public theorem semi_dp_check281 :
    weightedPrimeRowCheck 57 253 semiDPRow277 semiDPRow281 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
