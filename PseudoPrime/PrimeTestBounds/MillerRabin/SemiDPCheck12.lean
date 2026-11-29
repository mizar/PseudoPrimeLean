/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData12
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData11

/-! # Scale-ten recurrence checks, block 12 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 283 is included. -/
public theorem semi_dp_check283 :
    weightedPrimeRowCheck 57 253 semiDPRow281 semiDPRow283 = true := by
  decide +kernel

/-- Check the recurrence update when prime 293 is included. -/
public theorem semi_dp_check293 :
    weightedPrimeRowCheck 57 253 semiDPRow283 semiDPRow293 = true := by
  decide +kernel

/-- Check the recurrence update when prime 307 is included. -/
public theorem semi_dp_check307 :
    weightedPrimeRowCheck 58 253 semiDPRow293 semiDPRow307 = true := by
  decide +kernel

/-- Check the recurrence update when prime 311 is included. -/
public theorem semi_dp_check311 :
    weightedPrimeRowCheck 58 253 semiDPRow307 semiDPRow311 = true := by
  decide +kernel

/-- Check the recurrence update when prime 313 is included. -/
public theorem semi_dp_check313 :
    weightedPrimeRowCheck 58 253 semiDPRow311 semiDPRow313 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
