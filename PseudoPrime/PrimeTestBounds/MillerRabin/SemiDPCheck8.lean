/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData8
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData7

/-! # Scale-ten recurrence checks, block 8 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 179 is included. -/
public theorem semi_dp_check179 :
    weightedPrimeRowCheck 52 253 semiDPRow173 semiDPRow179 = true := by
  decide +kernel

/-- Check the recurrence update when prime 181 is included. -/
public theorem semi_dp_check181 :
    weightedPrimeRowCheck 52 253 semiDPRow179 semiDPRow181 = true := by
  decide +kernel

/-- Check the recurrence update when prime 191 is included. -/
public theorem semi_dp_check191 :
    weightedPrimeRowCheck 53 253 semiDPRow181 semiDPRow191 = true := by
  decide +kernel

/-- Check the recurrence update when prime 193 is included. -/
public theorem semi_dp_check193 :
    weightedPrimeRowCheck 53 253 semiDPRow191 semiDPRow193 = true := by
  decide +kernel

/-- Check the recurrence update when prime 197 is included. -/
public theorem semi_dp_check197 :
    weightedPrimeRowCheck 53 253 semiDPRow193 semiDPRow197 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
