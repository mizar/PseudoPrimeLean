/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData6
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData5

/-! # Scale-ten recurrence checks, block 6 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 127 is included. -/
public theorem semi_dp_check127 :
    weightedPrimeRowCheck 49 253 semiDPRow113 semiDPRow127 = true := by
  decide +kernel

/-- Check the recurrence update when prime 131 is included. -/
public theorem semi_dp_check131 :
    weightedPrimeRowCheck 49 253 semiDPRow127 semiDPRow131 = true := by
  decide +kernel

/-- Check the recurrence update when prime 137 is included. -/
public theorem semi_dp_check137 :
    weightedPrimeRowCheck 50 253 semiDPRow131 semiDPRow137 = true := by
  decide +kernel

/-- Check the recurrence update when prime 139 is included. -/
public theorem semi_dp_check139 :
    weightedPrimeRowCheck 50 253 semiDPRow137 semiDPRow139 = true := by
  decide +kernel

/-- Check the recurrence update when prime 149 is included. -/
public theorem semi_dp_check149 :
    weightedPrimeRowCheck 51 253 semiDPRow139 semiDPRow149 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
