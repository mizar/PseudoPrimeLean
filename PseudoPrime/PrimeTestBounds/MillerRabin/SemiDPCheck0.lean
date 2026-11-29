/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData0

/-! # Scale-ten recurrence checks, block 0 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 2 is included. -/
public theorem semi_dp_check2 :
    weightedPrimeRowCheck 7 253 semiDPRow0 semiDPRow2 = true := by
  decide +kernel

/-- Check the recurrence update when prime 3 is included. -/
public theorem semi_dp_check3 :
    weightedPrimeRowCheck 11 253 semiDPRow2 semiDPRow3 = true := by
  decide +kernel

/-- Check the recurrence update when prime 5 is included. -/
public theorem semi_dp_check5 :
    weightedPrimeRowCheck 17 253 semiDPRow3 semiDPRow5 = true := by
  decide +kernel

/-- Check the recurrence update when prime 7 is included. -/
public theorem semi_dp_check7 :
    weightedPrimeRowCheck 20 253 semiDPRow5 semiDPRow7 = true := by
  decide +kernel

/-- Check the recurrence update when prime 11 is included. -/
public theorem semi_dp_check11 :
    weightedPrimeRowCheck 24 253 semiDPRow7 semiDPRow11 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
