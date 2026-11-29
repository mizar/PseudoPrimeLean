/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData2
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData1

/-! # Scale-ten recurrence checks, block 2 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 31 is included. -/
public theorem semi_dp_check31 :
    weightedPrimeRowCheck 35 253 semiDPRow29 semiDPRow31 = true := by
  decide +kernel

/-- Check the recurrence update when prime 37 is included. -/
public theorem semi_dp_check37 :
    weightedPrimeRowCheck 37 253 semiDPRow31 semiDPRow37 = true := by
  decide +kernel

/-- Check the recurrence update when prime 41 is included. -/
public theorem semi_dp_check41 :
    weightedPrimeRowCheck 38 253 semiDPRow37 semiDPRow41 = true := by
  decide +kernel

/-- Check the recurrence update when prime 43 is included. -/
public theorem semi_dp_check43 :
    weightedPrimeRowCheck 38 253 semiDPRow41 semiDPRow43 = true := by
  decide +kernel

/-- Check the recurrence update when prime 47 is included. -/
public theorem semi_dp_check47 :
    weightedPrimeRowCheck 39 253 semiDPRow43 semiDPRow47 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
