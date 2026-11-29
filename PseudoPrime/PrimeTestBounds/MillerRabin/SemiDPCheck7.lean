/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData7
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData6

/-! # Scale-ten recurrence checks, block 7 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 151 is included. -/
public theorem semi_dp_check151 :
    weightedPrimeRowCheck 51 253 semiDPRow149 semiDPRow151 = true := by
  decide +kernel

/-- Check the recurrence update when prime 157 is included. -/
public theorem semi_dp_check157 :
    weightedPrimeRowCheck 51 253 semiDPRow151 semiDPRow157 = true := by
  decide +kernel

/-- Check the recurrence update when prime 163 is included. -/
public theorem semi_dp_check163 :
    weightedPrimeRowCheck 51 253 semiDPRow157 semiDPRow163 = true := by
  decide +kernel

/-- Check the recurrence update when prime 167 is included. -/
public theorem semi_dp_check167 :
    weightedPrimeRowCheck 52 253 semiDPRow163 semiDPRow167 = true := by
  decide +kernel

/-- Check the recurrence update when prime 173 is included. -/
public theorem semi_dp_check173 :
    weightedPrimeRowCheck 52 253 semiDPRow167 semiDPRow173 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
