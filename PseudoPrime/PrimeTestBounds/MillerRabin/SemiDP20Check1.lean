/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Data1
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Data0

/-! # Scale-twenty recurrence checks, block 1 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 13 is included. -/
public theorem semi_dp20_check13 :
    weightedPrimeRowCheck 52 253 semiDP20Row11 semiDP20Row13 = true := by decide +kernel

/-- Check the recurrence update when prime 17 is included. -/
public theorem semi_dp20_check17 :
    weightedPrimeRowCheck 57 253 semiDP20Row13 semiDP20Row17 = true := by decide +kernel

/-- Check the recurrence update when prime 19 is included. -/
public theorem semi_dp20_check19 :
    weightedPrimeRowCheck 59 253 semiDP20Row17 semiDP20Row19 = true := by decide +kernel

/-- Check the recurrence update when prime 23 is included. -/
public theorem semi_dp20_check23 :
    weightedPrimeRowCheck 63 253 semiDP20Row19 semiDP20Row23 = true := by decide +kernel

/-- Check the recurrence update when prime 29 is included. -/
public theorem semi_dp20_check29 :
    weightedPrimeRowCheck 68 253 semiDP20Row23 semiDP20Row29 = true := by decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
