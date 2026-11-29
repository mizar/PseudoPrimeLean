/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Data4
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Data3

/-! # Scale-twenty recurrence checks, block 4 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 73 is included. -/
public theorem semi_dp20_check73 :
    weightedPrimeRowCheck 86 253 semiDP20Row71 semiDP20Row73 = true := by decide +kernel

/-- Check the recurrence update when prime 79 is included. -/
public theorem semi_dp20_check79 :
    weightedPrimeRowCheck 88 253 semiDP20Row73 semiDP20Row79 = true := by decide +kernel

/-- Check the recurrence update when prime 83 is included. -/
public theorem semi_dp20_check83 :
    weightedPrimeRowCheck 89 253 semiDP20Row79 semiDP20Row83 = true := by decide +kernel

/-- Check the recurrence update when prime 89 is included. -/
public theorem semi_dp20_check89 :
    weightedPrimeRowCheck 90 253 semiDP20Row83 semiDP20Row89 = true := by decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
