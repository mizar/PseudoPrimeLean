/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Data0

/-! # Scale-twenty recurrence checks, block 0 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 2 is included. -/
public theorem semi_dp20_check2 :
    weightedPrimeRowCheck 14 253 semiDP20Row0 semiDP20Row2 = true := by decide +kernel

/-- Check the recurrence update when prime 3 is included. -/
public theorem semi_dp20_check3 :
    weightedPrimeRowCheck 22 253 semiDP20Row2 semiDP20Row3 = true := by decide +kernel

/-- Check the recurrence update when prime 5 is included. -/
public theorem semi_dp20_check5 :
    weightedPrimeRowCheck 33 253 semiDP20Row3 semiDP20Row5 = true := by decide +kernel

/-- Check the recurrence update when prime 7 is included. -/
public theorem semi_dp20_check7 :
    weightedPrimeRowCheck 39 253 semiDP20Row5 semiDP20Row7 = true := by decide +kernel

/-- Check the recurrence update when prime 11 is included. -/
public theorem semi_dp20_check11 :
    weightedPrimeRowCheck 48 253 semiDP20Row7 semiDP20Row11 = true := by decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
