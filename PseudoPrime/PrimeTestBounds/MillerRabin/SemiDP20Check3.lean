/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Data3
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Data2

/-! # Scale-twenty recurrence checks, block 3 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 53 is included. -/
public theorem semi_dp20_check53 :
    weightedPrimeRowCheck 80 253 semiDP20Row47 semiDP20Row53 = true := by decide +kernel

/-- Check the recurrence update when prime 59 is included. -/
public theorem semi_dp20_check59 :
    weightedPrimeRowCheck 82 253 semiDP20Row53 semiDP20Row59 = true := by decide +kernel

/-- Check the recurrence update when prime 61 is included. -/
public theorem semi_dp20_check61 :
    weightedPrimeRowCheck 83 253 semiDP20Row59 semiDP20Row61 = true := by decide +kernel

/-- Check the recurrence update when prime 67 is included. -/
public theorem semi_dp20_check67 :
    weightedPrimeRowCheck 85 253 semiDP20Row61 semiDP20Row67 = true := by decide +kernel

/-- Check the recurrence update when prime 71 is included. -/
public theorem semi_dp20_check71 :
    weightedPrimeRowCheck 86 253 semiDP20Row67 semiDP20Row71 = true := by decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
