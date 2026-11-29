/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Data2
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Data1

/-! # Scale-twenty recurrence checks, block 2 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 31 is included. -/
public theorem semi_dp20_check31 :
    weightedPrimeRowCheck 69 253 semiDP20Row29 semiDP20Row31 = true := by decide +kernel

/-- Check the recurrence update when prime 37 is included. -/
public theorem semi_dp20_check37 :
    weightedPrimeRowCheck 73 253 semiDP20Row31 semiDP20Row37 = true := by decide +kernel

/-- Check the recurrence update when prime 41 is included. -/
public theorem semi_dp20_check41 :
    weightedPrimeRowCheck 75 253 semiDP20Row37 semiDP20Row41 = true := by decide +kernel

/-- Check the recurrence update when prime 43 is included. -/
public theorem semi_dp20_check43 :
    weightedPrimeRowCheck 76 253 semiDP20Row41 semiDP20Row43 = true := by decide +kernel

/-- Check the recurrence update when prime 47 is included. -/
public theorem semi_dp20_check47 :
    weightedPrimeRowCheck 78 253 semiDP20Row43 semiDP20Row47 = true := by decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
