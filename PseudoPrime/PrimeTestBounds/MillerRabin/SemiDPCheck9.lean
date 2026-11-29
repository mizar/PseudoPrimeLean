/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData9
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPData8

/-! # Scale-ten recurrence checks, block 9 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the recurrence update when prime 199 is included. -/
public theorem semi_dp_check199 :
    weightedPrimeRowCheck 53 253 semiDPRow197 semiDPRow199 = true := by
  decide +kernel

/-- Check the recurrence update when prime 211 is included. -/
public theorem semi_dp_check211 :
    weightedPrimeRowCheck 54 253 semiDPRow199 semiDPRow211 = true := by
  decide +kernel

/-- Check the recurrence update when prime 223 is included. -/
public theorem semi_dp_check223 :
    weightedPrimeRowCheck 55 253 semiDPRow211 semiDPRow223 = true := by
  decide +kernel

/-- Check the recurrence update when prime 227 is included. -/
public theorem semi_dp_check227 :
    weightedPrimeRowCheck 55 253 semiDPRow223 semiDPRow227 = true := by
  decide +kernel

/-- Check the recurrence update when prime 229 is included. -/
public theorem semi_dp_check229 :
    weightedPrimeRowCheck 55 253 semiDPRow227 semiDPRow229 = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
