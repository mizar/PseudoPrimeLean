/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Check1
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply20
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Sound0

/-! # Scale-twenty recurrence soundness, block 1 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 13 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound13 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row13.getD h 0 = weightedPrimeCount id [52, 48, 39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 52 253 _ semiDP20Row11 semiDP20Row13 semi_dp20_check13
      semi_dp20_sound11 h hh

/-- The checked row at prime 17 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound17 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row17.getD h 0 = weightedPrimeCount id [57, 52, 48, 39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 57 253 _ semiDP20Row13 semiDP20Row17 semi_dp20_check17
      semi_dp20_sound13 h hh

/-- The checked row at prime 19 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound19 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row19.getD h 0 = weightedPrimeCount id [59, 57, 52, 48, 39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 59 253 _ semiDP20Row17 semiDP20Row19 semi_dp20_check19
      semi_dp20_sound17 h hh

/-- The checked row at prime 23 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound23 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row23.getD h 0 = weightedPrimeCount id [63, 59, 57, 52, 48, 39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 63 253 _ semiDP20Row19 semiDP20Row23 semi_dp20_check23
      semi_dp20_sound19 h hh

/-- The checked row at prime 29 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound29 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row29.getD h 0 = weightedPrimeCount id [68, 63, 59, 57, 52, 48, 39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 68 253 _ semiDP20Row23 semiDP20Row29 semi_dp20_check29
      semi_dp20_sound23 h hh

end PseudoPrime.PrimeTestBounds.MillerRabin
