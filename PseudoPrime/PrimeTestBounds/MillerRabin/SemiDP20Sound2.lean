/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Check2
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply20
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Sound1

/-! # Scale-twenty recurrence soundness, block 2 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 31 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound31 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row31.getD h 0 =
      weightedPrimeCount id [69, 68, 63, 59, 57, 52, 48, 39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 69 253 _ semiDP20Row29 semiDP20Row31 semi_dp20_check31
      semi_dp20_sound29 h hh

/-- The checked row at prime 37 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound37 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row37.getD h 0 =
      weightedPrimeCount id [73, 69, 68, 63, 59, 57, 52, 48, 39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 73 253 _ semiDP20Row31 semiDP20Row37 semi_dp20_check37
      semi_dp20_sound31 h hh

/-- The checked row at prime 41 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound41 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row41.getD h 0 =
      weightedPrimeCount id [75, 73, 69, 68, 63, 59, 57, 52, 48, 39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 75 253 _ semiDP20Row37 semiDP20Row41 semi_dp20_check41
      semi_dp20_sound37 h hh

/-- The checked row at prime 43 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound43 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row43.getD h 0 =
      weightedPrimeCount id [76, 75, 73, 69, 68, 63, 59, 57, 52, 48, 39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 76 253 _ semiDP20Row41 semiDP20Row43 semi_dp20_check43
      semi_dp20_sound41 h hh

/-- The checked row at prime 47 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound47 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row47.getD h 0 =
      weightedPrimeCount id [78, 76, 75, 73, 69, 68, 63, 59, 57, 52, 48, 39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 78 253 _ semiDP20Row43 semiDP20Row47 semi_dp20_check47
      semi_dp20_sound43 h hh

end PseudoPrime.PrimeTestBounds.MillerRabin
