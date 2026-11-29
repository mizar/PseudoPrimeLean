/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Check3
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply20
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Sound2

/-! # Scale-twenty recurrence soundness, block 3 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 53 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound53 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row53.getD h 0 =
      weightedPrimeCount id [80, 78, 76, 75, 73, 69, 68, 63, 59, 57, 52, 48, 39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 80 253 _ semiDP20Row47 semiDP20Row53 semi_dp20_check53
      semi_dp20_sound47 h hh

/-- The checked row at prime 59 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound59 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row59.getD h 0 =
      weightedPrimeCount id [82, 80, 78, 76, 75, 73, 69, 68, 63, 59, 57, 52, 48, 39, 33, 22, 14]
        h := by
  exact
    weightedPrimeRow_correct 82 253 _ semiDP20Row53 semiDP20Row59 semi_dp20_check59
      semi_dp20_sound53 h hh

/-- The checked row at prime 61 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound61 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row61.getD h 0 =
      weightedPrimeCount id [83, 82, 80, 78, 76, 75, 73, 69, 68, 63, 59, 57, 52, 48, 39, 33, 22, 14]
        h := by
  exact
    weightedPrimeRow_correct 83 253 _ semiDP20Row59 semiDP20Row61 semi_dp20_check61
      semi_dp20_sound59 h hh

/-- The checked row at prime 67 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound67 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row67.getD h 0 =
      weightedPrimeCount id
        [85, 83, 82, 80, 78, 76, 75, 73, 69, 68, 63, 59, 57, 52, 48, 39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 85 253 _ semiDP20Row61 semiDP20Row67 semi_dp20_check67
      semi_dp20_sound61 h hh

/-- The checked row at prime 71 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound71 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row71.getD h 0 =
      weightedPrimeCount id
        [86, 85, 83, 82, 80, 78, 76, 75, 73, 69, 68, 63, 59, 57, 52, 48, 39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 86 253 _ semiDP20Row67 semiDP20Row71 semi_dp20_check71
      semi_dp20_sound67 h hh

end PseudoPrime.PrimeTestBounds.MillerRabin
