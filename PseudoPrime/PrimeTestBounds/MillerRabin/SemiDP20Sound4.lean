/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Check4
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply20
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Sound3

/-! # Scale-twenty recurrence soundness, block 4 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 73 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound73 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row73.getD h 0 =
      weightedPrimeCount id
        [86, 86, 85, 83, 82, 80, 78, 76, 75, 73, 69, 68, 63, 59, 57, 52, 48, 39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 86 253 _ semiDP20Row71 semiDP20Row73 semi_dp20_check73
      semi_dp20_sound71 h hh

/-- The checked row at prime 79 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound79 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row79.getD h 0 =
      weightedPrimeCount id
        [88, 86, 86, 85, 83, 82, 80, 78, 76, 75, 73, 69, 68, 63, 59, 57, 52, 48, 39, 33, 22, 14]
        h := by
  exact
    weightedPrimeRow_correct 88 253 _ semiDP20Row73 semiDP20Row79 semi_dp20_check79
      semi_dp20_sound73 h hh

/-- The checked row at prime 83 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound83 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row83.getD h 0 =
      weightedPrimeCount id
        [89, 88, 86, 86, 85, 83, 82, 80, 78, 76, 75, 73, 69, 68, 63, 59, 57, 52, 48, 39, 33, 22, 14]
        h := by
  exact
    weightedPrimeRow_correct 89 253 _ semiDP20Row79 semiDP20Row83 semi_dp20_check83
      semi_dp20_sound79 h hh

/-- The checked row at prime 89 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound89 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row89.getD h 0 =
      weightedPrimeCount id
        [90, 89, 88, 86, 86, 85, 83, 82, 80, 78, 76, 75, 73, 69, 68, 63, 59, 57, 52, 48, 39, 33, 22,
          14]
        h := by
  exact
    weightedPrimeRow_correct 90 253 _ semiDP20Row83 semiDP20Row89 semi_dp20_check89
      semi_dp20_sound83 h hh

/-- The certified prime family through 89 has 32580 products at budget 253. -/
public theorem semi20_card_89_253 :
    (weightedPrimeFamily (semiLabels20 89).toFinset semiWeight20 253).card = 32580 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight20 253 (semiLabels20 89)
      [90, 89, 88, 86, 86, 85, 83, 82, 80, 78, 76, 75, 73, 69, 68, 63, 59, 57, 52, 48, 39, 33, 22,
        14]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp20_sound89 253 (by decide)).symm.trans (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
