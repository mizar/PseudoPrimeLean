/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck4
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound3

/-! # Scale-ten recurrence soundness, block 4 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 73 agrees with the weighted recurrence. -/
public theorem semi_dp_sound73 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow73.getD h 0 =
      weightedPrimeCount id
        [43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact
    weightedPrimeRow_correct 43 253 _ semiDPRow71 semiDPRow73 semi_dp_check73 semi_dp_sound71 h hh

/-- The certified prime family through 73 has 14038 products at budget 116. -/
public theorem semi449_card_73_116 :
    (weightedPrimeFamily (semiLabels449 73).toFinset semiWeight449 116).card = 14038 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 116 (semiLabels449 73)
      [43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound73 116 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 79 agrees with the weighted recurrence. -/
public theorem semi_dp_sound79 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow79.getD h 0 =
      weightedPrimeCount id
        [44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 44 253 _ semiDPRow73 semiDPRow79 semi_dp_check79 semi_dp_sound73 h hh

/-- The certified prime family through 79 has 16725 products at budget 118. -/
public theorem semi449_card_79_118 :
    (weightedPrimeFamily (semiLabels449 79).toFinset semiWeight449 118).card = 16725 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 118 (semiLabels449 79)
      [44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound79 118 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 83 agrees with the weighted recurrence. -/
public theorem semi_dp_sound83 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow83.getD h 0 =
      weightedPrimeCount id
        [45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 45 253 _ semiDPRow79 semiDPRow83 semi_dp_check83 semi_dp_sound79 h hh

/-- The certified prime family through 83 has 22432 products at budget 122. -/
public theorem semi449_card_83_122 :
    (weightedPrimeFamily (semiLabels449 83).toFinset semiWeight449 122).card = 22432 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 122 (semiLabels449 83)
      [45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound83 122 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 89 agrees with the weighted recurrence. -/
public theorem semi_dp_sound89 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow89.getD h 0 =
      weightedPrimeCount id
        [45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11,
          7]
        h := by
  exact
    weightedPrimeRow_correct 45 253 _ semiDPRow83 semiDPRow89 semi_dp_check89 semi_dp_sound83 h hh

/-- The checked row at prime 97 agrees with the weighted recurrence. -/
public theorem semi_dp_sound97 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow97.getD h 0 =
      weightedPrimeCount id
        [46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17,
          11, 7]
        h := by
  exact
    weightedPrimeRow_correct 46 253 _ semiDPRow89 semiDPRow97 semi_dp_check97 semi_dp_sound89 h hh

end PseudoPrime.PrimeTestBounds.MillerRabin
