/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck3
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound2

/-! # Scale-ten recurrence soundness, block 3 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 53 agrees with the weighted recurrence. -/
public theorem semi_dp_sound53 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow53.getD h 0 = weightedPrimeCount id
      [40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11,
        7] h := by
  exact weightedPrimeRow_correct 40 253 _ semiDPRow47 semiDPRow53
    semi_dp_check53 semi_dp_sound47 h hh

/-- The checked row at prime 59 agrees with the weighted recurrence. -/
public theorem semi_dp_sound59 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow59.getD h 0 = weightedPrimeCount id
      [41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17,
        11, 7] h := by
  exact weightedPrimeRow_correct 41 253 _ semiDPRow53 semiDPRow59
    semi_dp_check59 semi_dp_sound53 h hh

/-- The checked row at prime 61 agrees with the weighted recurrence. -/
public theorem semi_dp_sound61 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow61.getD h 0 = weightedPrimeCount id
      [42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20,
        17, 11, 7] h := by
  exact weightedPrimeRow_correct 42 253 _ semiDPRow59 semiDPRow61
    semi_dp_check61 semi_dp_sound59 h hh

/-- The certified prime family through 61 has 6862 products at budget 107. -/
public theorem semi449_card_61_107 :
    (weightedPrimeFamily (semiLabels449 61).toFinset semiWeight449 107).card = 6862 := by
  rw [← weightedPrimeCount_reverse_eq_card semiWeight449 107 (semiLabels449 61)
    [42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20,
      17, 11, 7] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)]
  exact (semi_dp_sound61 107 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 67 agrees with the weighted recurrence. -/
public theorem semi_dp_sound67 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow67.getD h 0 = weightedPrimeCount id
      [43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24,
        20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 43 253 _ semiDPRow61 semiDPRow67
    semi_dp_check67 semi_dp_sound61 h hh

/-- The certified prime family through 67 has 8705 products at budget 110. -/
public theorem semi449_card_67_110 :
    (weightedPrimeFamily (semiLabels449 67).toFinset semiWeight449 110).card = 8705 := by
  rw [← weightedPrimeCount_reverse_eq_card semiWeight449 110 (semiLabels449 67)
    [43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24,
      20, 17, 11, 7] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)]
  exact (semi_dp_sound67 110 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 71 agrees with the weighted recurrence. -/
public theorem semi_dp_sound71 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow71.getD h 0 = weightedPrimeCount id
      [43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26,
        24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 43 253 _ semiDPRow67 semiDPRow71
    semi_dp_check71 semi_dp_sound67 h hh

/-- The certified prime family through 71 has 10397 products at budget 112. -/
public theorem semi449_card_71_112 :
    (weightedPrimeFamily (semiLabels449 71).toFinset semiWeight449 112).card = 10397 := by
  rw [← weightedPrimeCount_reverse_eq_card semiWeight449 112 (semiLabels449 71)
    [43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26,
      24, 20, 17, 11, 7] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)]
  exact (semi_dp_sound71 112 (by decide)).symm.trans (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
