/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck5
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound4

/-! # Scale-ten recurrence soundness, block 5 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 101 agrees with the weighted recurrence. -/
public theorem semi_dp_sound101 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow101.getD h 0 =
      weightedPrimeCount id
        [47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20,
          17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 47 253 _ semiDPRow97 semiDPRow101 semi_dp_check101 semi_dp_sound97 h hh

/-- The certified prime family through 101 has 42082 products at budget 130. -/
public theorem semi449_card_101_130 :
    (weightedPrimeFamily (semiLabels449 101).toFinset semiWeight449 130).card = 42082 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 130 (semiLabels449 101)
      [47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20,
        17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound101 130 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 103 agrees with the weighted recurrence. -/
public theorem semi_dp_sound103 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow103.getD h 0 =
      weightedPrimeCount id
        [47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24,
          20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 47 253 _ semiDPRow101 semiDPRow103 semi_dp_check103 semi_dp_sound101 h
      hh

/-- The checked row at prime 107 agrees with the weighted recurrence. -/
public theorem semi_dp_sound107 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow107.getD h 0 =
      weightedPrimeCount id
        [47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26,
          24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 47 253 _ semiDPRow103 semiDPRow107 semi_dp_check107 semi_dp_sound103 h
      hh

/-- The certified prime family through 107 has 58704 products at budget 134. -/
public theorem semi449_card_107_134 :
    (weightedPrimeFamily (semiLabels449 107).toFinset semiWeight449 134).card = 58704 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 134 (semiLabels449 107)
      [47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26,
        24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound107 134 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 109 agrees with the weighted recurrence. -/
public theorem semi_dp_sound109 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow109.getD h 0 =
      weightedPrimeCount id
        [47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29,
          26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 47 253 _ semiDPRow107 semiDPRow109 semi_dp_check109 semi_dp_sound107 h
      hh

/-- The certified prime family through 109 has 69376 products at budget 136. -/
public theorem semi449_card_109_136 :
    (weightedPrimeFamily (semiLabels449 109).toFinset semiWeight449 136).card = 69376 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 136 (semiLabels449 109)
      [47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29,
        26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound109 136 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 113 agrees with the weighted recurrence. -/
public theorem semi_dp_sound113 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow113.getD h 0 =
      weightedPrimeCount id
        [48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30,
          29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 48 253 _ semiDPRow109 semiDPRow113 semi_dp_check113 semi_dp_sound109 h
      hh

/-- The certified prime family through 113 has 110778 products at budget 143. -/
public theorem semi449_card_113_143 :
    (weightedPrimeFamily (semiLabels449 113).toFinset semiWeight449 143).card = 110778 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 143 (semiLabels449 113)
      [48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30,
        29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound113 143 (by decide)).symm.trans (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
