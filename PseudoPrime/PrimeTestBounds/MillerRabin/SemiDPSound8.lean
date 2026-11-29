/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck8
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound7

/-! # Scale-ten recurrence soundness, block 8 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 179 agrees with the weighted recurrence. -/
public theorem semi_dp_sound179 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow179.getD h 0 =
      weightedPrimeCount id
        [52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43,
          42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 52 253 _ semiDPRow173 semiDPRow179 semi_dp_check179 semi_dp_sound173 h
      hh

/-- The checked row at prime 181 agrees with the weighted recurrence. -/
public theorem semi_dp_sound181 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow181.getD h 0 =
      weightedPrimeCount id
        [52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43,
          43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 52 253 _ semiDPRow179 semiDPRow181 semi_dp_check181 semi_dp_sound179 h
      hh

/-- The certified prime family through 181 has 997591 products at budget 172. -/
public theorem semi449_card_181_172 :
    (weightedPrimeFamily (semiLabels449 181).toFinset semiWeight449 172).card = 997591 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 172 (semiLabels449 181)
      [52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43,
        43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound181 172 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 191 agrees with the weighted recurrence. -/
public theorem semi_dp_sound191 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow191.getD h 0 =
      weightedPrimeCount id
        [53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43,
          43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 53 253 _ semiDPRow181 semiDPRow191 semi_dp_check191 semi_dp_sound181 h
      hh

/-- The checked row at prime 193 agrees with the weighted recurrence. -/
public theorem semi_dp_sound193 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow193.getD h 0 =
      weightedPrimeCount id
        [53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44,
          43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 53 253 _ semiDPRow191 semiDPRow193 semi_dp_check193 semi_dp_sound191 h
      hh

/-- The checked row at prime 197 agrees with the weighted recurrence. -/
public theorem semi_dp_sound197 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow197.getD h 0 =
      weightedPrimeCount id
        [53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45,
          44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 53 253 _ semiDPRow193 semiDPRow197 semi_dp_check197 semi_dp_sound193 h
      hh

end PseudoPrime.PrimeTestBounds.MillerRabin
