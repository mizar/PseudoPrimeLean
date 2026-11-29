/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck10
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound9

/-! # Scale-ten recurrence soundness, block 10 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 233 agrees with the weighted recurrence. -/
public theorem semi_dp_sound233 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow233.getD h 0 =
      weightedPrimeCount id
        [55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47,
          47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29,
          26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 55 253 _ semiDPRow229 semiDPRow233 semi_dp_check233 semi_dp_sound229 h
      hh

/-- The checked row at prime 239 agrees with the weighted recurrence. -/
public theorem semi_dp_sound239 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow239.getD h 0 =
      weightedPrimeCount id
        [55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48,
          47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30,
          29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 55 253 _ semiDPRow233 semiDPRow239 semi_dp_check239 semi_dp_sound233 h
      hh

/-- The checked row at prime 241 agrees with the weighted recurrence. -/
public theorem semi_dp_sound241 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow241.getD h 0 =
      weightedPrimeCount id
        [55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49,
          48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32,
          30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 55 253 _ semiDPRow239 semiDPRow241 semi_dp_check241 semi_dp_sound239 h
      hh

/-- The checked row at prime 251 agrees with the weighted recurrence. -/
public theorem semi_dp_sound251 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow251.getD h 0 =
      weightedPrimeCount id
        [56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49,
          49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34,
          32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 56 253 _ semiDPRow241 semiDPRow251 semi_dp_check251 semi_dp_sound241 h
      hh

/-- The certified prime family through 251 has 6152768 products at budget 196. -/
public theorem semi449_card_251_196 :
    (weightedPrimeFamily (semiLabels449 251).toFinset semiWeight449 196).card = 6152768 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 196 (semiLabels449 251)
      [56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49,
        49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32,
        30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound251 196 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 257 agrees with the weighted recurrence. -/
public theorem semi_dp_sound257 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow257.getD h 0 =
      weightedPrimeCount id
        [56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50,
          49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35,
          34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 56 253 _ semiDPRow251 semiDPRow257 semi_dp_check257 semi_dp_sound251 h
      hh

end PseudoPrime.PrimeTestBounds.MillerRabin
