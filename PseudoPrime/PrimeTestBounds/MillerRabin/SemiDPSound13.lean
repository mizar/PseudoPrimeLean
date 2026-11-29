/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck13
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound12

/-! # Scale-ten recurrence soundness, block 13 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 317 agrees with the weighted recurrence. -/
public theorem semi_dp_sound317 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow317.getD h 0 =
      weightedPrimeCount id
        [58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53,
          53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44,
          43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 58 253 _ semiDPRow313 semiDPRow317 semi_dp_check317 semi_dp_sound313 h
      hh

/-- The certified prime family through 317 has 33879718 products at budget 219. -/
public theorem semi449_card_317_219 :
    (weightedPrimeFamily (semiLabels449 317).toFinset semiWeight449 219).card = 33879718 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 219 (semiLabels449 317)
      [58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53,
        53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43,
        43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound317 219 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 331 agrees with the weighted recurrence. -/
public theorem semi_dp_sound331 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow331.getD h 0 =
      weightedPrimeCount id
        [59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53,
          53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45,
          44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 59 253 _ semiDPRow317 semiDPRow331 semi_dp_check331 semi_dp_sound317 h
      hh

/-- The checked row at prime 337 agrees with the weighted recurrence. -/
public theorem semi_dp_sound337 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow337.getD h 0 =
      weightedPrimeCount id
        [59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53,
          53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45,
          45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 59 253 _ semiDPRow331 semiDPRow337 semi_dp_check337 semi_dp_sound331 h
      hh

/-- The checked row at prime 347 agrees with the weighted recurrence. -/
public theorem semi_dp_sound347 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow347.getD h 0 =
      weightedPrimeCount id
        [59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54,
          53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46,
          45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17,
          11, 7]
        h := by
  exact
    weightedPrimeRow_correct 59 253 _ semiDPRow337 semiDPRow347 semi_dp_check347 semi_dp_sound337 h
      hh

/-- The certified prime family through 347 has 49176451 products at budget 224. -/
public theorem semi449_card_347_224 :
    (weightedPrimeFamily (semiLabels449 347).toFinset semiWeight449 224).card = 49176451 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 224 (semiLabels449 347)
      [59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54,
        53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45,
        45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound347 224 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 349 agrees with the weighted recurrence. -/
public theorem semi_dp_sound349 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow349.getD h 0 =
      weightedPrimeCount id
        [59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55,
          54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47,
          46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20,
          17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 59 253 _ semiDPRow347 semiDPRow349 semi_dp_check349 semi_dp_sound347 h
      hh

end PseudoPrime.PrimeTestBounds.MillerRabin
