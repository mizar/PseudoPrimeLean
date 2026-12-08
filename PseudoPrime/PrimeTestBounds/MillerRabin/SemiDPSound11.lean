/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck11
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound10

/-! # Scale-ten recurrence soundness, block 11 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 263 agrees with the weighted recurrence. -/
public theorem semi_dp_sound263 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow263.getD h 0 =
      weightedPrimeCount id
        [56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50,
          50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37,
          35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 56 253 _ semiDPRow257 semiDPRow263 semi_dp_check263 semi_dp_sound257 h
      hh

/-- The checked row at prime 269 agrees with the weighted recurrence. -/
public theorem semi_dp_sound269 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow269.getD h 0 =
      weightedPrimeCount id
        [56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51,
          50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38,
          37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 56 253 _ semiDPRow263 semiDPRow269 semi_dp_check269 semi_dp_sound263 h
      hh

/-- The checked row at prime 271 agrees with the weighted recurrence. -/
public theorem semi_dp_sound271 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow271.getD h 0 =
      weightedPrimeCount id
        [57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51,
          51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38,
          38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 57 253 _ semiDPRow269 semiDPRow271 semi_dp_check271 semi_dp_sound269 h
      hh

/-- The checked row at prime 277 agrees with the weighted recurrence. -/
public theorem semi_dp_sound277 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow277.getD h 0 =
      weightedPrimeCount id
        [57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51,
          51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39,
          38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 57 253 _ semiDPRow271 semiDPRow277 semi_dp_check277 semi_dp_sound271 h
      hh

/-- The checked row at prime 281 agrees with the weighted recurrence. -/
public theorem semi_dp_sound281 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow281.getD h 0 =
      weightedPrimeCount id
        [57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51,
          51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40,
          39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 57 253 _ semiDPRow277 semiDPRow281 semi_dp_check281 semi_dp_sound277 h
      hh

/-- The certified prime family through 281 has 11738474 products at budget 204. -/
public theorem semi449_card_281_204 :
    (weightedPrimeFamily (semiLabels449 281).toFinset semiWeight449 204).card = 11738474 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 204 (semiLabels449 281)
      [57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51,
        51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39,
        38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound281 204 (by decide)).symm.trans (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
