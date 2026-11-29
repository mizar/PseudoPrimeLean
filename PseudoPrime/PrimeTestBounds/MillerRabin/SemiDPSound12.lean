/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck12
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound11

/-! # Scale-ten recurrence soundness, block 12 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 283 agrees with the weighted recurrence. -/
public theorem semi_dp_sound283 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow283.getD h 0 =
      weightedPrimeCount id
        [57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52,
          51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41,
          40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 57 253 _ semiDPRow281 semiDPRow283 semi_dp_check283 semi_dp_sound281 h
      hh

/-- The checked row at prime 293 agrees with the weighted recurrence. -/
public theorem semi_dp_sound293 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow293.getD h 0 =
      weightedPrimeCount id
        [57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52,
          52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42,
          41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 57 253 _ semiDPRow283 semiDPRow293 semi_dp_check293 semi_dp_sound283 h
      hh

/-- The certified prime family through 293 has 20086085 products at budget 212. -/
public theorem semi449_card_293_212 :
    (weightedPrimeFamily (semiLabels449 293).toFinset semiWeight449 212).card = 20086085 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 212 (semiLabels449 293)
      [57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52,
        52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41,
        40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound293 212 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 307 agrees with the weighted recurrence. -/
public theorem semi_dp_sound307 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow307.getD h 0 =
      weightedPrimeCount id
        [58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52,
          52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43,
          42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 58 253 _ semiDPRow293 semiDPRow307 semi_dp_check307 semi_dp_sound293 h
      hh

/-- The checked row at prime 311 agrees with the weighted recurrence. -/
public theorem semi_dp_sound311 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow311.getD h 0 =
      weightedPrimeCount id
        [58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52,
          52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43,
          43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 58 253 _ semiDPRow307 semiDPRow311 semi_dp_check311 semi_dp_sound307 h
      hh

/-- The checked row at prime 313 agrees with the weighted recurrence. -/
public theorem semi_dp_sound313 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow313.getD h 0 =
      weightedPrimeCount id
        [58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53,
          52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43,
          43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 58 253 _ semiDPRow311 semiDPRow313 semi_dp_check313 semi_dp_sound311 h
      hh

end PseudoPrime.PrimeTestBounds.MillerRabin
