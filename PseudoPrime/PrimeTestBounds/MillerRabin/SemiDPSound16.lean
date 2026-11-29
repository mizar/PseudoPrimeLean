/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck16
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound15

/-! # Scale-ten recurrence soundness, block 16 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 419 agrees with the weighted recurrence. -/
public theorem semi_dp_sound419 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow419.getD h 0 =
      weightedPrimeCount id
        [61, 61, 60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57,
          57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51,
          51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39,
          38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 61 253 _ semiDPRow409 semiDPRow419 semi_dp_check419 semi_dp_sound409 h
      hh

/-- The checked row at prime 421 agrees with the weighted recurrence. -/
public theorem semi_dp_sound421 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow421.getD h 0 =
      weightedPrimeCount id
        [61, 61, 61, 60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57,
          57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51,
          51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40,
          39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 61 253 _ semiDPRow419 semiDPRow421 semi_dp_check421 semi_dp_sound419 h
      hh

/-- The certified prime family through 421 has 263800797 products at budget 247. -/
public theorem semi449_card_421_247 :
    (weightedPrimeFamily (semiLabels449 421).toFinset semiWeight449 247).card = 263800797 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 247 (semiLabels449 421)
      [61, 61, 61, 60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57,
        57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51,
        51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38,
        38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound421 247 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 431 agrees with the weighted recurrence. -/
public theorem semi_dp_sound431 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow431.getD h 0 =
      weightedPrimeCount id
        [61, 61, 61, 61, 60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57,
          57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52,
          51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41,
          40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 61 253 _ semiDPRow421 semiDPRow431 semi_dp_check431 semi_dp_sound421 h
      hh

/-- The checked row at prime 433 agrees with the weighted recurrence. -/
public theorem semi_dp_sound433 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow433.getD h 0 =
      weightedPrimeCount id
        [61, 61, 61, 61, 61, 60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57,
          57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52,
          52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42,
          41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 61 253 _ semiDPRow431 semiDPRow433 semi_dp_check433 semi_dp_sound431 h
      hh

/-- The certified prime family through 433 has 310643193 products at budget 249. -/
public theorem semi449_card_433_249 :
    (weightedPrimeFamily (semiLabels449 433).toFinset semiWeight449 249).card = 310643193 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 249 (semiLabels449 433)
      [61, 61, 61, 61, 61, 60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57,
        57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52,
        51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40,
        39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound433 249 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 439 agrees with the weighted recurrence. -/
public theorem semi_dp_sound439 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow439.getD h 0 =
      weightedPrimeCount id
        [61, 61, 61, 61, 61, 61, 60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58,
          57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52,
          52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43,
          42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 61 253 _ semiDPRow433 semiDPRow439 semi_dp_check439 semi_dp_sound433 h
      hh

/-- The certified prime family through 439 has 337101785 products at budget 250. -/
public theorem semi449_card_439_250 :
    (weightedPrimeFamily (semiLabels449 439).toFinset semiWeight449 250).card = 337101785 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 250 (semiLabels449 439)
      [61, 61, 61, 61, 61, 61, 60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58,
        57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52,
        52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41,
        40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound439 250 (by decide)).symm.trans (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
