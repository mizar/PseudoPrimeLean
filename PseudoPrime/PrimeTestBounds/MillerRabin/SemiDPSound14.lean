/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck14
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound13

/-! # Scale-ten recurrence soundness, block 14 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 353 agrees with the weighted recurrence. -/
public theorem semi_dp_sound353 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow353.getD h 0 =
      weightedPrimeCount id
        [59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55,
          55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47,
          47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24,
          20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 59 253 _ semiDPRow349 semiDPRow353 semi_dp_check353 semi_dp_sound349 h
      hh

/-- The checked row at prime 359 agrees with the weighted recurrence. -/
public theorem semi_dp_sound359 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow359.getD h 0 =
      weightedPrimeCount id
        [59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55,
          55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47,
          47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26,
          24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 59 253 _ semiDPRow353 semiDPRow359 semi_dp_check359 semi_dp_sound353 h
      hh

/-- The certified prime family through 359 has 71411812 products at budget 229. -/
public theorem semi449_card_359_229 :
    (weightedPrimeFamily (semiLabels449 359).toFinset semiWeight449 229).card = 71411812 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 229 (semiLabels449 359)
      [59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55,
        55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47,
        47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20,
        17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound359 229 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 367 agrees with the weighted recurrence. -/
public theorem semi_dp_sound367 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow367.getD h 0 =
      weightedPrimeCount id
        [60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55,
          55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47,
          47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29,
          26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 60 253 _ semiDPRow359 semiDPRow367 semi_dp_check367 semi_dp_sound359 h
      hh

/-- The checked row at prime 373 agrees with the weighted recurrence. -/
public theorem semi_dp_sound373 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow373.getD h 0 =
      weightedPrimeCount id
        [60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55,
          55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48,
          47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30,
          29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 60 253 _ semiDPRow367 semiDPRow373 semi_dp_check373 semi_dp_sound367 h
      hh

/-- The certified prime family through 373 has 95055080 products at budget 233. -/
public theorem semi449_card_373_233 :
    (weightedPrimeFamily (semiLabels449 373).toFinset semiWeight449 233).card = 95055080 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 233 (semiLabels449 373)
      [60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55,
        55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47,
        47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26,
        24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound373 233 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 379 agrees with the weighted recurrence. -/
public theorem semi_dp_sound379 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow379.getD h 0 =
      weightedPrimeCount id
        [60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55,
          55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49,
          48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32,
          30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 60 253 _ semiDPRow373 semiDPRow379 semi_dp_check379 semi_dp_sound373 h
      hh

end PseudoPrime.PrimeTestBounds.MillerRabin
