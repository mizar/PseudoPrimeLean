/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck17
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound16

/-! # Scale-ten recurrence soundness, block 17 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 443 agrees with the weighted recurrence. -/
public theorem semi_dp_sound443 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow443.getD h 0 =
      weightedPrimeCount id
        [61, 61, 61, 61, 61, 61, 61, 60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58,
          58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52,
          52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43,
          43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 61 253 _ semiDPRow439 semiDPRow443 semi_dp_check443 semi_dp_sound439 h
      hh

/-- The certified prime family through 443 has 365818346 products at budget 251. -/
public theorem semi449_card_443_251 :
    (weightedPrimeFamily (semiLabels449 443).toFinset semiWeight449 251).card = 365818346 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 251 (semiLabels449 443)
      [61, 61, 61, 61, 61, 61, 61, 60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58,
        58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52,
        52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42,
        41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound443 251 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 449 agrees with the weighted recurrence. -/
public theorem semi_dp_sound449 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow449.getD h 0 =
      weightedPrimeCount id
        [62, 61, 61, 61, 61, 61, 61, 61, 60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58,
          58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53,
          52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43,
          43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 62 253 _ semiDPRow443 semiDPRow449 semi_dp_check449 semi_dp_sound443 h
      hh

/-- The certified prime family through 449 has 421092599 products at budget 253. -/
public theorem semi449_card_449_253 :
    (weightedPrimeFamily (semiLabels449 449).toFinset semiWeight449 253).card = 421092599 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 253 (semiLabels449 449)
      [62, 61, 61, 61, 61, 61, 61, 61, 60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58,
        58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52,
        52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43,
        42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound449 253 (by decide)).symm.trans (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
