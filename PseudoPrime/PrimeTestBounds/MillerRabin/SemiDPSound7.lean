/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck7
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound6

/-! # Scale-ten recurrence soundness, block 7 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 151 agrees with the weighted recurrence. -/
public theorem semi_dp_sound151 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow151.getD h 0 =
      weightedPrimeCount id
        [51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38,
          38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 51 253 _ semiDPRow149 semiDPRow151 semi_dp_check151 semi_dp_sound149 h
      hh

/-- The certified prime family through 151 has 325532 products at budget 157. -/
public theorem semi449_card_151_157 :
    (weightedPrimeFamily (semiLabels449 151).toFinset semiWeight449 157).card = 325532 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 157 (semiLabels449 151)
      [51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38,
        38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound151 157 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 157 agrees with the weighted recurrence. -/
public theorem semi_dp_sound157 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow157.getD h 0 =
      weightedPrimeCount id
        [51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39,
          38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 51 253 _ semiDPRow151 semiDPRow157 semi_dp_check157 semi_dp_sound151 h
      hh

/-- The certified prime family through 157 has 404850 products at budget 160. -/
public theorem semi449_card_157_160 :
    (weightedPrimeFamily (semiLabels449 157).toFinset semiWeight449 160).card = 404850 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 160 (semiLabels449 157)
      [51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39,
        38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound157 160 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 163 agrees with the weighted recurrence. -/
public theorem semi_dp_sound163 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow163.getD h 0 =
      weightedPrimeCount id
        [51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40,
          39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 51 253 _ semiDPRow157 semiDPRow163 semi_dp_check163 semi_dp_sound157 h
      hh

/-- The certified prime family through 163 has 474046 products at budget 162. -/
public theorem semi449_card_163_162 :
    (weightedPrimeFamily (semiLabels449 163).toFinset semiWeight449 162).card = 474046 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 162 (semiLabels449 163)
      [51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40,
        39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound163 162 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 167 agrees with the weighted recurrence. -/
public theorem semi_dp_sound167 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow167.getD h 0 =
      weightedPrimeCount id
        [52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41,
          40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 52 253 _ semiDPRow163 semiDPRow167 semi_dp_check167 semi_dp_sound163 h
      hh

/-- The checked row at prime 173 agrees with the weighted recurrence. -/
public theorem semi_dp_sound173 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow173.getD h 0 =
      weightedPrimeCount id
        [52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42,
          41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 52 253 _ semiDPRow167 semiDPRow173 semi_dp_check173 semi_dp_sound167 h
      hh

end PseudoPrime.PrimeTestBounds.MillerRabin
