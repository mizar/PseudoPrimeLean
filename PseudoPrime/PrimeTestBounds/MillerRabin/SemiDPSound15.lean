/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck15
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound14

/-! # Scale-ten recurrence soundness, block 15 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 383 agrees with the weighted recurrence. -/
public theorem semi_dp_sound383 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow383.getD h 0 =
      weightedPrimeCount id
        [60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56, 56,
          55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49,
          49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34,
          32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 60 253 _ semiDPRow379 semiDPRow383 semi_dp_check383 semi_dp_sound379 h
      hh

/-- The checked row at prime 389 agrees with the weighted recurrence. -/
public theorem semi_dp_sound389 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow389.getD h 0 =
      weightedPrimeCount id
        [60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56,
          56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50,
          49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35,
          34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 60 253 _ semiDPRow383 semiDPRow389 semi_dp_check389 semi_dp_sound383 h
      hh

/-- The certified prime family through 389 has 137485943 products at budget 238. -/
public theorem semi449_card_389_238 :
    (weightedPrimeFamily (semiLabels449 389).toFinset semiWeight449 238).card = 137485943 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 238 (semiLabels449 389)
      [60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56, 56,
        56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49,
        49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32,
        30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound389 238 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 397 agrees with the weighted recurrence. -/
public theorem semi_dp_sound397 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow397.getD h 0 =
      weightedPrimeCount id
        [60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56, 56,
          56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50,
          50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37,
          35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 60 253 _ semiDPRow389 semiDPRow397 semi_dp_check397 semi_dp_sound389 h
      hh

/-- The checked row at prime 401 agrees with the weighted recurrence. -/
public theorem semi_dp_sound401 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow401.getD h 0 =
      weightedPrimeCount id
        [60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56,
          56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51,
          50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38,
          37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 60 253 _ semiDPRow397 semiDPRow401 semi_dp_check401 semi_dp_sound397 h
      hh

/-- The certified prime family through 401 has 172381017 products at budget 241. -/
public theorem semi449_card_401_241 :
    (weightedPrimeFamily (semiLabels449 401).toFinset semiWeight449 241).card = 172381017 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 241 (semiLabels449 401)
      [60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57, 56,
        56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50,
        50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35,
        34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound401 241 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 409 agrees with the weighted recurrence. -/
public theorem semi_dp_sound409 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow409.getD h 0 =
      weightedPrimeCount id
        [61, 60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57,
          56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51,
          51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38,
          38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 61 253 _ semiDPRow401 semiDPRow409 semi_dp_check409 semi_dp_sound401 h
      hh

/-- The certified prime family through 409 has 198643690 products at budget 243. -/
public theorem semi449_card_409_243 :
    (weightedPrimeFamily (semiLabels449 409).toFinset semiWeight449 243).card = 198643690 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 243 (semiLabels449 409)
      [61, 60, 60, 60, 60, 60, 60, 60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57, 57, 57, 57,
        56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51,
        50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37,
        35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound409 243 (by decide)).symm.trans (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
