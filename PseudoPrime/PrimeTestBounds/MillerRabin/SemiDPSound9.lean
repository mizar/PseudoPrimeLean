/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck9
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound8

/-! # Scale-ten recurrence soundness, block 9 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 199 agrees with the weighted recurrence. -/
public theorem semi_dp_sound199 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow199.getD h 0 =
      weightedPrimeCount id
        [53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45,
          45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 53 253 _ semiDPRow197 semiDPRow199 semi_dp_check199 semi_dp_sound197 h
      hh

/-- The certified prime family through 199 has 1738522 products at budget 179. -/
public theorem semi449_card_199_179 :
    (weightedPrimeFamily (semiLabels449 199).toFinset semiWeight449 179).card = 1738522 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 179 (semiLabels449 199)
      [53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45,
        45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound199 179 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 211 agrees with the weighted recurrence. -/
public theorem semi_dp_sound211 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow211.getD h 0 =
      weightedPrimeCount id
        [54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46,
          45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17,
          11, 7]
        h := by
  exact
    weightedPrimeRow_correct 54 253 _ semiDPRow199 semiDPRow211 semi_dp_check211 semi_dp_sound199 h
      hh

/-- The checked row at prime 223 agrees with the weighted recurrence. -/
public theorem semi_dp_sound223 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow223.getD h 0 =
      weightedPrimeCount id
        [55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47,
          46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20,
          17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 55 253 _ semiDPRow211 semiDPRow223 semi_dp_check223 semi_dp_sound211 h
      hh

/-- The checked row at prime 227 agrees with the weighted recurrence. -/
public theorem semi_dp_sound227 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow227.getD h 0 =
      weightedPrimeCount id
        [55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47,
          47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24,
          20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 55 253 _ semiDPRow223 semiDPRow227 semi_dp_check227 semi_dp_sound223 h
      hh

/-- The certified prime family through 227 has 2904198 products at budget 186. -/
public theorem semi449_card_227_186 :
    (weightedPrimeFamily (semiLabels449 227).toFinset semiWeight449 186).card = 2904198 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 186 (semiLabels449 227)
      [55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47,
        47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20,
        17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound227 186 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 229 agrees with the weighted recurrence. -/
public theorem semi_dp_sound229 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow229.getD h 0 =
      weightedPrimeCount id
        [55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47,
          47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26,
          24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 55 253 _ semiDPRow227 semiDPRow229 semi_dp_check229 semi_dp_sound227 h
      hh

end PseudoPrime.PrimeTestBounds.MillerRabin
