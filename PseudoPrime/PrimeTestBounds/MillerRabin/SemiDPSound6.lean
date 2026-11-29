/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck6
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound5

/-! # Scale-ten recurrence soundness, block 6 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 127 agrees with the weighted recurrence. -/
public theorem semi_dp_sound127 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow127.getD h 0 =
      weightedPrimeCount id
        [49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32,
          30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 49 253 _ semiDPRow113 semiDPRow127 semi_dp_check127 semi_dp_sound113 h
      hh

/-- The certified prime family through 127 has 130217 products at budget 145. -/
public theorem semi449_card_127_145 :
    (weightedPrimeFamily (semiLabels449 127).toFinset semiWeight449 145).card = 130217 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 145 (semiLabels449 127)
      [49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32,
        30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound127 145 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 131 agrees with the weighted recurrence. -/
public theorem semi_dp_sound131 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow131.getD h 0 =
      weightedPrimeCount id
        [49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34,
          32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 49 253 _ semiDPRow127 semiDPRow131 semi_dp_check131 semi_dp_sound127 h
      hh

/-- The certified prime family through 131 has 162643 products at budget 148. -/
public theorem semi449_card_131_148 :
    (weightedPrimeFamily (semiLabels449 131).toFinset semiWeight449 148).card = 162643 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 148 (semiLabels449 131)
      [49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34,
        32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound131 148 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 137 agrees with the weighted recurrence. -/
public theorem semi_dp_sound137 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow137.getD h 0 =
      weightedPrimeCount id
        [50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35,
          34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 50 253 _ semiDPRow131 semiDPRow137 semi_dp_check137 semi_dp_sound131 h
      hh

/-- The checked row at prime 139 agrees with the weighted recurrence. -/
public theorem semi_dp_sound139 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow139.getD h 0 =
      weightedPrimeCount id
        [50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37,
          35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 50 253 _ semiDPRow137 semiDPRow139 semi_dp_check139 semi_dp_sound137 h
      hh

/-- The certified prime family through 139 has 252465 products at budget 154. -/
public theorem semi449_card_139_154 :
    (weightedPrimeFamily (semiLabels449 139).toFinset semiWeight449 154).card = 252465 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 154 (semiLabels449 139)
      [50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37,
        35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound139 154 (by decide)).symm.trans (by decide +kernel)

/-- The checked row at prime 149 agrees with the weighted recurrence. -/
public theorem semi_dp_sound149 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow149.getD h 0 =
      weightedPrimeCount id
        [51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38,
          37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
        h := by
  exact
    weightedPrimeRow_correct 51 253 _ semiDPRow139 semiDPRow149 semi_dp_check149 semi_dp_sound139 h
      hh

end PseudoPrime.PrimeTestBounds.MillerRabin
