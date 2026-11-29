/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck0
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449

/-! # Scale-ten recurrence soundness, block 0 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The empty row agrees with the empty weight list. -/
private theorem semi_dp_sound0 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow0.getD h 0 = weightedPrimeCount id [] h := by
  exact weightedPrimeTableCheck_sound 253 [] semiDPRow0 [] (by decide +kernel) h hh

/-- The checked row at prime 2 agrees with the weighted recurrence. -/
public theorem semi_dp_sound2 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow2.getD h 0 = weightedPrimeCount id
      [7] h := by
  exact weightedPrimeRow_correct 7 253 _ semiDPRow0 semiDPRow2
    semi_dp_check2 semi_dp_sound0 h hh

/-- The checked row at prime 3 agrees with the weighted recurrence. -/
public theorem semi_dp_sound3 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow3.getD h 0 = weightedPrimeCount id
      [11, 7] h := by
  exact weightedPrimeRow_correct 11 253 _ semiDPRow2 semiDPRow3
    semi_dp_check3 semi_dp_sound2 h hh

/-- The checked row at prime 5 agrees with the weighted recurrence. -/
public theorem semi_dp_sound5 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow5.getD h 0 = weightedPrimeCount id
      [17, 11, 7] h := by
  exact weightedPrimeRow_correct 17 253 _ semiDPRow3 semiDPRow5
    semi_dp_check5 semi_dp_sound3 h hh

/-- The checked row at prime 7 agrees with the weighted recurrence. -/
public theorem semi_dp_sound7 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow7.getD h 0 = weightedPrimeCount id
      [20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 20 253 _ semiDPRow5 semiDPRow7
    semi_dp_check7 semi_dp_sound5 h hh

/-- The checked row at prime 11 agrees with the weighted recurrence. -/
public theorem semi_dp_sound11 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow11.getD h 0 = weightedPrimeCount id
      [24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 24 253 _ semiDPRow7 semiDPRow11
    semi_dp_check11 semi_dp_sound7 h hh

end PseudoPrime.PrimeTestBounds.MillerRabin
