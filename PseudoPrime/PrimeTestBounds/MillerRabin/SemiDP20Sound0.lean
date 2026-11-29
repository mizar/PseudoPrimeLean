/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDP20Check0
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply20

/-! # Scale-twenty recurrence soundness, block 0 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The empty row agrees with the empty weight list. -/
private theorem semi_dp20_sound0 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row0.getD h 0 = weightedPrimeCount id [] h := by
  exact weightedPrimeTableCheck_sound 253 [] semiDP20Row0 [] (by decide +kernel) h hh

/-- The checked row at prime 2 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound2 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row2.getD h 0 = weightedPrimeCount id [14] h := by
  exact
    weightedPrimeRow_correct 14 253 _ semiDP20Row0 semiDP20Row2 semi_dp20_check2 semi_dp20_sound0 h
      hh

/-- The checked row at prime 3 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound3 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row3.getD h 0 = weightedPrimeCount id [22, 14] h := by
  exact
    weightedPrimeRow_correct 22 253 _ semiDP20Row2 semiDP20Row3 semi_dp20_check3 semi_dp20_sound2 h
      hh

/-- The checked row at prime 5 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound5 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row5.getD h 0 = weightedPrimeCount id [33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 33 253 _ semiDP20Row3 semiDP20Row5 semi_dp20_check5 semi_dp20_sound3 h
      hh

/-- The checked row at prime 7 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound7 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row7.getD h 0 = weightedPrimeCount id [39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 39 253 _ semiDP20Row5 semiDP20Row7 semi_dp20_check7 semi_dp20_sound5 h
      hh

/-- The checked row at prime 11 agrees with the weighted recurrence. -/
public theorem semi_dp20_sound11 (h : ℕ) (hh : h ≤ 253) :
    semiDP20Row11.getD h 0 = weightedPrimeCount id [48, 39, 33, 22, 14] h := by
  exact
    weightedPrimeRow_correct 48 253 _ semiDP20Row7 semiDP20Row11 semi_dp20_check11 semi_dp20_sound7
      h hh

end PseudoPrime.PrimeTestBounds.MillerRabin
