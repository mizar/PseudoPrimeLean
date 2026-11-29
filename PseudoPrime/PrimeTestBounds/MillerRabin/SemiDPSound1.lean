/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck1
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound0

/-! # Scale-ten recurrence soundness, block 1 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 13 agrees with the weighted recurrence. -/
public theorem semi_dp_sound13 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow13.getD h 0 = weightedPrimeCount id
      [26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 26 253 _ semiDPRow11 semiDPRow13
    semi_dp_check13 semi_dp_sound11 h hh

/-- The checked row at prime 17 agrees with the weighted recurrence. -/
public theorem semi_dp_sound17 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow17.getD h 0 = weightedPrimeCount id
      [29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 29 253 _ semiDPRow13 semiDPRow17
    semi_dp_check17 semi_dp_sound13 h hh

/-- The checked row at prime 19 agrees with the weighted recurrence. -/
public theorem semi_dp_sound19 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow19.getD h 0 = weightedPrimeCount id
      [30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 30 253 _ semiDPRow17 semiDPRow19
    semi_dp_check19 semi_dp_sound17 h hh

/-- The checked row at prime 23 agrees with the weighted recurrence. -/
public theorem semi_dp_sound23 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow23.getD h 0 = weightedPrimeCount id
      [32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 32 253 _ semiDPRow19 semiDPRow23
    semi_dp_check23 semi_dp_sound19 h hh

/-- The checked row at prime 29 agrees with the weighted recurrence. -/
public theorem semi_dp_sound29 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow29.getD h 0 = weightedPrimeCount id
      [34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 34 253 _ semiDPRow23 semiDPRow29
    semi_dp_check29 semi_dp_sound23 h hh

end PseudoPrime.PrimeTestBounds.MillerRabin
