/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPCheck2
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound1

/-! # Scale-ten recurrence soundness, block 2 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked row at prime 31 agrees with the weighted recurrence. -/
public theorem semi_dp_sound31 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow31.getD h 0 = weightedPrimeCount id
      [35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 35 253 _ semiDPRow29 semiDPRow31
    semi_dp_check31 semi_dp_sound29 h hh

/-- The checked row at prime 37 agrees with the weighted recurrence. -/
public theorem semi_dp_sound37 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow37.getD h 0 = weightedPrimeCount id
      [37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 37 253 _ semiDPRow31 semiDPRow37
    semi_dp_check37 semi_dp_sound31 h hh

/-- The checked row at prime 41 agrees with the weighted recurrence. -/
public theorem semi_dp_sound41 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow41.getD h 0 = weightedPrimeCount id
      [38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 38 253 _ semiDPRow37 semiDPRow41
    semi_dp_check41 semi_dp_sound37 h hh

/-- The checked row at prime 43 agrees with the weighted recurrence. -/
public theorem semi_dp_sound43 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow43.getD h 0 = weightedPrimeCount id
      [38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 38 253 _ semiDPRow41 semiDPRow43
    semi_dp_check43 semi_dp_sound41 h hh

/-- The checked row at prime 47 agrees with the weighted recurrence. -/
public theorem semi_dp_sound47 (h : ℕ) (hh : h ≤ 253) :
    semiDPRow47.getD h 0 = weightedPrimeCount id
      [39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 39 253 _ semiDPRow43 semiDPRow47
    semi_dp_check47 semi_dp_sound43 h hh

end PseudoPrime.PrimeTestBounds.MillerRabin
