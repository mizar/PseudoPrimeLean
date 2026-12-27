/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerAggregate
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerPrefix

/-! # Unconditional finite Euler-prefix upper certificate -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The prime support has no repetitions, since it is a filtered range.
This permits transfer between list sums and finite-set sums. -/
theorem centerPrimes50000_nodup : centerPrimes50000.Nodup := by
  rw [centerPrimes50000_eq]
  exact (List.nodup_range' 1).filter _

/-- Kernel checking certifies distinctness of the 84 higher-power pairs.
Together with exact support this justifies their finite-set sum. -/
theorem centerHigherPowers_nodup : centerHigherPowers.Nodup := by decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
