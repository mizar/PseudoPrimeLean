/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGainSlice
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGainSlice

/-! # Restrict the initial score to the covered part of the odd sieve -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For a row `a` and cutoff `n`, count the proper powers by their base and
use just the first `(n - 999) / 2` odd slots. The initial comparisons use
these contributions before updating the score at larger cutoffs. -/
def prefixGain (a : ShortRow) (n : ℕ) : ℤ :=
  ((∑ p ∈ directSmall, if 0 < p ∧ p ≤ n then (directRecord p 1).gain a else 0) +
      liveSum (fun i ↦ (directRecord (1001 + 2 * i) 1).gain a) 17 0 (gainMask 0 n)) +
    ∑ x ∈ directPowers, if 0 < x.2 ∧ x.2 ≤ n then (directRecord x.2 x.1).gain a else 0

/-- The initial gain equals the restricted sum for every row and cutoff.
The slot identity drops all odd bases beyond the cutoff, while both finite
tables keep their original base tests. -/
theorem direct_gain_prefix (a : ShortRow) (n : ℕ) : directGain a 0 n = prefixGain a n := by
  rw [directGain, directPairs, directPrimeSum, gain_slots, prefixGain]

end PseudoPrime.PrimeTestBounds.MillerRabin
