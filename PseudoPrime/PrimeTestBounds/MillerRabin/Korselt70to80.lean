/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.KorseltSearch
import PseudoPrime.PrimeTestBounds.MillerRabin.KorseltFastSearch

/-! # Uniform Korselt search for smallest factors from 70 to 79 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

set_option maxRecDepth 32768 in
-- The kernel checks the reordered search before transferring emptiness to the original range.
/-- No candidate has smallest factor between 70 and 79. -/
theorem korselt_candidates_70to80 : korseltCandidateRange 70 10 = [] := by
  apply korselt_range_empty_of_fast
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
