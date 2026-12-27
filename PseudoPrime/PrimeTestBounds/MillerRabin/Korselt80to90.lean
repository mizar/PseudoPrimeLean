/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.KorseltSearch
import PseudoPrime.PrimeTestBounds.MillerRabin.KorseltFastSearch

/-! # Uniform Korselt search for smallest factors from 80 to 89 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

set_option maxRecDepth 32768 in
-- The kernel checks the reordered search before transferring emptiness to the original range.
/-- No candidate has smallest factor between 80 and 89. -/
theorem korselt_candidates_80to90 : korseltCandidateRange 80 10 = [] := by
  apply korselt_range_empty_of_fast
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
