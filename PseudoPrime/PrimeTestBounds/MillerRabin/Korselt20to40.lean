/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.KorseltSearch
import PseudoPrime.PrimeTestBounds.MillerRabin.KorseltFastSearch

/-! # Uniform Korselt search for smallest factors from 20 to 39 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

set_option maxRecDepth 32768 in
-- The kernel checks the reordered search before transferring emptiness to the original range.
/-- There are no candidates whose smallest factor is between 20 and 39.
The reordered check tests each middle prime before the quotient parameters. -/
theorem korselt_candidates_20to40 : korseltCandidateRange 20 20 = [] := by
  apply korselt_range_empty_of_fast
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
