/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFineUpperCertificate

/-! # Principal upper rows at cutoff 82 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper rows for cutoff 82, part 11. -/
def uniformUpper82Block10 : List UniformFineUpperRow :=
  [⟨82, 1103, 4, 2599068, 2599071, 28003, 28007, 33211443, 1028398768, 1⟩,
    ⟨82, 1109, 4, 2604493, 2604496, 22144, 22148, 33301651, 1022390997, 1⟩,
    ⟨82, 1117, 4, 2611681, 2611684, 14381, 14385, 33421549, 1014484902, 1⟩,
    ⟨82, 1123, 4, 2617038, 2617041, 8595, 8599, 33511192, 1008632042, 1⟩,
    ⟨82, 1129, 4, 2622367, 2622370, 2840, 2844, 33600595, 1002844035, 1⟩]

/-- The logarithm, exponential, and square-root endpoints in this block are valid. -/
theorem uniform_upper82_check10 : uniformUpper82Block10.all UniformFineUpperRow.check = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
