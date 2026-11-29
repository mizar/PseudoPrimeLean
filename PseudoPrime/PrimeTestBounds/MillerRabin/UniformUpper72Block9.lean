/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFineUpperCertificate

/-! # Principal upper rows at cutoff 72 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper rows for cutoff 72, part 10. -/
def uniformUpper72Block9 : List UniformFineUpperRow :=
  [⟨72, 977, 4, 2607819, 2607822, 18552, 18556, 31256999, 1018725156, 1⟩,
    ⟨72, 983, 4, 2613942, 2613945, 11939, 11943, 31352830, 1012010552, 1⟩,
    ⟨72, 991, 4, 2622047, 2622050, 3186, 3190, 31480152, 1003191080, 1⟩,
    ⟨72, 997, 4, 2628083, 2628086, (-3333), 0, 31575306, 996672517, 0⟩]

/-- The logarithm, exponential, and square-root endpoints in this block are valid. -/
theorem uniform_upper72_check9 : uniformUpper72Block9.all UniformFineUpperRow.check = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
