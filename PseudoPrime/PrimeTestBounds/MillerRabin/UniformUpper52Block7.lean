/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFineUpperCertificate

/-! # Principal upper rows at cutoff 52 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper rows for cutoff 52, part 8. -/
def uniformUpper52Block7 : List UniformFineUpperRow :=
  [⟨52, 701, 4, 2601263, 2601266, 25632, 25636, 26476404, 1025963322, 1⟩,
    ⟨52, 709, 4, 2612610, 2612613, 13377, 13382, 26627053, 1013466871, 1⟩,
    ⟨52, 719, 4, 2626616, 2626619, (-1749), 0, 26814175, 998252498, 0⟩,
    ⟨52, 727, 4, 2637681, 2637684, (-13699), 0, 26962937, 986394374, 0⟩]

/-- The logarithm, exponential, and square-root endpoints in this block are valid. -/
theorem uniform_upper52_check7 : uniformUpper52Block7.all UniformFineUpperRow.check = true := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
