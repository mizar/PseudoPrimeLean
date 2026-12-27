/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianWitnessCutoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Common rational scale for the direct Gaussian comparison -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The common rational scale used by the direct middle and high witnesses. -/
@[expose]
public noncomputable def gaussianDirectScale : ℝ :=
  519674416 / 10 ^ 9

end PseudoPrime.PrimeTestBounds.MillerRabin
