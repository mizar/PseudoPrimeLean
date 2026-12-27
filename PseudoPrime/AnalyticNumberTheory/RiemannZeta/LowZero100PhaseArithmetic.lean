/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Rat.Defs

/-! # Rational phase evaluator for low-zero endpoints -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A rational approximation to pi used only as an input to the finite phase evaluator.
Its difference from pi is bounded separately by an internal analytic theorem. -/
def endpointPi : ℚ :=
  3141592653589793 / 10 ^ 15

/-- Select a nearby power of two for the logarithmic Taylor series of the phase argument.
The three branches cover all endpoint arguments from 14 to 100. -/
def endpointPhaseScale (q : ℚ) : ℕ :=
  if q ≤ 4 then 2 else if q ≤ 8 then 3 else 4

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
