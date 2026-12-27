/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Monotonicity of the integrated ψ envelope main-term margin -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The Lee–Nosal logarithmic ψ envelope `L * (L - log L) / (8π)`.
It is the comparison target for the normalized integrated envelope. -/
@[expose]
noncomputable def leeNosalPsiLog (L : ℝ) : ℝ :=
  L * (L - Real.log L) / (8 * Real.pi)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
