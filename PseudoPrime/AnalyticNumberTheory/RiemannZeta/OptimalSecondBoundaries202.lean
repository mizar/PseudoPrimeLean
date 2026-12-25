/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries190
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries190
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 191 through 202 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 194 by updating the rows of state 190.
The check for blocks 191 through 194 verifies every proposed record. -/
def secondState194 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState190).nextPages)

/-- Propose the records at rotation 198 by updating the rows of state 194.
The check for blocks 195 through 198 verifies every proposed record. -/
def secondState198 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState194).nextPages)

/-- Propose the records at rotation 202 by updating the rows of state 198.
The check for blocks 199 through 202 verifies every proposed record. -/
def secondState202 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState198).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
