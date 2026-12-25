/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries34
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries34
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 35 through 46 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 38 by updating the rows of state 34.
The check for blocks 35 through 38 verifies every proposed record. -/
def secondState38 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState34).nextPages)

/-- Propose the records at rotation 42 by updating the rows of state 38.
The check for blocks 39 through 42 verifies every proposed record. -/
def secondState42 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState38).nextPages)

/-- Propose the records at rotation 46 by updating the rows of state 42.
The check for blocks 43 through 46 verifies every proposed record. -/
def secondState46 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState42).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
