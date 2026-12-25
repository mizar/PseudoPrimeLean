/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries298
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries298
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 299 through 310 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 302 by updating the rows of state 298.
The check for blocks 299 through 302 verifies every proposed record. -/
def secondState302 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState298).nextPages)

/-- Propose the records at rotation 306 by updating the rows of state 302.
The check for blocks 303 through 306 verifies every proposed record. -/
def secondState306 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState302).nextPages)

/-- Propose the records at rotation 310 by updating the rows of state 306.
The check for blocks 307 through 310 verifies every proposed record. -/
def secondState310 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState306).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
