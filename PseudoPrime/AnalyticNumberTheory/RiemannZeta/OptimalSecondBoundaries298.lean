/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries286
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries286
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 287 through 298 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 290 by updating the rows of state 286.
The check for blocks 287 through 290 verifies every proposed record. -/
def secondState290 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState286).nextPages)

/-- Propose the records at rotation 294 by updating the rows of state 290.
The check for blocks 291 through 294 verifies every proposed record. -/
def secondState294 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState290).nextPages)

/-- Propose the records at rotation 298 by updating the rows of state 294.
The check for blocks 295 through 298 verifies every proposed record. -/
def secondState298 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState294).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
