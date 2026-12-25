/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries370
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries370
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 371 through 382 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 374 by updating the rows of state 370.
The check for blocks 371 through 374 verifies every proposed record. -/
def secondState374 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState370).nextPages)

/-- Propose the records at rotation 378 by updating the rows of state 374.
The check for blocks 375 through 378 verifies every proposed record. -/
def secondState378 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState374).nextPages)

/-- Propose the records at rotation 382 by updating the rows of state 378.
The check for blocks 379 through 382 verifies every proposed record. -/
def secondState382 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState378).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
