/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries382
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries382
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 383 through 394 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 386 by updating the rows of state 382.
The check for blocks 383 through 386 verifies every proposed record. -/
def secondState386 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState382).nextPages)

/-- Propose the records at rotation 390 by updating the rows of state 386.
The check for blocks 387 through 390 verifies every proposed record. -/
def secondState390 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState386).nextPages)

/-- Propose the records at rotation 394 by updating the rows of state 390.
The check for blocks 391 through 394 verifies every proposed record. -/
def secondState394 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState390).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
