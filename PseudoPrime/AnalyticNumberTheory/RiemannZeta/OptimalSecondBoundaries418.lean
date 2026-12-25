/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries406
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries406
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 407 through 418 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 410 by updating the rows of state 406.
The check for blocks 407 through 410 verifies every proposed record. -/
def secondState410 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState406).nextPages)

/-- Propose the records at rotation 414 by updating the rows of state 410.
The check for blocks 411 through 414 verifies every proposed record. -/
def secondState414 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState410).nextPages)

/-- Propose the records at rotation 418 by updating the rows of state 414.
The check for blocks 415 through 418 verifies every proposed record. -/
def secondState418 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState414).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
