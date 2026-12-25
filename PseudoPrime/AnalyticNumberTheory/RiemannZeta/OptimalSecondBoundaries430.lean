/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries418
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries418
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 419 through 430 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 422 by updating the rows of state 418.
The check for blocks 419 through 422 verifies every proposed record. -/
def secondState422 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState418).nextPages)

/-- Propose the records at rotation 426 by updating the rows of state 422.
The check for blocks 423 through 426 verifies every proposed record. -/
def secondState426 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState422).nextPages)

/-- Propose the records at rotation 430 by updating the rows of state 426.
The check for blocks 427 through 430 verifies every proposed record. -/
def secondState430 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState426).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
