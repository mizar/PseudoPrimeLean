/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries430
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries430
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 431 through 442 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 434 by updating the rows of state 430.
The check for blocks 431 through 434 verifies every proposed record. -/
def secondState434 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState430).nextPages)

/-- Propose the records at rotation 438 by updating the rows of state 434.
The check for blocks 435 through 438 verifies every proposed record. -/
def secondState438 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState434).nextPages)

/-- Propose the records at rotation 442 by updating the rows of state 438.
The check for blocks 439 through 442 verifies every proposed record. -/
def secondState442 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState438).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
