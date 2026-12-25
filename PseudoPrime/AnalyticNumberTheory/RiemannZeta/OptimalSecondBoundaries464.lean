/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries454
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries454
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 455 through 464 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 458 by updating the rows of state 454.
The check for blocks 455 through 458 verifies every proposed record. -/
def secondState458 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState454).nextPages)

/-- Propose the records at rotation 462 by updating the rows of state 458.
The check for blocks 459 through 462 verifies every proposed record. -/
def secondState462 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState458).nextPages)

/-- Propose the records at rotation 464 by updating the rows of state 462.
The check for blocks 463 through 464 verifies every proposed record. -/
def secondState464 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[1] secondState462).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
