/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries346
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries346
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 347 through 358 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 350 by updating the rows of state 346.
The check for blocks 347 through 350 verifies every proposed record. -/
def secondState350 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState346).nextPages)

/-- Propose the records at rotation 354 by updating the rows of state 350.
The check for blocks 351 through 354 verifies every proposed record. -/
def secondState354 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState350).nextPages)

/-- Propose the records at rotation 358 by updating the rows of state 354.
The check for blocks 355 through 358 verifies every proposed record. -/
def secondState358 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState354).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
