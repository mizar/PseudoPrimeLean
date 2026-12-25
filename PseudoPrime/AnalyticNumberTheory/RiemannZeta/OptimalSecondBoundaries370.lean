/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries358
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries358
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 359 through 370 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 362 by updating the rows of state 358.
The check for blocks 359 through 362 verifies every proposed record. -/
def secondState362 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState358).nextPages)

/-- Propose the records at rotation 366 by updating the rows of state 362.
The check for blocks 363 through 366 verifies every proposed record. -/
def secondState366 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState362).nextPages)

/-- Propose the records at rotation 370 by updating the rows of state 366.
The check for blocks 367 through 370 verifies every proposed record. -/
def secondState370 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState366).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
