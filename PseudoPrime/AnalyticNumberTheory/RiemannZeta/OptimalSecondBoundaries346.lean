/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries334
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries334
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 335 through 346 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 338 by updating the rows of state 334.
The check for blocks 335 through 338 verifies every proposed record. -/
def secondState338 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState334).nextPages)

/-- Propose the records at rotation 342 by updating the rows of state 338.
The check for blocks 339 through 342 verifies every proposed record. -/
def secondState342 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState338).nextPages)

/-- Propose the records at rotation 346 by updating the rows of state 342.
The check for blocks 343 through 346 verifies every proposed record. -/
def secondState346 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState342).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
