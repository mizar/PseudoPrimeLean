/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries274
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries274
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 275 through 286 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 278 by updating the rows of state 274.
The check for blocks 275 through 278 verifies every proposed record. -/
def secondState278 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState274).nextPages)

/-- Propose the records at rotation 282 by updating the rows of state 278.
The check for blocks 279 through 282 verifies every proposed record. -/
def secondState282 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState278).nextPages)

/-- Propose the records at rotation 286 by updating the rows of state 282.
The check for blocks 283 through 286 verifies every proposed record. -/
def secondState286 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState282).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
