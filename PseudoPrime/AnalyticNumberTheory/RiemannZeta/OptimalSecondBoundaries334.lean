/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries322
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries322
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 323 through 334 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 326 by updating the rows of state 322.
The check for blocks 323 through 326 verifies every proposed record. -/
def secondState326 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState322).nextPages)

/-- Propose the records at rotation 330 by updating the rows of state 326.
The check for blocks 327 through 330 verifies every proposed record. -/
def secondState330 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState326).nextPages)

/-- Propose the records at rotation 334 by updating the rows of state 330.
The check for blocks 331 through 334 verifies every proposed record. -/
def secondState334 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState330).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
