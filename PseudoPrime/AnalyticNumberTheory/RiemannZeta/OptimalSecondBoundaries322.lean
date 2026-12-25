/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries310
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries310
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 311 through 322 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 314 by updating the rows of state 310.
The check for blocks 311 through 314 verifies every proposed record. -/
def secondState314 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState310).nextPages)

/-- Propose the records at rotation 318 by updating the rows of state 314.
The check for blocks 315 through 318 verifies every proposed record. -/
def secondState318 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState314).nextPages)

/-- Propose the records at rotation 322 by updating the rows of state 318.
The check for blocks 319 through 322 verifies every proposed record. -/
def secondState322 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState318).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
