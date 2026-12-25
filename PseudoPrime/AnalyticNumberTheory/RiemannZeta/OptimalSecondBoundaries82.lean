/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries70
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries70
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 71 through 82 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 74 by updating the rows of state 70.
The check for blocks 71 through 74 verifies every proposed record. -/
def secondState74 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState70).nextPages)

/-- Propose the records at rotation 78 by updating the rows of state 74.
The check for blocks 75 through 78 verifies every proposed record. -/
def secondState78 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState74).nextPages)

/-- Propose the records at rotation 82 by updating the rows of state 78.
The check for blocks 79 through 82 verifies every proposed record. -/
def secondState82 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState78).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
