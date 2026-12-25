/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries130
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries130
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 131 through 142 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 134 by updating the rows of state 130.
The check for blocks 131 through 134 verifies every proposed record. -/
def secondState134 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState130).nextPages)

/-- Propose the records at rotation 138 by updating the rows of state 134.
The check for blocks 135 through 138 verifies every proposed record. -/
def secondState138 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState134).nextPages)

/-- Propose the records at rotation 142 by updating the rows of state 138.
The check for blocks 139 through 142 verifies every proposed record. -/
def secondState142 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState138).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
