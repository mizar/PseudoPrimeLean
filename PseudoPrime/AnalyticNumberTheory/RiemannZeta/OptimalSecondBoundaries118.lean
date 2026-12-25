/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries106
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries106
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 107 through 118 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 110 by updating the rows of state 106.
The check for blocks 107 through 110 verifies every proposed record. -/
def secondState110 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState106).nextPages)

/-- Propose the records at rotation 114 by updating the rows of state 110.
The check for blocks 111 through 114 verifies every proposed record. -/
def secondState114 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState110).nextPages)

/-- Propose the records at rotation 118 by updating the rows of state 114.
The check for blocks 115 through 118 verifies every proposed record. -/
def secondState118 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState114).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
