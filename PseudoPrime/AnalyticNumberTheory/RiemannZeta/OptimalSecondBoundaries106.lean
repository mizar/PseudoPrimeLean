/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries94
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries94
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 95 through 106 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 98 by updating the rows of state 94.
The check for blocks 95 through 98 verifies every proposed record. -/
def secondState98 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState94).nextPages)

/-- Propose the records at rotation 102 by updating the rows of state 98.
The check for blocks 99 through 102 verifies every proposed record. -/
def secondState102 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState98).nextPages)

/-- Propose the records at rotation 106 by updating the rows of state 102.
The check for blocks 103 through 106 verifies every proposed record. -/
def secondState106 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState102).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
