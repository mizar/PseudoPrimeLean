/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries58
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries58
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 59 through 70 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 62 by updating the rows of state 58.
The check for blocks 59 through 62 verifies every proposed record. -/
def secondState62 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState58).nextPages)

/-- Propose the records at rotation 66 by updating the rows of state 62.
The check for blocks 63 through 66 verifies every proposed record. -/
def secondState66 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState62).nextPages)

/-- Propose the records at rotation 70 by updating the rows of state 66.
The check for blocks 67 through 70 verifies every proposed record. -/
def secondState70 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState66).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
