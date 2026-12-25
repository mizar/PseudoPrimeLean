/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries118
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries118
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 119 through 130 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 122 by updating the rows of state 118.
The check for blocks 119 through 122 verifies every proposed record. -/
def secondState122 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState118).nextPages)

/-- Propose the records at rotation 126 by updating the rows of state 122.
The check for blocks 123 through 126 verifies every proposed record. -/
def secondState126 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState122).nextPages)

/-- Propose the records at rotation 130 by updating the rows of state 126.
The check for blocks 127 through 130 verifies every proposed record. -/
def secondState130 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState126).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
