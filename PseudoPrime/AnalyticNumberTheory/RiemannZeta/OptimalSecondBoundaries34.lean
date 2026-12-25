/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries22
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries22
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 23 through 34 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 26 by updating the rows of state 22.
The check for blocks 23 through 26 verifies every proposed record. -/
def secondState26 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState22).nextPages)

/-- Propose the records at rotation 30 by updating the rows of state 26.
The check for blocks 27 through 30 verifies every proposed record. -/
def secondState30 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState26).nextPages)

/-- Propose the records at rotation 34 by updating the rows of state 30.
The check for blocks 31 through 34 verifies every proposed record. -/
def secondState34 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState30).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
