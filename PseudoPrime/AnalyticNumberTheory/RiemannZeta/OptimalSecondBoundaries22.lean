/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries10
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries10
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 11 through 22 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 14 by updating the rows of state 10.
The check for blocks 11 through 14 verifies every proposed record. -/
def secondState14 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState10).nextPages)

/-- Propose the records at rotation 18 by updating the rows of state 14.
The check for blocks 15 through 18 verifies every proposed record. -/
def secondState18 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState14).nextPages)

/-- Propose the records at rotation 22 by updating the rows of state 18.
The check for blocks 19 through 22 verifies every proposed record. -/
def secondState22 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState18).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
