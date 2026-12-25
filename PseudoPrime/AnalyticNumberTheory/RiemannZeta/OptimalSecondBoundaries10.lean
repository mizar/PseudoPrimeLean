/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondState
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 1 through 10 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 4 by updating the rows of state 0.
The check for blocks 1 through 4 verifies every proposed record. -/
def secondState4 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState0).nextPages)

/-- Propose the records at rotation 8 by updating the rows of state 4.
The check for blocks 5 through 8 verifies every proposed record. -/
def secondState8 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState4).nextPages)

/-- Propose the records at rotation 10 by updating the rows of state 8.
The check for blocks 9 through 10 verifies every proposed record. -/
def secondState10 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[1] secondState8).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
