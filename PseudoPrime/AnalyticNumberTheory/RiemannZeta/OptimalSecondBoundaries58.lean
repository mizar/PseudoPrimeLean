/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries46
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries46
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 47 through 58 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 50 by updating the rows of state 46.
The check for blocks 47 through 50 verifies every proposed record. -/
def secondState50 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState46).nextPages)

/-- Propose the records at rotation 54 by updating the rows of state 50.
The check for blocks 51 through 54 verifies every proposed record. -/
def secondState54 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState50).nextPages)

/-- Propose the records at rotation 58 by updating the rows of state 54.
The check for blocks 55 through 58 verifies every proposed record. -/
def secondState58 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState54).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
