/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries214
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries214
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 215 through 226 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 218 by updating the rows of state 214.
The check for blocks 215 through 218 verifies every proposed record. -/
def secondState218 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState214).nextPages)

/-- Propose the records at rotation 222 by updating the rows of state 218.
The check for blocks 219 through 222 verifies every proposed record. -/
def secondState222 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState218).nextPages)

/-- Propose the records at rotation 226 by updating the rows of state 222.
The check for blocks 223 through 226 verifies every proposed record. -/
def secondState226 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState222).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
