/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries202
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries202
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 203 through 214 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 206 by updating the rows of state 202.
The check for blocks 203 through 206 verifies every proposed record. -/
def secondState206 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState202).nextPages)

/-- Propose the records at rotation 210 by updating the rows of state 206.
The check for blocks 207 through 210 verifies every proposed record. -/
def secondState210 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState206).nextPages)

/-- Propose the records at rotation 214 by updating the rows of state 210.
The check for blocks 211 through 214 verifies every proposed record. -/
def secondState214 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState210).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
