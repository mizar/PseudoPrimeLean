/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries226
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries226
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 227 through 238 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 230 by updating the rows of state 226.
The check for blocks 227 through 230 verifies every proposed record. -/
def secondState230 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState226).nextPages)

/-- Propose the records at rotation 234 by updating the rows of state 230.
The check for blocks 231 through 234 verifies every proposed record. -/
def secondState234 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState230).nextPages)

/-- Propose the records at rotation 238 by updating the rows of state 234.
The check for blocks 235 through 238 verifies every proposed record. -/
def secondState238 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState234).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
