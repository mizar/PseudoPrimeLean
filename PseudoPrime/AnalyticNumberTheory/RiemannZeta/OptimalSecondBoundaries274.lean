/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries262
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries262
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 263 through 274 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 266 by updating the rows of state 262.
The check for blocks 263 through 266 verifies every proposed record. -/
def secondState266 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState262).nextPages)

/-- Propose the records at rotation 270 by updating the rows of state 266.
The check for blocks 267 through 270 verifies every proposed record. -/
def secondState270 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState266).nextPages)

/-- Propose the records at rotation 274 by updating the rows of state 270.
The check for blocks 271 through 274 verifies every proposed record. -/
def secondState274 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState270).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
