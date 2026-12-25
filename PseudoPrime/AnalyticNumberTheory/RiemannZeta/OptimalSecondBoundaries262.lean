/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries250
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries250
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 251 through 262 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 254 by updating the rows of state 250.
The check for blocks 251 through 254 verifies every proposed record. -/
def secondState254 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState250).nextPages)

/-- Propose the records at rotation 258 by updating the rows of state 254.
The check for blocks 255 through 258 verifies every proposed record. -/
def secondState258 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState254).nextPages)

/-- Propose the records at rotation 262 by updating the rows of state 258.
The check for blocks 259 through 262 verifies every proposed record. -/
def secondState262 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState258).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
