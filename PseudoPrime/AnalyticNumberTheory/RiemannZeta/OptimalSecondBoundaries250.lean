/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries238
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries238
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 239 through 250 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 242 by updating the rows of state 238.
The check for blocks 239 through 242 verifies every proposed record. -/
def secondState242 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState238).nextPages)

/-- Propose the records at rotation 246 by updating the rows of state 242.
The check for blocks 243 through 246 verifies every proposed record. -/
def secondState246 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState242).nextPages)

/-- Propose the records at rotation 250 by updating the rows of state 246.
The check for blocks 247 through 250 verifies every proposed record. -/
def secondState250 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState246).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
