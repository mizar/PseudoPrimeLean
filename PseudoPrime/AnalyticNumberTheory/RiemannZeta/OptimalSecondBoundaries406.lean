/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries394
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries394
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 395 through 406 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 398 by updating the rows of state 394.
The check for blocks 395 through 398 verifies every proposed record. -/
def secondState398 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState394).nextPages)

/-- Propose the records at rotation 402 by updating the rows of state 398.
The check for blocks 399 through 402 verifies every proposed record. -/
def secondState402 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState398).nextPages)

/-- Propose the records at rotation 406 by updating the rows of state 402.
The check for blocks 403 through 406 verifies every proposed record. -/
def secondState406 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState402).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
