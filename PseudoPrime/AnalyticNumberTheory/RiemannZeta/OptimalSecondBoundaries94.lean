/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries82
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries82
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 83 through 94 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 86 by updating the rows of state 82.
The check for blocks 83 through 86 verifies every proposed record. -/
def secondState86 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState82).nextPages)

/-- Propose the records at rotation 90 by updating the rows of state 86.
The check for blocks 87 through 90 verifies every proposed record. -/
def secondState90 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState86).nextPages)

/-- Propose the records at rotation 94 by updating the rows of state 90.
The check for blocks 91 through 94 verifies every proposed record. -/
def secondState94 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState90).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
