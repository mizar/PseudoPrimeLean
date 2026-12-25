/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries142
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries142
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 143 through 154 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 146 by updating the rows of state 142.
The check for blocks 143 through 146 verifies every proposed record. -/
def secondState146 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState142).nextPages)

/-- Propose the records at rotation 150 by updating the rows of state 146.
The check for blocks 147 through 150 verifies every proposed record. -/
def secondState150 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState146).nextPages)

/-- Propose the records at rotation 154 by updating the rows of state 150.
The check for blocks 151 through 154 verifies every proposed record. -/
def secondState154 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState150).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
