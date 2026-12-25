/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries178
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries178
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 179 through 190 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 182 by updating the rows of state 178.
The check for blocks 179 through 182 verifies every proposed record. -/
def secondState182 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState178).nextPages)

/-- Propose the records at rotation 186 by updating the rows of state 182.
The check for blocks 183 through 186 verifies every proposed record. -/
def secondState186 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState182).nextPages)

/-- Propose the records at rotation 190 by updating the rows of state 186.
The check for blocks 187 through 190 verifies every proposed record. -/
def secondState190 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState186).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
