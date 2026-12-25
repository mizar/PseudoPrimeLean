/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries154
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries154
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 155 through 166 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 158 by updating the rows of state 154.
The check for blocks 155 through 158 verifies every proposed record. -/
def secondState158 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState154).nextPages)

/-- Propose the records at rotation 162 by updating the rows of state 158.
The check for blocks 159 through 162 verifies every proposed record. -/
def secondState162 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState158).nextPages)

/-- Propose the records at rotation 166 by updating the rows of state 162.
The check for blocks 163 through 166 verifies every proposed record. -/
def secondState166 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState162).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
