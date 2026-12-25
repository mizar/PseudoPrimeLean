/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries166
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries166
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 167 through 178 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 170 by updating the rows of state 166.
The check for blocks 167 through 170 verifies every proposed record. -/
def secondState170 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState166).nextPages)

/-- Propose the records at rotation 174 by updating the rows of state 170.
The check for blocks 171 through 174 verifies every proposed record. -/
def secondState174 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState170).nextPages)

/-- Propose the records at rotation 178 by updating the rows of state 174.
The check for blocks 175 through 178 verifies every proposed record. -/
def secondState178 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState174).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
