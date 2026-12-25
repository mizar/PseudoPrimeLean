/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries442
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries442
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Second grid boundary records for rotations 443 through 454 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 446 by updating the rows of state 442.
The check for blocks 443 through 446 verifies every proposed record. -/
def secondState446 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState442).nextPages)

/-- Propose the records at rotation 450 by updating the rows of state 446.
The check for blocks 447 through 450 verifies every proposed record. -/
def secondState450 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState446).nextPages)

/-- Propose the records at rotation 454 by updating the rows of state 450.
The check for blocks 451 through 454 verifies every proposed record. -/
def secondState454 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] secondState450).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
