/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries61
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries61
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Third grid boundary records for rotations 62 through 121 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 66 by updating the rows of state 61.
The check for blocks 62 through 66 verifies every proposed record. -/
def thirdState66 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState61).nextPages)

/-- Propose the records at rotation 71 by updating the rows of state 66.
The check for blocks 67 through 71 verifies every proposed record. -/
def thirdState71 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState66).nextPages)

/-- Propose the records at rotation 76 by updating the rows of state 71.
The check for blocks 72 through 76 verifies every proposed record. -/
def thirdState76 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState71).nextPages)

/-- Propose the records at rotation 81 by updating the rows of state 76.
The check for blocks 77 through 81 verifies every proposed record. -/
def thirdState81 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState76).nextPages)

/-- Propose the records at rotation 86 by updating the rows of state 81.
The check for blocks 82 through 86 verifies every proposed record. -/
def thirdState86 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState81).nextPages)

/-- Propose the records at rotation 91 by updating the rows of state 86.
The check for blocks 87 through 91 verifies every proposed record. -/
def thirdState91 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState86).nextPages)

/-- Propose the records at rotation 96 by updating the rows of state 91.
The check for blocks 92 through 96 verifies every proposed record. -/
def thirdState96 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState91).nextPages)

/-- Propose the records at rotation 101 by updating the rows of state 96.
The check for blocks 97 through 101 verifies every proposed record. -/
def thirdState101 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState96).nextPages)

/-- Propose the records at rotation 106 by updating the rows of state 101.
The check for blocks 102 through 106 verifies every proposed record. -/
def thirdState106 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState101).nextPages)

/-- Propose the records at rotation 111 by updating the rows of state 106.
The check for blocks 107 through 111 verifies every proposed record. -/
def thirdState111 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState106).nextPages)

/-- Propose the records at rotation 116 by updating the rows of state 111.
The check for blocks 112 through 116 verifies every proposed record. -/
def thirdState116 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState111).nextPages)

/-- Propose the records at rotation 121 by updating the rows of state 116.
The check for blocks 117 through 121 verifies every proposed record. -/
def thirdState121 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState116).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
