/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBoundaries56
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBoundaries56
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # First grid boundary records for rotations 57 through 111 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 61 by updating the rows of state 56.
The check for blocks 57 through 61 verifies every proposed record. -/
def firstState61 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState56).nextPages)

/-- Propose the records at rotation 66 by updating the rows of state 61.
The check for blocks 62 through 66 verifies every proposed record. -/
def firstState66 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState61).nextPages)

/-- Propose the records at rotation 71 by updating the rows of state 66.
The check for blocks 67 through 71 verifies every proposed record. -/
def firstState71 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState66).nextPages)

/-- Propose the records at rotation 76 by updating the rows of state 71.
The check for blocks 72 through 76 verifies every proposed record. -/
def firstState76 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState71).nextPages)

/-- Propose the records at rotation 81 by updating the rows of state 76.
The check for blocks 77 through 81 verifies every proposed record. -/
def firstState81 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState76).nextPages)

/-- Propose the records at rotation 86 by updating the rows of state 81.
The check for blocks 82 through 86 verifies every proposed record. -/
def firstState86 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState81).nextPages)

/-- Propose the records at rotation 91 by updating the rows of state 86.
The check for blocks 87 through 91 verifies every proposed record. -/
def firstState91 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState86).nextPages)

/-- Propose the records at rotation 96 by updating the rows of state 91.
The check for blocks 92 through 96 verifies every proposed record. -/
def firstState96 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState91).nextPages)

/-- Propose the records at rotation 101 by updating the rows of state 96.
The check for blocks 97 through 101 verifies every proposed record. -/
def firstState101 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState96).nextPages)

/-- Propose the records at rotation 106 by updating the rows of state 101.
The check for blocks 102 through 106 verifies every proposed record. -/
def firstState106 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState101).nextPages)

/-- Propose the records at rotation 111 by updating the rows of state 106.
The check for blocks 107 through 111 verifies every proposed record. -/
def firstState111 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState106).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
