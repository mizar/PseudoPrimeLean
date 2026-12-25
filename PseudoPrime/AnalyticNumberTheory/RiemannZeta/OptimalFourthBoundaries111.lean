/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBoundaries56
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBoundaries56
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Fourth grid boundary records for rotations 57 through 111 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 61 by updating the rows of state 56.
The check for blocks 57 through 61 verifies every proposed record. -/
def fourthState61 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState56).nextPages)

/-- Propose the records at rotation 66 by updating the rows of state 61.
The check for blocks 62 through 66 verifies every proposed record. -/
def fourthState66 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState61).nextPages)

/-- Propose the records at rotation 71 by updating the rows of state 66.
The check for blocks 67 through 71 verifies every proposed record. -/
def fourthState71 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState66).nextPages)

/-- Propose the records at rotation 76 by updating the rows of state 71.
The check for blocks 72 through 76 verifies every proposed record. -/
def fourthState76 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState71).nextPages)

/-- Propose the records at rotation 81 by updating the rows of state 76.
The check for blocks 77 through 81 verifies every proposed record. -/
def fourthState81 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState76).nextPages)

/-- Propose the records at rotation 86 by updating the rows of state 81.
The check for blocks 82 through 86 verifies every proposed record. -/
def fourthState86 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState81).nextPages)

/-- Propose the records at rotation 91 by updating the rows of state 86.
The check for blocks 87 through 91 verifies every proposed record. -/
def fourthState91 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState86).nextPages)

/-- Propose the records at rotation 96 by updating the rows of state 91.
The check for blocks 92 through 96 verifies every proposed record. -/
def fourthState96 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState91).nextPages)

/-- Propose the records at rotation 101 by updating the rows of state 96.
The check for blocks 97 through 101 verifies every proposed record. -/
def fourthState101 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState96).nextPages)

/-- Propose the records at rotation 106 by updating the rows of state 101.
The check for blocks 102 through 106 verifies every proposed record. -/
def fourthState106 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState101).nextPages)

/-- Propose the records at rotation 111 by updating the rows of state 106.
The check for blocks 107 through 111 verifies every proposed record. -/
def fourthState111 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState106).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
