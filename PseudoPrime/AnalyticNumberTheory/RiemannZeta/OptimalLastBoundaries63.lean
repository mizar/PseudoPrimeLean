/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastState
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Last grid boundary records for rotations 1 through 63 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 5 by updating the rows of state 0.
The check for blocks 1 through 5 verifies every proposed record. -/
def lastState5 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] lastState0).nextPages)

/-- Propose the records at rotation 10 by updating the rows of state 5.
The check for blocks 6 through 10 verifies every proposed record. -/
def lastState10 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] lastState5).nextPages)

/-- Propose the records at rotation 14 by updating the rows of state 10.
The check for blocks 11 through 14 verifies every proposed record. -/
def lastState14 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] lastState10).nextPages)

/-- Propose the records at rotation 18 by updating the rows of state 14.
The check for blocks 15 through 18 verifies every proposed record. -/
def lastState18 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] lastState14).nextPages)

/-- Propose the records at rotation 22 by updating the rows of state 18.
The check for blocks 19 through 22 verifies every proposed record. -/
def lastState22 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] lastState18).nextPages)

/-- Propose the records at rotation 26 by updating the rows of state 22.
The check for blocks 23 through 26 verifies every proposed record. -/
def lastState26 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] lastState22).nextPages)

/-- Propose the records at rotation 30 by updating the rows of state 26.
The check for blocks 27 through 30 verifies every proposed record. -/
def lastState30 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] lastState26).nextPages)

/-- Propose the records at rotation 34 by updating the rows of state 30.
The check for blocks 31 through 34 verifies every proposed record. -/
def lastState34 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] lastState30).nextPages)

/-- Propose the records at rotation 38 by updating the rows of state 34.
The check for blocks 35 through 38 verifies every proposed record. -/
def lastState38 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] lastState34).nextPages)

/-- Propose the records at rotation 42 by updating the rows of state 38.
The check for blocks 39 through 42 verifies every proposed record. -/
def lastState42 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] lastState38).nextPages)

/-- Propose the records at rotation 46 by updating the rows of state 42.
The check for blocks 43 through 46 verifies every proposed record. -/
def lastState46 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] lastState42).nextPages)

/-- Propose the records at rotation 50 by updating the rows of state 46.
The check for blocks 47 through 50 verifies every proposed record. -/
def lastState50 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] lastState46).nextPages)

/-- Propose the records at rotation 54 by updating the rows of state 50.
The check for blocks 51 through 54 verifies every proposed record. -/
def lastState54 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] lastState50).nextPages)

/-- Propose the records at rotation 58 by updating the rows of state 54.
The check for blocks 55 through 58 verifies every proposed record. -/
def lastState58 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[3] lastState54).nextPages)

/-- Propose the records at rotation 63 by updating the rows of state 58.
The check for blocks 59 through 63 verifies every proposed record. -/
def lastState63 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] lastState58).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
