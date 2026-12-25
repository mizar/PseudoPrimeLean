/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstState
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # First grid boundary records for rotations 1 through 56 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 6 by updating the rows of state 0.
The check for blocks 1 through 6 verifies every proposed record. -/
def firstState6 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[5] firstState0).nextPages)

/-- Propose the records at rotation 11 by updating the rows of state 6.
The check for blocks 7 through 11 verifies every proposed record. -/
def firstState11 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState6).nextPages)

/-- Propose the records at rotation 16 by updating the rows of state 11.
The check for blocks 12 through 16 verifies every proposed record. -/
def firstState16 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState11).nextPages)

/-- Propose the records at rotation 21 by updating the rows of state 16.
The check for blocks 17 through 21 verifies every proposed record. -/
def firstState21 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState16).nextPages)

/-- Propose the records at rotation 26 by updating the rows of state 21.
The check for blocks 22 through 26 verifies every proposed record. -/
def firstState26 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState21).nextPages)

/-- Propose the records at rotation 31 by updating the rows of state 26.
The check for blocks 27 through 31 verifies every proposed record. -/
def firstState31 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState26).nextPages)

/-- Propose the records at rotation 36 by updating the rows of state 31.
The check for blocks 32 through 36 verifies every proposed record. -/
def firstState36 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState31).nextPages)

/-- Propose the records at rotation 41 by updating the rows of state 36.
The check for blocks 37 through 41 verifies every proposed record. -/
def firstState41 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState36).nextPages)

/-- Propose the records at rotation 46 by updating the rows of state 41.
The check for blocks 42 through 46 verifies every proposed record. -/
def firstState46 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState41).nextPages)

/-- Propose the records at rotation 51 by updating the rows of state 46.
The check for blocks 47 through 51 verifies every proposed record. -/
def firstState51 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState46).nextPages)

/-- Propose the records at rotation 56 by updating the rows of state 51.
The check for blocks 52 through 56 verifies every proposed record. -/
def firstState56 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] firstState51).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
