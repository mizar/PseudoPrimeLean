/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthState
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Fourth grid boundary records for rotations 1 through 56 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 6 by updating the rows of state 0.
The check for blocks 1 through 6 verifies every proposed record. -/
def fourthState6 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[5] fourthState0).nextPages)

/-- Propose the records at rotation 11 by updating the rows of state 6.
The check for blocks 7 through 11 verifies every proposed record. -/
def fourthState11 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState6).nextPages)

/-- Propose the records at rotation 16 by updating the rows of state 11.
The check for blocks 12 through 16 verifies every proposed record. -/
def fourthState16 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState11).nextPages)

/-- Propose the records at rotation 21 by updating the rows of state 16.
The check for blocks 17 through 21 verifies every proposed record. -/
def fourthState21 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState16).nextPages)

/-- Propose the records at rotation 26 by updating the rows of state 21.
The check for blocks 22 through 26 verifies every proposed record. -/
def fourthState26 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState21).nextPages)

/-- Propose the records at rotation 31 by updating the rows of state 26.
The check for blocks 27 through 31 verifies every proposed record. -/
def fourthState31 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState26).nextPages)

/-- Propose the records at rotation 36 by updating the rows of state 31.
The check for blocks 32 through 36 verifies every proposed record. -/
def fourthState36 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState31).nextPages)

/-- Propose the records at rotation 41 by updating the rows of state 36.
The check for blocks 37 through 41 verifies every proposed record. -/
def fourthState41 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState36).nextPages)

/-- Propose the records at rotation 46 by updating the rows of state 41.
The check for blocks 42 through 46 verifies every proposed record. -/
def fourthState46 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState41).nextPages)

/-- Propose the records at rotation 51 by updating the rows of state 46.
The check for blocks 47 through 51 verifies every proposed record. -/
def fourthState51 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState46).nextPages)

/-- Propose the records at rotation 56 by updating the rows of state 51.
The check for blocks 52 through 56 verifies every proposed record. -/
def fourthState56 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] fourthState51).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
