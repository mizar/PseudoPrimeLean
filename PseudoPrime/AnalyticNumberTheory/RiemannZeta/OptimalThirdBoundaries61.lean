/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdState
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Third grid boundary records for rotations 1 through 61 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 6 by updating the rows of state 0.
The check for blocks 1 through 6 verifies every proposed record. -/
def thirdState6 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[5] thirdState0).nextPages)

/-- Propose the records at rotation 11 by updating the rows of state 6.
The check for blocks 7 through 11 verifies every proposed record. -/
def thirdState11 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState6).nextPages)

/-- Propose the records at rotation 16 by updating the rows of state 11.
The check for blocks 12 through 16 verifies every proposed record. -/
def thirdState16 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState11).nextPages)

/-- Propose the records at rotation 21 by updating the rows of state 16.
The check for blocks 17 through 21 verifies every proposed record. -/
def thirdState21 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState16).nextPages)

/-- Propose the records at rotation 26 by updating the rows of state 21.
The check for blocks 22 through 26 verifies every proposed record. -/
def thirdState26 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState21).nextPages)

/-- Propose the records at rotation 31 by updating the rows of state 26.
The check for blocks 27 through 31 verifies every proposed record. -/
def thirdState31 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState26).nextPages)

/-- Propose the records at rotation 36 by updating the rows of state 31.
The check for blocks 32 through 36 verifies every proposed record. -/
def thirdState36 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState31).nextPages)

/-- Propose the records at rotation 41 by updating the rows of state 36.
The check for blocks 37 through 41 verifies every proposed record. -/
def thirdState41 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState36).nextPages)

/-- Propose the records at rotation 46 by updating the rows of state 41.
The check for blocks 42 through 46 verifies every proposed record. -/
def thirdState46 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState41).nextPages)

/-- Propose the records at rotation 51 by updating the rows of state 46.
The check for blocks 47 through 51 verifies every proposed record. -/
def thirdState51 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState46).nextPages)

/-- Propose the records at rotation 56 by updating the rows of state 51.
The check for blocks 52 through 56 verifies every proposed record. -/
def thirdState56 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState51).nextPages)

/-- Propose the records at rotation 61 by updating the rows of state 56.
The check for blocks 57 through 61 verifies every proposed record. -/
def thirdState61 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState56).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
