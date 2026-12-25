/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries181
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries181
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Third grid boundary records for rotations 182 through 241 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 186 by updating the rows of state 181.
The check for blocks 182 through 186 verifies every proposed record. -/
def thirdState186 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState181).nextPages)

/-- Propose the records at rotation 191 by updating the rows of state 186.
The check for blocks 187 through 191 verifies every proposed record. -/
def thirdState191 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState186).nextPages)

/-- Propose the records at rotation 196 by updating the rows of state 191.
The check for blocks 192 through 196 verifies every proposed record. -/
def thirdState196 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState191).nextPages)

/-- Propose the records at rotation 201 by updating the rows of state 196.
The check for blocks 197 through 201 verifies every proposed record. -/
def thirdState201 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState196).nextPages)

/-- Propose the records at rotation 206 by updating the rows of state 201.
The check for blocks 202 through 206 verifies every proposed record. -/
def thirdState206 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState201).nextPages)

/-- Propose the records at rotation 211 by updating the rows of state 206.
The check for blocks 207 through 211 verifies every proposed record. -/
def thirdState211 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState206).nextPages)

/-- Propose the records at rotation 216 by updating the rows of state 211.
The check for blocks 212 through 216 verifies every proposed record. -/
def thirdState216 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState211).nextPages)

/-- Propose the records at rotation 221 by updating the rows of state 216.
The check for blocks 217 through 221 verifies every proposed record. -/
def thirdState221 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState216).nextPages)

/-- Propose the records at rotation 226 by updating the rows of state 221.
The check for blocks 222 through 226 verifies every proposed record. -/
def thirdState226 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState221).nextPages)

/-- Propose the records at rotation 231 by updating the rows of state 226.
The check for blocks 227 through 231 verifies every proposed record. -/
def thirdState231 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState226).nextPages)

/-- Propose the records at rotation 236 by updating the rows of state 231.
The check for blocks 232 through 236 verifies every proposed record. -/
def thirdState236 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState231).nextPages)

/-- Propose the records at rotation 241 by updating the rows of state 236.
The check for blocks 237 through 241 verifies every proposed record. -/
def thirdState241 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState236).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
