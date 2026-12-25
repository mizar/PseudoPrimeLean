/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries241
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries241
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Third grid boundary records for rotations 242 through 301 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 246 by updating the rows of state 241.
The check for blocks 242 through 246 verifies every proposed record. -/
def thirdState246 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState241).nextPages)

/-- Propose the records at rotation 251 by updating the rows of state 246.
The check for blocks 247 through 251 verifies every proposed record. -/
def thirdState251 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState246).nextPages)

/-- Propose the records at rotation 256 by updating the rows of state 251.
The check for blocks 252 through 256 verifies every proposed record. -/
def thirdState256 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState251).nextPages)

/-- Propose the records at rotation 261 by updating the rows of state 256.
The check for blocks 257 through 261 verifies every proposed record. -/
def thirdState261 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState256).nextPages)

/-- Propose the records at rotation 266 by updating the rows of state 261.
The check for blocks 262 through 266 verifies every proposed record. -/
def thirdState266 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState261).nextPages)

/-- Propose the records at rotation 271 by updating the rows of state 266.
The check for blocks 267 through 271 verifies every proposed record. -/
def thirdState271 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState266).nextPages)

/-- Propose the records at rotation 276 by updating the rows of state 271.
The check for blocks 272 through 276 verifies every proposed record. -/
def thirdState276 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState271).nextPages)

/-- Propose the records at rotation 281 by updating the rows of state 276.
The check for blocks 277 through 281 verifies every proposed record. -/
def thirdState281 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState276).nextPages)

/-- Propose the records at rotation 286 by updating the rows of state 281.
The check for blocks 282 through 286 verifies every proposed record. -/
def thirdState286 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState281).nextPages)

/-- Propose the records at rotation 291 by updating the rows of state 286.
The check for blocks 287 through 291 verifies every proposed record. -/
def thirdState291 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState286).nextPages)

/-- Propose the records at rotation 296 by updating the rows of state 291.
The check for blocks 292 through 296 verifies every proposed record. -/
def thirdState296 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState291).nextPages)

/-- Propose the records at rotation 301 by updating the rows of state 296.
The check for blocks 297 through 301 verifies every proposed record. -/
def thirdState301 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState296).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
