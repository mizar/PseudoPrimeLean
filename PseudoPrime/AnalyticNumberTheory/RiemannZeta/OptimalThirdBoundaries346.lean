/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries301
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries301
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Third grid boundary records for rotations 302 through 346 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 306 by updating the rows of state 301.
The check for blocks 302 through 306 verifies every proposed record. -/
def thirdState306 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState301).nextPages)

/-- Propose the records at rotation 311 by updating the rows of state 306.
The check for blocks 307 through 311 verifies every proposed record. -/
def thirdState311 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState306).nextPages)

/-- Propose the records at rotation 316 by updating the rows of state 311.
The check for blocks 312 through 316 verifies every proposed record. -/
def thirdState316 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState311).nextPages)

/-- Propose the records at rotation 321 by updating the rows of state 316.
The check for blocks 317 through 321 verifies every proposed record. -/
def thirdState321 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState316).nextPages)

/-- Propose the records at rotation 326 by updating the rows of state 321.
The check for blocks 322 through 326 verifies every proposed record. -/
def thirdState326 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState321).nextPages)

/-- Propose the records at rotation 331 by updating the rows of state 326.
The check for blocks 327 through 331 verifies every proposed record. -/
def thirdState331 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState326).nextPages)

/-- Propose the records at rotation 336 by updating the rows of state 331.
The check for blocks 332 through 336 verifies every proposed record. -/
def thirdState336 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState331).nextPages)

/-- Propose the records at rotation 341 by updating the rows of state 336.
The check for blocks 337 through 341 verifies every proposed record. -/
def thirdState341 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState336).nextPages)

/-- Propose the records at rotation 346 by updating the rows of state 341.
The check for blocks 342 through 346 verifies every proposed record. -/
def thirdState346 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState341).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
