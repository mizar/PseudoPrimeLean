/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries121
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries121
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
import Mathlib.Tactic.Eval

/-! # Third grid boundary records for rotations 122 through 181 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Propose the records at rotation 126 by updating the rows of state 121.
The check for blocks 122 through 126 verifies every proposed record. -/
def thirdState126 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState121).nextPages)

/-- Propose the records at rotation 131 by updating the rows of state 126.
The check for blocks 127 through 131 verifies every proposed record. -/
def thirdState131 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState126).nextPages)

/-- Propose the records at rotation 136 by updating the rows of state 131.
The check for blocks 132 through 136 verifies every proposed record. -/
def thirdState136 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState131).nextPages)

/-- Propose the records at rotation 141 by updating the rows of state 136.
The check for blocks 137 through 141 verifies every proposed record. -/
def thirdState141 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState136).nextPages)

/-- Propose the records at rotation 146 by updating the rows of state 141.
The check for blocks 142 through 146 verifies every proposed record. -/
def thirdState146 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState141).nextPages)

/-- Propose the records at rotation 151 by updating the rows of state 146.
The check for blocks 147 through 151 verifies every proposed record. -/
def thirdState151 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState146).nextPages)

/-- Propose the records at rotation 156 by updating the rows of state 151.
The check for blocks 152 through 156 verifies every proposed record. -/
def thirdState156 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState151).nextPages)

/-- Propose the records at rotation 161 by updating the rows of state 156.
The check for blocks 157 through 161 verifies every proposed record. -/
def thirdState161 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState156).nextPages)

/-- Propose the records at rotation 166 by updating the rows of state 161.
The check for blocks 162 through 166 verifies every proposed record. -/
def thirdState166 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState161).nextPages)

/-- Propose the records at rotation 171 by updating the rows of state 166.
The check for blocks 167 through 171 verifies every proposed record. -/
def thirdState171 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState166).nextPages)

/-- Propose the records at rotation 176 by updating the rows of state 171.
The check for blocks 172 through 176 verifies every proposed record. -/
def thirdState176 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState171).nextPages)

/-- Propose the records at rotation 181 by updating the rows of state 176.
The check for blocks 177 through 181 verifies every proposed record. -/
def thirdState181 : RotationState :=
  RotationState.ofPages (eval% (RotationState.forward^[4] thirdState176).nextPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
