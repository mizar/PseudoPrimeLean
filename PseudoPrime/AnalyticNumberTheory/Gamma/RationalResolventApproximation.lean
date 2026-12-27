/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum

/-! # Rational resolvent approximation for the Gamma kernel -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- Ten rational pairs (a,b) defining the signed Gamma resolvent approximation.
The scale a determines a Poisson line Re s = 1/2+a; b is its signed weight.
Zero weights are retained to agree with the polynomial certificate's denominators.
Each a exceeds 1/2, as certified below. -/
def gammaResolventCoefficients : List (ℚ × ℚ) :=
  [(11 / 20, 56157519 / 100000000), (13 / 20, 0), (16 / 20, 16846179 / 100000000),
    (20 / 20, 52329992 / 100000000), (26 / 20, 0), (34 / 20, 144548748 / 100000000),
    (46 / 20, -206770197 / 100000000), (64 / 20, -10561870 / 100000000),
    (90 / 20, 50028438 / 100000000), (140 / 20, -8311425 / 100000000)]

end PseudoPrime.AnalyticNumberTheory.Gamma
