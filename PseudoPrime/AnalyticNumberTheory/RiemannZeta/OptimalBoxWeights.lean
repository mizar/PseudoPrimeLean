/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.Factorial.Basic

/-! # Natural coefficients for the signed and unsigned phase polynomials -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Natural Taylor weights with the common phase denominator. -/
def boxNatWeight (j : ℕ) : ℕ :=
  Nat.factorial 19 / Nat.factorial j * (2 ^ 17 * 10 ^ 24) ^ (19 - j)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
