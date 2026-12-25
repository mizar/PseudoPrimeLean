/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortPowers

/-! # A complete kernel check for one short critical-line box -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Sum the integer power pairs from one through k. The zero case
contributes no terms and the endpoint is handled separately. -/
def shortPrefix (f : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | k + 1 => shortPrefix f k + f (k + 1)

/-- Combine the ordinary powers and the corrected endpoint before
converting from the common binary denominator to rational coordinates. -/
def shortValue (N : ℕ) (f : ℕ → ℤ × ℤ) (t : ℤ) : ℚ × ℚ :=
  Analysis.gridPair (2 ^ 48) (shortMul (shortCoefficient t N) (f N) + shortPrefix f (N - 1))

/-- A negative dot upper bound is computed only after the integer sums. -/
def shortCompare (p q : ℚ × ℚ) : Bool :=
  let e : ℚ := 1 / 10 ^ 11 + 18 / 10 ^ 9
  decide (p.1 * q.1 + p.2 * q.2 + e * (|p.1| + |q.1| + |p.2| + |q.2| + 2 * e) < 0)

/-- Compute both sides of the box around the center m in billionths.
The left and right offsets are exactly one millionth. -/
def shortTest (m N : ℕ) : Bool :=
  shortCompare (shortValue N (shortPowers m shortLeft) ((m : ℤ) - 1000))
    (shortValue N (shortPowers m shortTurn) ((m : ℤ) + 1000))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
