/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortInput
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortWords
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Independent intervals of verified centers -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Choose the least admissible cutoff for a center given in billionths.
Order 64 requires at least 128 terms and four times the cutoff must cover
the center plus 65. The row test verifies both inequalities independently. -/
private def shortCutoff (m : ℕ) : ℕ :=
  max 128 ((m + 65 * 10 ^ 9 + (4 * 10 ^ 9 - 1)) / (4 * 10 ^ 9))

/-- Check both endpoints of the k consecutive centers starting at index b.
Each row uses the common half-length archive and the integer dot product. -/
def shortBatch (b k : ℕ) : Bool :=
  (List.range k).all fun j =>
    let m := centerInteger (b + j)
    shortHalfRow shortInput m (shortCutoff m)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
