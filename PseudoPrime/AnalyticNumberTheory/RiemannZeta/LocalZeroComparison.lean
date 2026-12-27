/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LogDerivBound

/-!
# Local zero residues in the zeta trigonometric comparison

Jensen factorization supplies an explicit squared-log remainder bound at every large
height, without requiring the height to avoid zeros. A selected actual zero is retained
in the three-four-one comparison.
-/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Every zeta zero has real part at most one. Right-half-plane nonvanishing
excludes a larger real part. This gives the sign of the local zero residues. -/
theorem re_zero_le_one {u : ℂ} (hu : riemannZeta u = 0) : u.re ≤ 1 := by
  by_contra h
  exact riemannZeta_ne_zero_of_one_lt_re (lt_of_not_ge h) hu

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
