/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Certified prefixes of the shared zero table -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Each of the first n boxes contains a critical zero within the
fixed radius. The phase estimates use only this existence statement. -/
@[expose]
def CertifiedCenters (n : ℕ) : Prop :=
  ∀ i < n,
    ∃ t : ℝ,
      |t - (optimalCenter i : ℝ)| ≤ 0.000001 ∧ riemannZeta (↑(1 / 2 : ℝ) + ↑t * Complex.I) = 0

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
