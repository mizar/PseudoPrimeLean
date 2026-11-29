/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply2657
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.Band3500

/-! # Finite ψ supply through the 3500 band -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked bands below 3500 extend the 0.81 lower estimate from 17.
Only the low, middle and two joint bands are required. -/
public theorem psi81_before3500 {x : ℝ} (hl : 17 ≤ x) (hr : x < 3500) :
    x - (81 / 100 : ℝ) * Real.sqrt x ≤ Chebyshev.psi x := by
  rcases lt_or_ge x 2657 with hx | hx
  · exact psi81_before2657 hl hx
  have h : |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x := by
    rcases lt_or_ge x 3100 with hy | hy
    · exact (AnalyticNumberTheory.Cert.Chebyshev.Joint.prefix3100.2 x hx hy).1
    · exact (AnalyticNumberTheory.Cert.Chebyshev.Joint.prefix3500.2 x hy hr).1
  linarith only [(abs_le.mp h).1, Real.sqrt_nonneg x]

end PseudoPrime.PrimeTestBounds.MillerRabin
