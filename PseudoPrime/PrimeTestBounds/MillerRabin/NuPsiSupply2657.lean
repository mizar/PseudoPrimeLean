/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupplyLow
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.ThetaEntry

/-! # Finite ψ supply for the low radius intervals -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The first joint band extends the 0.81 lower estimate to x < 2657. -/
public theorem psi81_before2657 {x : ℝ} (hl : 17 ≤ x) (hr : x < 2657) :
    x - (81 / 100 : ℝ) * Real.sqrt x ≤ Chebyshev.psi x := by
  rcases lt_or_ge x 1423 with hx | hx
  · exact psi81_before1423 hl hx
  have h := (abs_le.mp (AnalyticNumberTheory.Cert.Chebyshev.Joint.theta_entry.2 x hx hr)).1
  linarith only [h, Real.sqrt_nonneg x]

end PseudoPrime.PrimeTestBounds.MillerRabin
