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

/-- The low, middle and first joint bands certify the two-sided 0.81
Chebyshev error on the whole real interval [17, 2657). -/
public theorem psi81_abs_before2657 {x : ℝ} (hl : 17 ≤ x) (hr : x < 2657) :
    |Chebyshev.psi x - x| ≤ (81 / 100 : ℝ) * Real.sqrt x := by
  rcases lt_or_ge x 1423 with hx | hx
  · exact psi81_abs_before1423 hl hx
  have h := AnalyticNumberTheory.Cert.Chebyshev.Joint.theta_entry.2 x hx hr
  linarith only [h, Real.sqrt_nonneg x]

/-- The lower side of the two-sided Chebyshev error on [17, 2657). -/
public theorem psi81_before2657 {x : ℝ} (hl : 17 ≤ x) (hr : x < 2657) :
    x - (81 / 100 : ℝ) * Real.sqrt x ≤ Chebyshev.psi x := by
  linarith only [(abs_le.mp (psi81_abs_before2657 hl hr)).1]

end PseudoPrime.PrimeTestBounds.MillerRabin
