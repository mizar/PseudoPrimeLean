/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.MiddlePrefix

/-! # Finite ψ supply for the low radius intervals -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The low and middle certificate segments give the 0.81 lower estimate
for every real x in [17, 1423). -/
public theorem psi81_before1423 {x : ℝ} (hl : 17 ≤ x) (hr : x < 1423) :
    x - (81 / 100 : ℝ) * Real.sqrt x ≤ Chebyshev.psi x := by
  have h : |Chebyshev.psi x - x| ≤ (81 / 100 : ℝ) * Real.sqrt x := by
    rcases lt_or_ge x 101 with hx | hx
    · exact AnalyticNumberTheory.Cert.Chebyshev.Joint.low_prefix.2.2 x hl hx
    · exact AnalyticNumberTheory.Cert.Chebyshev.Joint.middle_prefix.2 x hx hr
  linarith only [(abs_le.mp h).1]

end PseudoPrime.PrimeTestBounds.MillerRabin
