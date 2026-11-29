/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply3500
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.FirstHighPrefix

/-! # Finite ψ supply below 6539 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The first high batch supplies the 0.81 lower estimate through the
support sizes of the first analytic uniform cell. -/
public theorem psi81_before6539 {x : ℝ} (hl : 17 ≤ x) (hr : x < 6539) :
    x - (81 / 100 : ℝ) * Real.sqrt x ≤ Chebyshev.psi x := by
  rcases lt_or_ge x 3500 with hx | hx
  · exact psi81_before3500 hl hx
  have hb := AnalyticNumberTheory.Cert.Chebyshev.Joint.first_high_prefix.2 x hx hr
  linarith only [(abs_le.mp hb.1).1, Real.sqrt_nonneg x]

end PseudoPrime.PrimeTestBounds.MillerRabin
