/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply6539
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.FirstHighPrefix
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.HighBatch6539

/-! # Finite ψ supply below 11539 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The required high bands extend the finite lower estimate to x < 11539.
The scalar boundary states of adjacent certificates match exactly. -/
public theorem psi81_before11539 {x : ℝ} (hl : 17 ≤ x) (hr : x < 11539) :
    x - (81 / 100 : ℝ) * Real.sqrt x ≤ Chebyshev.psi x := by
  rcases lt_or_ge x 6539 with hy | hy
  · exact psi81_before6539 hl hy
  have hb :=
    AnalyticNumberTheory.Cert.Chebyshev.Joint.batch6539
      AnalyticNumberTheory.Cert.Chebyshev.Joint.first_high_prefix.1
  have h := (abs_le.mp (hb.2 x hy hr).1).1
  linarith only [h, Real.sqrt_nonneg x]

end PseudoPrime.PrimeTestBounds.MillerRabin
