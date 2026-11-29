/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply11539
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.FirstHighPrefix
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.HighBatch6539
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.HighBatch11539
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.HighBatch16539
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.HighBatch21539
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.HighBatch26539

/-! # Finite ψ supply below 31539 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The required high bands extend the finite lower estimate to x < 31539.
The scalar boundary states of adjacent certificates match exactly. -/
public theorem psi81_before31539 {x : ℝ} (hl : 17 ≤ x) (hr : x < 31539) :
    x - (81 / 100 : ℝ) * Real.sqrt x ≤ Chebyshev.psi x := by
  rcases lt_or_ge x 11539 with hx | hx
  · exact psi81_before11539 hl hx
  have h6539 := AnalyticNumberTheory.Cert.Chebyshev.Joint.first_high_prefix.1
  have h11539 := (AnalyticNumberTheory.Cert.Chebyshev.Joint.batch6539 h6539).1
  have h₂ :=
    AnalyticNumberTheory.Cert.Chebyshev.Joint.segment_comp
      AnalyticNumberTheory.Cert.Chebyshev.Joint.batch11539
      AnalyticNumberTheory.Cert.Chebyshev.Joint.batch16539
  have h₄ :=
    AnalyticNumberTheory.Cert.Chebyshev.Joint.segment_comp
      AnalyticNumberTheory.Cert.Chebyshev.Joint.batch21539
      AnalyticNumberTheory.Cert.Chebyshev.Joint.batch26539
  have h := AnalyticNumberTheory.Cert.Chebyshev.Joint.segment_comp h₂ h₄
  have hlower := (abs_le.mp ((h h11539).2 x hx hr).1).1
  linarith only [hlower, Real.sqrt_nonneg x]

end PseudoPrime.PrimeTestBounds.MillerRabin
