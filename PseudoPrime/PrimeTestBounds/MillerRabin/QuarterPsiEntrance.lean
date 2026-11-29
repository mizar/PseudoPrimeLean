/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPsiCertificates

/-! # Chebyshev lower bound at the uniform interval entrance -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified prime-power prefix gives an unconditional lower bound at 39760. -/
theorem psi_39760_lower : (39400 : ℝ) ≤ Chebyshev.psi 39760 := by exact psi_prefix_39760

/-- On the entrance interval, the certified prefix and monotonicity bound `psi` below. -/
theorem psi_lower_entrance {x : ℝ} (ha : 39760 ≤ x) (hb : x < 40000) :
    x - 600 ≤ Chebyshev.psi x := by
  have h := psi_39760_lower
  have hm := Chebyshev.psi_mono ha
  linarith only [h, hm, hb]

end PseudoPrime.PrimeTestBounds.MillerRabin
