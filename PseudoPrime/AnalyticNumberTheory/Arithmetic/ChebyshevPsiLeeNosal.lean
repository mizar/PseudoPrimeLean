/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPsiBound

/-! # The Lee–Nosal bound for the Chebyshev psi function -/

public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- Under RH the normalized absolute psi error stays at least 299/10000 below the
Lee–Nosal envelope on [101, ∞). Combine the unconditional finite margin with
the integrated sinc estimates and take the first part of the minimum. -/
theorem psi_margin_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) - 299 / 10000 := by
  exact (le_min_iff.mp (RiemannZeta.psi_sinc_of_RH hRH hx)).1

/-- Under RH, the normalized Chebyshev ψ error satisfies the Lee–Nosal logarithmic bound
for every `x ≥ 101`. Drop the positive margin of `299 / 10000` from the sinc estimate. -/
theorem psi_lee_nosal_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) := by
  exact (psi_margin_of_RH hRH hx).trans (sub_le_self _ (by norm_num only))

end PseudoPrime.AnalyticNumberTheory.Arithmetic
