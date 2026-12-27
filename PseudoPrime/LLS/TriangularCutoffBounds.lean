/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.TriangularCutoffMangoldt
public import PseudoPrime.Analysis.TriangularCutoffMainTerm
public import PseudoPrime.LLS.RiemannChebyshevNumericalBounds

/-! # RH error for the alpha-18 finite cutoff sum -/

@[expose] public section

namespace PseudoPrime.LLS

/-- Under RH and positive scale, the finite cutoff Mangoldt sum differs
from its Abel main term by at most 1456 times the scale to power 3/4.
Apply the explicit Chebyshev bound; no further analytic error assumption remains. -/
theorem triangular18_cutoff_mangoldt_error_le_of_rh (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) :
    |(∑ k ∈ Finset.Ioc ⌊Real.exp (-36) * x⌋₊ ⌊x⌋₊,
            ((36 + Real.log ((k : ℝ) / x)) * ((k : ℝ) / x) ^ (-1 / 2 : ℝ)) *
              ArithmeticFunction.vonMangoldt k) -
          (36 * x -
            ∫ t in (Real.exp (-36) * x)..x,
              (((t / x) ^ (-3 / 2 : ℝ) * (1 - (36 + Real.log (t / x)) / 2)) / x) * t)| ≤
      1456 * x ^ (3 / 4 : ℝ) := by
  exact Analysis.triangular18_cutoff_mangoldt_error_le hx (fun t ht ↦ psi_error_le_thirteen hRH ht)

end PseudoPrime.LLS
