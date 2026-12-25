/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenterSums
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Mass checks for the second band -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Rounding the reciprocal weights down gives the common lower mass. -/
theorem mass_5500 :
    7.426 ≤ ∑ i : Fin 5500, phaseFloor (2 / (optimalCenter i.val + 1 / 1000000)) := by
  rw [center_lower_mass_eq]
  decide +kernel

/-- Twice the sum of the right endpoints bounds the curvature for interpolation. -/
theorem curve_5500 : (∑ i : Fin 5500, 2 * (optimalCenter i.val + 1 / 1000000)) ≤ 35279000 := by
  rw [center_curve_eq]
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
