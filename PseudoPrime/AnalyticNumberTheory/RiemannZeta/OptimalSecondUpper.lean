/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenterSums
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Upper checks for the second band -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Adding one rounding unit to each weight gives the uniform upper mass. -/
theorem upper_5500 :
    (∑ i : Fin 5500, (phaseFloor (2 / (optimalCenter i.val - 1 / 1000000)) + 1 / 10 ^ 12)) ≤
      7428 / 1000 := by
  rw [center_upper_mass_eq]
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
