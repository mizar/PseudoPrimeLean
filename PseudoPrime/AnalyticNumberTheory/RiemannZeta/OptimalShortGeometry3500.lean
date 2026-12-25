/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortGeometry
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenterSums
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Lower mass and curvature for the first 3500 centers -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The rounded reciprocal weights supply the lower bound for this prefix. -/
private theorem prefix_mass_3500 :
    6.612 ≤ ∑ i : Fin 3500, phaseFloor (2 / (optimalCenter i.val + 1 / 1000000)) := by
  rw [center_lower_mass_eq]
  decide +kernel

/-- Summing twice the right endpoints bounds the curvature for this prefix. -/
private theorem prefix_curve_3500 :
    (∑ i : Fin 3500, 2 * (optimalCenter i.val + 1 / 1000000)) ≤ 15373000 := by
  rw [center_curve_eq]
  decide +kernel

/-- Given the first 3500 certified centers, use their two prefix sums and the
shared gap and upper mass estimates to obtain the phase boxes. -/
theorem short_boxes_3500 (hc : CertifiedCenters 3500) :
    PhaseBoxes (fun i : Fin 3500 ↦ (optimalCenter i.val : ℝ)) 6.612 15373000 := by
  have ht := short_prefix_boxes (n := 3499) (by decide) hc prefix_mass_3500 prefix_curve_3500
  norm_num only [Rat.cast_ofNat] at ht ⊢
  exact ht

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
