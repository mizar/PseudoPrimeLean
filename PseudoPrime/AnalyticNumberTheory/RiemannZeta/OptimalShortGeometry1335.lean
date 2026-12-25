/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortGeometry
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenterSums
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Lower mass and curvature for the first 1335 centers -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The rounded reciprocal weights supply the lower bound for this prefix. -/
private theorem prefix_mass_1335 :
    5.059 ≤ ∑ i : Fin 1335, phaseFloor (2 / (optimalCenter i.val + 1 / 1000000)) := by
  rw [center_lower_mass_eq]
  decide +kernel

/-- Summing twice the right endpoints bounds the curvature for this prefix. -/
private theorem prefix_curve_1335 :
    (∑ i : Fin 1335, 2 * (optimalCenter i.val + 1 / 1000000)) ≤ 2659000 := by
  rw [center_curve_eq]
  decide +kernel

/-- Given the first 1335 certified centers, use their two prefix sums and the
shared gap and upper mass estimates to obtain the phase boxes. -/
theorem short_boxes_1335 (hc : CertifiedCenters 1335) :
    PhaseBoxes (fun i : Fin 1335 ↦ (optimalCenter i.val : ℝ)) 5.059 2659000 := by
  have ht := short_prefix_boxes (n := 1334) (by decide) hc prefix_mass_1335 prefix_curve_1335
  norm_num only [Rat.cast_ofNat] at ht ⊢
  exact ht

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
