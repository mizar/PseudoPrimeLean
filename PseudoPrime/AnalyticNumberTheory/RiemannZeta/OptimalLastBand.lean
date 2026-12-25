/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortGeometry
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortPrefix
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenterSums
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # The first 480 boxes for the low and last phase grids -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The rounded reciprocal weights supply the lower bound for this prefix. -/
private theorem prefix_mass_480 :
    3.677 ≤ ∑ i : Fin 480, phaseFloor (2 / (optimalCenter i.val + 1 / 1000000)) := by
  rw [center_lower_mass_eq]
  decide +kernel

/-- Summing twice the right endpoints bounds the curvature for this prefix. -/
private theorem prefix_curve_480 :
    (∑ i : Fin 480, 2 * (optimalCenter i.val + 1 / 1000000)) ≤ 426000 := by
  rw [center_curve_eq]
  decide +kernel

/-- The 512-box prefix supplies the required 480 critical zeros. The full
table supplies spacing and an upper mass bound. The two rounded checks
above give the lower mass and curvature for this prefix. -/
theorem phase_boxes_last :
    PhaseBoxes (fun i : Fin 480 ↦ (optimalCenter i.val : ℝ)) 3.677 426000 := by
  have hc : CertifiedCenters 480 := fun i hi =>
    short_prefix_512 i (hi.trans_le (by decide : 480 ≤ 512))
  have hb := short_prefix_check (n := 479) (by decide) prefix_mass_480 prefix_curve_480
  have ht := phase_boxes_of_prefix (n := 479) hc hb
  norm_num only [Rat.cast_ofNat] at ht ⊢
  exact ht

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
