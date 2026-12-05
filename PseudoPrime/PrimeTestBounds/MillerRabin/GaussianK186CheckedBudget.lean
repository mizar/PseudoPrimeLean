/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186GapCurvCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186GroupedEndpoints

import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186FiniteCells

/-! # Checked finite K186 budget -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The right cell starts at or before the end of the left cell in every group. -/
private theorem group_cells_overlap (i : Fin 17) :
    (k186FiniteCell (k186GroupIndices i).2).left ≤
      (k186FiniteCell (k186GroupIndices i).1).right := by
  fin_cases i <;> decide +kernel

/-- Bound the signed curvature over a grouped cell, including the old join point. -/
private theorem group_curv_checked (i : Fin 17) {x : ℝ}
    (hx : x ∈ Set.Ioo ((k186GroupedCell i).left : ℝ) (k186GroupedCell i).right) :
    gaussianMidResidualCurv k186GapSlope (4 * (301 / 20000 + 1 / 6000)) k186GapRates k186GapProfiles
        x ≤
      ((k186GroupedCell i).upperCurvature : ℝ) := by
  let a := k186GroupIndices i |>.1
  let b := k186GroupIndices i |>.2
  change _ ≤ (↑(max (k186FiniteCell a).upperCurvature (k186FiniteCell b).upperCurvature) : ℝ)
  rw [Rat.cast_max]
  by_cases h : x ≤ ((k186FiniteCell a).right : ℝ)
  · exact (k186_gap_curv_closed a ⟨hx.1.le, h⟩).trans (le_max_left _ _)
  · have hl := (Rat.cast_le.mpr (group_cells_overlap i)).trans (le_of_not_ge h)
    exact (k186_gap_curv_closed b ⟨hl, hx.2.le⟩).trans (le_max_right _ _)

/-- The 18 retained endpoint evaluations and the closed curvature certificates prove
strict positivity on the entire finite K186 interval. -/
theorem k186_finite_gap_pos_grouped {x : ℝ} (hx : x ∈ Set.Icc (30 : ℝ) 61) :
    0 < k186FiniteGap x := by
  have hl := k186_group_left_checked
  have hr := k186_group_right_checked
  rw [k186_finite_gap_eq_residual] at hl hr ⊢
  exact
    k186_pos_of_grouped_cells
      (fun i ↦
        gaussian_mid_cell_bounds (k186GroupedCell i) _ _ _ _ _ (hl i) (hr i)
          (fun _ h ↦ group_curv_checked i h))
      hx

/-- The checked finite interval closes the K186 budget used in the
uniform Korselt triple case. -/
theorem k186_finite_budget : K186FiniteBudget := by
  exact k186_budget_of_positive_gap (fun _ hx ↦ k186_finite_gap_pos_grouped hx)

end PseudoPrime.PrimeTestBounds.MillerRabin
