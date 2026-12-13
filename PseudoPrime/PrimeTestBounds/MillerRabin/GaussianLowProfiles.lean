/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianLowFloorNumerics

/-! # Low-floor profile constants -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Five floor/residual pairs for order comparisons: the low profile, two old-prefix
profiles, and two fine-prefix profiles. The final family uses low, middle, upper. -/
inductive LowRow
  | low
  | middleOld
  | upperOld
  | middle
  | upper
  deriving DecidableEq

namespace LowRow

/-- The positive root floor fixes the tail domain of each profile. -/
noncomputable def floor : LowRow → ℝ
  | .low => 91 / 10
  | .middleOld | .middle => 19 / 2
  | .upperOld | .upper => 49 / 5

/-- The residual allowance in the quadratic large-index budget. -/
noncomputable def residual : LowRow → ℝ
  | .low => 93 / 10
  | .middleOld => 204 / 25
  | .upperOld => 407 / 50
  | .middle => 163 / 20
  | .upper => 813 / 100

/-- The floored quadratic root at logarithmic scale L. -/
noncomputable def root (f : LowRow) (L : ℝ) : ℝ :=
  gaussianLowRoot f.floor f.residual L

/-- The square of the floored root is the comparison radius. -/
noncomputable def radius (f : LowRow) (L : ℝ) : ℝ :=
  f.root L ^ 2

/-- Six fifths of the squared radius bounds a rejecting prime. -/
noncomputable def bound (f : LowRow) (L : ℝ) : ℝ :=
  (6 / 5 : ℝ) * f.radius L ^ 2

/-- Every profile has floor at least 9.1 and positive residual. -/
theorem signs (f : LowRow) : (91 / 10 : ℝ) ≤ f.floor ∧ 0 < f.residual := by
  cases f <;> norm_num only [floor, residual, and_self]

/-- The floored profile root is at least its floor for every L. -/
theorem root_floor (f : LowRow) (L : ℝ) : f.floor ≤ f.root L :=
  le_max_left _ _

/-- The positive floor makes the profile root positive for every L. -/
theorem root_pos (f : LowRow) (L : ℝ) : 0 < f.root L := by
  have hu : (0 : ℝ) < f.floor := by cases f <;> norm_num only [floor]
  exact hu.trans_le (le_max_left _ _)

/-- Every profile cutoff is monotone on the whole real logarithmic scale. -/
theorem bound_mono (f : LowRow) : Monotone f.bound := by
  intro L K hLK
  have hs := gaussianLow_root_mono (u := f.floor) (D := f.residual) hLK
  have hp : 0 ≤ f.root L := by
    have hu : (0 : ℝ) ≤ f.floor := by cases f <;> norm_num only [floor]
    exact hu.trans (le_max_left _ _)
  have hsq := (sq_le_sq₀ hp (hp.trans hs)).mpr hs
  have hsq2 := (sq_le_sq₀ (sq_nonneg (f.root L)) (sq_nonneg (f.root K))).mpr hsq
  exact mul_le_mul_of_nonneg_left hsq2 (by norm_num only : (0 : ℝ) ≤ 6 / 5)

/-- Every radius is at least the square of 9.1. -/
theorem radius_floor (f : LowRow) (L : ℝ) : (91 / 10 : ℝ) ^ 2 ≤ f.radius L := by
  have hs := f.signs.1.trans (f.root_floor L)
  exact (sq_le_sq₀ (by norm_num only : (0 : ℝ) ≤ 91 / 10) (le_trans (by norm_num only) hs)).mpr hs

end LowRow

/-- The fine-prefix Gaussian family is the minimum of its three certified cutoffs. -/
noncomputable def gaussianLowFamily (L : ℝ) : ℝ :=
  min (LowRow.low.bound L) (min (LowRow.middle.bound L) (LowRow.upper.bound L))

/-- The old-prefix family retains the low floor and its two old-prefix companions. -/
noncomputable def gaussianLowOldFamily (L : ℝ) : ℝ :=
  min (LowRow.low.bound L) (min (LowRow.middleOld.bound L) (LowRow.upperOld.bound L))

end PseudoPrime.PrimeTestBounds.MillerRabin
