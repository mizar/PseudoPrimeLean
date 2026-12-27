/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.NumericalLogBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Explicit profiles in Sections 6.2 and 6.3

The triangular and gamma profiles describe the real integrals and coefficients
after a kernel is inserted into Proposition 6.1. They are kept separate from the
analytic construction of a Mellin kernel and the proof of that proposition.
-/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- The triangular inverse-Mellin profile with width `2α`, for positive `u`.
Its compact support in logarithmic coordinates is the profile of Section 6.2.
The value at zero is irrelevant to its integrals. -/
noncomputable def triangularKernelProfile (α u : ℝ) : ℝ :=
  max 0 (2 * α - |Real.log u|)

/-- The triangular profile is nonnegative for all real arguments.
This is the sign condition used when discarding terms in character averages. -/
theorem triangularKernelProfile_nonneg (α u : ℝ) : 0 ≤ triangularKernelProfile α u := by
  exact le_max_left _ _

/-- For positive width the triangular profile is positive at one.
This ensures that the nonnegative profile is nonzero. -/
theorem triangularKernelProfile_one {α : ℝ} (hα : 0 < α) : 0 < triangularKernelProfile α 1 := by
  unfold triangularKernelProfile
  rw [Real.log_one, abs_zero, sub_zero, max_eq_right (by linarith only [hα])]
  exact mul_pos (by norm_num only) hα

end PseudoPrime.LLS.PaperStatements
