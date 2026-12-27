/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedReflectedCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellDeriv
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison

/-! # Absolute curvature bounds for the negative Appendix A subcells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The clipped-control curvature cost of one negative subcell. -/
noncomputable def refinedNegCost (j k : ℕ) : ℝ :=
  let n := (refinedAppendixDivisions j : ℝ)
  let c := refinedClipControls j ((k : ℝ) / n) (((k : ℝ) + 1) / n)
  (3 / (refinedNegWidth j * (6 * 10240 * (10 ^ 15) ^ 2))) *
    (|(c.2.2.1 - c.2.1) - (c.2.1 - c.1)| + |(c.2.2.2 - c.2.2.1) - (c.2.2.1 - c.2.1)|)

/-- On any subcell the reflected curvature model has the full clipped
Bernstein cost as an upper bound. Change variables by reflection and use
the normalized subcell coordinate. No sign restriction on the endpoints
is needed for the model, including the cell crossing zero. -/
theorem refined_neg_cell_curvature_le (S : ℝ) (j k : ℕ) :
    (∫ x in S - (refinedNegNode j k + refinedNegWidth j)..S - refinedNegNode j k,
        |refinedNegRefCurvature S j k x|) ≤
      refinedNegCost j k := by
  let n := (refinedAppendixDivisions j : ℝ)
  let g (v : ℝ) :=
    |refinedClipCurvature j (k / n) ((k + 1) / n) ((v - refinedNegNode j k) / refinedNegWidth j) /
        refinedNegWidth j ^ 2|
  have he (x : ℝ) : |refinedNegRefCurvature S j k x| = g (S - x) := by
    dsimp only [refinedNegRefCurvature, refinedNegRefCoord, g, n]
    rw [refined_neg_coord, refinedNegWidth, one_div, inv_pow, div_inv_eq_mul, div_inv_eq_mul]
  rw [intervalIntegral.integral_congr (fun x _ ↦ he x), intervalIntegral.integral_comp_sub_left g S,
    sub_sub_cancel, sub_sub_cancel]
  exact refined_clip_physical_curvature_le j (k / n) ((k + 1) / n) _ (refined_neg_width_pos j)

/-- Bound the part of the origin subcell up to zero by the entire
subcell. The absolute curvature is continuous and nonnegative there. -/
theorem refined_origin_neg_curvature_le (S : ℝ) :
    (∫ x in S..S - refinedNegNode 66559 0, |refinedNegRefCurvature S 66559 0 x|) ≤
      refinedNegCost 66559 0 := by
  obtain ⟨hl, hr⟩ := refined_neg_origin_mem
  apply le_trans _ (refined_neg_cell_curvature_le S 66559 0)
  exact
    intervalIntegral.integral_mono_interval (sub_le_self S hr)
      (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hl)) le_rfl
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((refined_neg_ref_models S 66559 0).2.1.abs.intervalIntegrable _ _)

/-- Absolute curvature integrals for one negative parent, enumerated in
reflected order. -/
noncomputable def refinedNegParentCurv (S : ℝ) (j : ℕ) : ℝ :=
  let n := refinedAppendixDivisions j
  let a := refinedNegRefNode S j
  ∑ k ∈ Finset.range n, ∫ x in a k..a (k + 1), |refinedNegRefCurvature S j (n - 1 - k) x|

/-- Reverse the finite sum of costs to match the reflected subcell order.
The full-cell model estimate holds for every parent index. -/
theorem refined_neg_parent_curv_le (S : ℝ) (j : ℕ) :
    refinedNegParentCurv S j ≤
      ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegCost j k := by
  rw [← Finset.sum_range_reflect (refinedNegCost j)]
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨hl, hr⟩ := refined_neg_ref_node_step S (Finset.mem_range.mp hk)
  rw [Nat.sub_right_comm _ 1 k, hl, hr]
  exact refined_neg_cell_curvature_le S j _

/-- A bound on the negative clipped-control curvature sum controls all of the
negative model integrals in the global cosine estimate. -/
theorem refined_neg_model_budget_le (S : ℝ) :
    (∑ k ∈ Finset.range 66559, refinedNegParentCurv S (66558 - k)) +
        (∫ x in S..S - refinedNegNode 66559 0, |refinedNegRefCurvature S 66559 0 x|) ≤
      (∑ j ∈ Finset.range 66559,
          ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegCost j k) +
        refinedNegCost 66559 0 := by
  rw [show (66558 : ℕ) = 66559 - 1 by decide, Finset.sum_range_reflect]
  exact
    add_le_add (Finset.sum_le_sum fun j _ ↦ refined_neg_parent_curv_le S j)
      (refined_origin_neg_curvature_le S)

end PseudoPrime.PrimeTestBounds.MillerRabin
