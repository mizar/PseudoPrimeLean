/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedReflectedCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellDeriv
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCellDeriv
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineBernsteinBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineTranslation

/-! # Slope jumps in the reflected Appendix A remainder -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Every unreflected node has integer local coordinate relative to a
subcell of the same parent. -/
theorem refined_neg_coord_at_node (S : ℝ) (j i k : ℕ) :
    refinedNegRefCoord S j k (S - refinedNegNode j i) = (i : ℝ) - k := by
  have hn : (refinedAppendixDivisions j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (refined_divisions_pos j).ne'
  rw [refinedNegRefCoord, sub_sub_cancel, refinedNegNode]
  linear_combination div_mul_cancel₀ (i : ℝ) hn

/-- Evaluate the slope model at the two physical endpoints of a subcell. -/
theorem refined_neg_ref_slope_at_nodes (S : ℝ) (j k : ℕ) :
    refinedNegRefSlope S j k (S - refinedNegNode j k) = refinedNegSlope j k 0 ∧
      refinedNegRefSlope S j k (S - refinedNegNode j (k + 1)) = refinedNegSlope j k 1 := by
  constructor
  · rw [refinedNegRefSlope, refined_neg_coord_at_node, sub_self]
  · rw [refinedNegRefSlope, refined_neg_coord_at_node, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_left]

/-- The absolute slope jumps at subcell boundaries sum to the same value
in the reflected and original order. -/
theorem refined_neg_parent_jumps_eq (S : ℝ) (j : ℕ) :
    let m := refinedAppendixDivisions j - 1
    let a := refinedNegRefNode S j
    (∑ k ∈ Finset.range m,
        |refinedNegRefSlope S j (m - k) (a (k + 1)) -
            refinedNegRefSlope S j (m - (k + 1)) (a (k + 1))|) =
      ∑ k ∈ Finset.range m, |refinedNegSlope j k 1 - refinedNegSlope j (k + 1) 0| := by
  let m := refinedAppendixDivisions j - 1
  let F (k : ℕ) := |refinedNegSlope j k 1 - refinedNegSlope j (k + 1) 0|
  change _ = ∑ k ∈ Finset.range m, F k
  rw [← Finset.sum_range_reflect F m]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  let i := m - 1 - k
  have hi : i + 1 = m - k := by
    dsimp only [i]
    rw [Nat.sub_right_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt hk')]
  have hi' : i = m - (k + 1) := by rw [← Nat.sub_sub, Nat.sub_right_comm]
  have ha : refinedNegRefNode S j (k + 1) = S - refinedNegNode j (i + 1) := by
    rw [refinedNegRefNode, hi, ← Nat.sub_sub, Nat.sub_right_comm]
  dsimp only [F]
  rw [ha, ← hi, ← hi', (refined_neg_ref_slope_at_nodes S j (i + 1)).1,
    (refined_neg_ref_slope_at_nodes S j i).2, abs_sub_comm]

/-- The absolute support slope and the sum of absolute negative-side slope
jumps in original cell order, including the join to the origin cell. -/
noncomputable def refinedNegJumpSum : ℝ :=
  |refinedNegSlope 0 0 0| +
    ∑ j ∈ Finset.range 66559,
      ((∑ k ∈ Finset.range (refinedAppendixDivisions j - 1),
          |refinedNegSlope j k 1 - refinedNegSlope j (k + 1) 0|) +
        |refinedNegSlope j (refinedAppendixDivisions j - 1) 1 - refinedNegSlope (j + 1) 0 0|)

private theorem neg_end_at_next_node (S : ℝ) (j : ℕ) :
    refinedNegRefSlope S j (refinedAppendixDivisions j - 1) (S - refinedNegNode (j + 1) 0) =
      refinedNegSlope j (refinedAppendixDivisions j - 1) 1 := by
  have hn := Nat.sub_add_cancel (show 1 ≤ refinedAppendixDivisions j from refined_divisions_pos j)
  rw [← refined_neg_parent_succ]
  simpa only [hn] using (refined_neg_ref_slope_at_nodes S j (refinedAppendixDivisions j - 1)).2

/-- The external support slope and all negative-side model jumps are
exactly the slope jump sum computed in the original cell order. -/
theorem refined_neg_grid_jumps_eq (S : ℝ) :
    let a (k : ℕ) := S - refinedNegNode (66559 - k) 0
    let L (k : ℕ) :=
      refinedNegRefSlope S (66558 - k) (refinedAppendixDivisions (66558 - k) - 1) (a k)
    let R (k : ℕ) := refinedNegRefSlope S (66558 - k) 0 (a (k + 1))
    |R 66558| + |refinedNegRefSlope S 66559 0 (a 0) - L 0| +
        (∑ k ∈ Finset.range 66558, |R k - L (k + 1)|) +
        (∑ j ∈ Finset.range 66559,
          let m := refinedAppendixDivisions (66558 - j) - 1
          let b := refinedNegRefNode S (66558 - j)
          ∑ k ∈ Finset.range m,
            |refinedNegRefSlope S (66558 - j) (m - k) (b (k + 1)) -
                refinedNegRefSlope S (66558 - j) (m - (k + 1)) (b (k + 1))|) =
      refinedNegJumpSum := by
  let a (k : ℕ) := S - refinedNegNode (66559 - k) 0
  let L (k : ℕ) := refinedNegRefSlope S (66558 - k) (refinedAppendixDivisions (66558 - k) - 1) (a k)
  let R (k : ℕ) := refinedNegRefSlope S (66558 - k) 0 (a (k + 1))
  let J (j : ℕ) :=
    |refinedNegSlope j (refinedAppendixDivisions j - 1) 1 - refinedNegSlope (j + 1) 0 0|
  let H (j : ℕ) :=
    ∑ k ∈ Finset.range (refinedAppendixDivisions j - 1),
      |refinedNegSlope j k 1 - refinedNegSlope j (k + 1) 0|
  let K (j : ℕ) :=
    let m := refinedAppendixDivisions j - 1
    let b := refinedNegRefNode S j
    ∑ k ∈ Finset.range m,
      |refinedNegRefSlope S j (m - k) (b (k + 1)) -
          refinedNegRefSlope S j (m - (k + 1)) (b (k + 1))|
  have hR : R 66558 = refinedNegSlope 0 0 0 := by
    simpa only [R, a, Nat.reduceSub, Nat.reduceAdd] using (refined_neg_ref_slope_at_nodes S 0 0).1
  have hO : |refinedNegRefSlope S 66559 0 (a 0) - L 0| = J 66558 := by
    dsimp only [a, L, J]
    simp only [Nat.sub_zero, Nat.reduceAdd, (refined_neg_ref_slope_at_nodes S 66559 0).1,
      neg_end_at_next_node S 66558, abs_sub_comm]
  have hJ : (∑ k ∈ Finset.range 66558, |R k - L (k + 1)|) = ∑ j ∈ Finset.range 66558, J j := by
    rw [← Finset.sum_range_reflect J 66558]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    let j := 66558 - 1 - k
    have h₁ : 66558 - k = j + 1 := by
      dsimp only [j]
      rw [Nat.sub_right_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt hk')]
    have h₂ : 66558 - (k + 1) = j := by rw [← Nat.sub_sub, Nat.sub_right_comm]
    have h₃ : 66559 - (k + 1) = j + 1 := by
      rw [Nat.succ_sub_succ_eq_sub]
      exact h₁
    dsimp only [R, L, a]
    rw [h₁, h₂, h₃, (refined_neg_ref_slope_at_nodes S (j + 1) 0).1, neg_end_at_next_node]
    exact abs_sub_comm _ _
  have hK : (∑ j ∈ Finset.range 66559, K (66558 - j)) = ∑ j ∈ Finset.range 66559, H j := by
    rw [show (66558 : ℕ) = 66559 - 1 by decide, Finset.sum_range_reflect]
    exact Finset.sum_congr rfl fun j _ ↦ refined_neg_parent_jumps_eq S j
  change
    |R 66558| + |refinedNegRefSlope S 66559 0 (a 0) - L 0| +
        (∑ k ∈ Finset.range 66558, |R k - L (k + 1)|) +
        (∑ j ∈ Finset.range 66559, K (66558 - j)) =
      refinedNegJumpSum
  rw [hR, hO, hJ, hK]
  change _ = |refinedNegSlope 0 0 0| + ∑ j ∈ Finset.range 66559, (H j + J j)
  have hlast : (∑ j ∈ Finset.range 66559, J j) = (∑ j ∈ Finset.range 66558, J j) + J 66558 :=
    Finset.sum_range_succ J 66558
  rw [Finset.sum_add_distrib, hlast]
  ring

/-- The normalized coordinate of the origin within its convolution cell. -/
noncomputable def refinedOriginCoord : ℝ :=
  1 - 10240 * (155 / 10 ^ 8)

/-- The two one-sided slope extensions at the reflected origin differ
by less than 1.896, using the certified boundary controls. -/
theorem refined_origin_slope_jump_lt (S : ℝ)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    |refinedPositiveSlope 66559 S S refinedOriginCoord -
          (refinedClipSlope 66559 0 1 refinedOriginCoord * (-10240))| <
      1896 / 1000 := by
  let e : ℝ := 155 / 10 ^ 8
  let t := refinedOriginCoord
  have ht₀ : 0 ≤ t := by norm_num only [t, refinedOriginCoord]
  have ht₁ : t ≤ 1 := by norm_num only [t, refinedOriginCoord]
  have h := integral_refined_spline_cell (by decide : 66559 < 578560) ht₀ ht₁
  have hx : (((66559 : ℕ) : ℝ) + t) / 10240 - 13 / 2 = -e := by
    norm_num only [t, e, refinedOriginCoord, Nat.cast_ofNat]
  rw [hcontrols, hx] at h
  dsimp only at h
  rw [refinedPositiveSlope, refinedClipSlope, refinedClipControls, hcontrols, sub_self, zero_div,
    Real.exp_zero, mul_one, refinedAppendixJump, refinedSplineTranslatedKernel, zero_sub]
  rw [h]
  norm_num only [cubicBernsteinSlope, cubicBernstein, splineLowerControl, cubicBlossom, min_def,
    refinedOriginCoord, t, Int.cast_ofNat, ite_false]

/-- At the reflected origin, the two local models give exactly the
pair of slopes in the boundary certificate. -/
theorem refined_origin_models_jump_lt (S : ℝ)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    |refinedPosRefSlope S 66559 S - refinedNegRefSlope S 66559 0 S| < 1896 / 1000 := by
  have hp : refinedPosRefCoord S 66559 S = refinedOriginCoord := by
    unfold refinedPosRefCoord refinedOriginCoord
    rw [sub_self, Nat.cast_ofNat]
    ring
  have hn : refinedNegRefCoord S 66559 0 S = refinedOriginCoord := by
    rw [refinedNegRefCoord, refined_origin_divisions, Nat.cast_one, one_mul, Nat.cast_zero,
      sub_zero]
    exact hp
  unfold refinedPosRefSlope refinedNegRefSlope
  rw [hp, hn]
  simpa only [refinedNegSlope, refined_origin_divisions, Nat.cast_one, Nat.cast_zero, zero_div,
    zero_add, div_one, mul_one] using refined_origin_slope_jump_lt S hcontrols

end PseudoPrime.PrimeTestBounds.MillerRabin
