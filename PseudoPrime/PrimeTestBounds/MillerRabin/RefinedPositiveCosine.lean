/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCellDeriv
public import PseudoPrime.AnalyticNumberTheory.General.CosinePartition
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCellDeriv

/-! # Cosine integration across the positive Appendix A grid -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Reflected grid boundaries in increasing order, starting at the right
support endpoint before reflection. -/
noncomputable def refinedPosNode (S : ℝ) (k : ℕ) : ℝ :=
  S - (50 + 155 / 10 ^ 8) + k / 10240

/-- The initial node is the reflection of the right support endpoint.
The zero grid offset vanishes, giving the lower limit of the full cells. -/
theorem refined_pos_node_zero (S : ℝ) : refinedPosNode S 0 = S - (50 + 155 / 10 ^ 8) := by
  rw [refinedPosNode, Nat.cast_zero, zero_div, add_zero]

/-- The last full positive grid node lies at the translated origin. -/
theorem refined_pos_node_origin (S : ℝ) : refinedPosNode S 512000 = S - 155 / 10 ^ 8 := by
  unfold refinedPosNode
  norm_num only [Nat.cast_ofNat]
  ring

/-- Positive reflected nodes are in increasing order. -/
theorem refined_pos_node_mono (S : ℝ) : Monotone (refinedPosNode S) := by
  intro k l hkl
  have h : (k : ℝ) ≤ l := by exact_mod_cast hkl
  unfold refinedPosNode
  gcongr

/-- The local coordinate decreases linearly from one at the left reflected
boundary to zero at the right reflected boundary. -/
theorem refined_pos_grid_coord (S x : ℝ) {k : ℕ} (hk : k ≤ 578559) :
    refinedPosRefCoord S (578559 - k) x = 1 - 10240 * (x - refinedPosNode S k) := by
  unfold refinedPosRefCoord refinedPosNode
  rw [Nat.cast_sub hk]
  rw [Nat.cast_ofNat]
  ring

/-- The reflected grid is uniformly spaced. -/
theorem refined_pos_grid_next (S : ℝ) (k : ℕ) :
    refinedPosNode S (k + 1) = refinedPosNode S k + 1 / 10240 := by
  unfold refinedPosNode
  rw [Nat.cast_add, Nat.cast_one]
  ring

/-- Inside any reflected cell with a valid index the coordinate lies strictly
between zero and one. This follows from the grid spacing and applies also to
the truncated cell at the origin. -/
theorem refined_pos_coord_mem (S : ℝ) {k : ℕ} (hk : k ≤ 578559) {x : ℝ}
    (hx : x ∈ Set.Ioo (refinedPosNode S k) (refinedPosNode S (k + 1))) :
    refinedPosRefCoord S (578559 - k) x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [refined_pos_grid_coord S x hk]
  have hr := hx.2
  rw [refined_pos_grid_next] at hr
  exact ⟨by linarith only [hr], by linarith only [hx.1]⟩

/-- The nonnegative portion's full cell model differentiates the actual
remainder on each open reflected grid interval. -/
theorem hasDerivAt_refined_pos_grid_model (S : ℝ) {k : ℕ} (hk : k < 512000) {x : ℝ}
    (hx : x ∈ Set.Ioo (refinedPosNode S k) (refinedPosNode S (k + 1))) :
    HasDerivAt (fun y ↦ refinedAppendixRemainder (S - y)) (refinedPosRefSlope S (578559 - k) x)
      x := by
  have hu : 0 < S - x := by
    have hr := hx.2.trans_le (refined_pos_node_mono S (Nat.succ_le_of_lt hk))
    rw [refined_pos_node_origin S] at hr
    linarith only [hr]
  have hj : 578559 - k < 578560 := Nat.lt_succ_of_le (Nat.sub_le _ _)
  have ht := refined_pos_coord_mem S (hk.le.trans (by decide)) hx
  exact hasDerivAt_refined_pos_ref_model hj hu ht.1 ht.2

/-- Two adjacent reflected slope models agree at their shared node. The local
coordinates are zero and one, including the join with the short origin cell. -/
theorem refined_pos_grid_slope_join (S : ℝ) {k : ℕ} (hk : k < 578559) :
    refinedPosRefSlope S (578559 - k) (refinedPosNode S (k + 1)) =
      refinedPosRefSlope S (578559 - (k + 1)) (refinedPosNode S (k + 1)) := by
  let j := 578559 - (k + 1)
  have he : 578559 - k = j + 1 := by
    dsimp only [j]
    rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hk)]
  have h₀ : refinedPosRefCoord S (578559 - k) (refinedPosNode S (k + 1)) = 0 := by
    rw [refined_pos_grid_coord S _ hk.le, refined_pos_grid_next]
    ring
  have h₁ : refinedPosRefCoord S j (refinedPosNode S (k + 1)) = 1 := by
    dsimp only [j]
    rw [refined_pos_grid_coord S _ hk]
    ring
  unfold refinedPosRefSlope
  rw [h₀, he, h₁]
  exact (refined_positive_slope_adjacent j S (refinedPosNode S (k + 1))).symm

/-- Sum the twice-integrated cosine identity across the complete
positive convolution cells. All interior slope terms vanish. -/
theorem refined_pos_cosine_parts (S t : ℝ)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    let a := refinedPosNode S
    let f (x : ℝ) := refinedAppendixRemainder (S - x)
    let d (k : ℕ) := refinedPosRefSlope S (578559 - k)
    let q (k : ℕ) := refinedPosRefCurvature S (578559 - k)
    t ^ 2 * (∫ x in a 0..a 512000, f x * Real.cos (x * t)) =
      t * (f (a 512000) * Real.sin (a 512000 * t) - f (a 0) * Real.sin (a 0 * t)) +
          d 511999 (a 512000) * Real.cos (a 512000 * t) -
        d 0 (a 0) * Real.cos (a 0 * t) -
        ∑ k ∈ Finset.range 512000, ∫ x in a k..a (k + 1), q k x * Real.cos (x * t) := by
  let a := refinedPosNode S
  let f (x : ℝ) := refinedAppendixRemainder (S - x)
  let d (k : ℕ) := refinedPosRefSlope S (578559 - k)
  let q (k : ℕ) := refinedPosRefCurvature S (578559 - k)
  have hf : Continuous f :=
    (continuous_refined_appendix_remainder hcontrols).comp' (continuous_const.sub continuous_id')
  have hm := refined_pos_node_mono S
  have hfd (k : ℕ) (hk : k < 511999 + 1) (x : ℝ)
    (hx : x ∈ Set.Ioo (min (a k) (a (k + 1))) (max (a k) (a (k + 1)))) :
    HasDerivAt f (d k x) x := by
    have hle := hm (Nat.le_succ k)
    rw [min_eq_left hle, max_eq_right hle] at hx
    exact hasDerivAt_refined_pos_grid_model S hk hx
  have he :=
    AnalyticNumberTheory.General.cosine_integral_partition (n := 511999) (a := a) (f := f) (d := d)
      (q := q) (t := t) hf (fun k _ ↦ (refined_pos_ref_continuous S (578559 - k)).1.continuousOn)
      hfd (fun k _ x _ ↦ hasDerivAt_refined_pos_ref_slope S (578559 - k) x)
      (fun k _ ↦ (refined_pos_ref_continuous S (578559 - k)).2.intervalIntegrable _ _)
  have hjumps :
    (∑ k ∈ Finset.range 511999,
        (d k (a (k + 1)) - d (k + 1) (a (k + 1))) * Real.cos (a (k + 1) * t)) =
      0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h := refined_pos_grid_slope_join S ((Finset.mem_range.mp hk).trans (by decide))
    change d k (a (k + 1)) = d (k + 1) (a (k + 1)) at h
    rw [h, sub_self, zero_mul]
  rw [hjumps, add_zero] at he
  exact he

end PseudoPrime.PrimeTestBounds.MillerRabin
