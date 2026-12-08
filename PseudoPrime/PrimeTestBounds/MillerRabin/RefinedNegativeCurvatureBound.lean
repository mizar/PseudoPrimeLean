/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedReflectedCosine
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCurvatureBound
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellDeriv
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison

/-! # Absolute curvature bounds for the negative Appendix A subcells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- On a negative clipped subcell, a function given by the reflected
kernel has the scaled Bernstein curvature as its second derivative. -/
theorem hasDerivAt_clip_cell_deriv {f : ℝ → ℝ} {fine : Finset ℕ} {j k n : ℕ} (hj : j < 578560)
    (hn : n = if j ∈ fine then 128 else 1) (hk : k < n) {e S x : ℝ}
    (heq : ∀ y, S - y < 0 → f y = refinedSplineClipKernel fine e (S - y)) (hu : S - x < 0)
    (hl : (k : ℝ) / n < 10240 * (S - x - e + 13 / 2) - j)
    (hr : 10240 * (S - x - e + 13 / 2) - j < ((k : ℝ) + 1) / n) :
    HasDerivAt (deriv f)
      (refinedClipCurvature j (k / (n : ℝ)) ((k + 1 : ℝ) / n)
          ((n : ℝ) * (10240 * (S - x - e + 13 / 2) - j) - k) *
        (10240 * (n : ℝ)) ^ 2)
      x := by
  let z (y : ℝ) := 10240 * (S - y - e + 13 / 2) - j
  have hc : Continuous z := by
    dsimp only [z]; fun_prop
  have hs : Continuous (fun y : ℝ ↦ S - y) := continuous_const.sub continuous_id'
  apply
    (hasDerivAt_reflected_clip_slope j (k / (n : ℝ)) ((k + 1 : ℝ) / n) S e x n
        k).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hl,
    (isOpen_lt hc continuous_const).mem_nhds hr, (isOpen_lt hs continuous_const).mem_nhds hu] with y
    hyl hyr hy
  have hd := hasDerivAt_reflected_clip_cell (fine := fine) hj hn hk hy hyl hyr
  apply HasDerivAt.deriv
  apply hd.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt hs continuous_const).mem_nhds hy] with v hv
  exact heq v hv

/-- On a complete negative subcell, reflection preserves the absolute
curvature integral. The clipped control differences bound its value. -/
theorem reflected_clip_curvature_le {f : ℝ → ℝ} {fine : Finset ℕ} {j k n : ℕ} (hj : j < 578560)
    (hn : n = if j ∈ fine then 128 else 1) (hk : k < n) {e S : ℝ}
    (heq : ∀ y, S - y < 0 → f y = refinedSplineClipKernel fine e (S - y))
    (hneg : e - 13 / 2 + ((j : ℝ) + ((k : ℝ) + 1) / n) / 10240 ≤ 0) :
    let a := (k : ℝ) / n
    let b := ((k : ℝ) + 1) / n
    let w : ℝ := 1 / (10240 * n)
    let s := e - 13 / 2 + ((j : ℝ) + a) / 10240
    let c := refinedClipControls j a b
    (∫ x in S - (s + w)..S - s, |deriv (deriv f) x|) ≤
      (3 / (w * (6 * 10240 * (10 ^ 15) ^ 2))) *
        (|(c.2.2.1 - c.2.1) - (c.2.1 - c.1)| + |(c.2.2.2 - c.2.2.1) - (c.2.2.1 - c.2.1)|) := by
  let a := (k : ℝ) / n
  let b := ((k : ℝ) + 1) / n
  let w : ℝ := 1 / (10240 * n)
  let s := e - 13 / 2 + ((j : ℝ) + a) / 10240
  have hN : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hw : 0 < w := by
    dsimp only [w]; positivity
  have hs : s + w = e - 13 / 2 + ((j : ℝ) + b) / 10240 := by
    dsimp only [s, w, a, b]
    field_simp; ring
  have hab : S - (s + w) ≤ S - s := by linarith only [hw]
  let g (u : ℝ) := |refinedClipCurvature j a b ((u - s) / w) / w ^ 2|
  have hEq (x : ℝ) (hx : x ∈ Set.Ioo (S - (s + w)) (S - s)) : |deriv (deriv f) x| = g (S - x) := by
    have hlo : s < S - x := by linarith only [hx.2]
    have hhi : S - x < s + w := by linarith only [hx.1]
    have hU : S - x < 0 := hhi.trans_le (hs ▸ hneg)
    have hl : a < 10240 * (S - x - e + 13 / 2) - j := by
      dsimp only [s] at hlo
      linarith only [hlo]
    have hr : 10240 * (S - x - e + 13 / 2) - j < b := by
      rw [hs] at hhi
      linarith only [hhi]
    rw [(hasDerivAt_clip_cell_deriv hj hn hk heq hU hl hr).deriv]
    change |_| = |refinedClipCurvature j a b ((S - x - s) / w) / w ^ 2|
    have ht : (n : ℝ) * (10240 * (S - x - e + 13 / 2) - j) - k = (S - x - s) / w := by
      dsimp only [s, w, a]
      field_simp; ring
    rw [ht]
    apply congrArg abs
    dsimp only [w]
    field_simp; ring
  change (∫ x in S - (s + w)..S - s, |deriv (deriv f) x|) ≤ _
  rw [intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume) hab hEq,
    intervalIntegral.integral_comp_sub_left g S, sub_sub_cancel, sub_sub_cancel]
  exact refined_clip_physical_curvature_le j a b s hw

/-- On a negative initial part of a subcell, reflection preserves the absolute
curvature integral. The clipped control differences bound its value. -/
theorem reflected_clip_partial_curvature_le {f : ℝ → ℝ} {fine : Finset ℕ} {j k n : ℕ}
    (hj : j < 578560) (hn : n = if j ∈ fine then 128 else 1) (hk : k < n) {e S u : ℝ}
    (heq : ∀ y, S - y < 0 → f y = refinedSplineClipKernel fine e (S - y))
    (hloU : e - 13 / 2 + ((j : ℝ) + (k : ℝ) / n) / 10240 ≤ u)
    (hhiU : u ≤ e - 13 / 2 + ((j : ℝ) + ((k : ℝ) + 1) / n) / 10240) (hneg : u ≤ 0) :
    let a := (k : ℝ) / n
    let b := ((k : ℝ) + 1) / n
    let w : ℝ := 1 / (10240 * n)
    let s := e - 13 / 2 + ((j : ℝ) + a) / 10240
    let c := refinedClipControls j a b
    (∫ x in S - u..S - s, |deriv (deriv f) x|) ≤
      (3 / (w * (6 * 10240 * (10 ^ 15) ^ 2))) *
        (|(c.2.2.1 - c.2.1) - (c.2.1 - c.1)| + |(c.2.2.2 - c.2.2.1) - (c.2.2.1 - c.2.1)|) := by
  let a := (k : ℝ) / n
  let b := ((k : ℝ) + 1) / n
  let w : ℝ := 1 / (10240 * n)
  let s := e - 13 / 2 + ((j : ℝ) + a) / 10240
  have hN : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hw : 0 < w := by
    dsimp only [w]; positivity
  have hs : s + w = e - 13 / 2 + ((j : ℝ) + b) / 10240 := by
    dsimp only [s, w, a, b]
    field_simp; ring
  have hab : S - u ≤ S - s := sub_le_sub_left hloU S
  let g (u : ℝ) := |refinedClipCurvature j a b ((u - s) / w) / w ^ 2|
  have hEq (x : ℝ) (hx : x ∈ Set.Ioo (S - u) (S - s)) : |deriv (deriv f) x| = g (S - x) := by
    have hlo : s < S - x := by linarith only [hx.2]
    have hxu : S - x < u := by linarith only [hx.1]
    have hhi : S - x < s + w := hxu.trans_le (hs ▸ hhiU)
    have hU : S - x < 0 := hxu.trans_le hneg
    have hl : a < 10240 * (S - x - e + 13 / 2) - j := by
      dsimp only [s] at hlo
      linarith only [hlo]
    have hr : 10240 * (S - x - e + 13 / 2) - j < b := by
      rw [hs] at hhi
      linarith only [hhi]
    rw [(hasDerivAt_clip_cell_deriv hj hn hk heq hU hl hr).deriv]
    change |_| = |refinedClipCurvature j a b ((S - x - s) / w) / w ^ 2|
    have ht : (n : ℝ) * (10240 * (S - x - e + 13 / 2) - j) - k = (S - x - s) / w := by
      dsimp only [s, w, a]
      field_simp; ring
    rw [ht]
    apply congrArg abs
    dsimp only [w]
    field_simp; ring
  change (∫ x in S - u..S - s, |deriv (deriv f) x|) ≤ _
  rw [intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume) hab hEq,
    intervalIntegral.integral_comp_sub_left g S, sub_sub_cancel, sub_sub_cancel]
  have hg : Continuous g := by
    rcases he : refinedClipControls j a b with ⟨p, q, r, t⟩
    dsimp only [g, refinedClipCurvature]
    rw [he]
    dsimp only [cubicBernsteinCurvature]
    fun_prop
  apply le_trans _ (refined_clip_physical_curvature_le j a b s hw)
  exact
    intervalIntegral.integral_mono_interval le_rfl hloU (hs ▸ hhiU)
      (Filter.Eventually.of_forall fun x ↦ abs_nonneg _) (hg.intervalIntegrable _ _)

/-- The clipped-control curvature cost of one negative subcell. -/
noncomputable def refinedNegCost (j k : ℕ) : ℝ :=
  let n := (refinedAppendixDivisions j : ℝ)
  let c := refinedClipControls j ((k : ℝ) / n) (((k : ℝ) + 1) / n)
  (3 / (refinedNegWidth j * (6 * 10240 * (10 ^ 15) ^ 2))) *
    (|(c.2.2.1 - c.2.1) - (c.2.1 - c.1)| + |(c.2.2.2 - c.2.2.1) - (c.2.2.1 - c.2.1)|)

/-- The actual reflected Appendix A remainder obeys the clipped curvature
budget in every parent cell lying entirely on the negative side. -/
theorem refined_neg_cell_curvature_le (S : ℝ) {j k : ℕ} (hj : j < 66559)
    (hk : k < refinedAppendixDivisions j) :
    (∫ x in S - (refinedNegNode j k + refinedNegWidth j)..S - refinedNegNode j k,
        |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x|) ≤
      refinedNegCost j k := by
  let n := refinedAppendixDivisions j
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hkR : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
  have hjR : (j : ℝ) ≤ 66558 := by exact_mod_cast (show j ≤ 66558 by omega)
  have hfrac : ((k : ℝ) + 1) / n ≤ 1 := (div_le_one hn).mpr hkR
  have hneg : 155 / 10 ^ 8 - 13 / 2 + ((j : ℝ) + ((k : ℝ) + 1) / n) / 10240 ≤ 0 := by
    linarith only [hfrac, hjR]
  have heq (y : ℝ) (hy : S - y < 0) :
    refinedAppendixRemainder (S - y) =
      refinedSplineClipKernel refinedGainCells.toFinset (155 / 10 ^ 8) (S - y) := by
    rw [refinedAppendixRemainder, ite_eq_right (not_le_of_gt hy), sub_zero, refinedAppendixEnvelope]
  exact reflected_clip_curvature_le (show j < 578560 by omega) rfl hk heq hneg

/-- Sum the curvature allowance over all complete negative parent cells
and all of their Appendix A subcells. -/
theorem refined_neg_full_curvature_le (S : ℝ) :
    (∑ j ∈ Finset.range 66559,
        ∑ k ∈ Finset.range (refinedAppendixDivisions j),
          ∫ x in S - (refinedNegNode j k + refinedNegWidth j)..S - refinedNegNode j k,
            |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x|) ≤
      ∑ j ∈ Finset.range 66559,
        ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegCost j k := by
  exact
    Finset.sum_le_sum fun _ hj ↦
      Finset.sum_le_sum fun _ hk ↦
        refined_neg_cell_curvature_le S (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)

/-- Bound the curvature integral on the negative part of the origin cell. -/
theorem refined_origin_neg_curvature_le (S : ℝ) :
    (∫ x in S..S - refinedNegNode 66559 0,
        |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x|) ≤
      refinedNegCost 66559 0 := by
  have heq (y : ℝ) (hy : S - y < 0) :
    refinedAppendixRemainder (S - y) =
      refinedSplineClipKernel refinedGainCells.toFinset (155 / 10 ^ 8) (S - y) := by
    rw [refinedAppendixRemainder, ite_eq_right (not_le_of_gt hy), sub_zero, refinedAppendixEnvelope]
  have hk : 0 < refinedAppendixDivisions 66559 := by
    rw [refined_origin_divisions]; decide
  have hlo :
    155 / 10 ^ 8 - 13 / 2 +
        (((66559 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) / refinedAppendixDivisions 66559) / 10240 ≤
      0 := by
    rw [refined_origin_divisions]
    norm_num
  have hhi :
    0 ≤
      155 / 10 ^ 8 - 13 / 2 +
        (((66559 : ℕ) : ℝ) + (((0 : ℕ) : ℝ) + 1) / refinedAppendixDivisions 66559) / 10240 := by
    rw [refined_origin_divisions]
    norm_num
  have h :=
    reflected_clip_partial_curvature_le (j := 66559) (k := 0) (n := refinedAppendixDivisions 66559)
      (by decide) rfl hk heq hlo hhi le_rfl
  simpa only [sub_zero, refinedNegNode, refinedNegCost, refinedNegWidth] using h

/-- The negative-side curvature budget includes the complete subcells
and the truncated interval ending at zero. -/
theorem refined_neg_total_curvature_le (S : ℝ) :
    (∑ j ∈ Finset.range 66559,
          ∑ k ∈ Finset.range (refinedAppendixDivisions j),
            ∫ x in S - (refinedNegNode j k + refinedNegWidth j)..S - refinedNegNode j k,
              |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x|) +
        (∫ x in S..S - refinedNegNode 66559 0,
          |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x|) ≤
      (∑ j ∈ Finset.range 66559,
          ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegCost j k) +
        refinedNegCost 66559 0 :=
  add_le_add (refined_neg_full_curvature_le S) (refined_origin_neg_curvature_le S)

/-- Absolute curvature integrals for one negative parent, enumerated in
reflected order. -/
noncomputable def refinedNegParentCurv (S : ℝ) (j : ℕ) : ℝ :=
  let n := refinedAppendixDivisions j
  let a := refinedNegRefNode S j
  ∑ k ∈ Finset.range n, ∫ x in a k..a (k + 1), |refinedNegRefCurvature S j (n - 1 - k) x|

/-- The order of summation does not affect the curvature integral of a
negative parent. The integrands can be replaced by the second derivative. -/
theorem refined_neg_parent_curv_eq (S : ℝ) {j : ℕ} (hj : j < 66559) :
    refinedNegParentCurv S j =
      ∑ k ∈ Finset.range (refinedAppendixDivisions j),
        ∫ x in S - (refinedNegNode j k + refinedNegWidth j)..S - refinedNegNode j k,
          |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x| := by
  let n := refinedAppendixDivisions j
  let g (k : ℕ) :=
    ∫ x in S - (refinedNegNode j k + refinedNegWidth j)..S - refinedNegNode j k,
      |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x|
  change _ = ∑ k ∈ Finset.range n, g k
  rw [← Finset.sum_range_reflect g n]
  unfold refinedNegParentCurv
  dsimp only
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  let i := n - 1 - k
  have hi : i < n := by
    dsimp only [i]; omega
  obtain ⟨hl, hr⟩ := refined_neg_ref_node_step S hk'
  have he : n - 1 - k = n - k - 1 := by omega
  rw [← he] at hl hr
  have hle := refined_neg_ref_node_mono S j (Nat.le_succ k)
  rw [hl, hr] at hle ⊢
  exact
    integral_abs_curvature_model hle (fun _ hx ↦ hasDerivAt_refined_neg_full_model hj hi S hx)
      (fun x _ ↦ (refined_neg_ref_models S j i).2.2 x)

/-- A bound on the negative clipped-control curvature sum controls all of the
negative model integrals in the global cosine estimate. -/
theorem refined_neg_model_budget_le (S : ℝ) {B : ℝ}
    (hB :
      (∑ j ∈ Finset.range 66559,
            ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegCost j k) +
          refinedNegCost 66559 0 ≤
        B) :
    (∑ k ∈ Finset.range 66559, refinedNegParentCurv S (66558 - k)) +
        (∫ x in S..S - refinedNegNode 66559 0, |refinedNegRefCurvature S 66559 0 x|) ≤
      B := by
  rw [show (66558 : ℕ) = 66559 - 1 by decide, Finset.sum_range_reflect]
  have hsum :
    (∑ j ∈ Finset.range 66559, refinedNegParentCurv S j) =
      ∑ j ∈ Finset.range 66559,
        ∑ k ∈ Finset.range (refinedAppendixDivisions j),
          ∫ x in S - (refinedNegNode j k + refinedNegWidth j)..S - refinedNegNode j k,
            |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x| :=
    Finset.sum_congr rfl fun j hj ↦ refined_neg_parent_curv_eq S (Finset.mem_range.mp hj)
  have h₀ : refinedNegNode 66559 0 ≤ 0 := by norm_num [refinedNegNode]
  have hle : S ≤ S - refinedNegNode 66559 0 := by linarith only [h₀]
  have hO :=
    integral_abs_curvature_model hle (fun _ hx ↦ hasDerivAt_refined_origin_neg_model S hx)
      (fun x _ ↦ (refined_neg_ref_models S 66559 0).2.2 x)
  rw [hsum, hO]
  exact (refined_neg_total_curvature_le S).trans hB

end PseudoPrime.PrimeTestBounds.MillerRabin
